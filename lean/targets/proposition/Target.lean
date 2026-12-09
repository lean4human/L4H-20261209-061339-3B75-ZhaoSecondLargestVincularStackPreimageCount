import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Card

/-- A copy of the pattern 1-23 in a word read from top to bottom.
Only the positions playing 2 and 3 must be adjacent. -/
def zhaoContains1Dash23 (word : List ℕ) : Prop :=
  ∃ i : Fin word.length, ∃ j : Fin word.length,
    i.val < j.val ∧ j.val + 1 < word.length ∧
      word[i.val]! < word[j.val]! ∧ word[j.val]! < word[j.val + 1]!

instance (word : List ℕ) : Decidable (zhaoContains1Dash23 word) := by
  unfold zhaoContains1Dash23
  infer_instance

/-- Try to push the next input. If the resulting stack contains 1-23, emit
the top entry and try the same input again. Return the emitted word and the
new stack, with the top first. -/
def zhaoPush1Dash23 (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [x])
  | top :: rest =>
      if zhaoContains1Dash23 (x :: top :: rest) then
        let result := zhaoPush1Dash23 x rest
        (top :: result.1, result.2)
      else
        ([], x :: top :: rest)

/-- Read the input left to right, then emit the remaining stack top first. -/
def zhaoProcess1Dash23 : List ℕ → List ℕ → List ℕ
  | [], stack => stack
  | x :: input, stack =>
      let result := zhaoPush1Dash23 x stack
      result.1 ++ zhaoProcess1Dash23 input result.2

def zhaoSC1Dash23 (input : List ℕ) : List ℕ :=
  zhaoProcess1Dash23 input []

/-- One-line permutations in the paper's symmetric group S_n. -/
def zhaoIsPermutation (n : ℕ) (word : List ℕ) : Prop :=
  word.Perm (List.range' 1 n)

/-- The fibre over an output, as a finite set of input permutations. -/
def zhaoFibre1Dash23 (n : ℕ) (output : List ℕ) : Finset (List ℕ) :=
  (((List.range' 1 n).permutations').filter
    (fun input => zhaoSC1Dash23 input == output)).toFinset

def zhaoPreimageCount1Dash23 (n : ℕ) (output : List ℕ) : ℕ :=
  (zhaoFibre1Dash23 n output).card

/-- William Zhao, arXiv:2410.17057v1, Conjecture 5.2, first sentence.
The stated count is attained and there is exactly one distinct larger
attained count. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let k := 2 ^ (n - 3)
    (∃ output, zhaoIsPermutation n output ∧ zhaoPreimageCount1Dash23 n output = k) ∧
      ∃ m, k < m ∧
        (∃ output, zhaoIsPermutation n output ∧ zhaoPreimageCount1Dash23 n output = m) ∧
        ∀ output, zhaoIsPermutation n output →
          k < zhaoPreimageCount1Dash23 n output → zhaoPreimageCount1Dash23 n output = m
