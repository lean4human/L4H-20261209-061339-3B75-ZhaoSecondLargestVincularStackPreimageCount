-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S1.Words.Patterns.ZhaoVincularPreimageRefutations

open D5.S1.Words.Patterns.ZhaoVincularPreimageRefutations

private theorem zhaoContains_eq (word : List ℕ) :
    zhaoContains1Dash23 word = Contains false word := rfl

private theorem zhaoPush_eq (x : ℕ) (stack : List ℕ) :
    zhaoPush1Dash23 x stack = Push false x stack := by
  induction stack with
  | nil => rfl
  | cons top rest ih =>
    simp only [zhaoPush1Dash23, Push, zhaoContains_eq, ih]

private theorem zhaoProcess_eq (input stack : List ℕ) :
    zhaoProcess1Dash23 input stack = Process false input stack := by
  induction input generalizing stack with
  | nil => rfl
  | cons x input ih =>
    simp only [zhaoProcess1Dash23, Process, zhaoPush_eq, ih]

private theorem zhaoPreimageCount_eq (n : ℕ) (output : List ℕ) :
    zhaoPreimageCount1Dash23 n output = F false n output := by
  simp only [zhaoPreimageCount1Dash23, zhaoFibre1Dash23, F, Fibre, Sn,
    zhaoSC1Dash23, SC, zhaoProcess_eq]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  have atFive : SecondLargestIs 5 4 := by
    have firstClause := claim 5 (by decide)
    simpa only [zhaoPreimageCount_eq, zhaoIsPermutation, SecondLargestIs, IsPerm]
      using firstClause
  obtain ⟨_, m, _, _, allLarger⟩ := atFive
  have five : F false 5 [3, 2, 4, 1, 5] = 5 := by decide +kernel
  have eight : F false 5 [4, 3, 2, 1, 5] = 8 := by decide +kernel
  have equalsFive := allLarger [3, 2, 4, 1, 5] (by decide +kernel) (by rw [five]; decide)
  have equalsEight := allLarger [4, 3, 2, 1, 5] (by decide +kernel) (by rw [eight]; decide)
  omega
