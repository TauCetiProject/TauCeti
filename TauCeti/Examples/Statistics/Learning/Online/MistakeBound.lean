/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Online.Halving
public import TauCeti.Statistics.Learning.Online.Thresholds

/-!
# Examples: mistakes, the halving learner and the ranking of the standard optimal learner

Small classes on which the mistake bounds of online learners can be computed by hand.

* The learner that always predicts `true` errs twice on `[(0, false), (1, true), (2, false)]`.
  On a one-member class `{h}`, the learner that predicts `h x` makes no mistake on any realizable
  sequence.
* On the pair `{h, fun x ↦ !h x}` the halving learner meets a tie in the first round: one of the
  two members is `true` at the instance, and the tie goes to `true`. So the label `false` costs one
  mistake, and its mistake bound is `1 = ⌊log₂ 2⌋`. On the class of all classifiers on `Fin n`
  its mistake bound is `n = ⌊log₂ 2 ^ n⌋`, by `Set.mistakeBound_halvingLearner_univ`.
* The halving bound needs a finite class. The thresholds on `ℕ` form an infinite class, whose
  `Set.ncard` is `0`. So the halving learner predicts `true` in the first round and errs on the
  sequence `[(0, false)]`, which the threshold at `0` realizes, while `Nat.log 2 0 = 0`.
* The standard optimal learner must rank an empty part of the version space below a one-member
  part. The learner that compares the two parts by their Littlestone dimensions, both `0` here,
  always predicts `true` on the class `{fun _ ↦ false}`. It errs in every round of the sequences
  that repeat one instance with the label `false`, so its mistake bound is `⊤`, while the
  Littlestone dimension of the class is `0`.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), Definition 21.1 and Theorem 21.3.
-/

public section

open Set

namespace TauCeti.Examples.MistakeBound

variable {X : Type*}

/-! ### Mistakes of simple learners -/

/-- The learner that always predicts `true` errs in rounds `0` and `2` of the sequence
`[(0, false), (1, true), (2, false)]`. -/
theorem mistakes_const_true :
    mistakes (fun _ _ ↦ true : Learner ℕ) [(0, false), (1, true), (2, false)] = 2 := by
  -- Split the sequence into its rounds, which `mistakes_append_singleton` counts one at a time.
  rw [show [(0, false), (1, true), (2, false)] =
    [] ++ [(0, false)] ++ [(1, true)] ++ [(2, false)] from rfl]
  simp only [mistakes_append_singleton, mistakes_nil]
  decide

/-- On the one-member class `{h}`, the learner that predicts `h x` at `x`, whatever the history,
makes no mistake on a realizable sequence: its mistake bound is `0`. -/
theorem mistakeBound_const_singleton (h : X → Bool) :
    mistakeBound (fun _ ↦ h) ({h} : Set (X → Bool)) = 0 := by
  refine nonpos_iff_eq_zero.1 (mistakeBound_le_iff.2 fun s hs ↦ ?_)
  obtain ⟨_, rfl, hh⟩ := isRealizable_iff.1 hs
  clear hs
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s p ih =>
    rw [List.forall_mem_append, List.forall_mem_singleton] at hh
    simp [ih hh.1, hh.2]

/-! ### The halving learner -/

/-- On the pair `{h, fun x ↦ !h x}`, the version space before any example is the whole pair and
exactly one of its members is `true` at `x`. The tie `2 ≤ 2 * 1` sends the prediction of the
halving learner to `true`. -/
theorem halvingLearner_pair_not_nil (h : X → Bool) (x : X) :
    halvingLearner {h, fun x ↦ !h x} [] x = true := by
  have hne : h ≠ fun x ↦ !h x := fun e ↦ by simpa using congrFun e x
  have hsep : {g ∈ ({h, fun x ↦ !h x} : Set (X → Bool)) | g x = true} =
      {if h x then h else fun x ↦ !h x} := by
    ext g
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, hg⟩ <;> simp_all
    · rintro rfl
      cases hx : h x <;> simp [hx]
  rw [halvingLearner_eq_true_iff, versionSpace_nil, ncard_pair hne, hsep, ncard_singleton]

/-- On the pair `{h, fun x ↦ !h x}`, the halving learner errs on the one-round sequence that
labels `x` with `false`, which the member equal to `false` at `x` realizes. -/
theorem mistakes_halvingLearner_pair_not (h : X → Bool) (x : X) :
    mistakes (halvingLearner {h, fun x ↦ !h x}) [(x, false)] = 1 := by
  rw [← List.nil_append [(x, false)], mistakes_append_singleton,
    halvingLearner_pair_not_nil]
  simp

/-- On the pair `{h, fun x ↦ !h x}` over a nonempty type, the halving learner has mistake bound
`1 = ⌊log₂ 2⌋`: the halving bound is attained. -/
theorem mistakeBound_halvingLearner_pair_not [Nonempty X] (h : X → Bool) :
    mistakeBound (halvingLearner {h, fun x ↦ !h x}) {h, fun x ↦ !h x} = 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hne : h ≠ fun x ↦ !h x := fun e ↦ by simpa using congrFun e x
  refine le_antisymm ?_ ((littlestoneDim_pair_not h).symm.trans_le
    (littlestoneDim_le_mistakeBound _ _))
  have hlog : Nat.log 2 2 = 1 := by simpa using Nat.log_pow one_lt_two 1
  simpa [ncard_pair hne, hlog] using
    mistakeBound_halvingLearner_le _ (toFinite {h, fun x ↦ !h x})

/-! ### The halving bound needs a finite class -/

/-- On the thresholds on `ℕ`, the halving learner predicts `true` in round `0`: the version space
is the whole infinite class, whose `Set.ncard` is `0`. -/
theorem halvingLearner_thresholds_nat_nil (x : ℕ) : halvingLearner (thresholds ℕ) [] x = true := by
  rw [halvingLearner_eq_true_iff, versionSpace_nil, infinite_thresholds.ncard]
  exact Nat.zero_le _

/-- The threshold at `0` realizes the sequence `[(0, false)]`. -/
theorem isRealizable_thresholds_nat_zero_false : (thresholds ℕ).IsRealizable [(0, false)] :=
  isRealizable_iff.2 ⟨_, mem_thresholds.2 ⟨0, rfl⟩, by simp⟩

/-- On the thresholds on `ℕ`, the halving learner errs on `[(0, false)]`. -/
theorem mistakes_halvingLearner_thresholds_nat :
    mistakes (halvingLearner (thresholds ℕ)) [(0, false)] = 1 := by
  rw [← List.nil_append [(0, false)], mistakes_append_singleton,
    halvingLearner_thresholds_nat_nil]
  simp

/-- Finiteness is needed in the halving bound `Set.mistakeBound_halvingLearner_le`: on the
infinite class of the thresholds on `ℕ`, the halving learner makes a mistake on a realizable
sequence, while `Nat.log 2 (thresholds ℕ).ncard = 0`. -/
theorem not_mistakeBound_halvingLearner_thresholds_nat_le :
    ¬mistakeBound (halvingLearner (thresholds ℕ)) (thresholds ℕ) ≤
      (Nat.log 2 (thresholds ℕ).ncard : ℕ∞) := by
  intro hle
  have := (mistakes_le_mistakeBound _ isRealizable_thresholds_nat_zero_false).trans hle
  simp [mistakes_halvingLearner_thresholds_nat, infinite_thresholds.ncard] at this

/-! ### Ranking the parts of the version space by their dimension fails -/

/-- The learner that compares the members of the version space that are `false` at `x` with
those that are `true` at `x` by their Littlestone dimensions, ties going to `true`. Unlike
`Set.standardOptimalLearner`, it does not rank an empty part below a one-member part. -/
noncomputable def dimRankingLearner (H : Set (X → Bool)) : Learner X := fun s x ↦
  decide ({h ∈ versionSpace H s | h x = false}.littlestoneDim ≤
    {h ∈ versionSpace H s | h x = true}.littlestoneDim)

/-- On a class with at most one member, both parts of every version space have Littlestone
dimension `0`, so `dimRankingLearner` always predicts `true`. -/
theorem dimRankingLearner_eq_true {H : Set (X → Bool)} (hH : H.Subsingleton)
    (s : List (X × Bool)) (x : X) : dimRankingLearner H s x = true := by
  have hzero (b : Bool) : {h ∈ versionSpace H s | h x = b}.littlestoneDim = 0 :=
    littlestoneDim_eq_zero_iff.2 (hH.anti ((sep_subset _ _).trans (versionSpace_subset H s)))
  unfold dimRankingLearner
  simp only [hzero, le_refl, decide_true]

/-- The sequence that repeats `(x, false)` `n` times costs `dimRankingLearner {fun _ ↦ false}`
a mistake in every round. -/
theorem mistakes_dimRankingLearner_replicate (x : X) (n : ℕ) :
    mistakes (dimRankingLearner {fun _ ↦ false}) (List.replicate n (x, false)) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', mistakes_append_singleton, ih,
      dimRankingLearner_eq_true subsingleton_singleton]
    simp

/-- On the one-member class `{fun _ ↦ false}` over a nonempty type, `dimRankingLearner` has
mistake bound `⊤`. The Littlestone dimension of this class is `0` by
`Set.littlestoneDim_eq_zero_iff`, and so is the mistake bound of the standard optimal learner, by
`Set.mistakeBound_standardOptimalLearner`. -/
theorem mistakeBound_dimRankingLearner [Nonempty X] :
    mistakeBound (dimRankingLearner {fun _ ↦ false}) ({fun _ ↦ false} : Set (X → Bool)) = ⊤ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ENat.eq_top_iff_forall_ge.2 fun n ↦ ?_
  rw [← mistakes_dimRankingLearner_replicate x n]
  refine mistakes_le_mistakeBound _ (isRealizable_iff.2 ⟨_, rfl, fun p hp ↦ ?_⟩)
  rw [List.eq_of_mem_replicate hp]

end TauCeti.Examples.MistakeBound
