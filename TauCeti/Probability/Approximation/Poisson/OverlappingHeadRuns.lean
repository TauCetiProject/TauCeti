/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.HeadRuns
import Mathlib.Algebra.Order.Field.GeomSum
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Data.Fin.PrefixCount
import TauCeti.MeasureTheory.Constructions.Cylinder.Events
import TauCeti.Probability.Independence.DependencyGraph
import TauCeti.Probability.Independence.Map

/-!
# Poisson approximation of the number of overlapping head runs

In `n` coin tosses `y : Fin n → Bool`, with `true` for heads, a head window of length `w` is a
position `i` with `i + w ≤ n` such that the tosses `i, …, i + w - 1` are heads. The number `W` of
head windows counts the runs of `w` heads with overlaps: a run of `w + 2` heads contains three
windows. For independent tosses with head probability `p`, this file bounds the distance between
the law of `W` and the Poisson law with the same mean `λ = (n + 1 - w) p^w`.

Head windows come in clumps: for `w ≠ 0` and `p > 0`, given a window at a position `i` with
`i + w < n`, there is one at `i + 1` with conditional probability `p`. So the bound tends to `0`
with `p`, uniformly in `w ≠ 0` and `n`, but for a fixed `p` it does not tend to `0` as `w` grows
with `λ` bounded away from `0`. By contrast, `TauCeti.Probability.headRunCount` counts each run
once, at its start, and the bound of `TauCeti.Probability.tvDist_headRunCount_le` tends to `0` as
the length grows, for every fixed `p < 1`.

## Main definitions

* `TauCeti.Probability.IsHeadWindow w y i`: the `w` tosses from `i` on are heads.
* `TauCeti.Probability.headWindowCount w y`: the number of head windows of length `w`.

## Main statements

* `TauCeti.Probability.isHeadWindow_and_isHeadWindow_add_iff`: two head windows of length `w` at
  distance `d ≤ w` are one head window of length `w + d`.
* `TauCeti.Probability.headRunCount_le_headWindowCount` and
  `TauCeti.Probability.headWindowCount_eq_zero_iff`: there are at least as many head windows as
  runs of at least `w` heads, and for `w ≠ 0` there is no window exactly when there is no run.
* `TauCeti.Probability.measureReal_isHeadWindow`: for independent tosses, a head window occurs at a
  position where it fits with probability `p^w`.
* `TauCeti.Probability.map_headWindowCount_self`: for `w = n`, the law of `W` is the Bernoulli law
  with success probability `p^n`.
* `TauCeti.Probability.tvDist_headWindowCount_le`: the law of `W` is within
  `2 (1 - e^(-λ)) / λ · (m p^(2w) + 2 ∑_{0 < d < w} (m - d) (p^(2w) + p^(w + d)))` of `Po(λ)`,
  where `m = n + 1 - w` is the number of positions.
* `TauCeti.Probability.tvDist_headWindowCount_le_div`: the simpler bound
  `8 (1 - e^(-λ)) p / (1 - p)`, for `w ≠ 0` and `p < 1`.

## Implementation notes

The indicators of windows at `i` and `j` read disjoint sets of tosses when `|i - j| ≥ w`. So
`TauCeti.Probability.tvDist_le_of_dependencyNeighbourhoods` applies with the neighbourhoods
`{j | |i - j| < w}`, to which `i` is added for `w = 0`, and both sums `b₁` and `b₂` can be
evaluated exactly. Positions are natural numbers, not elements of `Fin n`, so that the empty window
fits at `n` too and the number of positions is `n + 1 - w` for `w = 0` as well.

## References

* Richard Arratia, Larry Goldstein and Louis Gordon, *Two moments suffice for Poisson
  approximations: the Chen-Stein method*, Annals of Probability 17 (1989), 9-25, Theorem 1 and
  Example 3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable {n : ℕ}

/-- The `w` tosses of `y` from position `i` on are heads: `i + w ≤ n`, and the tosses
`i, …, i + w - 1` are `true`. -/
def IsHeadWindow (w : ℕ) (y : Fin n → Bool) (i : ℕ) : Prop :=
  i + w ≤ n ∧ ∀ j : Fin n, i ≤ j → (j : ℕ) < i + w → y j = true

/-- The defining formula of `IsHeadWindow`. -/
theorem isHeadWindow_iff {w : ℕ} {y : Fin n → Bool} {i : ℕ} :
    IsHeadWindow w y i ↔ i + w ≤ n ∧ ∀ j : Fin n, i ≤ j → (j : ℕ) < i + w → y j = true :=
  Iff.rfl

instance (w : ℕ) (y : Fin n → Bool) : DecidablePred (IsHeadWindow w y) :=
  fun _ ↦ decidable_of_iff _ isHeadWindow_iff.symm

/-- The number of head windows of length `w` in the tosses `y`, which is the number of runs of `w`
heads when overlapping runs are counted separately. -/
def headWindowCount (w : ℕ) (y : Fin n → Bool) : ℕ :=
  ((Finset.range (n + 1)).filter (IsHeadWindow w y)).card

/-- The defining formula of `headWindowCount`. -/
theorem headWindowCount_def (w : ℕ) (y : Fin n → Bool) :
    headWindowCount w y = ((Finset.range (n + 1)).filter (IsHeadWindow w y)).card :=
  (rfl)

/-- The empty window fits at every position `i ≤ n`. -/
@[simp]
theorem isHeadWindow_zero {y : Fin n → Bool} {i : ℕ} : IsHeadWindow 0 y i ↔ i ≤ n := by
  rw [isHeadWindow_iff]
  exact and_iff_left fun j h h' ↦ by omega

/-- Two head windows of length `w` at distance `d ≤ w` are one head window of length `w + d`. -/
theorem isHeadWindow_and_isHeadWindow_add_iff {w d : ℕ} (hd : d ≤ w) {y : Fin n → Bool} {i : ℕ} :
    IsHeadWindow w y i ∧ IsHeadWindow w y (i + d) ↔ IsHeadWindow (w + d) y i := by
  simp only [isHeadWindow_iff]
  constructor
  · rintro ⟨⟨-, h₁⟩, h, h₂⟩
    refine ⟨by omega, fun j hj hj' ↦ ?_⟩
    rcases lt_or_ge (j : ℕ) (i + w) with h' | h'
    · exact h₁ j hj h'
    · exact h₂ j (by omega) (by omega)
  · rintro ⟨h, h₁⟩
    exact ⟨⟨by omega, fun j hj hj' ↦ h₁ j hj (by omega)⟩, by omega,
      fun j hj hj' ↦ h₁ j (by omega) (by omega)⟩

/-- A run of at least `w` heads starts with a head window of length `w`. -/
theorem IsHeadRunStart.isHeadWindow {w : ℕ} {y : Fin n → Bool} {i : Fin n}
    (h : IsHeadRunStart w y i) : IsHeadWindow w y i :=
  have h := isHeadRunStart_iff.1 h
  ⟨h.1, h.2.1⟩

/-- There are at least as many head windows of length `w` as runs of at least `w` heads. -/
theorem headRunCount_le_headWindowCount (w : ℕ) (y : Fin n → Bool) :
    headRunCount w y ≤ headWindowCount w y := by
  rw [headRunCount_def, headWindowCount_def]
  refine Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ ?_) Fin.val_injective.injOn
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_range]
    at hi ⊢
  exact ⟨by omega, hi.isHeadWindow⟩

/-- For `w ≠ 0`, there is no head window of length `w` exactly when there is no run of at least `w`
heads. -/
theorem headWindowCount_eq_zero_iff {w : ℕ} (hw : w ≠ 0) {y : Fin n → Bool} :
    headWindowCount w y = 0 ↔ headRunCount w y = 0 := by
  refine ⟨fun h ↦ Nat.le_zero.1 (h ▸ headRunCount_le_headWindowCount w y), fun h ↦ ?_⟩
  rw [headWindowCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i - ⟨hi, hy⟩
  obtain ⟨j, h₁, h₂, hj⟩ := headRunCount_eq_zero_iff.1 h ⟨i, by omega⟩ hi
  exact Bool.false_ne_true (hj.symm.trans (hy j h₁ h₂))

/-- If all tosses are heads, there is a head window at each of the `n + 1 - w` positions. -/
@[simp]
theorem headWindowCount_const_true (w : ℕ) :
    headWindowCount w (fun _ : Fin n ↦ true) = n + 1 - w := by
  rw [headWindowCount_def, ← Finset.card_range (n + 1 - w)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, isHeadWindow_iff, implies_true, and_true]
  omega

/-- A head window of length `n` in `n` tosses exists exactly when all tosses are heads, and then
there is only one. -/
@[simp]
theorem headWindowCount_self (y : Fin n → Bool) :
    headWindowCount n y = if ∀ i, y i = true then 1 else 0 := by
  split_ifs with h
  · rw [funext h, headWindowCount_const_true, Nat.add_sub_cancel_left]
  · rw [headWindowCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro i - ⟨hi, hy⟩
    exact h fun j ↦ hy j (by omega) (by omega)

/-! ### The indicators of head windows -/

/-- The family of indicators of head windows of length `w`, over the positions where such a window
fits. -/
private def headWindows (w : ℕ) (y : Fin n → Bool) : Fin (n + 1 - w) → Bool :=
  fun i ↦ decide (IsHeadWindow w y i)

private theorem occurrences_headWindows (w : ℕ) (y : Fin n → Bool) :
    occurrences (headWindows w y) = headWindowCount w y := by
  simp only [occurrences_def, headWindows, decide_eq_true_eq, headWindowCount_def]
  rw [Fin.card_filter_univ_eq_card_filter_range (IsHeadWindow w y)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_left fun h ↦ by have := h.1; omega

/-- The tosses read by the indicator of a window of length `w` at `i`. -/
private def windowTosses (w i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ i ≤ j ∧ (j : ℕ) < i + w

/-- The neighbourhood of a position `i`: `i` and the positions at distance less than `w`. -/
private def windowNbhd (w : ℕ) (i : Fin (n + 1 - w)) : Finset (Fin (n + 1 - w)) :=
  Finset.univ.filter fun j ↦ j = i ∨ (j : ℕ) < i + w ∧ (i : ℕ) < j + w

/-- The neighbourhood of `i` consists of `i` and the windows that share a toss with the one
at `i`. -/
private theorem insert_filter_not_disjoint_windowTosses (w : ℕ) (i : Fin (n + 1 - w)) :
    insert i (Finset.univ.filter fun j : Fin (n + 1 - w) ↦
      ¬ Disjoint (windowTosses (n := n) w i) (windowTosses w j)) = windowNbhd w i := by
  ext j
  simp only [windowNbhd, windowTosses, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.not_disjoint_iff]
  refine or_congr_right ⟨?_, fun h ↦ ⟨⟨max i j, by omega⟩, by simp only; omega⟩⟩
  rintro ⟨v, hv⟩
  omega

/-- Under independent tosses, the indicator of a head window at `i` is independent of the
indicators outside the neighbourhood of `i`. -/
private theorem indepFun_headWindows (w : ℕ) (p : unitInterval) (i : Fin (n + 1 - w)) :
    IndepFun (fun x : Fin (n + 1 - w) → Bool ↦ x i)
      (fun (x : Fin (n + 1 - w) → Bool) (j : {j // j ∉ windowNbhd w i}) ↦ x j)
      ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headWindows w)) := by
  rw [indepFun_map_iff_comp (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable]
  -- the indicators, as real variables, are functions of the tosses in their windows
  have hdep (j : Fin (n + 1 - w)) : DependsOn
      (fun y : Fin n → Bool ↦ ((headWindows w y j).toNat : ℝ))
      (windowTosses (n := n) w j : Set (Fin n)) :=
    fun y y' h ↦ by
      have h' (l : Fin n) (h₁ : (j : ℕ) ≤ l) (h₂ : (l : ℕ) < j + w) : y l = y' l :=
        h l (by simp [windowTosses, h₁, h₂])
      have : IsHeadWindow w y j ↔ IsHeadWindow w y' j := and_congr_right fun _ ↦
        forall₃_congr fun l h₁ h₂ ↦ by rw [h' l h₁ h₂]
      simp only [headWindows, this]
  have h := (isDependencyGraph_of_measurable (P := Measure.pi fun _ : Fin n ↦
    bernoulliMeasure true false p) (fun j (y : Fin n → Bool) ↦ y j)
    (fun j ↦ (measurable_pi_apply j).aemeasurable) (iIndepFun_pi (X := fun _ ↦ id)
      fun _ ↦ aemeasurable_id) (fun j : Fin (n + 1 - w) ↦ windowTosses w j)
    (fun j y ↦ ((headWindows w y j).toNat : ℝ))
    fun j ↦ (hdep j).measurable_cylinderEvents (Finset.finite_toSet _)).indepFun_compl i
  rw [insert_filter_not_disjoint_windowTosses] at h
  -- recover the indicators from the real variables
  have hb (b : Bool) : decide ((b.toNat : ℝ) = 1) = b := by cases b <;> simp
  have hm : Measurable fun t : ℝ ↦ decide (t = 1) :=
    measurable_to_bool (by simp [Set.preimage])
  simpa only [Function.comp_def, hb] using h.comp hm
    (Measurable.of_eval fun j ↦ hm.comp (measurable_pi_apply j) :
      Measurable fun (z : {j // j ∉ windowNbhd w i} → ℝ) j ↦ decide (z j = 1))

/-! ### The probability of a head window -/

/-- Under independent tosses with head probability `p`, a head window of length `w` occurs at a
position where it fits with probability `p^w`. -/
theorem measureReal_isHeadWindow {w i : ℕ} (hi : i + w ≤ n) (p : unitInterval) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real {y | IsHeadWindow w y i} =
      (p : ℝ) ^ w := by
  have hset : {y : Fin n → Bool | IsHeadWindow w y i} =
      (windowTosses (n := n) w i : Set (Fin n)).pi fun _ ↦ {true} := by
    ext y
    simp [isHeadWindow_iff, hi, windowTosses, Set.mem_pi]
  rw [hset, measureReal_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  simp only [← measureReal_def, Finset.prod_const, windowTosses, Fin.card_filter_le_val_lt,
    bernoulliMeasure_real_apply_singleton_left p Bool.false_ne_true.symm]
  congr 1
  omega

/-- The number of head windows of length `n` in `n` independent tosses with head probability `p` is
a Bernoulli variable with success probability `p^n`. -/
theorem map_headWindowCount_self (n : ℕ) (p : unitInterval) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headWindowCount n) =
      bernoulliMeasure (1 : ℕ) 0 (p ^ n) := by
  have hcount : (headWindowCount n : (Fin n → Bool) → ℕ) =
      Set.indicator {y | IsHeadWindow n y 0} 1 := by
    funext y
    simp [Set.indicator_apply, isHeadWindow_iff]
  rw [hcount, (hasLaw_indicator_one_bernoulliMeasure (M := ℕ)
    (MeasurableSet.of_discrete).nullMeasurableSet).map_eq]
  congr 1
  exact Subtype.ext (by simpa using measureReal_isHeadWindow (zero_add n).le p)

/-! ### The terms of the local dependence theorem -/

/-- The probability of the `i`-th indicator of a head window. -/
private theorem map_headWindows_real (w : ℕ) (p : unitInterval) (i : Fin (n + 1 - w)) :
    ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headWindows w)).real
      {x | x i = true} = (p : ℝ) ^ w := by
  rw [map_measureReal_apply (measurable_of_finite _) .of_discrete]
  simpa [headWindows] using measureReal_isHeadWindow (by omega : (i : ℕ) + w ≤ n) p

/-- Two head windows at distance at most `w` both occur with probability `p^(w + d)`, where `d` is
their distance. -/
private theorem map_headWindows_real_and {w : ℕ} (p : unitInterval) {i j : Fin (n + 1 - w)}
    (hij : (j : ℕ) ≤ i + w) (hji : (i : ℕ) ≤ j + w) :
    ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headWindows w)).real
      {x | x i = true ∧ x j = true} = (p : ℝ) ^ (w + ((j : ℤ) - i).natAbs) := by
  wlog h : (i : ℕ) ≤ j generalizing i j
  · rw [← Int.natAbs_neg, neg_sub, ← this hji hij (Nat.le_of_not_le h)]
    simp only [and_comm]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  rw [map_measureReal_apply (measurable_of_finite _) .of_discrete,
    show ((j : ℤ) - i).natAbs = d by omega,
    ← measureReal_isHeadWindow (by omega : (i : ℕ) + (w + d) ≤ n) p]
  congr 1
  ext y
  simp only [headWindows, Set.mem_preimage, Set.mem_ofPred_eq, decide_eq_true_eq, hd]
  exact isHeadWindow_and_isHeadWindow_add_iff (by omega)

/-- The contribution to `b₁ + b₂` of a pair of head windows of length `w` whose positions differ
by `k`. -/
private noncomputable def windowPairTerm (w : ℕ) (p : unitInterval) (k : ℤ) : ℝ :=
  if k = 0 then (p : ℝ) ^ (2 * w) else
    if k.natAbs < w then (p : ℝ) ^ (2 * w) + (p : ℝ) ^ (w + k.natAbs) else 0

private theorem windowPairTerm_zero (w : ℕ) (p : unitInterval) :
    windowPairTerm w p 0 = (p : ℝ) ^ (2 * w) :=
  ite_eq_left rfl

private theorem windowPairTerm_add_neg {w d : ℕ} (hd : 1 ≤ d) (p : unitInterval) :
    windowPairTerm w p d + windowPairTerm w p (-d) =
      if d < w then 2 * ((p : ℝ) ^ (2 * w) + (p : ℝ) ^ (w + d)) else 0 := by
  have hd₀ : d ≠ 0 := by omega
  simp only [windowPairTerm, Int.natAbs_neg, Int.natAbs_natCast, neg_eq_zero, Nat.cast_eq_zero,
    hd₀, ite_false]
  split_ifs <;> ring

/-- The contribution of one position `i` to `b₁ + b₂`, as a sum over all positions. -/
private theorem sum_windowNbhd_add_sum_erase (w : ℕ) (p : unitInterval) (i : Fin (n + 1 - w)) :
    ∑ _j ∈ windowNbhd w i, (p : ℝ) ^ w * (p : ℝ) ^ w +
      ∑ j ∈ (windowNbhd w i).erase i,
        ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headWindows w)).real
          {x | x i = true ∧ x j = true} =
      ∑ j : Fin (n + 1 - w), windowPairTerm w p ((j : ℤ) - i) := by
  have hi : i ∈ windowNbhd w i := by simp [windowNbhd]
  rw [← Finset.add_sum_erase _ _ hi, add_assoc, ← Finset.sum_add_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, windowPairTerm_zero, two_mul, pow_add]
  congr 1
  refine Finset.sum_subset_zero_on_sdiff (Finset.erase_subset_erase _ (Finset.subset_univ _))
    (fun j hj ↦ ?_) fun j hj ↦ ?_
  · simp only [windowNbhd, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true, Fin.ext_iff] at hj
    rw [windowPairTerm, ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [windowNbhd, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff] at hj
    rw [map_headWindows_real_and p (by omega) (by omega), windowPairTerm, ite_eq_right (by omega),
      ite_eq_left (by omega), two_mul, pow_add _ w w]

/-- The sum `b₁ + b₂` of the local dependence theorem for head windows, in closed form. -/
private theorem sum_sum_windowNbhd_add (w : ℕ) (p : unitInterval) :
    ∑ i, ∑ j ∈ windowNbhd w i,
        ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headWindows w)).real
          {x | x i = true} *
        ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headWindows w)).real
          {x | x j = true} +
      ∑ i, ∑ j ∈ (windowNbhd w i).erase i,
        ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headWindows w)).real
          {x | x i = true ∧ x j = true} =
      (n + 1 - w : ℕ) * (p : ℝ) ^ (2 * w) +
        2 * ∑ d ∈ Finset.Ico 1 w,
          (n + 1 - w - d : ℕ) * ((p : ℝ) ^ (2 * w) + (p : ℝ) ^ (w + d)) := by
  simp only [map_headWindows_real]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ sum_windowNbhd_add_sum_erase w p i]
  set m := n + 1 - w
  have hrange : ∑ i : Fin m, ∑ j : Fin m, windowPairTerm w p ((j : ℤ) - i) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, windowPairTerm w p ((j : ℤ) - i) := by
    simp only [Finset.sum_range]
  rw [hrange, Finset.sum_range_sum_range_int_sub_eq, windowPairTerm_zero, nsmul_eq_mul,
    Finset.mul_sum]
  congr 1
  -- both sums are the sum over `1 ≤ d < min m w`
  rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (min_le_left m w)) fun d hd hd' ↦ ?_,
    ← Finset.sum_subset (Finset.Ico_subset_Ico_right (min_le_right m w)) fun d hd hd' ↦ ?_]
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [Finset.mem_Ico, lt_min_iff] at hd
    rw [windowPairTerm_add_neg hd.1, ite_eq_left hd.2.2, nsmul_eq_mul]
    ring
  · simp only [Finset.mem_Ico] at hd hd'
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul, mul_zero]
  · simp only [Finset.mem_Ico] at hd hd'
    rw [windowPairTerm_add_neg hd.1, ite_eq_right (by omega), nsmul_zero]

/-! ### The Poisson approximation -/

/-- **Poisson approximation of overlapping head runs.** Let `y` be `n` independent tosses with head
probability `p`, let `m = n + 1 - w` be the number of positions of a window of length `w`, and let
`λ = m p^w`, the mean number of head windows of length `w`. Then the law of the number of head
windows is within
`2 (1 - e^(-λ)) / λ · (m p^(2w) + 2 ∑_{0 < d < w} (m - d) (p^(2w) + p^(w + d)))` of the Poisson law
with mean `λ`, in `MeasureTheory.tvDist`, which on laws on `ℕ` is `∑ₖ |μ{k} - ν{k}|`. Subtraction is
that of natural numbers, so the terms with `d ≥ m` vanish, and for `w > n` both sides are `0`. -/
theorem tvDist_headWindowCount_le (w : ℕ) (p : unitInterval) {lam : ℝ≥0}
    (hlam : (lam : ℝ) = (n + 1 - w : ℕ) * (p : ℝ) ^ w) :
    tvDist ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headWindowCount w))
        (poissonMeasure lam) ≤
      2 * ((1 - Real.exp (-lam)) / lam) * ((n + 1 - w : ℕ) * (p : ℝ) ^ (2 * w) +
        2 * ∑ d ∈ Finset.Ico 1 w,
          (n + 1 - w - d : ℕ) * ((p : ℝ) ^ (2 * w) + (p : ℝ) ^ (w + d))) := by
  set P := Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p
  have hlaw : P.map (headWindowCount w) = (P.map (headWindows w)).map occurrences := by
    rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
    exact congrArg P.map (funext fun y ↦ (occurrences_headWindows w y).symm)
  have hint : intensity (P.map (headWindows w)) = lam := NNReal.eq <| by
    rw [coe_intensity, Finset.sum_congr rfl fun i _ ↦ map_headWindows_real w p i, hlam]
    simp
  have key := tvDist_le_of_dependencyNeighbourhoods (P.map (headWindows w)) (windowNbhd w)
    (fun i ↦ by simp [windowNbhd]) (indepFun_headWindows w p)
  rwa [← hlaw, hint, sum_sum_windowNbhd_add] at key

/-- **Overlapping head runs are approximately Poisson when `p` is small**, uniformly in the length
`w ≠ 0` and in the number `n` of tosses. The law of the number of head windows of length `w` among
`n` independent tosses with head probability `p < 1` is within `8 (1 - e^(-λ)) p / (1 - p)` of the
Poisson law with the same mean `λ = (n + 1 - w) p^w`. -/
theorem tvDist_headWindowCount_le_div {w : ℕ} (hw : w ≠ 0) {p : unitInterval} (hp : p < 1)
    {lam : ℝ≥0} (hlam : (lam : ℝ) = (n + 1 - w : ℕ) * (p : ℝ) ^ w) :
    tvDist ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headWindowCount w))
        (poissonMeasure lam) ≤ 8 * (1 - Real.exp (-lam)) * (p / (1 - p)) := by
  refine (tvDist_headWindowCount_le w p hlam).trans ?_
  have hp₀ : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp₁ : (p : ℝ) ≤ 1 := unitInterval.le_one p
  have he : 0 ≤ 1 - Real.exp (-lam) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by simp))
  rcases eq_or_ne (lam : ℝ) 0 with h0 | h0
  · simp [h0]
  -- the lag `d` contributes at most `4 λ p^d`, and the diagonal at most `4 λ p^w`
  have hterm (d : ℕ) (hd : d ∈ Finset.Ico 1 w) :
      (n + 1 - w - d : ℕ) * ((p : ℝ) ^ (2 * w) + (p : ℝ) ^ (w + d)) ≤
        2 * lam * (p : ℝ) ^ d := by
    have hdw : (p : ℝ) ^ w ≤ (p : ℝ) ^ d :=
      pow_le_pow_of_le_one hp₀ hp₁ (Finset.mem_Ico.1 hd).2.le
    calc _ ≤ ((n + 1 - w : ℕ) : ℝ) * ((p : ℝ) ^ w * (p : ℝ) ^ d + (p : ℝ) ^ w * (p : ℝ) ^ d) := by
          rw [two_mul, pow_add, pow_add]
          exact mul_le_mul (Nat.cast_le.2 (Nat.sub_le _ _))
            (add_le_add_left (mul_le_mul_of_nonneg_left hdw (by positivity)) _)
            (by positivity) (Nat.cast_nonneg _)
      _ = _ := by rw [hlam]; ring
  have hsum : (n + 1 - w : ℕ) * (p : ℝ) ^ (2 * w) + 2 * ∑ d ∈ Finset.Ico 1 w,
      (n + 1 - w - d : ℕ) * ((p : ℝ) ^ (2 * w) + (p : ℝ) ^ (w + d)) ≤
      lam * (4 * (p / (1 - p))) := by
    calc _ ≤ 4 * lam * (p : ℝ) ^ w + 2 * ∑ d ∈ Finset.Ico 1 w, 2 * lam * (p : ℝ) ^ d := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) zero_le_two)
          rw [two_mul, pow_add, ← mul_assoc, ← hlam]
          nlinarith [mul_nonneg lam.coe_nonneg (pow_nonneg hp₀ w)]
      _ = lam * (4 * ∑ d ∈ Finset.Ico 1 (w + 1), (p : ℝ) ^ d) := by
          rw [Finset.sum_Ico_succ_top (by omega), ← Finset.mul_sum]
          ring
      _ ≤ lam * (4 * ((p : ℝ) ^ 1 / (1 - p))) := by
          gcongr
          exact geom_sum_Ico_le_of_lt_one hp₀ hp
      _ = _ := by rw [pow_one]
  calc _ ≤ 2 * ((1 - Real.exp (-lam)) / lam) * (lam * (4 * (p / (1 - p)))) :=
        mul_le_mul_of_nonneg_left hsum
          (mul_nonneg zero_le_two (div_nonneg he lam.coe_nonneg))
    _ = _ := by field_simp; ring

end TauCeti.Probability
