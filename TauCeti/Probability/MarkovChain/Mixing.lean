/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Composition.TotalVariation
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Subadditive
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Map
import TauCeti.Analysis.SpecificLimits.BlockDecay

/-!
# Worst-case total variation distances and mixing times for Markov chains

`Kernel.tvToStationary` measures the worst-case distance from a time-`t` law to a reference
measure, and `Kernel.tvBetweenStarts` measures the worst-case distance between two time-`t`
laws. Both are real-valued suprema of half of Mathlib's total variation distance, with value
zero for an empty or unbounded family. For a Markov kernel, the distance between starts lies
in `[0, 1]`, as does the distance to a reference probability measure.

For a Markov kernel on a finite state space with measurable singletons, both distances are
nonincreasing. If the space is also nonempty, point starts attain the worst-case distances over
all initial probability laws. The distance between starts is submultiplicative and bounds the
factor by which additional steps contract the distance to an invariant probability measure.

`Kernel.mixingTime κ π ε` is the least time `t` with `κ.tvToStationary π t ≤ ε`, as an element
of `ℕ∞`, with value `⊤` if there is no such time.

## Main declarations

* `Kernel.tvToStationary` and `Kernel.tvBetweenStarts`: the worst-case distances `d(t)` to a
  reference measure and `D(t)` between two starts.
* `Kernel.tvToStationary_eq_of_map_apply`: conjugating a kernel by a measurable equivalence
  does not change the distance to the transported reference measure.
* `Kernel.tvBetweenStarts_one_eq_zero_iff`: for a finite kernel, `D(1) = 0` exactly when
  all row measures are equal.
* `Kernel.isGreatest_tvToStationary` and `Kernel.isGreatest_tvBetweenStarts`: on a nonempty
  finite space with measurable singletons, point starts attain the worst-case distances over
  all initial probability laws.
* `Kernel.tvToStationary_antitone` and `Kernel.tvBetweenStarts_antitone`: for a Markov kernel
  on a finite space with measurable singletons, both distances are nonincreasing.
* `Kernel.dobrushinCoeff_comp_le`: the coefficient of a composition is at most the product of
  the coefficients when the first kernel is Markov and the second is finite, on a finite state
  space with measurable singletons.
* `Kernel.tvBetweenStarts_eq_dobrushinCoeff_pow`: `D(t)` is the Dobrushin coefficient of `κ ^ t`.
* `Kernel.tvBetweenStarts_add_le`: the bound `D(s + t) ≤ D(s) D(t)`.
* `Kernel.mixingTime`: the mixing time `t_mix(ε)`.
* `Kernel.mixingTime_eq_of_map_apply`: conjugating a kernel by a measurable equivalence does not
  change the mixing time with respect to the transported reference measure.
* `Kernel.ceil_le_mixingTime_of_forall_lt_tvToStationary`: if `ε < d(t)` for every `t < r`, then
  `⌈r⌉₊ ≤ t_mix(ε)`.
* `Kernel.mixingTime_le_ceil_log_sub_log_div`: if `d(t) ≤ C exp (-r t)` for every `t`, then
  `t_mix(ε) ≤ ⌈(log C - log ε) / r⌉₊`.
* `Kernel.mixingTime_le_iff`: for a Markov kernel on a finite space with measurable
  singletons, `t_mix(ε) ≤ t` exactly when `κ.tvToStationary π t ≤ ε`.
* `Kernel.tvBetweenStarts_mul_le` and `Kernel.tvToStationary_mul_le`: the bounds
  `D(k t) ≤ D(t) ^ k` and, for an invariant probability measure, `d(k t) ≤ (2 d(t)) ^ k`.
* `Kernel.Invariant.tvDist_pow_comp_le_dobrushinCoeff_pow`: for an invariant probability
  measure `π`, `t` steps contract the total variation distance to `π` by `D(1) ^ t`.
* `Kernel.mixingTime_le_ceil_logb_mul`: for an invariant probability measure and `0 < ε`,
  `t_mix(ε) ≤ ⌈log₂ ε⁻¹⌉ t_mix(1/4)`.
* `Kernel.tvBetweenStarts_mul_le_two_mul_pow`: under `t_mix(ε) ≤ T`, `D(k T) ≤ (2 ε) ^ k`.
* `Kernel.tvBetweenStarts_mul_le_half_pow`, `Kernel.summable_tvBetweenStarts`,
  `Kernel.tsum_tvBetweenStarts_le`: under `t_mix(1/4) ≤ T`, `D(k T) ≤ 2⁻ᵏ`, so the distances
  between starts are summable with sum at most `2 T`.
* `Kernel.summable_tvToStationary`: for an invariant probability measure with
  `t_mix(1/4) ≤ T`, the distances to stationarity are summable.
* `Kernel.Invariant.tsum_tvToStationary_add_le`: under the same hypotheses, the distances to
  stationarity from time `B` on sum to at most `2 T / 2 ^ (B / T)`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Lemmas 4.10 and 4.11, Exercises 4.1–4.3
  and equations (4.32) to (4.34).
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-- The worst-case normalized total variation distance after `t` steps from a reference
measure `π`. On a nonempty finite space the supremum is a maximum. The value is zero if the
space is empty, the row distances are unbounded, or the reference measure is infinite. -/
noncomputable def tvToStationary (κ : Kernel α α) (π : Measure α) (t : ℕ) : ℝ :=
  ⨆ x, tvDist ((κ ^ t) x) π / 2

/-- The worst-case normalized total variation distance between two `t`-step laws. On a
nonempty finite space the supremum is a maximum. The value is zero if the space is empty
or the row distances are unbounded. -/
noncomputable def tvBetweenStarts (κ : Kernel α α) (t : ℕ) : ℝ :=
  ⨆ z : α × α, tvDist ((κ ^ t) z.1) ((κ ^ t) z.2) / 2

/-- The supremum formula for the worst-case distance to a fixed measure. -/
theorem tvToStationary_def (κ : Kernel α α) (π : Measure α) (t : ℕ) :
    κ.tvToStationary π t = ⨆ x, tvDist ((κ ^ t) x) π / 2 := (rfl)

/-- The supremum formula for the worst-case distance between starts. -/
theorem tvBetweenStarts_def (κ : Kernel α α) (t : ℕ) :
    κ.tvBetweenStarts t = ⨆ z : α × α, tvDist ((κ ^ t) z.1) ((κ ^ t) z.2) / 2 := (rfl)

/-- The worst-case distance to the reference measure is nonnegative. -/
theorem tvToStationary_nonneg {κ : Kernel α α} {π : Measure α} {t : ℕ} :
    0 ≤ κ.tvToStationary π t :=
  Real.iSup_nonneg fun _ ↦ div_nonneg tvDist_nonneg (by norm_num)

/-- The worst-case distance between starts is nonnegative. -/
theorem tvBetweenStarts_nonneg {κ : Kernel α α} {t : ℕ} : 0 ≤ κ.tvBetweenStarts t :=
  Real.iSup_nonneg fun _ ↦ div_nonneg tvDist_nonneg (by norm_num)

/-- On a subsingleton state space, the worst-case distance to a reference probability measure
is zero. -/
@[simp] theorem tvToStationary_of_subsingleton [Subsingleton α] (κ : Kernel α α)
    [IsMarkovKernel κ] (π : Measure α) [IsProbabilityMeasure π] (t : ℕ) :
    κ.tvToStationary π t = 0 := by
  have h (x : α) : tvDist ((κ ^ t) x) π = 0 := by
    rw [((κ ^ t) x).eq_dirac_of_subsingleton x, π.eq_dirac_of_subsingleton x, tvDist_self]
  simp [tvToStationary_def, h]

/-- On a subsingleton state space, the worst-case distance between starts is zero. -/
@[simp] theorem tvBetweenStarts_of_subsingleton [Subsingleton α] (κ : Kernel α α) (t : ℕ) :
    κ.tvBetweenStarts t = 0 := by
  have h (z : α × α) : tvDist ((κ ^ t) z.1) ((κ ^ t) z.2) = 0 := by
    rw [Subsingleton.elim z.2 z.1, tvDist_self]
  simp [tvBetweenStarts_def, h]

/-- **Distance to stationarity under a change of state space.** If a measurable equivalence `e`
sends every row `κ x` to the row `η (e x)`, then the worst-case distance of `κ` to `π` equals that
of `η` to the pushforward of `π` along `e`. -/
theorem tvToStationary_eq_of_map_apply {β : Type*} [MeasurableSpace β] {κ : Kernel α α}
    {η : Kernel β β} (e : α ≃ᵐ β) (h : ∀ x, (κ x).map e = η (e x)) (π : Measure α) (t : ℕ) :
    κ.tvToStationary π t = η.tvToStationary (π.map e) t := by
  rw [tvToStationary_def, tvToStationary_def, ← e.toEquiv.iSup_comp]
  refine iSup_congr fun x ↦ ?_
  rw [MeasurableEquiv.coe_toEquiv, ← map_pow_apply_of_map_apply e.measurable h,
    MeasurableEquiv.tvDist_map]

/-- The real conditional supremum of half the pairwise `tvDist` distances between
one-step row laws. See Mitra, Romeo, and Sangiovanni-Vincentelli,
*Convergence and finite-time behavior of simulated annealing*, Definition 4.2. -/
noncomputable abbrev dobrushinCoeff (κ : Kernel α α) : ℝ := κ.tvBetweenStarts 1

/-- The worst-case distance between starts after `t` steps is the Dobrushin coefficient of
`κ ^ t`. -/
theorem tvBetweenStarts_eq_dobrushinCoeff_pow (κ : Kernel α α) (t : ℕ) :
    κ.tvBetweenStarts t = (κ ^ t).dobrushinCoeff := by
  rw [dobrushinCoeff, tvBetweenStarts_def, tvBetweenStarts_def, pow_one]

variable {κ : Kernel α α} {π : Measure α} {s t : ℕ}

section RowBounds

variable [Finite α] (κ)

/-- Each point start is bounded by the worst-case distance to the reference measure. -/
theorem tvDist_pow_apply_div_two_le_tvToStationary (x : α) :
    tvDist ((κ ^ t) x) π / 2 ≤ κ.tvToStationary π t :=
  le_ciSup (f := fun z ↦ tvDist ((κ ^ t) z) π / 2) (Set.finite_range _).bddAbove x

/-- Each pair of point starts is bounded by the worst-case distance between starts. -/
theorem tvDist_pow_apply_div_two_le_tvBetweenStarts (x y : α) :
    tvDist ((κ ^ t) x) ((κ ^ t) y) / 2 ≤ κ.tvBetweenStarts t :=
  le_ciSup (f := fun z : α × α ↦ tvDist ((κ ^ t) z.1) ((κ ^ t) z.2) / 2)
    (Set.finite_range _).bddAbove (x, y)

variable {κ} [Nonempty α]

/-- A uniform upper bound for the distances of the rows bounds the worst-case distance. -/
theorem tvToStationary_le_iff {r : ℝ} :
    κ.tvToStationary π t ≤ r ↔ ∀ x, tvDist ((κ ^ t) x) π / 2 ≤ r :=
  ciSup_le_iff (Set.finite_range _).bddAbove

/-- A uniform upper bound for the distances between pairs of rows bounds the worst-case
distance between starts. -/
theorem tvBetweenStarts_le_iff {r : ℝ} :
    κ.tvBetweenStarts t ≤ r ↔ ∀ x y, tvDist ((κ ^ t) x) ((κ ^ t) y) / 2 ≤ r := by
  rw [tvBetweenStarts_def, ciSup_le_iff (Set.finite_range _).bddAbove]
  exact Prod.forall

end RowBounds

/-- For a finite kernel, each point start is bounded by the worst-case distance to the reference
measure on any state space: the distances of the rows are bounded by the bound of the kernel plus
the mass of the reference measure. -/
theorem tvDist_pow_apply_div_two_le_tvToStationary_of_isFiniteKernel (κ : Kernel α α)
    [IsFiniteKernel κ] (x : α) : tvDist ((κ ^ t) x) π / 2 ≤ κ.tvToStationary π t := by
  refine le_ciSup (f := fun z ↦ tvDist ((κ ^ t) z) π / 2)
    ⟨((κ ^ t).bound.toReal + π.real univ) / 2, ?_⟩ x
  rintro _ ⟨z, rfl⟩
  dsimp only
  gcongr
  refine tvDist_le_add.trans ?_
  gcongr
  exact ENNReal.toReal_mono (κ ^ t).bound_ne_top ((κ ^ t).measure_le_bound z univ)

/-- For a finite kernel, each pair of point starts is bounded by the worst-case distance between
starts on any state space: the distances between rows of `κ ^ t` are at most twice the bound of
`κ ^ t`. -/
theorem tvDist_pow_apply_div_two_le_tvBetweenStarts_of_isFiniteKernel (κ : Kernel α α)
    [IsFiniteKernel κ] (x y : α) :
    tvDist ((κ ^ t) x) ((κ ^ t) y) / 2 ≤ κ.tvBetweenStarts t := by
  refine le_ciSup (f := fun z : α × α ↦ tvDist ((κ ^ t) z.1) ((κ ^ t) z.2) / 2)
    ⟨(κ ^ t).bound.toReal, ?_⟩ (x, y)
  rintro _ ⟨z, rfl⟩
  have hmass (a : α) : ((κ ^ t) a).real univ ≤ (κ ^ t).bound.toReal :=
    ENNReal.toReal_mono (κ ^ t).bound_ne_top ((κ ^ t).measure_le_bound a univ)
  linarith [tvDist_le_add (μ := (κ ^ t) z.1) (ν := (κ ^ t) z.2), hmass z.1, hmass z.2]

/-- The worst-case distance between starts is at most twice the distance to any fixed finite
measure. -/
theorem tvBetweenStarts_le_two_mul_tvToStationary [Finite α] [IsFiniteMeasure π] :
    κ.tvBetweenStarts t ≤ 2 * κ.tvToStationary π t := by
  rw [tvBetweenStarts_def]
  refine Real.iSup_le (fun ⟨x, y⟩ ↦ ?_) (mul_nonneg (by norm_num) tvToStationary_nonneg)
  have h := tvDist_triangle ((κ ^ t) x) π ((κ ^ t) y)
  rw [tvDist_comm π] at h
  linarith [κ.tvDist_pow_apply_div_two_le_tvToStationary (π := π) (t := t) x,
    κ.tvDist_pow_apply_div_two_le_tvToStationary (π := π) (t := t) y]

section ProbabilityBounds

variable [IsMarkovKernel κ]

/-- The worst-case distance to a reference probability measure is at most one. -/
theorem tvToStationary_le_one [IsProbabilityMeasure π] : κ.tvToStationary π t ≤ 1 := by
  rw [tvToStationary_def]
  exact Real.iSup_le (fun _ ↦ tvDist_div_two_le_one) zero_le_one

/-- The worst-case distance between starts is at most one. -/
theorem tvBetweenStarts_le_one : κ.tvBetweenStarts t ≤ 1 := by
  rw [tvBetweenStarts_def]
  exact Real.iSup_le (fun _ ↦ tvDist_div_two_le_one) zero_le_one

end ProbabilityBounds

/-- The one-step Dobrushin coefficient `κ.tvBetweenStarts 1` of a finite kernel vanishes
exactly when all its row measures are equal. -/
@[simp] theorem tvBetweenStarts_one_eq_zero_iff (κ : Kernel α α) [IsFiniteKernel κ] :
    κ.tvBetweenStarts 1 = 0 ↔ ∀ x y, κ x = κ y := by
  constructor
  · intro h x y
    have hle := κ.tvDist_pow_apply_div_two_le_tvBetweenStarts_of_isFiniteKernel (t := 1) x y
    rw [h, pow_one] at hle
    exact tvDist_eq_zero_iff.mp (by linarith [tvDist_nonneg (μ := κ x) (ν := κ y)])
  · simp only [tvBetweenStarts_def, pow_one]
    intro h
    have hzero (z : α × α) : tvDist (κ z.1) (κ z.2) / 2 = 0 := by
      rw [h z.1 z.2, tvDist_self, zero_div]
    simp only [hzero, Real.iSup_const_zero]

section TimeZero

variable (κ)

/-- At time zero, the distance to a reference probability measure is one minus its smallest
singleton mass on a finite state space. -/
theorem tvToStationary_zero [Finite α] [IsProbabilityMeasure π] :
    κ.tvToStationary π 0 = 1 - ⨅ x, π.real {x} := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure π
  simp only [tvToStationary_def, pow_zero, one_apply, tvDist_dirac_left,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hb := (Set.finite_range (fun x : α ↦ π.real {x})).bddBelow
  have hd := (Set.finite_range (fun x : α ↦ 1 - π.real {x})).bddAbove
  refine le_antisymm (ciSup_le fun x ↦ sub_le_sub_left (ciInf_le hb x) 1) ?_
  apply sub_le_comm.mp
  refine le_ciInf fun x ↦ ?_
  linarith [le_ciSup hd x]

variable [MeasurableSingletonClass α]

/-- Distinct states have disjoint time-zero laws, so the worst-case distance is one. -/
@[simp] theorem tvBetweenStarts_zero [Nontrivial α] :
    κ.tvBetweenStarts 0 = 1 := by
  have hle (z : α × α) : tvDist ((κ ^ 0) z.1) ((κ ^ 0) z.2) / 2 ≤ 1 := by
    simpa only [pow_zero, one_apply] using tvDist_div_two_le_one
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  rw [tvBetweenStarts_def]
  refine le_antisymm (Real.iSup_le hle zero_le_one)
    (le_ciSup_of_le ⟨1, Set.forall_mem_range.2 hle⟩ (x, y) ?_)
  simp [hxy.symm]

end TimeZero

section MixingTime

variable {ε : ℝ}

/-- The mixing time `t_mix(ε)`: the least time `t` at which the worst-case distance to the
reference measure `π` is at most `ε`, and `⊤` if there is no such time. -/
noncomputable def mixingTime (κ : Kernel α α) (π : Measure α) (ε : ℝ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : κ.tvToStationary π t ≤ ε), (t : ℕ∞)

/-- The infimum formula for the mixing time. -/
theorem mixingTime_def (κ : Kernel α α) (π : Measure α) (ε : ℝ) :
    κ.mixingTime π ε = ⨅ (t : ℕ) (_ : κ.tvToStationary π t ≤ ε), (t : ℕ∞) := (rfl)

/-- **Mixing time under a change of state space.** If a measurable equivalence `e` sends every
row `κ x` to the row `η (e x)`, then the mixing time of `κ` with respect to `π` equals that of
`η` with respect to the pushforward of `π` along `e`. -/
theorem mixingTime_eq_of_map_apply {β : Type*} [MeasurableSpace β] {κ : Kernel α α}
    {η : Kernel β β} (e : α ≃ᵐ β) (h : ∀ x, (κ x).map e = η (e x)) (π : Measure α) (ε : ℝ) :
    κ.mixingTime π ε = η.mixingTime (π.map e) ε := by
  simp only [mixingTime_def, tvToStationary_eq_of_map_apply e h]

/-- The mixing time is at most `t` exactly when the distance to the reference measure is at
most `ε` at some time `s ≤ t`. -/
theorem mixingTime_le_iff_exists :
    κ.mixingTime π ε ≤ t ↔ ∃ s ≤ t, κ.tvToStationary π s ≤ ε := by
  simp only [mixingTime_def, ← ENat.lt_add_one_iff (ENat.natCast_ne_top t), iInf_lt_iff,
    exists_prop, ← Nat.cast_add_one, Nat.cast_lt, Nat.lt_succ_iff, and_comm]

/-- If the distance to the reference measure is at most `ε` at time `t`, then the mixing time
is at most `t`. -/
theorem mixingTime_le_of_tvToStationary_le (h : κ.tvToStationary π t ≤ ε) :
    κ.mixingTime π ε ≤ t :=
  iInf₂_le t h

/-- If the distance to the reference measure exceeds `ε` at every time `t < r`, then the mixing time
is at least `⌈r⌉₊`. -/
theorem ceil_le_mixingTime_of_forall_lt_tvToStationary {r : ℝ}
    (h : ∀ t : ℕ, (t : ℝ) < r → ε < κ.tvToStationary π t) :
    (⌈r⌉₊ : ℕ∞) ≤ κ.mixingTime π ε := by
  rw [mixingTime_def]
  refine le_iInf₂ fun t ht ↦ Nat.cast_le.2 (Nat.ceil_le.2 ?_)
  by_contra! hlt
  exact (h t hlt).not_ge ht

/-- **Mixing time from an exponential bound.** If `d(t) ≤ C exp (-r t)` for every `t`, with `0 < r`,
then for `0 < ε` the mixing time is at most `⌈(log C - log ε) / r⌉₊`. -/
theorem mixingTime_le_ceil_log_sub_log_div {C r : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (h : ∀ s : ℕ, κ.tvToStationary π s ≤ C * Real.exp (-(r * s))) :
    κ.mixingTime π ε ≤ ⌈(Real.log C - Real.log ε) / r⌉₊ := by
  refine mixingTime_le_of_tvToStationary_le ((h _).trans ?_)
  set t := ⌈(Real.log C - Real.log ε) / r⌉₊
  rcases le_or_gt C 0 with hC | hC
  · exact (mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos _).le).trans hε.le
  -- After `t` steps, `exp (-r t) ≤ ε / C`.
  have ht : Real.log C - Real.log ε ≤ r * t := (div_le_iff₀' hr).1 (Nat.le_ceil _)
  calc C * Real.exp (-(r * t)) ≤ C * Real.exp (-(Real.log C - Real.log ε)) := by gcongr
    _ = ε := by
      rw [neg_sub, Real.exp_sub, Real.exp_log hε, Real.exp_log hC, mul_div_cancel₀ _ hC.ne']

/-- The mixing time is `⊤` exactly when the distance to the reference measure stays above
`ε` at all times. -/
@[simp]
theorem mixingTime_eq_top_iff : κ.mixingTime π ε = ⊤ ↔ ∀ t, ε < κ.tvToStationary π t := by
  simp [mixingTime_def, not_le]

/-- The mixing time is antitone in the accuracy `ε`. -/
theorem mixingTime_antitone : Antitone (κ.mixingTime π) :=
  fun _ _ hεδ ↦ iInf₂_mono' fun t ht ↦ ⟨t, ht.trans hεδ, le_rfl⟩

/-- For a negative accuracy, the mixing time is `⊤`. -/
theorem mixingTime_eq_top_of_neg (hε : ε < 0) : κ.mixingTime π ε = ⊤ :=
  mixingTime_eq_top_iff.mpr fun _ ↦ hε.trans_le tvToStationary_nonneg

/-- For a reference probability measure and an accuracy `ε ≥ 1`, the mixing time is zero. -/
theorem mixingTime_eq_zero_of_one_le [IsProbabilityMeasure π] (hε : 1 ≤ ε) :
    κ.mixingTime π ε = 0 := by
  refine nonpos_iff_eq_zero.mp (mixingTime_le_of_tvToStationary_le (t := 0) ?_)
  rw [tvToStationary_def]
  refine Real.iSup_le (fun x ↦ ?_) (zero_le_one.trans hε)
  rw [pow_zero, one_apply]
  exact tvDist_div_two_le_one.trans hε

end MixingTime

variable [Finite α] [MeasurableSingletonClass α] (κ)

/-- The distance after `t` steps from any initial distribution to a fixed measure is bounded
by the worst-case distance from point starts. -/
theorem tvDist_pow_comp_div_two_le_tvToStationary [IsFiniteKernel κ] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    tvDist ((κ ^ t : Kernel α α) ∘ₘ μ) π / 2 ≤ κ.tvToStationary π t := by
  by_cases hπ : IsFiniteMeasure π
  · let := Fintype.ofFinite α
    have h := μ.tvDist_comp_le_sum (κ ^ t) (Kernel.const α π)
    simp only [Measure.const_comp, measure_univ, one_smul, Kernel.const_apply] at h
    apply (div_le_iff₀ (by norm_num)).mpr
    calc
      _ ≤ ∑ x, μ.real {x} * tvDist ((κ ^ t) x) π := h
      _ ≤ ∑ x, μ.real {x} * (κ.tvToStationary π t * 2) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          ((div_le_iff₀ (by norm_num)).mp (κ.tvDist_pow_apply_div_two_le_tvToStationary x))
          measureReal_nonneg
      _ = κ.tvToStationary π t * 2 := by
        rw [← Finset.sum_mul, sum_measureReal_singleton, Finset.coe_univ]
        simp
  · simpa only [tvDist_of_not_isFiniteMeasure_right hπ, zero_div] using
      (tvToStationary_nonneg (κ := κ) (π := π) (t := t))

omit [MeasurableSingletonClass α] in
/-- After `t` steps, the distance between the evolved laws is bounded by the initial
distance multiplied by the worst-case distance between point starts. -/
theorem tvDist_pow_comp_le_mul_tvBetweenStarts [IsFiniteKernel κ] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist ((κ ^ t : Kernel α α) ∘ₘ μ) ((κ ^ t : Kernel α α) ∘ₘ ν) / 2 ≤
      tvDist μ ν / 2 * κ.tvBetweenStarts t := by
  have h := μ.tvDist_comp_le_mul (κ ^ t) (ν := ν) (by simp)
    (c := κ.tvBetweenStarts t) fun x y ↦ by
      linarith [κ.tvDist_pow_apply_div_two_le_tvBetweenStarts (t := t) x y]
  linarith

omit [MeasurableSingletonClass α] in
/-- After `t` steps, any two initial distributions have distance at most the worst-case
distance between point starts. -/
theorem tvDist_pow_comp_div_two_le_tvBetweenStarts [IsFiniteKernel κ] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist ((κ ^ t : Kernel α α) ∘ₘ μ) ((κ ^ t : Kernel α α) ∘ₘ ν) / 2 ≤ κ.tvBetweenStarts t := by
  refine (κ.tvDist_pow_comp_le_mul_tvBetweenStarts μ ν).trans ?_
  exact mul_le_of_le_one_left tvBetweenStarts_nonneg tvDist_div_two_le_one

/-- The worst-case distance to the reference measure is attained over all initial
probability laws, including point masses. -/
theorem isGreatest_tvToStationary [Nonempty α] [IsFiniteKernel κ] :
    IsGreatest (range fun μ : ProbabilityMeasure α ↦
      tvDist ((κ ^ t : Kernel α α) ∘ₘ (μ : Measure α)) π / 2)
      (κ.tvToStationary π t) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := Finite.ciSup_mem (fun x ↦ tvDist ((κ ^ t) x) π / 2)
    refine ⟨⟨Measure.dirac x, inferInstance⟩, ?_⟩
    simpa only [ProbabilityMeasure.coe_mk, Measure.dirac_bind (κ ^ t).measurable,
      tvToStationary_def] using hx
  · rintro _ ⟨μ, rfl⟩
    exact κ.tvDist_pow_comp_div_two_le_tvToStationary (μ : Measure α)

omit [MeasurableSingletonClass α] in
/-- The worst-case distance between starts is attained over all pairs of initial
probability laws, including pairs of point masses. -/
theorem isGreatest_tvBetweenStarts [Nonempty α] [IsFiniteKernel κ] :
    IsGreatest (range fun z : ProbabilityMeasure α × ProbabilityMeasure α ↦
      tvDist ((κ ^ t : Kernel α α) ∘ₘ (z.1 : Measure α))
        ((κ ^ t : Kernel α α) ∘ₘ (z.2 : Measure α)) / 2)
      (κ.tvBetweenStarts t) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨x, y⟩, hxy⟩ :=
      Finite.ciSup_mem (fun z : α × α ↦ tvDist ((κ ^ t) z.1) ((κ ^ t) z.2) / 2)
    refine ⟨(⟨Measure.dirac x, inferInstance⟩, ⟨Measure.dirac y, inferInstance⟩), ?_⟩
    simpa only [ProbabilityMeasure.coe_mk, Measure.dirac_bind (κ ^ t).measurable,
      tvBetweenStarts_def] using hxy
  · rintro _ ⟨⟨μ, ν⟩, rfl⟩
    exact κ.tvDist_pow_comp_div_two_le_tvBetweenStarts (μ : Measure α) (ν : Measure α)

omit [MeasurableSingletonClass α] in
/-- For an invariant probability measure, the distance to stationarity is at most the
worst-case distance between starts. -/
theorem tvToStationary_le_tvBetweenStarts [IsFiniteKernel κ] [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    κ.tvToStationary π t ≤ κ.tvBetweenStarts t := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure π
  refine tvToStationary_le_iff.mpr fun x ↦ ?_
  simpa only [Measure.dirac_bind (κ ^ t).measurable, hπ.pow_comp] using
    κ.tvDist_pow_comp_div_two_le_tvBetweenStarts (t := t) (Measure.dirac x) π

omit [MeasurableSingletonClass α] in
/-- The Dobrushin coefficient of a composition is at most the product of the coefficients
when the first kernel is Markov and the second is finite, on a finite state space. -/
theorem dobrushinCoeff_comp_le (κ η : Kernel α α) [IsMarkovKernel κ] [IsFiniteKernel η] :
    (η ∘ₖ κ).dobrushinCoeff ≤ κ.dobrushinCoeff * η.dobrushinCoeff := by
  have hκ : 0 ≤ κ.dobrushinCoeff := tvBetweenStarts_nonneg
  have hη : 0 ≤ η.dobrushinCoeff := tvBetweenStarts_nonneg
  rw [dobrushinCoeff, tvBetweenStarts_def, pow_one]
  refine Real.iSup_le (fun ⟨x, y⟩ ↦ ?_) (mul_nonneg hκ hη)
  have hcontract :
      tvDist (η ∘ₘ κ x) (η ∘ₘ κ y) / 2 ≤ tvDist (κ x) (κ y) / 2 * η.dobrushinCoeff := by
    simpa only [pow_one] using η.tvDist_pow_comp_le_mul_tvBetweenStarts (t := 1) (κ x) (κ y)
  have hrows : tvDist (κ x) (κ y) / 2 ≤ κ.dobrushinCoeff := by
    simpa only [pow_one] using κ.tvDist_pow_apply_div_two_le_tvBetweenStarts (t := 1) x y
  rw [comp_apply, comp_apply]
  exact hcontract.trans (mul_le_mul_of_nonneg_right hrows hη)

variable {κ} [IsMarkovKernel κ]

omit [MeasurableSingletonClass α] in
/-- The worst-case distance between starts is submultiplicative in time. -/
theorem tvBetweenStarts_add_le :
    κ.tvBetweenStarts (s + t) ≤ κ.tvBetweenStarts s * κ.tvBetweenStarts t := by
  rw [tvBetweenStarts_eq_dobrushinCoeff_pow κ s, tvBetweenStarts_eq_dobrushinCoeff_pow κ t,
    tvBetweenStarts_eq_dobrushinCoeff_pow, Nat.add_comm, Kernel.pow_add]
  exact (κ ^ s).dobrushinCoeff_comp_le (κ ^ t)

omit [MeasurableSingletonClass α] in
/-- For an invariant probability measure, the worst-case distance after `s + t` steps is at
most the distance to stationarity at time `s` times the distance between starts at time `t`. -/
theorem tvToStationary_add_le [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    κ.tvToStationary π (s + t) ≤ κ.tvToStationary π s * κ.tvBetweenStarts t := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure π
  refine tvToStationary_le_iff.mpr fun x ↦ ?_
  rw [Nat.add_comm, Kernel.pow_add, Kernel.comp_apply]
  have h := κ.tvDist_pow_comp_le_mul_tvBetweenStarts (t := t) ((κ ^ s) x) π
  rw [hπ.pow_comp] at h
  exact h.trans (mul_le_mul_of_nonneg_right (κ.tvDist_pow_apply_div_two_le_tvToStationary x)
    tvBetweenStarts_nonneg)

/-- The worst-case distance to any fixed measure is nonincreasing in time. -/
theorem tvToStationary_antitone : Antitone (κ.tvToStationary π) := by
  intro s t hst
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [tvToStationary_def]
  refine Real.iSup_le (fun x ↦ ?_) tvToStationary_nonneg
  rw [Kernel.pow_add, Kernel.comp_apply]
  exact κ.tvDist_pow_comp_div_two_le_tvToStationary ((κ ^ u) x)

omit [MeasurableSingletonClass α] in
/-- The worst-case distance between starts is nonincreasing in time. -/
theorem tvBetweenStarts_antitone : Antitone κ.tvBetweenStarts := by
  intro s t hst
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hst
  exact tvBetweenStarts_add_le.trans (mul_le_of_le_one_right tvBetweenStarts_nonneg
    tvBetweenStarts_le_one)

/-- The mixing time is at most `t` exactly when the distance to the reference measure is at most
`ε` at time `t`, since this distance is nonincreasing in time. -/
@[simp]
theorem mixingTime_le_iff {ε : ℝ} : κ.mixingTime π ε ≤ t ↔ κ.tvToStationary π t ≤ ε :=
  mixingTime_le_iff_exists.trans
    ⟨fun ⟨_, hst, hs⟩ ↦ (tvToStationary_antitone hst).trans hs, fun h ↦ ⟨t, le_rfl, h⟩⟩

omit [MeasurableSingletonClass α] in
/-- The worst-case distance between starts after `k * t` steps is at most its `k`-th power at
time `t`. -/
theorem tvBetweenStarts_mul_le (k : ℕ) :
    κ.tvBetweenStarts (k * t) ≤ κ.tvBetweenStarts t ^ k := by
  have h : Submultiplicative κ.tvBetweenStarts := fun _ _ ↦ tvBetweenStarts_add_le
  simpa only [add_zero] using (h.apply_mul_add_le k t 0 tvBetweenStarts_nonneg).trans
    (mul_le_of_le_one_right (pow_nonneg tvBetweenStarts_nonneg k) tvBetweenStarts_le_one)

omit [MeasurableSingletonClass α] in
/-- For an invariant probability measure `π`, `t` steps of the chain contract the total variation
distance from any initial probability law to `π` by the factor `κ.dobrushinCoeff ^ t`. -/
theorem Invariant.tvDist_pow_comp_le_dobrushinCoeff_pow [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (μ : Measure α) [IsProbabilityMeasure μ] (t : ℕ) :
    tvDist ((κ ^ t : Kernel α α) ∘ₘ μ) π / 2 ≤ κ.dobrushinCoeff ^ t * (tvDist μ π / 2) := by
  have h := κ.tvDist_pow_comp_le_mul_tvBetweenStarts (t := t) μ π
  rw [hπ.pow_comp, mul_comm] at h
  have hD : κ.tvBetweenStarts t ≤ κ.dobrushinCoeff ^ t := by
    simpa only [mul_one] using tvBetweenStarts_mul_le (κ := κ) (t := 1) t
  exact h.trans (mul_le_mul_of_nonneg_right hD (div_nonneg tvDist_nonneg zero_le_two))

omit [MeasurableSingletonClass α] in
/-- For an invariant probability measure, the distance to stationarity after `k * t` steps is at
most `(2 d(t)) ^ k`, where `d(t)` is the distance to stationarity at time `t`. -/
theorem tvToStationary_mul_le [IsProbabilityMeasure π] (hπ : κ.Invariant π) (k : ℕ) :
    κ.tvToStationary π (k * t) ≤ (2 * κ.tvToStationary π t) ^ k :=
  (tvToStationary_le_tvBetweenStarts κ hπ).trans <| (tvBetweenStarts_mul_le k).trans <|
    pow_le_pow_left₀ tvBetweenStarts_nonneg tvBetweenStarts_le_two_mul_tvToStationary k

/-- For an invariant probability measure and `0 < ε`, the mixing time `t_mix(ε)` is at most
`⌈log₂ ε⁻¹⌉ t_mix(1/4)`. -/
theorem mixingTime_le_ceil_logb_mul [IsProbabilityMeasure π] (hπ : κ.Invariant π) {ε : ℝ}
    (hε : 0 < ε) :
    κ.mixingTime π ε ≤ (⌈Real.logb 2 ε⁻¹⌉₊ : ℕ∞) * κ.mixingTime π (1 / 4) := by
  set k := ⌈Real.logb 2 ε⁻¹⌉₊
  have hk : ε⁻¹ ≤ 2 ^ k := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow one_lt_two (inv_pos.mpr hε)).mp (Nat.le_ceil _)
  rcases eq_or_ne (κ.mixingTime π (1 / 4)) ⊤ with h | h
  · rcases eq_or_ne k 0 with hk0 | hk0
    · rw [hk0, pow_zero, inv_le_one₀ hε] at hk
      simp [mixingTime_eq_zero_of_one_le hk]
    · rw [h, ENat.mul_top (by exact_mod_cast hk0)]
      exact le_top
  · obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp h
    rw [← ht, ← Nat.cast_mul]
    refine mixingTime_le_of_tvToStationary_le ((tvToStationary_mul_le hπ k).trans ?_)
    have h4 : κ.tvToStationary π t ≤ 1 / 4 := mixingTime_le_iff.mp ht.ge
    calc (2 * κ.tvToStationary π t) ^ k ≤ 2⁻¹ ^ k :=
          pow_le_pow_left₀ (mul_nonneg zero_le_two tvToStationary_nonneg) (by linarith) k
      _ = (2 ^ k)⁻¹ := inv_pow 2 k
      _ ≤ ε := inv_le_of_inv_le₀ hε hk


/-- Under `t_mix(ε) ≤ T`, the distance between starts after `k T` steps is at most
`(2 ε) ^ k`. -/
theorem tvBetweenStarts_mul_le_two_mul_pow [IsFiniteMeasure π] {ε : ℝ} {T : ℕ}
    (hT : κ.mixingTime π ε ≤ T) (k : ℕ) :
    κ.tvBetweenStarts (k * T) ≤ (2 * ε) ^ k :=
  (tvBetweenStarts_mul_le k).trans <| pow_le_pow_left₀ tvBetweenStarts_nonneg
    (tvBetweenStarts_le_two_mul_tvToStationary.trans (by gcongr; exact mixingTime_le_iff.1 hT)) k

/-- Under `t_mix(1/4) ≤ T`, the distance between starts after `k T` steps is at most `2⁻ᵏ`. -/
theorem tvBetweenStarts_mul_le_half_pow [IsFiniteMeasure π] {T : ℕ}
    (hT : κ.mixingTime π (1 / 4) ≤ T) (k : ℕ) :
    κ.tvBetweenStarts (k * T) ≤ (1 / 2) ^ k :=
  (tvBetweenStarts_mul_le_two_mul_pow hT k).trans_eq (by norm_num)

/-- Under `t_mix(1/4) ≤ T`, the distances between starts are summable. -/
theorem summable_tvBetweenStarts [IsFiniteMeasure π] {T : ℕ}
    (hT : κ.mixingTime π (1 / 4) ≤ T) : Summable κ.tvBetweenStarts :=
  tvBetweenStarts_antitone.summable_of_le_half_pow (fun _ ↦ tvBetweenStarts_nonneg)
    (tvBetweenStarts_mul_le_half_pow hT)

/-- Under `t_mix(1/4) ≤ T`, the distances between starts sum to at most `2 T`. -/
theorem tsum_tvBetweenStarts_le [IsFiniteMeasure π] {T : ℕ}
    (hT : κ.mixingTime π (1 / 4) ≤ T) : ∑' t, κ.tvBetweenStarts t ≤ 2 * T :=
  tvBetweenStarts_antitone.tsum_le_of_le_half_pow (tvBetweenStarts_mul_le_half_pow hT)

/-- For an invariant probability measure `π` with `t_mix(1/4) ≤ T`, the distances to
stationarity are summable. -/
theorem summable_tvToStationary [IsProbabilityMeasure π] (hπ : κ.Invariant π) {T : ℕ}
    (hT : κ.mixingTime π (1 / 4) ≤ T) : Summable (κ.tvToStationary π) :=
  (summable_tvBetweenStarts hT).of_nonneg_of_le (fun _ ↦ tvToStationary_nonneg)
    fun _ ↦ tvToStationary_le_tvBetweenStarts κ hπ

/-- For an invariant probability measure `π` with `t_mix(1/4) ≤ T`, the distances to stationarity
from time `B` on sum to at most `2 T / 2 ^ (B / T)`, with natural division in the exponent. -/
theorem Invariant.tsum_tvToStationary_add_le [IsProbabilityMeasure π] (hπ : κ.Invariant π) {T : ℕ}
    (hT : κ.mixingTime π (1 / 4) ≤ T) (B : ℕ) :
    ∑' t, κ.tvToStationary π (B + t) ≤ 2 * T / 2 ^ (B / T) := by
  have hle (t : ℕ) :
      κ.tvToStationary π (B + t) ≤ κ.tvBetweenStarts t * (1 / 2) ^ (B / T) := calc
    _ ≤ κ.tvToStationary π (t + B / T * T) :=
        tvToStationary_antitone (by have := Nat.div_mul_le_self B T; omega)
    _ ≤ κ.tvToStationary π t * κ.tvBetweenStarts (B / T * T) := tvToStationary_add_le hπ
    _ ≤ κ.tvBetweenStarts t * (1 / 2) ^ (B / T) :=
        mul_le_mul (tvToStationary_le_tvBetweenStarts κ hπ) (tvBetweenStarts_mul_le_half_pow hT _)
          tvBetweenStarts_nonneg tvBetweenStarts_nonneg
  have hsum := (summable_tvBetweenStarts hT).mul_right ((1 / 2 : ℝ) ^ (B / T))
  calc ∑' t, κ.tvToStationary π (B + t)
      ≤ ∑' t, κ.tvBetweenStarts t * (1 / 2) ^ (B / T) :=
        (hsum.of_nonneg_of_le (fun _ ↦ tvToStationary_nonneg) hle).tsum_le_tsum hle hsum
    _ = (∑' t, κ.tvBetweenStarts t) * (1 / 2) ^ (B / T) := tsum_mul_right
    _ ≤ 2 * T * (1 / 2) ^ (B / T) := by gcongr; exact tsum_tvBetweenStarts_le hT
    _ = 2 * T / 2 ^ (B / T) := by rw [one_div, inv_pow, div_eq_mul_inv]

end ProbabilityTheory.Kernel
