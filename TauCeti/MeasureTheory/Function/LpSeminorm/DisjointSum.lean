/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# `Lᵖ` seminorms of functions constant on disjoint cells

Let `A i`, for `i` in a finite type, be pairwise disjoint measurable sets. A function that takes
the value `c i` on `A i` and vanishes off their union is the finite sum of indicators
`∑ i, 𝟙_{A i} c i`. Its `Lᵖ` seminorm is a weighted `ℓᵖ` norm of the values:

* `(∑ i, μ (A i) * c i ^ p) ^ (1 / p)` for `0 < p < ∞`
  (`TauCeti.eLpNorm_sum_indicator_const`);
* the largest `c i` over the cells of positive measure for `p = ∞`
  (`TauCeti.eLpNorm_top_sum_indicator_const`).

It is finite when the values are finite and the cells have finite measure
(`TauCeti.eLpNorm_sum_indicator_const_ne_top`), monotone in the values
(`TauCeti.eLpNorm_sum_indicator_const_mono`), and at least the seminorm of the value on any one
cell (`TauCeti.eLpNorm_indicator_const_le_eLpNorm_sum_indicator`). Raising the values to a power
`r` trades the exponent `p = q * r` for `q`: the values `N (c i / N) ^ r` have `L^q` seminorm at
most `N` once the `c i` have `Lᵖ` seminorm at most `N`
(`TauCeti.eLpNorm_sum_indicator_mul_div_rpow_le`), and in particular, with singleton cells, for
functions on a finite discrete space (`TauCeti.eLpNorm_mul_div_rpow_le`).

Consequently, when the values `y i t` also depend on a second variable `t`, taking the `Lᵖ`
seminorm first in `t` or first on the cells gives the same mixed seminorm, for every exponent
(`TauCeti.eLpNorm_eLpNorm_sum_indicator`): the cells of positive measure behave like the points of
a weighted finite measure, since almost every point lies in no null cell
(`TauCeti.ae_forall_notMem_of_measure_eq_zero`).

These identities compute norms of functions that are constant on the cells of a finite partition
in mixed `Lᵖ` spaces, such as the weighted norms of mean representations in the Bochner couple
`(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {α ι : Type*} [Fintype ι] {A : ι → Set α}

variable [MeasurableSpace α] {μ : Measure α}

/-- A function constant on finitely many measurable sets is measurable. -/
theorem measurable_sum_indicator_const (hA : ∀ i, MeasurableSet (A i)) (c : ι → ℝ≥0∞) :
    Measurable fun a ↦ ∑ i, (A i).indicator (fun _ ↦ c i) a :=
  Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.indicator (hA i)

/-- The `Lᵖ` seminorm of a function constant on finitely many measurable sets is monotone in its
values. -/
theorem eLpNorm_sum_indicator_const_mono (hA : ∀ i, MeasurableSet (A i)) {a b : ι → ℝ≥0∞}
    (hab : ∀ i, a i ≤ b i) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ ∑ i, (A i).indicator (fun _ ↦ a i) x) p μ ≤
      eLpNorm (fun x ↦ ∑ i, (A i).indicator (fun _ ↦ b i) x) p μ :=
  eLpNorm_mono_eNorm (measurable_sum_indicator_const hA a).aestronglyMeasurable fun x ↦ by
    simp only [eNorm_eq_self]
    exact Finset.sum_le_sum fun i _ ↦ Set.indicator_le_indicator (hab i)

/-- The `Lᵖ` seminorm of the value on a single set is at most that of the whole function constant
on finitely many sets. -/
theorem eLpNorm_indicator_const_le_eLpNorm_sum_indicator {i : ι} (hAi : MeasurableSet (A i))
    (c : ι → ℝ≥0∞) (p : ℝ≥0∞) :
    eLpNorm ((A i).indicator fun _ ↦ c i) p μ ≤
      eLpNorm (fun x ↦ ∑ j, (A j).indicator (fun _ ↦ c j) x) p μ :=
  eLpNorm_mono_eNorm (measurable_const.indicator hAi).aestronglyMeasurable fun x ↦ by
    simpa only [eNorm_eq_self] using
      Finset.single_le_sum (f := fun j ↦ (A j).indicator (fun _ ↦ c j) x)
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)

/-- A function taking finitely many finite values on sets of finite measure, and vanishing off
their union, has finite `Lᵖ` seminorm for every exponent. -/
theorem eLpNorm_sum_indicator_const_ne_top (hA : ∀ i, MeasurableSet (A i))
    (hμA : ∀ i, μ (A i) ≠ ∞) {c : ι → ℝ≥0∞} (hc : ∀ i, c i ≠ ∞) (p : ℝ≥0∞) :
    eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ c i) a) p μ ≠ ∞ := by
  have hU : μ (⋃ i, A i) ≠ ∞ := ((measure_iUnion_fintype_le μ A).trans_lt
    (ENNReal.sum_lt_top.2 fun i _ ↦ (hμA i).lt_top)).ne
  refine ne_top_of_le_ne_top ?_ ((eLpNorm_mono_eNorm
    (measurable_sum_indicator_const hA c).aestronglyMeasurable fun a ↦ ?_).trans
      (eLpNorm_indicator_const_le (∑ i, c i) p (MeasurableSet.iUnion hA).nullMeasurableSet))
  · exact ENNReal.mul_ne_top (by simpa using hc)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hU)
  · simp only [eNorm_eq_self]
    by_cases ha : a ∈ ⋃ i, A i
    · rw [Set.indicator_of_mem ha]
      exact Finset.sum_le_sum fun i _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) a
    · simp only [Set.mem_iUnion, not_exists] at ha
      simp [ha]

/-- For `0 < p < ∞`, the `Lᵖ` seminorm of the function equal to `c i` on the pairwise disjoint
measurable sets `A i` and to `0` off their union is `(∑ i, μ (A i) * c i ^ p) ^ (1 / p)`. -/
theorem eLpNorm_sum_indicator_const {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) (c : ι → ℝ≥0∞) :
    eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ c i) a) p μ =
      (∑ i, μ (A i) * c i ^ p.toReal) ^ p.toReal⁻¹ := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp
    (measurable_sum_indicator_const hA c).aestronglyMeasurable, one_div]
  congr 1
  simp_rw [eNorm_eq_self, Finset.comp_sum_indicator hd c (φ := (· ^ p.toReal))
    (ENNReal.zero_rpow_of_pos hp')]
  rw [lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator (hA i)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [lintegral_indicator_const (hA i), mul_comm]

/-- The `L^∞` seminorm of the function equal to `c i` on the pairwise disjoint measurable sets
`A i` and to `0` off their union is the largest `c i` over the sets of positive measure. -/
theorem eLpNorm_top_sum_indicator_const (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (c : ι → ℝ≥0∞) :
    eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ c i) a) ∞ μ =
      ⨆ (i) (_ : μ (A i) ≠ 0), c i := by
  refine le_antisymm ?_ (iSup₂_le fun i hi ↦ ?_)
  · rw [eLpNorm_exponent_top (measurable_sum_indicator_const hA c).aestronglyMeasurable,
      eLpNormEssSup_eq_essSup_eNorm]
    simp_rw [eNorm_eq_self]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_forall_notMem_of_measure_eq_zero A] with a ha
    by_cases hk : ∃ k, a ∈ A k
    · obtain ⟨k, hk⟩ := hk
      rw [Finset.sum_indicator_apply_of_mem (hd.set_pairwise _) (Finset.mem_univ k) hk]
      exact le_iSup₂ (f := fun i (_ : μ (A i) ≠ 0) ↦ c i) k fun h ↦ ha k h hk
    · simp only [not_exists] at hk
      simp [hk]
  · calc c i = eLpNorm ((A i).indicator fun _ ↦ c i) ∞ μ := by
          rw [eLpNorm_exponent_top (measurable_const.indicator (hA i)).aestronglyMeasurable,
            eLpNormEssSup_indicator_const_eq _ _ hi, eNorm_eq_self]
      _ ≤ _ := eLpNorm_indicator_const_le_eLpNorm_sum_indicator (hA i) c ∞

/-- **Rescaling the values by a power.** Let `N > 0` and `c i ≥ 0`. If the function equal to
`c i` on the pairwise disjoint measurable sets `A i` has `Lᵖ` seminorm at most `N`, then the
function equal to `N (c i / N) ^ r` on the `A i` has `L^q` seminorm at most `N`, whenever
`q * r = p` (and `q = ∞` when `r = 0`). -/
theorem eLpNorm_sum_indicator_mul_div_rpow_le (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) {p q : ℝ≥0∞} {r N : ℝ} (hN : 0 < N) (hr : 0 ≤ r)
    (hqr : r ≠ 0 → q * ENNReal.ofReal r = p) (hq : r = 0 → q = ∞) {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i)
    (hcN : eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ ENNReal.ofReal (c i)) a) p μ ≤
      ENNReal.ofReal N) :
    eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ ENNReal.ofReal (N * (c i / N) ^ r)) a)
      q μ ≤ ENNReal.ofReal N := by
  rcases hr.eq_or_lt with rfl | hr₀
  · rw [hq rfl, eLpNorm_top_sum_indicator_const hA hd]
    exact iSup₂_le fun i _ ↦ by simp
  set G := fun a ↦ ∑ i, (A i).indicator (fun _ ↦ ENNReal.ofReal (c i)) a
  have hG : Measurable G := measurable_sum_indicator_const hA _
  -- `N (c / N) ^ r = N ^ (1 - r) c ^ r`, so the cell function is `N ^ (1 - r) G ^ r`.
  have hpt : (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ ENNReal.ofReal (N * (c i / N) ^ r)) a) =
      fun a ↦ ENNReal.ofReal (N ^ (1 - r)) * ‖G a‖ₑ ^ r := by
    funext a
    rw [eNorm_eq_self, Finset.comp_sum_indicator hd (fun i ↦ ENNReal.ofReal (c i))
      (φ := fun z ↦ ENNReal.ofReal (N ^ (1 - r)) * z ^ r) (by simp [hr₀])]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    funext _
    rw [Real.div_rpow (hc i) hN.le, Real.rpow_sub hN, Real.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (hc i) hr, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hpt, eLpNorm_const_mul_ennreal (hG.eNorm.pow_const r).aestronglyMeasurable,
    eLpNorm_eNorm_rpow G hG.aestronglyMeasurable hr₀, hqr hr₀.ne']
  calc ENNReal.ofReal (N ^ (1 - r)) * eLpNorm G p μ ^ r
      ≤ ENNReal.ofReal (N ^ (1 - r)) * ENNReal.ofReal N ^ r := by gcongr
    _ = ENNReal.ofReal N := by
      rw [ENNReal.ofReal_rpow_of_nonneg hN.le hr, ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add hN, sub_add_cancel, Real.rpow_one]

/-- **Rescaling by a power on a finite discrete space.** Let `N > 0` and `c a ≥ 0` on a finite
type with measurable singletons. If `c` has `Lᵖ` seminorm at most `N`, then `N (c / N) ^ r` has
`L^q` seminorm at most `N`, whenever `q * r = p` (and `q = ∞` when `r = 0`). This is the case of
`TauCeti.eLpNorm_sum_indicator_mul_div_rpow_le` whose cells are the singletons. -/
theorem eLpNorm_mul_div_rpow_le [Finite α] [MeasurableSingletonClass α] {p q : ℝ≥0∞} {r N : ℝ}
    (hN : 0 < N) (hr : 0 ≤ r) (hqr : r ≠ 0 → q * ENNReal.ofReal r = p) (hq : r = 0 → q = ∞)
    {c : α → ℝ} (hc : ∀ a, 0 ≤ c a) (hcN : eLpNorm (fun a ↦ ENNReal.ofReal (c a)) p μ ≤
      ENNReal.ofReal N) :
    eLpNorm (fun a ↦ ENNReal.ofReal (N * (c a / N) ^ r)) q μ ≤ ENNReal.ofReal N := by
  classical
  have := Fintype.ofFinite α
  -- A function on `α` is the cell function of its values on the singletons.
  have hcell (f : α → ℝ≥0∞) : (fun a ↦ ∑ i, ({i} : Set α).indicator (fun _ ↦ f i) a) = f := by
    simp_rw [Set.indicator_singleton, ← Finset.sum_apply, Finset.univ_sum_single]
  have hd : Pairwise (Function.onFun Disjoint fun i : α ↦ ({i} : Set α)) :=
    fun i j hij ↦ Set.disjoint_singleton.2 hij
  have h := eLpNorm_sum_indicator_mul_div_rpow_le (μ := μ) (fun i ↦ measurableSet_singleton i)
    hd hN hr hqr hq hc (by rwa [hcell])
  rwa [hcell] at h

/-- **Mixed seminorms of cell functions.** For pairwise disjoint measurable sets `A i` and values
`y i t` depending on a second variable, the `Lᵖ(ν)` seminorm in `t` of the `Lᵖ(μ)` seminorm of the
cell function `∑ i, 𝟙_{A i} y i t` is the `Lᵖ(μ)` seminorm of the cell function of the `Lᵖ(ν)`
seminorms of the `y i`, for every exponent `p`. -/
theorem eLpNorm_eLpNorm_sum_indicator {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    {y : ι → β → ℝ≥0∞} (hy : ∀ i, AEMeasurable (y i) ν) (p : ℝ≥0∞) :
    eLpNorm (fun t ↦ eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ y i t) a) p μ) p ν =
      eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ eLpNorm (y i) p ν) a) p μ := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · have h0 (t : β) : eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ y i t) a) 0 μ = 0 :=
      eLpNorm_exponent_zero (measurable_sum_indicator_const hA _).aestronglyMeasurable
    simp only [h0, eLpNorm_exponent_zero (measurable_sum_indicator_const hA _).aestronglyMeasurable]
    simp
  rcases eq_or_ne p ∞ with rfl | hp
  · simp only [eLpNorm_top_sum_indicator_const hA hd]
    have hm : AEMeasurable (fun t ↦ ⨆ (i) (_ : μ (A i) ≠ 0), y i t) ν :=
      AEMeasurable.iSup fun i ↦ AEMeasurable.iSup fun _ ↦ hy i
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
    simp_rw [eNorm_eq_self]
    refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup₂_le fun i hi ↦ ?_)
    · filter_upwards [ae_all_iff.2 fun i ↦ ae_le_eLpNormEssSup (f := y i) (μ := ν)] with t ht
      refine iSup₂_mono fun i _ ↦ ?_
      simpa [eLpNorm_exponent_top (hy i).aestronglyMeasurable] using ht i
    · rw [eLpNorm_exponent_top (hy i).aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
      simp_rw [eNorm_eq_self]
      exact essSup_mono_ae (.of_forall fun t ↦
        le_iSup₂ (f := fun j (_ : μ (A j) ≠ 0) ↦ y j t) i hi)
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  simp only [eLpNorm_sum_indicator_const hp₀ hp hA hd]
  have hm : AEMeasurable (fun t ↦ ∑ i, μ (A i) * y i t ^ p.toReal) ν :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ ((hy i).pow_const _).const_mul _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp (hm.pow_const _).aestronglyMeasurable,
    one_div]
  congr 1
  simp_rw [eNorm_eq_self, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp'.ne', ENNReal.rpow_one]
  rw [lintegral_finsetSum' _ fun i _ ↦ ((hy i).pow_const _).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_const_mul'' _ ((hy i).pow_const _),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp (hy i).aestronglyMeasurable, one_div,
    ← ENNReal.rpow_mul, inv_mul_cancel₀ hp'.ne', ENNReal.rpow_one]
  simp_rw [eNorm_eq_self]

end TauCeti
