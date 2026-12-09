/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Averages over disjoint cells in mixed `Lᵖ` norms

Let `A i` be finitely many pairwise disjoint measurable sets and `1 ≤ r`.
Replacing a function by its averages on the cells does not increase the `r`-th power of its
`Lʳ` norm:

`∑ i, μ (A i) ‖⨍_{A i} f‖ₑ ^ r ≤ ∫⁻ ‖f‖ₑ ^ r dμ`.

The mixed-norm form of this inequality concerns a family `v : β → Lᵖ(μ; X)` and a weight `w`.
Take the `Lᵖ(ν)` norm in `t` of `w t ‖⨍_{A i} v t‖` on each cell, and form the function of `s`
equal to this value on `A i` and to zero off the cells. Its `Lᵖ(μ)` norm is at most the
`Lᵖ(ν)` norm of `t ↦ w t ‖v t‖`. This holds for every exponent `1 ≤ p ≤ ∞`, and it is the
estimate that passes from a representing function with values in a Bochner space to
representing functions of its cell averages, as in real interpolation of Bochner spaces.

## Main statements

* `TauCeti.setAverage_indicatorConstLp_self`, `TauCeti.setAverage_indicatorConstLp_of_disjoint`:
  averages of indicator classes.
* `TauCeti.sum_measure_mul_eNorm_setAverage_rpow_le`: the inequality for one function.
* `TauCeti.eLpNorm_sum_indicator_eLpNorm_mul_norm_setAverage_le`: the mixed-norm form.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Set

variable {α F 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
  [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] [NormedSpace ℝ F] [SMulCommClass ℝ 𝕜 F]
  [SMulCommClass 𝕜 ℝ F] [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Average an `Lᵖ` class over a set of finite measure, as a continuous linear map. -/
noncomputable def setAverageLp (s : Set α) (hμs : μ s < ∞) : Lp F p μ →L[𝕜] F :=
  (μ.real s)⁻¹ • setIntegralLp (𝕜 := 𝕜) s hμs

/-- The average of an `Lᵖ` class over a set of finite measure is the average of its
representative. -/
@[simp]
theorem setAverageLp_apply (s : Set α) (hμs : μ s < ∞) (f : Lp F p μ) :
    setAverageLp (𝕜 := 𝕜) s hμs f = ⨍ x in s, f x ∂μ := by
  simp [setAverageLp, setAverage_eq]

end Set

namespace TauCeti

variable {α ι X : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι] {A : ι → Set α}

omit [MeasurableSpace α] in
/-- On a point of one of finitely many pairwise disjoint cells, a real power of a sum of
constant indicators is the sum of the indicators of the powers. -/
private theorem sum_indicator_const_rpow (hd : Pairwise (Function.onFun Disjoint A))
    (c : ι → ℝ≥0∞) {r : ℝ} (hr : 0 < r) (s : α) :
    (∑ i, (A i).indicator (fun _ ↦ c i) s) ^ r = ∑ i, (A i).indicator (fun _ ↦ c i ^ r) s := by
  by_cases hs : ∃ j, s ∈ A j
  · obtain ⟨j, hj⟩ := hs
    have hpd : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint A :=
      fun i _ k _ hik ↦ hd hik
    rw [Finset.sum_indicator_apply_of_mem hpd (Finset.mem_univ j) hj,
      Finset.sum_indicator_apply_of_mem hpd (Finset.mem_univ j) hj]
  · push Not at hs
    simp only [indicator_of_notMem (hs _), Finset.sum_const_zero, ENNReal.zero_rpow_of_pos hr]

/-- The integral of a real power of a function constant on finitely many pairwise disjoint
measurable cells and zero off them. -/
private theorem lintegral_sum_indicator_const_rpow (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (c : ι → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    ∫⁻ s, (∑ i, (A i).indicator (fun _ ↦ c i) s) ^ r ∂μ = ∑ i, μ (A i) * c i ^ r := by
  simp_rw [sum_indicator_const_rpow hd c hr]
  rw [lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator (hA i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_indicator_const (hA i), mul_comm]

/-- **Averaging over disjoint cells.** For finitely many pairwise disjoint measurable sets `A i`
and `1 ≤ r`, the sum over the cells of `μ (A i) ‖⨍_{A i} f‖ₑ ^ r` is at most `∫⁻ ‖f‖ₑ ^ r`.
No integrability of `f` and no finiteness of the measures is needed. -/
theorem sum_measure_mul_eNorm_setAverage_rpow_le [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) {r : ℝ} (hr : 1 ≤ r) (f : α → X) :
    ∑ i, μ (A i) * ‖⨍ x in A i, f x ∂μ‖ₑ ^ r ≤ ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
  calc ∑ i, μ (A i) * ‖⨍ x in A i, f x ∂μ‖ₑ ^ r
      ≤ ∑ i, ∫⁻ x in A i, ‖f x‖ₑ ^ r ∂μ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc μ (A i) * ‖⨍ x in A i, f x ∂μ‖ₑ ^ r
            ≤ μ (A i) * ((μ (A i))⁻¹ * ∫⁻ x in A i, ‖f x‖ₑ ^ r ∂μ) := by
              gcongr
              exact enorm_setAverage_rpow_le hr
          _ ≤ ∫⁻ x in A i, ‖f x‖ₑ ^ r ∂μ := by
              rw [← mul_assoc]
              exact mul_le_of_le_one_left' (ENNReal.mul_inv_le_one _)
    _ = ∫⁻ x in ⋃ i, A i, ‖f x‖ₑ ^ r ∂μ := by
        rw [lintegral_iUnion hA hd, tsum_fintype]
    _ ≤ ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := setLIntegral_le_lintegral _ _

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [Fintype ι] in
/-- The average over a set `s` of finite positive measure of the indicator class `𝟙_s x` is `x`. -/
theorem setAverage_indicatorConstLp_self {q : ℝ≥0∞} {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (hμs₀ : μ s ≠ 0) (x : X) :
    ⨍ a in s, (indicatorConstLp q hs hμs x : Lp X q μ) a ∂μ = x := by
  rw [setAverage_congr_fun hs (indicatorConstLp_coeFn.mono fun a ha has ↦
      ha.trans (indicator_of_mem has _)),
    setAverage_const hμs₀ hμs]

omit [Fintype ι] [CompleteSpace X] in
/-- The average over a set `s` of the indicator class `𝟙_t x` of a set disjoint from `s` is `0`. -/
theorem setAverage_indicatorConstLp_of_disjoint {q : ℝ≥0∞} {s t : Set α} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hμt : μ t ≠ ∞) (hst : Disjoint s t) (x : X) :
    ⨍ a in s, (indicatorConstLp q ht hμt x : Lp X q μ) a ∂μ = 0 := by
  rw [setAverage_congr_fun hs (indicatorConstLp_coeFn.mono fun a ha has ↦
      ha.trans (indicator_of_notMem (Set.disjoint_left.1 hst has) _))]
  simp

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

/-- The average over a set of finite measure of a strongly measurable family of `Lᵖ` classes is
strongly measurable. -/
private theorem aestronglyMeasurable_setAverage {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : Set α}
    (hμs : μ s ≠ ∞) {v : β → Lp X p μ} (hv : AEStronglyMeasurable v ν) :
    AEStronglyMeasurable (fun t ↦ ⨍ x in s, v t x ∂μ) ν := by
  simpa using (Set.setAverageLp (𝕜 := ℝ) (F := X) (p := p) s
    hμs.lt_top).continuous.comp_aestronglyMeasurable hv

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] in
/-- A function constant on finitely many pairwise disjoint cells, with every value at most `C`, has
`L^∞` norm at most `C`. -/
private theorem eLpNorm_top_sum_indicator_le (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) {c : ι → ℝ≥0∞} {C : ℝ≥0∞} (hc : ∀ i, c i ≤ C) :
    eLpNorm (fun s ↦ ∑ i, (A i).indicator (fun _ ↦ c i) s) ∞ μ ≤ C := by
  refine (eLpNorm_le_of_ae_eNorm_bound (C := C) (Finset.measurable_fun_sum _ fun i _ ↦
    measurable_const.indicator (hA i)).aestronglyMeasurable (.of_forall fun s ↦ ?_)).trans
      (by simp)
  simp only [eNorm_eq_self]
  by_cases hs : ∃ j, s ∈ A j
  · obtain ⟨j, hj⟩ := hs
    rw [Finset.sum_indicator_apply_of_mem (fun i _ k _ hik ↦ hd hik) (Finset.mem_univ j) hj]
    exact hc j
  · push Not at hs
    simp [indicator_of_notMem (hs _)]

/-- The finite-exponent form of the mixed-norm estimate, for the `p`-th powers of the norms. -/
private theorem sum_measure_mul_lintegral_rpow_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) {w : β → ℝ} (hw : AEStronglyMeasurable w ν)
    {v : β → Lp X p μ} (hv : AEStronglyMeasurable v ν) :
    ∑ i, μ (A i) * ∫⁻ t, ‖w t‖ₑ ^ p.toReal * ‖⨍ x in A i, v t x ∂μ‖ₑ ^ p.toReal ∂ν ≤
      ∫⁻ t, ‖w t * ‖v t‖‖ₑ ^ p.toReal ∂ν := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr
  have hmeas (i : ι) : AEMeasurable (fun t ↦ μ (A i) *
      (‖w t‖ₑ ^ p.toReal * ‖⨍ x in A i, v t x ∂μ‖ₑ ^ p.toReal)) ν :=
    ((hw.eNorm.pow_const _).mul
      ((aestronglyMeasurable_setAverage (hμA i) hv).eNorm.pow_const _)).const_mul _
  calc ∑ i, μ (A i) * ∫⁻ t, ‖w t‖ₑ ^ p.toReal * ‖⨍ x in A i, v t x ∂μ‖ₑ ^ p.toReal ∂ν
      = ∫⁻ t, ∑ i, μ (A i) * (‖w t‖ₑ ^ p.toReal * ‖⨍ x in A i, v t x ∂μ‖ₑ ^ p.toReal) ∂ν := by
        rw [lintegral_finsetSum' _ fun i _ ↦ hmeas i]
        exact Finset.sum_congr rfl fun i _ ↦ (lintegral_const_mul' _ _ (hμA i)).symm
    _ = ∫⁻ t, ‖w t‖ₑ ^ p.toReal * ∑ i, μ (A i) * ‖⨍ x in A i, v t x ∂μ‖ₑ ^ p.toReal ∂ν := by
        simp_rw [Finset.mul_sum]
        exact lintegral_congr fun t ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∫⁻ t, ‖w t‖ₑ ^ p.toReal * ∫⁻ x, ‖v t x‖ₑ ^ p.toReal ∂μ ∂ν := by
        gcongr with t
        exact sum_measure_mul_eNorm_setAverage_rpow_le hA hd hr _
    _ = ∫⁻ t, ‖w t * ‖v t‖‖ₑ ^ p.toReal ∂ν := by
        refine lintegral_congr fun t ↦ ?_
        rw [eNorm_mul, eNorm_norm, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, Lp.eNorm_def,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable _),
          ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]

/-- **Cell averages in a mixed norm.** Let `A i` be finitely many pairwise disjoint measurable
sets of finite measure, `1 ≤ p ≤ ∞`, `w` a measurable real weight and `v` a strongly measurable
family in `Lᵖ(μ; X)`. The function equal on `A i` to the `Lᵖ(ν)` norm of
`t ↦ w t ‖⨍_{A i} v t‖`, and to zero off the cells, has `Lᵖ(μ)` norm at most the `Lᵖ(ν)` norm
of `t ↦ w t ‖v t‖`. -/
theorem eLpNorm_sum_indicator_eLpNorm_mul_norm_setAverage_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) {w : β → ℝ} (hw : AEStronglyMeasurable w ν)
    {v : β → Lp X p μ} (hv : AEStronglyMeasurable v ν) :
    eLpNorm (fun s ↦ ∑ i, (A i).indicator
        (fun _ ↦ eLpNorm (fun t ↦ w t * ‖⨍ x in A i, v t x ∂μ‖) p ν) s) p μ ≤
      eLpNorm (fun t ↦ w t * ‖v t‖) p ν := by
  have hwa (i : ι) : AEStronglyMeasurable (fun t ↦ w t * ‖⨍ x in A i, v t x ∂μ‖) ν :=
    hw.mul (aestronglyMeasurable_setAverage (hμA i) hv).norm
  have hp1 : 1 ≤ p := Fact.out
  rcases eq_or_ne p ∞ with rfl | hp
  · -- At `p = ∞` each cell value is at most the right side, since averages are contractive.
    refine eLpNorm_top_sum_indicator_le hA hd fun i ↦ eLpNorm_mono (hwa i) fun t ↦ ?_
    simp only [norm_mul, norm_norm]
    gcongr
    have h := enorm_setAverage_le (s := A i) (mu := μ) (f := v t) (p := ∞) le_top
    rw [ENNReal.toReal_top, inv_zero, neg_zero, ENNReal.rpow_zero, one_mul] at h
    rw [← eNorm_le_iff_norm_le, Lp.eNorm_def]
    exact h.trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
  -- For finite `p` compare the integrals of the `p`-th powers.
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Finset.measurable_fun_sum _ fun i _ ↦
      measurable_const.indicator (hA i)).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun t ↦ w t * ‖v t‖) hp0 hp (hw.mul hv.norm)]
  gcongr
  simp only [eNorm_eq_self]
  rw [lintegral_sum_indicator_const_rpow hA hd _ hr0]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ ?_)
    (sum_measure_mul_lintegral_rpow_le hp hA hμA hd hw hv)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hwa i), ← ENNReal.rpow_mul,
    one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
  simp_rw [eNorm_mul, eNorm_norm, ENNReal.mul_rpow_of_nonneg _ _ hr0.le]

end TauCeti
