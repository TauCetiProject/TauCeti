/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Lebesgue.Indicator
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Averages over disjoint cells in mixed `Lᵖ` norms

Let `A i` be finitely many pairwise disjoint measurable sets of finite measure, `v : β → Lᵖ(μ; X)`
a strongly measurable family and `w` a weight. Take the `Lᵖ(ν)` norm in `t` of
`w t ‖⨍_{A i} v t‖` on each cell, and form the function of `s` equal to this value on `A i` and
to zero off the cells. Its `Lᵖ(μ)` norm is at most the `Lᵖ(ν)` norm of `t ↦ w t ‖v t‖`. This
holds for every exponent `1 ≤ p ≤ ∞`, and it is the estimate that passes from a representing
function with values in a Bochner space to representing functions of its cell averages, as in
real interpolation of Bochner spaces.

For finite `p` it follows from the single-function inequality
`∑ i, μ (A i) ‖⨍_{A i} f‖ₑ ^ p ≤ ∫⁻ ‖f‖ₑ ^ p dμ`
(`TauCeti.sum_measure_mul_eNorm_setAverage_rpow_le`) applied to each `v t`, and for `p = ∞`
from the contractivity of averages in `L^∞`.

## Main statements

* `TauCeti.eLpNorm_sum_indicator_eLpNorm_mul_norm_setAverage_le`: the mixed-norm estimate.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α ι X : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι] {A : ι → Set α}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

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
    have h : ‖⨍ x in A i, v t x ∂μ‖ₑ ≤ eLpNorm (v t) ∞ (μ.restrict (A i)) := by
      simpa using enorm_setAverage_le (s := A i) (mu := μ) (f := v t) (p := ∞) le_top
    rw [← eNorm_le_iff_norm_le, Lp.eNorm_def]
    exact h.trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
  -- For finite `p` compare the integrals of the `p`-th powers.
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      (measurable_sum_indicator_const (fun i _ ↦ hA i) _).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun t ↦ w t * ‖v t‖) hp0 hp (hw.mul hv.norm)]
  gcongr
  rw [lintegral_enorm_rpow_sum_indicator_const μ (fun i _ ↦ hA i) (fun i _ k _ hik ↦ hd hik) _ hr0]
  simp_rw [eNorm_eq_self, mul_comm _ (μ _)]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ ?_)
    (sum_measure_mul_lintegral_rpow_le hp hA hμA hd hw hv)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hwa i), ← ENNReal.rpow_mul,
    one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
  simp_rw [eNorm_mul, eNorm_norm, ENNReal.mul_rpow_of_nonneg _ _ hr0.le]

end TauCeti
