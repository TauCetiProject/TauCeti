/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Laplace.MassFunction
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.Asymptotics.RegularVariation.Laplace
import TauCeti.Analysis.CompletelyMonotone.Laplace.Kernel

/-!
# The tail function of a measure on `ℝ≥0`

For a measure `μ` on `ℝ≥0`, the *tail function* `tailFn μ x = μ((x, ∞))` is a real function of a
real threshold `x`; it is the complement of the mass function `massFunction μ x = μ([0, x])`, so for
a finite measure the two add up to the total mass. For the law `F` of a nonnegative random variable
`X`, `tailFn F x = P(X > x)`.

The Laplace transform of a finite measure is determined by its tail through
`μ(ℝ≥0) - μ̂(t) = t ∫₀^∞ μ((v, ∞)) e^{-tv} dv`. When the tail of a probability measure `F` is
regularly varying with index `-α`, `α < 1`, this identity and the Abelian theorem for regularly
varying functions give `1 - F̂(s) ∼ Γ(1 - α) F((1/s, ∞))` as `s ↓ 0`. This is the estimate behind
the asymptotics of the renewal function of a law with infinite mean, and behind the stable limit
of sums of such laws.

## Main definitions

* `TauCeti.tailFn μ x`: the real mass `μ.real {p | x < p}` of `(x, ∞)`.

## Main results

* `TauCeti.massFunction_add_tailFn`: `massFunction μ x + tailFn μ x = μ.real univ` for finite `μ`.
* `TauCeti.antitone_tailFn`, `TauCeti.continuousWithinAt_tailFn`: the tail of a finite measure
  is nonincreasing and right-continuous.
* `TauCeti.measurable_tailFn`, `TauCeti.tendsto_tailFn_atTop`: every tail function is measurable
  and tends to zero at `∞`.
* `TauCeti.laplaceTransform_eq_sub_mul_integral_tailFn`: the Laplace transform in terms of the
  tail.
* `TauCeti.tendsto_one_sub_laplaceTransform_div_tailFn`: **the Abelian estimate**
  `(1 - F̂(s)) / F((1/s, ∞)) → Γ(1 - α)` as `s ↓ 0`, for a regularly varying tail of index `-α`
  with `α < 1`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, §8.1.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, volume II,
  second edition, Wiley, 1971, §XIII.5.
-/

public section

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace TauCeti

/-- The tail of a measure on `ℝ≥0`, viewed as a function on `ℝ`: the real mass of `(x, ∞)`. It
equals the total mass for negative thresholds; an infinite mass gives zero by the convention for
`Measure.real`. -/
def tailFn (μ : Measure ℝ≥0) (x : ℝ) : ℝ :=
  μ.real {p : ℝ≥0 | x < p}

/-- The defining formula for the tail function at a real threshold. -/
theorem tailFn_def (μ : Measure ℝ≥0) (x : ℝ) : tailFn μ x = μ.real {p : ℝ≥0 | x < p} :=
  (rfl)

/-- The tail function at a nonnegative threshold is the mass of the corresponding open ray. -/
@[simp]
theorem tailFn_coe (μ : Measure ℝ≥0) (x : ℝ≥0) : tailFn μ x = μ.real (Ioi x) := by
  simp [tailFn, Ioi]

/-- At a negative threshold, the tail function is the total mass. -/
@[simp]
theorem tailFn_of_neg (μ : Measure ℝ≥0) {x : ℝ} (hx : x < 0) : tailFn μ x = μ.real univ := by
  have he : {p : ℝ≥0 | x < p} = univ := eq_univ_of_forall fun p ↦ hx.trans_le p.coe_nonneg
  rw [tailFn_def, he]

/-- The tail function is nonnegative. -/
theorem tailFn_nonneg (μ : Measure ℝ≥0) (x : ℝ) : 0 ≤ tailFn μ x :=
  measureReal_nonneg

/-- For a finite measure, the mass function and the tail function add up to the total mass. -/
theorem massFunction_add_tailFn (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : ℝ) :
    massFunction μ x + tailFn μ x = μ.real univ := by
  have hc : {p : ℝ≥0 | x < p} = {p : ℝ≥0 | (p : ℝ) ≤ x}ᶜ := by
    ext p
    simp
  rw [massFunction_def, tailFn_def, hc, measureReal_add_measureReal_compl
    (measurableSet_le measurable_coe_nnreal_real measurable_const)]

/-- For a finite measure, the tail function is the total mass minus the mass function. -/
theorem tailFn_eq_sub_massFunction (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : ℝ) :
    tailFn μ x = μ.real univ - massFunction μ x := by
  rw [← massFunction_add_tailFn μ x, add_sub_cancel_left]

/-- The tail function of a finite measure is at most its total mass. -/
theorem tailFn_le_measureReal_univ (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : ℝ) :
    tailFn μ x ≤ μ.real univ := by
  rw [tailFn_eq_sub_massFunction]
  exact sub_le_self _ (massFunction_nonneg μ x)

/-- The tail function of a finite measure is nonincreasing. -/
theorem antitone_tailFn (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : Antitone (tailFn μ) := by
  intro x y hxy
  simp only [tailFn_eq_sub_massFunction]
  exact sub_le_sub_left (monotone_massFunction μ hxy) _

/-- Every tail function is measurable, even when infinite masses are replaced by zero by the
real-mass convention. -/
@[fun_prop]
theorem measurable_tailFn (μ : Measure ℝ≥0) : Measurable (tailFn μ) := by
  have hm : Antitone (fun x : ℝ ↦ μ {p : ℝ≥0 | x < p}) :=
    fun _ _ hxy ↦ measure_mono (fun _ hp ↦ hxy.trans_lt hp)
  have he : tailFn μ = fun x : ℝ ↦ (μ {p : ℝ≥0 | x < p}).toReal :=
    funext fun x ↦ by rw [tailFn_def, measureReal_def]
  rw [he]
  exact hm.measurable.ennreal_toReal

/-- The tail function of a finite measure is continuous from the right, including at atoms. -/
theorem continuousWithinAt_tailFn (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : ℝ) :
    ContinuousWithinAt (tailFn μ) (Ici x) x := by
  rw [show tailFn μ = fun y ↦ μ.real univ - massFunction μ y from
    funext (tailFn_eq_sub_massFunction μ)]
  exact (continuousWithinAt_massFunction μ x).const_sub (μ.real univ)

/-- Every tail function tends to zero at `∞`: by continuity from above when some tail mass is
finite, and because it vanishes identically otherwise. -/
theorem tendsto_tailFn_atTop (μ : Measure ℝ≥0) : Tendsto (tailFn μ) atTop (𝓝 0) := by
  by_cases h : ∃ x : ℝ, μ {p : ℝ≥0 | x < p} ≠ ⊤
  · have hinter : ⋂ x : ℝ, {p : ℝ≥0 | x < p} = ∅ :=
      eq_empty_of_forall_notMem fun p hp ↦ lt_irrefl (p : ℝ) (mem_iInter.1 hp p)
    have hlim := tendsto_measure_iInter_atTop (μ := μ)
      (fun x ↦ (measurableSet_lt measurable_const measurable_coe_nnreal_real).nullMeasurableSet)
      (fun _ _ hxy _ hp ↦ hxy.trans_lt hp) h
    rw [hinter, measure_empty] at hlim
    have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rw [ENNReal.toReal_zero] at hreal
    refine hreal.congr fun x ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, tailFn_def, measureReal_def]
  · push Not at h
    refine tendsto_const_nhds.congr fun x ↦ ?_
    rw [tailFn_def, measureReal_def, h x, ENNReal.toReal_top]

/-- **The Laplace transform in terms of the tail.** For a finite measure `μ` and `t > 0`,
`μ̂(t) = μ(ℝ≥0) - t ∫₀^∞ μ((v, ∞)) e^{-tv} dv`. -/
theorem laplaceTransform_eq_sub_mul_integral_tailFn (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    laplaceTransform μ t =
      μ.real univ - t * ∫ v in Ioi (0 : ℝ), tailFn μ v * Real.exp (-(t * v)) := by
  have hexp : IntegrableOn (fun v ↦ Real.exp (-(t * v))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 0
  have hint : ∫ v in Ioi (0 : ℝ), Real.exp (-(t * v)) = t⁻¹ := by
    simp only [← neg_mul]
    rw [integral_exp_mul_Ioi (neg_neg_of_pos ht), mul_zero, Real.exp_zero, div_neg, neg_div,
      neg_neg, one_div]
  rw [laplaceTransform_eq_mul_integral_massFunction ht (integrable_exp_neg_mul μ ht.le)]
  simp only [tailFn_eq_sub_massFunction, sub_mul]
  rw [integral_sub (hexp.const_mul _)
      (integrableOn_massFunction_mul_exp_neg_mul ht (integrable_exp_neg_mul μ ht.le)),
    integral_const_mul, hint, mul_sub, mul_left_comm, mul_inv_cancel₀ ht.ne', mul_one,
    sub_sub_cancel]

/-- **The Abelian estimate.** If the tail of a probability measure `F` on `ℝ≥0` is regularly
varying with index `-α`, `α < 1`, then `(1 - F̂(s)) / F((1/s, ∞)) → Γ(1 - α)` as `s ↓ 0`. -/
theorem tendsto_one_sub_laplaceTransform_div_tailFn (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {α : ℝ} (hα : α < 1) (hF : IsRegularlyVarying (-α) (tailFn F)) :
    Tendsto (fun s ↦ (1 - laplaceTransform F s) / tailFn F s⁻¹) (𝓝[>] 0)
      (𝓝 (Real.Gamma (1 - α))) := by
  have hint (x : ℝ) : IntegrableOn (tailFn F) (Ioc 0 x) :=
    (((antitone_tailFn F).antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hlim := (hF.tendsto_integral_mul_exp_neg_div_div_mul (measurable_tailFn F) hint
    (by linarith)).comp tendsto_inv_nhdsGT_zero
  rw [neg_add_eq_sub] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  simp only [Function.comp_apply, div_inv_eq_mul]
  rw [laplaceTransform_eq_sub_mul_integral_tailFn F hs, probReal_univ, sub_sub_cancel]
  simp_rw [mul_comm _ s]
  field_simp

end TauCeti
