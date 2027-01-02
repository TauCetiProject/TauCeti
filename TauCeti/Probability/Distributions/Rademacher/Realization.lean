/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Moment
public import TauCeti.Probability.Distributions.Rademacher.Int
public import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
public import TauCeti.Probability.RandomSums.Realization
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm

/-!
# Realizations of Rademacher moments

The product of the real Rademacher laws gives the same extended Lᵖ seminorm as the uniform
cube of integer signs, at every exponent including infinity
(`TauCeti.eLpNorm_sum_units_smul_eq_lawNorm_rademacherMeasure`). Consequently, a sum with any
independent realization of real Rademacher coefficients has exactly the finite-average
`TauCeti.rademacherMoment` at every positive finite exponent.
The identities include exponents below one and require neither completeness nor a
measurable-space structure on the target. They allow finite-average moment estimates to
be applied directly to random sums on an arbitrary probability space. In the language of
coefficient laws, `MeasureTheory.Measure.lawNorm_rademacherMeasure` says that the random norm
`rademacherMeasure.lawNorm` is the Rademacher moment; at exponent two it is the Rademacher
second moment (`MeasureTheory.Measure.lawNorm_rademacherMeasure_two`).

The product-law calculation uses the uniform law on sign vectors from
`TauCeti.Probability.Distributions.Rademacher.Int`, and the cube moment identity from
`TauCeti.Probability.Distributions.Rademacher.Moment`. For two equal coefficients,
`TauCeti.rademacherMoment_const_fin_two` gives the exact moment and hence the factor
for deleting one term.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.2, pp. 18–26.
-/

public section

open MeasureTheory ProbabilityTheory
open TauCeti.Probability
open scoped ENNReal

namespace TauCeti

/-- The uniform sign-cube Lᵖ seminorm is the random norm with independent real Rademacher
coefficients, at every extended exponent. -/
theorem eLpNorm_sum_units_smul_eq_lawNorm_rademacherMeasure
    {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ≥0∞) (x : ι → E) :
    eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) p (uniformOn Set.univ) =
      rademacherMeasure.lawNorm p x := by
  classical
  have hsum : Continuous (fun z : ι → ℝ ↦ ∑ i, z i • x i) := by fun_prop
  rw [Measure.lawNorm_def, ← uniformOfFinset_univ_map_pi_val_eq_pi_rademacherMeasure,
    ← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ,
    eLpNorm_map_measure hsum.aestronglyMeasurable Measurable.of_discrete.aemeasurable]
  simp only [Function.comp_def, Int.cast_smul_eq_zsmul, Units.smul_def]

/-- The extended seminorm on the product of real Rademacher laws is the finite-average
Rademacher moment at every positive finite exponent, including those below one. -/
theorem eLpNorm_sum_smul_pi_rademacherMeasure_eq
    {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 0 < p) (x : ι → E) :
    eLpNorm (fun z : ι → ℝ ↦ ∑ i, z i • x i) (.ofReal p)
      (Measure.pi fun _ : ι ↦ rademacherMeasure) =
        ENNReal.ofReal (rademacherMoment p x) := by
  rw [← Measure.lawNorm_def, ← eLpNorm_sum_units_smul_eq_lawNorm_rademacherMeasure,
    eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment hp]

/-- The second moment of a sum with independent real Rademacher coefficients is the
finite-average Rademacher second moment. -/
theorem eLpNorm_two_sum_smul_pi_rademacherMeasure_eq
    {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : ι → E) :
    eLpNorm (fun z : ι → ℝ ↦ ∑ i, z i • x i) 2 (Measure.pi fun _ : ι ↦ rademacherMeasure) =
      ENNReal.ofReal (rademacherSecondMoment x) := by
  simpa [rademacherMoment_two] using eLpNorm_sum_smul_pi_rademacherMeasure_eq two_pos x

/-- The random norm with independent real Rademacher coefficients is the finite-average
Rademacher moment at every positive finite exponent. -/
theorem _root_.MeasureTheory.Measure.lawNorm_rademacherMeasure
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 0 < p) (x : ι → E) :
    rademacherMeasure.lawNorm (.ofReal p) x = ENNReal.ofReal (rademacherMoment p x) := by
  rw [Measure.lawNorm_def, eLpNorm_sum_smul_pi_rademacherMeasure_eq hp x]

/-- The random `L²` norm with independent real Rademacher coefficients is the Rademacher second
moment. -/
theorem _root_.MeasureTheory.Measure.lawNorm_rademacherMeasure_two
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ι → E) :
    rademacherMeasure.lawNorm 2 x = ENNReal.ofReal (rademacherSecondMoment x) := by
  rw [← rademacherMoment_two, ← Measure.lawNorm_rademacherMeasure two_pos, ENNReal.ofReal_ofNat]

end TauCeti

/-- A finite sum with independent real Rademacher coefficients has exactly the
finite-average Rademacher moment. The coefficients may be only a.e. measurable;
no integrability assumption is needed. -/
theorem ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_eq_ofReal_rademacherMoment
    {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {r : ι → Ω → ℝ} (hi : iIndepFun r μ)
    (hr : ∀ i, HasLaw (r i) rademacherMeasure μ)
    {p : ℝ} (hp : 0 < p) (x : ι → E) :
    eLpNorm (fun ω ↦ ∑ i, r i ω • x i) (.ofReal p) μ =
      ENNReal.ofReal (TauCeti.rademacherMoment p x) := by
  rw [hi.eLpNorm_sum_smul_eq_lawNorm hr, Measure.lawNorm_rademacherMeasure hp]

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {r : Fin 2 → Ω → ℝ} {p : ℝ≥0∞}

/-- The moment norm of the sum of two independent real signs with the same vector
coefficient is `2 ^ (1 - 1 / p) * ‖x‖` for `p ≠ 0`, with value `2 * ‖x‖` at infinity. -/
theorem eLpNorm_sum_smul_const_fin_two_of_rademacherMeasure (hi : iIndepFun r μ)
    (hr : ∀ i, HasLaw (r i) rademacherMeasure μ) (x : E) (hp : p ≠ 0) :
    eLpNorm (fun ω ↦ ∑ j, r j ω • x) p μ =
      ENNReal.ofReal ((2 : ℝ) ^ (1 - 1 / p.toReal) * ‖x‖) := by
  rcases eq_or_ne p ∞ with rfl | hf
  · rw [hi.eLpNorm_sum_smul_eq_lawNorm hr,
      ← TauCeti.eLpNorm_sum_units_smul_eq_lawNorm_rademacherMeasure,
      eLpNorm_exponent_top .of_discrete]
    simp only [ENNReal.toReal_top, div_zero, sub_zero, Real.rpow_one]
    refine le_antisymm (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun ε ↦ ?_)) ?_
    · rw [← ofReal_norm, Fin.sum_univ_two, two_mul]
      apply ENNReal.ofReal_le_ofReal
      simpa only [norm_units_zsmul] using norm_add_le (ε 0 • x) (ε 1 • x)
    · have h := ae_iff_of_countable.mp (eNorm_ae_le_eLpNormEssSup
        (fun ε : Fin 2 → ℤˣ ↦ ∑ j, ε j • x) (uniformOn Set.univ)) 1
        (uniformOn_univ_singleton_ne_zero _)
      simpa only [Fin.sum_univ_two, Pi.one_apply, one_smul, ← two_smul ℝ x, ← ofReal_norm,
        norm_smul, Real.norm_of_nonneg zero_le_two] using h
  have hp' := ENNReal.toReal_pos hp hf
  simpa only [ENNReal.ofReal_toReal hf, TauCeti.rademacherMoment_const_fin_two hp'.ne'] using
    hi.eLpNorm_sum_smul_eq_ofReal_rademacherMoment hr hp' (fun _ ↦ x)

/-- Deleting one of two equal sign coefficients multiplies the moment norm by
`2 ^ (1 / p - 1)` at every extended exponent. At zero both seminorms vanish. -/
theorem eLpNorm_smul_eq_two_rpow_mul_eLpNorm_sum_of_rademacherMeasure
    (hi : iIndepFun r μ)
    (hr : ∀ i, HasLaw (r i) rademacherMeasure μ) (i : Fin 2) (x : E) :
    eLpNorm (fun ω ↦ r i ω • x) p μ =
      (2 : ℝ≥0∞) ^ (1 / p.toReal - 1) * eLpNorm (fun ω ↦ ∑ j, r j ω • x) p μ := by
  have hm (j : Fin 2) := (hr j).aemeasurable.aestronglyMeasurable.smul_const x
  rcases eq_or_ne p 0 with rfl | hp
  · rw [eLpNorm_exponent_zero (hm i),
      eLpNorm_exponent_zero (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ hm j), mul_zero]
  have := hi.isProbabilityMeasure
  have hx : ∀ᵐ ω ∂μ, ‖r i ω • x‖ = ‖x‖ :=
    (hr i).ae_norm_eq_one_of_rademacherMeasure.mono fun ω hω ↦ by simp [norm_smul, hω]
  rw [eLpNorm_eq_ofReal_of_ae_norm_eq (hm i) hx hp (IsProbabilityMeasure.ne_zero μ),
    hi.eLpNorm_sum_smul_const_fin_two_of_rademacherMeasure hr x hp]
  simp only [measure_univ, ENNReal.one_rpow, mul_one, ENNReal.ofReal_mul' (norm_nonneg x),
    ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat, ← mul_assoc]
  rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
  simp [sub_add_sub_cancel]

end ProbabilityTheory.iIndepFun
