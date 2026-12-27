/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.MeasureTheory.Function.Lp.CountableFamily
import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Probability.RandomSums.Norm.Realification
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Pointwise contractions in randomized Lᵖ seminorms

The scalar multiplying each summand may depend on the spatial variable. Take the
sign-cube norm first and use the contraction principle separately at each point.
For real coefficients the constant is one. Complex coefficients acting on real signs
cost a factor of π / 2.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2 and 4.4.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

namespace TauCeti

open Probability

variable {ι Ω E : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  {p : ℝ≥0∞}

private theorem eLpNorm_sum_units_smul_eq_lawNorm_quotient
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : ι → E) :
    eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) p (uniformOn Set.univ) =
      rademacherMeasure.lawNorm p (fun i ↦ SeparationQuotient.mkCLM ℝ E (x i)) := by
  rw [← eLpNorm_sum_units_smul_eq_lawNorm_rademacherMeasure]
  apply eLpNorm_congr_eNorm_ae .of_discrete .of_discrete
  exact .of_forall fun ε ↦ by
    simp only [← ofReal_norm, Units.smul_def, ← map_zsmul, ← map_sum]
    simp only [SeparationQuotient.mkCLM_apply, SeparationQuotient.norm_mk]

private theorem rademacherELpNorm_smul_le_of_lawNorm_le
    {𝕜 : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {d : ι → Ω → E} {a : ι → Ω → 𝕜} {K : ℝ≥0∞}
    (hd : ∀ i, AEStronglyMeasurable (d i) μ)
    (ha : ∀ i, AEStronglyMeasurable (a i) μ) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖a i ω‖ ≤ 1)
    (h : ∀ (x : ι → SeparationQuotient E) (c : ι → 𝕜), (∀ i, ‖c i‖ ≤ 1) →
      rademacherMeasure.lawNorm p (fun i ↦ c i • x i) ≤ K * rademacherMeasure.lawNorm p x) :
    rademacherELpNorm (fun i ω ↦ a i ω • d i ω) p μ ≤ K * rademacherELpNorm d p μ := by
  have hm (i : ι) : AEStronglyMeasurable (fun ω ↦ a i ω • d i ω) μ := (ha i).smul (hd i)
  rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ hm,
    rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ hd]
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul''
  · apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_eLpNorm_countable
    intro ε
    exact (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hm i).const_smul (ε i)).eNorm
  filter_upwards [ae_all_iff.mpr hb] with ω hω
  rw [eNorm_eq_self, eNorm_eq_self, eLpNorm_sum_units_smul_eq_lawNorm_quotient,
    eLpNorm_sum_units_smul_eq_lawNorm_quotient]
  exact h (fun i ↦ SeparationQuotient.mk (d i ω)) (fun i ↦ a i ω) hω

/-- Almost everywhere bounded real contractions decrease the randomized Lᵖ seminorm.
The coefficients may depend on the summands. -/
theorem rademacherELpNorm_smul_le [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ι → Ω → E} {a : ι → Ω → ℝ} (hp : 1 ≤ p)
    (hd : ∀ i, AEStronglyMeasurable (d i) μ)
    (ha : ∀ i, AEStronglyMeasurable (a i) μ) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖a i ω‖ ≤ 1) :
    rademacherELpNorm (fun i ω ↦ a i ω • d i ω) p μ ≤ rademacherELpNorm d p μ := by
  rw [← one_mul (rademacherELpNorm d p μ)]
  refine rademacherELpNorm_smul_le_of_lawNorm_le hd ha hb fun x c hc ↦ ?_
  exact Measure.lawNorm_smul_le_of_forall_norm_le Measure.isUnitLaw_rademacherMeasure.symmetricLaw
    hp (M := 1) (a := c) hc x

/-- Complex contractions of summands randomized by real signs cost at most π / 2.
No independence between the coefficients and the summands is required. -/
theorem rademacherELpNorm_smul_le_pi_div_two_mul [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ι → Ω → E} {a : ι → Ω → ℂ} (hp : 1 ≤ p)
    (hd : ∀ i, AEStronglyMeasurable (d i) μ)
    (ha : ∀ i, AEStronglyMeasurable (a i) μ) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖a i ω‖ ≤ 1) :
    rademacherELpNorm (fun i ω ↦ a i ω • d i ω) p μ ≤
      ENNReal.ofReal (π / 2) * rademacherELpNorm d p μ :=
  rademacherELpNorm_smul_le_of_lawNorm_le hd ha hb fun x _ hc ↦
    Measure.lawNorm_rademacherMeasure_smul_le_pi_div_two_mul hp x hc

end TauCeti
