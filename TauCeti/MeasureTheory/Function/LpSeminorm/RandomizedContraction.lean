/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.MeasureTheory.Function.Lp.CountableFamily
import TauCeti.MeasureTheory.Function.LpSeminorm.ComplexSign
import TauCeti.MeasureTheory.Function.LpSeminorm.PhaseContraction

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

variable {ι Ω E : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  {p : ℝ≥0∞}

private theorem rademacherELpNorm_smul_le_of_sign_bound
    {𝕜 : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {d : ι → Ω → E} {a : ι → Ω → 𝕜} {K : ℝ≥0∞}
    (hd : ∀ i, AEStronglyMeasurable (d i) μ)
    (ha : ∀ i, AEStronglyMeasurable (a i) μ) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖a i ω‖ ≤ 1)
    (h : ∀ (g : ι → (ι → ℤˣ) → E) (M : ℝ≥0∞),
      (∀ δ : ι → ℤˣ, eLpNorm (∑ i, δ i • g i) p (uniformOn Set.univ) ≤ M) →
      ∀ c : ι → 𝕜, (∀ i, ‖c i‖ ≤ 1) →
        eLpNorm (∑ i, c i • g i) p (uniformOn Set.univ) ≤ K * M) :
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
  rw [eNorm_eq_self, eNorm_eq_self]
  let g (i : ι) (ε : ι → ℤˣ) := ε i • d i ω
  have he (δ : ι → ℤˣ) : eLpNorm (∑ i, δ i • g i) p (uniformOn Set.univ) =
      eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • d i ω) p (uniformOn Set.univ) := by
    simp only [Finset.sum_fn, Pi.smul_apply, g, smul_comm (δ _) (_ : ℤˣ)]
    exact eLpNorm_sum_units_smul_units_smul p δ id (fun i ↦ d i ω)
  simpa only [Finset.sum_fn, Pi.smul_apply, g, smul_comm (a _ _) (_ : ℤˣ)] using
    h g _ (fun δ ↦ (he δ).le) (fun i ↦ a i ω) hω

/-- Almost everywhere bounded real contractions decrease the randomized Lᵖ seminorm.
The coefficients may depend on the summands. -/
theorem rademacherELpNorm_smul_le [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ι → Ω → E} {a : ι → Ω → ℝ} (hp : 1 ≤ p)
    (hd : ∀ i, AEStronglyMeasurable (d i) μ)
    (ha : ∀ i, AEStronglyMeasurable (a i) μ) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖a i ω‖ ≤ 1) :
    rademacherELpNorm (fun i ω ↦ a i ω • d i ω) p μ ≤ rademacherELpNorm d p μ := by
  rw [← one_mul (rademacherELpNorm d p μ)]
  apply rademacherELpNorm_smul_le_of_sign_bound hd ha hb
  intro g M hM c hc
  -- Apply phase contraction in the Hausdorff quotient of the summand space.
  let q := SeparationQuotient.mkCLM ℝ E
  have he (r : ι → ℝ) : eLpNorm (∑ i, r i • g i) p (uniformOn Set.univ) =
      eLpNorm (∑ i, r i • (q ∘ g i)) p (uniformOn Set.univ) := by
    apply eLpNorm_congr_eNorm_ae .of_discrete .of_discrete
    exact .of_forall fun ε ↦ by
      simp only [← ofReal_norm, Finset.sum_apply, Pi.smul_apply, Function.comp_apply,
        ← map_smul, ← map_sum]
      simp only [q, SeparationQuotient.mkCLM_apply, SeparationQuotient.norm_mk]
  rw [he c]
  refine eLpNorm_sum_const_smul_le_of_forall_norm_eq_one hp (t := 1)
    (fun _ _ ↦ .of_discrete) ?_ (fun i _ ↦ hc i)
  intro ε hε
  rw [← he ε]
  have hex (i : ι) : ∃ δ : ℤˣ, ((δ : ℤ) : ℝ) = ε i := by
    rcases (abs_eq (zero_le_one' ℝ)).mp (hε i) with hi | hi
    · exact ⟨1, by simp [hi]⟩
    · exact ⟨-1, by simp [hi]⟩
  choose δ hδ using hex
  simpa only [← hδ, Units.smul_def, Int.cast_smul_eq_zsmul] using hM δ

/-- Complex contractions of summands randomized by real signs cost at most π / 2.
No independence between the coefficients and the summands is required. -/
theorem rademacherELpNorm_smul_le_pi_div_two_mul [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ι → Ω → E} {a : ι → Ω → ℂ} (hp : 1 ≤ p)
    (hd : ∀ i, AEStronglyMeasurable (d i) μ)
    (ha : ∀ i, AEStronglyMeasurable (a i) μ) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖a i ω‖ ≤ 1) :
    rademacherELpNorm (fun i ω ↦ a i ω • d i ω) p μ ≤
      ENNReal.ofReal (π / 2) * rademacherELpNorm d p μ :=
  rademacherELpNorm_smul_le_of_sign_bound hd ha hb fun g _ hM _ hc ↦
    eLpNorm_sum_smul_le_pi_div_two_mul_of_forall_units_smul_le hp g hM (fun i _ ↦ hc i)

end TauCeti
