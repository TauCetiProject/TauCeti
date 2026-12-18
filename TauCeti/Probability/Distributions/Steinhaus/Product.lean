/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Steinhaus.Basic
public import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Phase contraction on product spaces

Rotation-invariant phase contraction also holds for functions with an additional spatial variable.
Uniformly bounded complex coefficients cost only their common bound in the product `Lᵖ`
seminorm. This allows different scalar weights in randomized integral estimates. Unimodular
coefficients that depend measurably on the additional variable preserve the norm exactly, since
for each fixed value they do not change the joint law of the phases.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {ι Ω S X : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace S]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  {μ : Measure Ω} {σ : Measure S}
  {r : ι → Ω → Circle}

/-- Phase contraction for measurable functions on a product space when the joint phase law
is invariant under coordinatewise rotations. The phase measure may be any s-finite measure,
the complex coefficients may have any common bound, and the exponent may be infinite. -/
theorem eLpNorm_sum_mul_smul_prod_le_of_map_mul_eq [SFinite μ]
    (hr : ∀ i, AEMeasurable (r i) μ)
    (hrot : ∀ a : ι → Circle, μ.map (fun ω i ↦ a i * r i ω) = μ.map (fun ω i ↦ r i ω))
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : ι → S → X) (hf : ∀ i, AEStronglyMeasurable (f i) σ)
    {c : ι → ℂ} {D : ℝ≥0} (hc : ∀ i, ‖c i‖ ≤ D) :
    eLpNorm (fun z : S × Ω ↦ ∑ i, (c i * r i z.2) • f i z.1) p (σ.prod μ) ≤
      D * eLpNorm (fun z : S × Ω ↦ ∑ i, (r i z.2 : ℂ) • f i z.1) p (σ.prod μ) := by
  classical
  by_cases hD : D = 0
  · have hz (i : ι) : c i = 0 := norm_le_zero_iff.mp (by simpa [hD] using hc i)
    simp [hz, hD]
  let d (i : ι) : ℂ := c i / D
  have hd (i : ι) : ‖d i‖ ≤ 1 := by
    simpa [d, norm_div, Complex.norm_real, abs_of_nonneg D.coe_nonneg]
      using (div_le_one (by exact_mod_cast (pos_iff_ne_zero.mpr hD))).mpr (hc i)
  have hm (a : ι → ℂ) : AEStronglyMeasurable
      (fun z : S × Ω ↦ ∑ i, (a i * r i z.2) • f i z.1) (σ.prod μ) := by
    have hri (i : ι) : AEStronglyMeasurable (fun z : S × Ω ↦ (r i z.2 : ℂ))
        (σ.prod μ) :=
      (Circle.measurable_coe.comp_aemeasurable (hr i)).aestronglyMeasurable.comp_snd
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      ((hri i).const_mul (a i)).smul ((hf i).comp_fst)
  have heq : (fun z : S × Ω ↦ ∑ i, (c i * r i z.2) • f i z.1) =
      (D : ℂ) • (fun z : S × Ω ↦ ∑ i, (d i * r i z.2) • f i z.1) := by
    ext z
    simp [Finset.smul_sum, smul_smul, d, mul_div_cancel₀, hD,
      ← mul_assoc (D : ℂ)]
  rw [heq, eLpNorm_const_smul]
  have hnorm : ‖(D : ℂ)‖ₑ = (D : ℝ≥0∞) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg D.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
  rw [hnorm]
  gcongr
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm (hm d),
    eLpNorm_prod_eq_eLpNorm_eLpNorm (by simpa using hm (fun _ ↦ 1))]
  exact eLpNorm_mono_eNorm_ae (hm d |>.eLpNorm_prod_right) (.of_forall fun x ↦ by
    simpa only [eNorm_eq_self] using
      eLpNorm_sum_mul_smul_le_of_map_mul_eq hr hrot (fun i ↦ f i x) hd hp)

/-- Independent phase contraction for a finite family of measurable functions on a product
space, with any common bound on the complex coefficients. The exponent may be infinite. -/
theorem IndependentPhases.eLpNorm_sum_mul_smul_prod_le
    (hr : IndependentPhases μ r) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : ι → S → X) (hf : ∀ i, AEStronglyMeasurable (f i) σ)
    {c : ι → ℂ} {D : ℝ≥0} (hc : ∀ i, ‖c i‖ ≤ D) :
    eLpNorm (fun z : S × Ω ↦ ∑ i, (c i * r i z.2) • f i z.1) p (σ.prod μ) ≤
      D * eLpNorm (fun z : S × Ω ↦ ∑ i, (r i z.2 : ℂ) • f i z.1) p (σ.prod μ) := by
  have := hr.independent.isProbabilityMeasure
  exact eLpNorm_sum_mul_smul_prod_le_of_map_mul_eq (fun i ↦ (hr.measurable i).aemeasurable)
    hr.map_mul_eq hp f hf hc

/-- Multiplying independent phases by unimodular coefficients that depend measurably on an
additional variable does not change the `Lᵖ` norm of the phase sum: on the product with a
probability space, the norm of the jointly defined sum is that of the phase sum. -/
theorem IndependentPhases.eLpNorm_prod_sum_mul_smul_eq [IsProbabilityMeasure σ]
    (hr : IndependentPhases μ r) {a : ι → S → ℂ} (ha : ∀ i, Measurable (a i))
    (ha₁ : ∀ i s, ‖a i s‖ = 1) (x : ι → X) (p : ℝ≥0∞) :
    eLpNorm (fun z : S × Ω ↦ ∑ i, (a i z.1 * r i z.2) • x i) p (σ.prod μ) =
      eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ := by
  have hrm := hr.measurable
  rcases eq_or_ne p 0 with rfl | hp
  · rw [eLpNorm_exponent_zero (by fun_prop), eLpNorm_exponent_zero (by fun_prop)]
  have := hr.independent.isProbabilityMeasure
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm (by fun_prop)]
  have hconst (s : S) : eLpNorm (fun ω ↦ ∑ i, (a i s * r i ω) • x i) p μ =
      eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ :=
    hr.eLpNorm_sum_mul_smul_eq (fun i ↦ ⟨a i s, mem_sphere_zero_iff_norm.2 (ha₁ i s)⟩) x p
  simp only [hconst, eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero σ), measure_univ,
    ENNReal.one_rpow, mul_one, eNorm_eq_self]

end TauCeti
