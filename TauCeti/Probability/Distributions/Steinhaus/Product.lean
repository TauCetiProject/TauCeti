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
seminorm. This allows different scalar weights in randomized integral estimates. Almost
everywhere unimodular coefficients that are almost everywhere measurable in the additional variable
preserve the norm exactly, since for almost every value they do not change the joint law of the
phases.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {ι Ω S X : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace S]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  {μ : Measure Ω} {σ : Measure S}
  {r : ι → Ω → Circle}

/-- Almost everywhere replacement by complex scalar multiples of norm at most one contracts
the joint spatial and phase seminorm when the joint phase law is rotation invariant.
Both vector families need only be a.e. strongly measurable; the scalar multiples need not be
chosen measurably. The phase measure may be s-finite and the exponent may be infinite. -/
theorem eLpNorm_sum_smul_prod_le_of_exists_smul_of_map_mul_eq [SFinite μ]
    (hr : ∀ i, AEMeasurable (r i) μ)
    (hrot : ∀ a : ι → Circle, μ.map (fun ω i ↦ a i * r i ω) = μ.map (fun ω i ↦ r i ω))
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f g : ι → S → X) (hf : ∀ i, AEStronglyMeasurable (f i) σ)
    (hg : ∀ i, AEStronglyMeasurable (g i) σ)
    (hgf : ∀ᵐ s ∂σ, ∀ i, ∃ c : ℂ, ‖c‖ ≤ 1 ∧ g i s = c • f i s) :
    eLpNorm (fun z : S × Ω ↦ ∑ i, (r i z.2 : ℂ) • g i z.1) p (σ.prod μ) ≤
      eLpNorm (fun z : S × Ω ↦ ∑ i, (r i z.2 : ℂ) • f i z.1) p (σ.prod μ) := by
  have hm (v : ι → S → X) (hv : ∀ i, AEStronglyMeasurable (v i) σ) :
      AEStronglyMeasurable (fun z : S × Ω ↦ ∑ i, (r i z.2 : ℂ) • v i z.1)
        (σ.prod μ) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      ((Circle.measurable_coe.comp_aemeasurable (hr i)).aestronglyMeasurable.comp_snd).smul
        (hv i).comp_fst
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm (hm g hg),
    eLpNorm_prod_eq_eLpNorm_eLpNorm (hm f hf)]
  apply eLpNorm_mono_eNorm_ae (hm g hg).eLpNorm_prod_right
  filter_upwards [hgf] with s hs
  choose c hc he using hs
  simpa only [eNorm_eq_self, he, smul_smul, mul_comm] using
    eLpNorm_sum_mul_smul_le_of_map_mul_eq hr hrot (fun i ↦ f i s) hc hp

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
  simpa only [smul_smul, mul_comm] using
    eLpNorm_sum_smul_prod_le_of_exists_smul_of_map_mul_eq hr hrot hp f
      (fun i s ↦ d i • f i s) hf (fun i ↦ (hf i).const_smul (d i))
      (.of_forall fun _ i ↦ ⟨d i, hd i, rfl⟩)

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

/-- Almost everywhere replacement by complex scalar multiples of norm at most one contracts
the joint spatial and independent-phase seminorm. Both vector families need only be a.e.
strongly measurable; the scalar multiples need not be chosen measurably, and the exponent may
be infinite. -/
theorem IndependentPhases.eLpNorm_sum_smul_prod_le_of_exists_smul
    (hr : IndependentPhases μ r) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f g : ι → S → X) (hf : ∀ i, AEStronglyMeasurable (f i) σ)
    (hg : ∀ i, AEStronglyMeasurable (g i) σ)
    (hgf : ∀ᵐ s ∂σ, ∀ i, ∃ c : ℂ, ‖c‖ ≤ 1 ∧ g i s = c • f i s) :
    eLpNorm (fun z : S × Ω ↦ ∑ i, (r i z.2 : ℂ) • g i z.1) p (σ.prod μ) ≤
      eLpNorm (fun z : S × Ω ↦ ∑ i, (r i z.2 : ℂ) • f i z.1) p (σ.prod μ) := by
  have := hr.independent.isProbabilityMeasure
  exact eLpNorm_sum_smul_prod_le_of_exists_smul_of_map_mul_eq
    (fun i ↦ (hr.measurable i).aemeasurable) hr.map_mul_eq hp f g hf hg hgf

/-- Multiplying independent phases by almost everywhere unimodular, almost everywhere measurable
coefficients depending on an additional variable does not change the `Lᵖ` norm on the product, also
when the vectors depend on the additional variable: for almost every value the coefficients do not
change the joint law of the phases. -/
theorem IndependentPhases.eLpNorm_sum_mul_smul_prod_eq
    (hr : IndependentPhases μ r) {a : ι → S → ℂ} (ha : ∀ i, AEMeasurable (a i) σ)
    (ha₁ : ∀ᵐ s ∂σ, ∀ i, ‖a i s‖ = 1)
    (f : ι → S → X) (hf : ∀ i, AEStronglyMeasurable (f i) σ)
    (p : ℝ≥0∞) :
    eLpNorm (fun z : S × Ω ↦ ∑ i, (a i z.1 * r i z.2) • f i z.1) p (σ.prod μ) =
      eLpNorm (fun z : S × Ω ↦ ∑ i, (r i z.2 : ℂ) • f i z.1) p (σ.prod μ) := by
  have := hr.independent.isProbabilityMeasure
  have hri (i : ι) : AEStronglyMeasurable (fun z : S × Ω ↦ (r i z.2 : ℂ)) (σ.prod μ) :=
    (Circle.measurable_coe.comp (hr.measurable i)).aestronglyMeasurable.comp_snd
  have hai (i : ι) : AEStronglyMeasurable (fun z : S × Ω ↦ a i z.1) (σ.prod μ) :=
    (ha i).aestronglyMeasurable.comp_fst
  have hL : AEStronglyMeasurable (fun z : S × Ω ↦ ∑ i, (a i z.1 * r i z.2) • f i z.1)
      (σ.prod μ) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ((hai i).mul (hri i)).smul (hf i).comp_fst
  have hR : AEStronglyMeasurable (fun z : S × Ω ↦ ∑ i, (r i z.2 : ℂ) • f i z.1) (σ.prod μ) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hri i).smul (hf i).comp_fst
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm hL, eLpNorm_prod_eq_eLpNorm_eLpNorm hR]
  apply eLpNorm_congr_ae
  filter_upwards [ha₁] with s hs
  exact hr.eLpNorm_sum_mul_smul_eq (fun i ↦ ⟨a i s, mem_sphere_zero_iff_norm.2 (hs i)⟩)
    (fun i ↦ f i s) p

end TauCeti
