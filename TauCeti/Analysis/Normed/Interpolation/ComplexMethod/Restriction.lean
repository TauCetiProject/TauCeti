/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma

/-!
# Restriction of complex interpolation norms to a support

Restriction to a set and extension by zero from a null-measurable set are contractions on Bochner
endpoints.
Consequently a supported element of the endpoint intersection has the same complex interpolation
norm before and after restriction. This permits localization of interpolation identities to
finite-measure supports, without a sigma-finiteness assumption on the original measure.
The statements hold for every real `θ`; outside `[0, 1]` both interpolation spaces are zero.

The results are independent of the ambient realization of the Bochner couples: their endpoint
embeddings must agree exactly when the fibre embeddings agree almost everywhere. The upper
endpoints may be submodules preserved by restriction and extension by zero. In particular,
`norm_ofInter_eq_of_restrict_linftySigma` treats the support-restricted infinity endpoint.

The proof uses the exact interpolation maps `ComplexMethodSpace.map` and the native restriction
and zero-extension maps on `Lp`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer, 1976,
  §4.1 (exactness of the complex method).
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple.ComplexMethodSpace

variable {S X₀ X₁ V W W' : Type*} [MeasurableSpace S]
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W] [T1Space W]
  [AddCommGroup W'] [Module ℂ W'] [TopologicalSpace W'] [ContinuousAdd W'] [T1Space W']
  {C : CompatibleCouple ℂ X₀ X₁ V} {μ : Measure S} {A : Set S}
  {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

section Submodule

variable
  {P : Submodule ℂ (Lp X₁ p₁ μ)} {Q : Submodule ℂ (Lp X₁ p₁ (μ.restrict A))}
  {D : CompatibleCouple ℂ (Lp X₀ p₀ μ) P W}
  {D' : CompatibleCouple ℂ (Lp X₀ p₀ (μ.restrict A)) Q W'}

/-- Restricting an intersection element contracts its complex interpolation norm whenever
restriction preserves the upper endpoint submodule. Only one direction of the endpoint agreement
property is needed for each couple. -/
theorem norm_ofInter_restrict_le
    (hD : ∀ f g, D.embed₀ f = D.embed₁ g →
      ∀ᵐ s ∂μ, C.embed₀ (f s) = C.embed₁ (g.val s))
    (hD' : ∀ f g, (∀ᵐ s ∂μ.restrict A, C.embed₀ (f s) = C.embed₁ (g.val s)) →
      D'.embed₀ f = D'.embed₁ g)
    (hR : ∀ g : P, LpToLpRestrictCLM S X₁ ℂ μ p₁ A g.val ∈ Q)
    {θ : ℝ} (u : D.inter) (v : D'.inter)
    (huv : (D'.interFst v : S → X₀) =ᵐ[μ.restrict A] D.interFst u) :
    ‖ofInter θ v‖ ≤ ‖ofInter θ u‖ := by
  by_cases hθ : θ ∈ Icc 0 1
  swap
  · simp [eq_zero_of_notMem hθ (ofInter θ v)]
  let R₀ := LpToLpRestrictCLM S X₀ ℂ μ p₀ A
  let R₁ := ((LpToLpRestrictCLM S X₁ ℂ μ p₁ A).comp P.subtypeL).codRestrict Q hR
  have hRcompat (w : D.inter) :
      D'.fstToSum (R₀ (D.interFst w)) = D'.sndToSum (R₁ (D.interSnd w)) := by
    apply D'.sumSpaceEmbed_injective
    simp only [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum]
    apply hD'
    filter_upwards [ae_restrict_of_ae (hD _ _ (D.embed₀_interFst w)),
      LpToLpRestrictCLM_coeFn ℂ A (D.interFst w),
      LpToLpRestrictCLM_coeFn ℂ A (D.interSnd w).val] with s hs h₀ h₁
    exact h₀ ▸ h₁ ▸ hs
  have hv : D'.interFst v = R₀ (D.interFst u) :=
    Lp.ext (huv.trans (LpToLpRestrictCLM_coeFn ℂ A (D.interFst u)).symm)
  rw [← map_ofInter R₀ R₁ hRcompat hθ hv]
  exact norm_map_le_of_norm_le R₀ R₁ hRcompat
    (fun f => norm_Lp_toLp_restrict_le A f)
    (fun g => norm_Lp_toLp_restrict_le A g.val) _

/-- Extension by zero contracts the complex interpolation norm whenever it preserves the
upper endpoint submodule. Only one direction of the endpoint agreement property is needed for
each couple. -/
theorem norm_ofInter_extendByZero_le
    (hD : ∀ f g, (∀ᵐ s ∂μ, C.embed₀ (f s) = C.embed₁ (g.val s)) →
      D.embed₀ f = D.embed₁ g)
    (hD' : ∀ f g, D'.embed₀ f = D'.embed₁ g →
      ∀ᵐ s ∂μ.restrict A, C.embed₀ (f s) = C.embed₁ (g.val s))
    (hA : NullMeasurableSet A μ)
    (hE : ∀ g : Q, extendByZeroRestrict ℂ μ hA g.val ∈ P)
    {θ : ℝ} (u : D.inter) (v : D'.inter)
    (huv : (D.interFst u : S → X₀) =ᵐ[μ] A.indicator (D'.interFst v)) :
    ‖ofInter θ u‖ ≤ ‖ofInter θ v‖ := by
  by_cases hθ : θ ∈ Icc 0 1
  swap
  · simp [eq_zero_of_notMem hθ (ofInter θ u)]
  let E₀ :=
    (extendByZeroRestrict (F := X₀) (p := p₀) ℂ μ hA).toContinuousLinearMap
  let e₁ := extendByZeroRestrict (F := X₁) (p := p₁) ℂ μ hA
  let E₁ := (e₁.toContinuousLinearMap.comp Q.subtypeL).codRestrict P hE
  have hEcompat (w : D'.inter) :
      D.fstToSum (E₀ (D'.interFst w)) = D.sndToSum (E₁ (D'.interSnd w)) := by
    apply D.sumSpaceEmbed_injective
    simp only [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum]
    apply hD
    filter_upwards [coeFn_extendByZeroRestrict ℂ hA (D'.interFst w),
      coeFn_extendByZeroRestrict ℂ hA (D'.interSnd w).val,
      (ae_restrict_iff'₀ hA).1 (hD' _ _ (D'.embed₀_interFst w))] with s h₀ h₁ hs
    refine (congrArg C.embed₀ h₀).trans (Eq.trans ?_ (congrArg C.embed₁ h₁.symm))
    by_cases h : s ∈ A
    · simpa only [indicator_of_mem h] using hs h
    · simp [indicator_of_notMem h]
  have hu : D.interFst u = E₀ (D'.interFst v) :=
    Lp.ext (huv.trans (coeFn_extendByZeroRestrict ℂ hA (D'.interFst v)).symm)
  rw [← map_ofInter E₀ E₁ hEcompat hθ hu]
  exact norm_map_le_of_norm_le E₀ E₁ hEcompat
    (fun f => (extendByZeroRestrict ℂ μ hA).norm_map f |>.le)
    (fun g => (extendByZeroRestrict ℂ μ hA).norm_map g.val |>.le) _

/-- A supported intersection element has the same complex interpolation norm on the restricted
measure, provided restriction and extension by zero preserve the upper endpoint submodules. -/
theorem norm_ofInter_eq_of_restrict
    (hD : ∀ f g, D.embed₀ f = D.embed₁ g ↔
      ∀ᵐ s ∂μ, C.embed₀ (f s) = C.embed₁ (g.val s))
    (hD' : ∀ f g, D'.embed₀ f = D'.embed₁ g ↔
      ∀ᵐ s ∂μ.restrict A, C.embed₀ (f s) = C.embed₁ (g.val s))
    (hA : NullMeasurableSet A μ)
    (hR : ∀ g : P, LpToLpRestrictCLM S X₁ ℂ μ p₁ A g.val ∈ Q)
    (hE : ∀ g : Q, extendByZeroRestrict ℂ μ hA g.val ∈ P)
    {θ : ℝ} (u : D.inter) (v : D'.inter)
    (hsupp : ∀ᵐ s ∂μ, s ∉ A → D.interFst u s = 0)
    (huv : (D'.interFst v : S → X₀) =ᵐ[μ.restrict A] D.interFst u) :
    ‖ofInter θ u‖ = ‖ofInter θ v‖ := by
  apply le_antisymm
  · apply norm_ofInter_extendByZero_le (fun f g => (hD f g).2) (fun f g => (hD' f g).1)
      hA hE u v
    refine Filter.EventuallyEq.trans ?_ ((ae_eq_restrict_iff_indicator_ae_eq₀ hA).1 huv).symm
    filter_upwards [hsupp] with s hs
    by_cases h : s ∈ A
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hs h]
  · exact norm_ofInter_restrict_le (fun f g => (hD f g).1) (fun f g => (hD' f g).2)
      hR u v huv

end Submodule

section Linfty

variable
  {D : CompatibleCouple ℂ (Lp X₀ p₀ μ) (linftySigma ℂ X₁ μ) W}
  {D' : CompatibleCouple ℂ (Lp X₀ p₀ (μ.restrict A)) (linftySigma ℂ X₁ (μ.restrict A)) W'}

/-- Restriction to a null-measurable support preserves the complex interpolation norm with the
support-restricted infinity endpoint. No finiteness of the measure or completeness of the fibres
is required. The hypotheses on the ambient embeddings are exactly their a.e. agreement property. -/
theorem norm_ofInter_eq_of_restrict_linftySigma
    (hD : ∀ f g, D.embed₀ f = D.embed₁ g ↔
      ∀ᵐ s ∂μ, C.embed₀ (f s) = C.embed₁ (g.val s))
    (hD' : ∀ f g, D'.embed₀ f = D'.embed₁ g ↔
      ∀ᵐ s ∂μ.restrict A, C.embed₀ (f s) = C.embed₁ (g.val s))
    (hA : NullMeasurableSet A μ) {θ : ℝ} (u : D.inter) (v : D'.inter)
    (hsupp : ∀ᵐ s ∂μ, s ∉ A → D.interFst u s = 0)
    (huv : (D'.interFst v : S → X₀) =ᵐ[μ.restrict A] D.interFst u) :
    ‖ofInter θ u‖ = ‖ofInter θ v‖ := by
  apply norm_ofInter_eq_of_restrict hD hD' hA
    (fun g => LpToLpRestrictCLM_mem_linftySigma g.property A) _ u v hsupp huv
  intro g
  rw [extendByZeroRestrict_apply, castLpₗᵢ_mem_linftySigma_iff,
    extendByZeroLpₗᵢ_mem_linftySigma_iff]
  exact g.property

end Linfty

end TauCeti.CompatibleCouple.ComplexMethodSpace
