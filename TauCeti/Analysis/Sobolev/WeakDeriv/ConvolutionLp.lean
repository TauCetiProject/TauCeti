/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.Analysis.Sobolev.GraphStep.Convolution
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Weak derivatives of convolutions on `Lᵖ`

Let `E` be a finite-dimensional real normed space with an additive Haar measure that is invariant
under negation, let `G` be a real Banach space and `1 ≤ p < ∞`. If `f ∈ Lᵖ(E; G)` has the weak
derivative `D ∈ Lᵖ` on the whole space, then for every integrable real kernel `k` the convolution
`k ⋆ f` on `Lᵖ` (`TauCeti.convolutionLp`) has the weak derivative `k ⋆ D`
(`TauCeti.HasWeakFDerivOn.convolutionLp`).

The kernel need not be smooth or compactly supported. The statement is the bundled convolution
`W^{1,p} → W^{1,p}` of `TauCeti.Analysis.Sobolev.GraphStep.Convolution`, read through the classes
in `Lᵖ`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap WeakDerivStep
open scoped Convolution ENNReal

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {μ : Measure E} [μ.IsAddHaarMeasure] [μ.IsNegInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace G] [μ.IsAddHaarMeasure]
  [μ.IsNegInvariant] in
/-- Convolution along the scalar multiplication on `E →L[ℝ] G` is convolution along the scalar
multiplication of `G` after each argument: the two integrands agree. -/
private theorem convolution_precompR_lsmul (k : E → ℝ) (g : E → E →L[ℝ] G) :
    k ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G).precompR E, μ] g = k ⋆[lsmul ℝ ℝ, μ] g := by
  funext x
  rw [convolution_def, convolution_def]
  rfl

/-- **The weak derivative of a convolution.** If `f ∈ Lᵖ(E; G)`, `1 ≤ p < ∞`, has the weak
derivative `D ∈ Lᵖ` on the whole space and `k` is an integrable real kernel, then the convolution
`k ⋆ f` has the weak derivative `k ⋆ D`. -/
theorem HasWeakFDerivOn.convolutionLp (hp : p ≠ ∞) {k : E → ℝ} (hk : Integrable k μ)
    {f : Lp G p μ} {D : Lp (E →L[ℝ] G) p μ} (h : HasWeakFDerivOn μ ⊤ f D) :
    HasWeakFDerivOn μ ⊤ (convolutionLp hp k μ f) (convolutionLp hp k μ D) := by
  -- Transport `f` and `D` from `μ` to `μ.restrict ⊤`, where the graph space lives.
  set c := castLpₗᵢ (𝕜 := ℝ) (E := G) (p := p) (Measure.restrict_coe_opens_top μ)
  set c' := castLpₗᵢ (𝕜 := ℝ) (E := E →L[ℝ] G) (p := p) (Measure.restrict_coe_opens_top μ)
  have hx : ⇑(c.symm f) = ⇑f := funext fun _ ↦ by simp only [c, castLpₗᵢ_symm, coeFn_castLpₗᵢ]
  have hD : ⇑(c'.symm D) = ⇑D := funext fun _ ↦ by simp only [c', castLpₗᵢ_symm, coeFn_castLpₗᵢ]
  have hxD : HasWeakFDerivOn μ ⊤
      (ContinuousLinearMap.id ℝ (Lp G p (μ.restrict (⊤ : Opens E))) (c.symm f)) (c'.symm D) := by
    rw [ContinuousLinearMap.id_apply, hx, hD]
    exact h
  set u := WeakDerivStep.mk (ContinuousLinearMap.id ℝ _) (c.symm f) (c'.symm D) hxD
  have hr : (1 : ℝ≥0∞)⁻¹ + p⁻¹ = 1 + p⁻¹ := by rw [inv_one]
  set v := (lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G).convolutionW1pL (μ := μ) hp hr (hk.toL1 k) u
  have h₁ := hasWeakFDerivOn_base_prev _ v
  rw [ContinuousLinearMap.id_apply] at h₁
  refine (h₁.congr_ae (ae_restrict_of_ae ?_)).congr_ae_deriv (ae_restrict_of_ae ?_)
  · have hv := ContinuousLinearMap.coeFn_prev_convolutionW1pL (μ := μ) (lsmul ℝ ℝ) hp hr
      (hk.toL1 k) u
    rw [prev_mk, hx, convolution_congr _ hk.coeFn_toL1 .rfl] at hv
    exact hv.trans (convolutionLp_ae_eq_convolution_coeFn hp hk f).symm
  · have hv := ContinuousLinearMap.coeFn_weakFDeriv_convolutionW1pL (μ := μ) (lsmul ℝ ℝ) hp hr
      (hk.toL1 k) u
    rw [weakFDeriv_mk, hD, convolution_congr _ hk.coeFn_toL1 .rfl,
      convolution_precompR_lsmul] at hv
    exact hv.trans (convolutionLp_ae_eq_convolution_coeFn hp hk D).symm

end TauCeti
