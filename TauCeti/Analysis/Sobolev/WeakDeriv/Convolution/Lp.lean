/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Basic
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Sobolev.WeakDeriv.Convolution.Basic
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

For a `C¹` compactly supported kernel `φ` the derivative can instead fall on the kernel, for
every `1 ≤ p ≤ ∞` and without assuming that `f` is weakly differentiable: convolution with `φ` on
`Lᵖ` (`Lp.addConvolutionL`) maps `f` to a function with the weak derivative `(∂ᵥφ) ⋆ f` along `v`
(`TauCeti.hasWeakLineDerivOn_addConvolutionL`). For a smooth kernel `φ` the convolutions with `φ`
and with `∂ᵥφ` commute (`TauCeti.commute_addConvolutionL_fderiv`), so the weak derivatives along
`v₁, …, vₙ` of the `n`-th power of convolution with `φ` are the products of the convolutions with
the `∂_{vᵢ}φ`
(`TauCeti.hasWeakIteratedLineDerivOn_addConvolutionL_pow`).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap WeakDerivStep
open scoped Convolution ENNReal

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {μ : Measure E} [μ.IsAddHaarMeasure] [μ.IsNegInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)]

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
      precompR_lsmul] at hv
    exact hv.trans (convolutionLp_ae_eq_convolution_coeFn hp hk D).symm

section SmoothKernel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [μ.IsNegInvariant] in
/-- **The weak derivative of a mollification on `Lᵖ`.** For a `C¹` compactly supported kernel `φ`
and `u ∈ Lᵖ`, `1 ≤ p ≤ ∞`, the convolution `φ ⋆ u` has the weak derivative `(∂ᵥφ) ⋆ u` along `v`
on the whole space. -/
theorem hasWeakLineDerivOn_addConvolutionL {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (v : E) (hk : Integrable φ μ)
    (hk' : Integrable (fun x ↦ fderiv ℝ φ x v) μ) (u : Lp F p μ) :
    HasWeakLineDerivOn μ ⊤ (Lp.addConvolutionL μ p (hk.toL1 _) u)
      (Lp.addConvolutionL μ p (hk'.toL1 _) u) v := by
  have hu : LocallyIntegrable u μ := (Lp.memLp u).locallyIntegrable Fact.out
  have hc : ContDiff ℝ 1 (φ ⋆[lsmul ℝ ℝ, μ] (u : E → F)) :=
    hφc.contDiff_convolution_left _ hφ hu
  have h := (hc.contDiffOn (s := (⊤ : Opens E))).hasWeakFDerivOn_fderiv (μ := μ)
    |>.hasWeakLineDerivOn v
  refine (h.congr_ae ?_).congr_ae_deriv ?_
  · exact ae_restrict_of_ae (Lp.coeFn_addConvolutionL_toL1 hk u).symm
  · refine ae_restrict_of_ae ?_
    filter_upwards [Lp.coeFn_addConvolutionL_toL1 hk' u] with x hx
    rw [hx, hφc.fderiv_convolution_left_apply _ hφ hu]

omit [μ.IsNegInvariant] in
/-- For a smooth compactly supported kernel `φ`, convolution with `∂ᵥφ` on `Lᵖ` commutes with
convolution with `φ`. -/
theorem commute_addConvolutionL_fderiv {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (v : E) (hk : Integrable φ μ)
    (hk' : Integrable (fun x ↦ fderiv ℝ φ x v) μ) :
    Commute (Lp.addConvolutionL (X := F) μ p (hk'.toL1 _))
      (Lp.addConvolutionL μ p (hk.toL1 _)) := by
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  have hloc (w : Lp F p μ) : LocallyIntegrable w μ := (Lp.memLp w).locallyIntegrable Fact.out
  have h := (hasWeakLineDerivOn_top_iff_convolution (hloc _) (hloc _)).1
    (hasWeakLineDerivOn_addConvolutionL (hφ.of_le (by simp)) hφc v hk hk' u) φ hφ hφc
  exact (Lp.coeFn_addConvolutionL_toL1 hk' _).trans
    ((Filter.EventuallyEq.of_eq h).trans (Lp.coeFn_addConvolutionL_toL1 hk _).symm)

omit [μ.IsNegInvariant] in
/-- The weak derivatives of `T ^ n u`, for `T` convolution with a smooth compactly supported kernel
`φ` on `Lᵖ`, distribute over the factors `T`: along `v₁, …, vₙ` the weak derivative is the product
of the convolutions with the `∂_{vᵢ} φ`. -/
theorem hasWeakIteratedLineDerivOn_addConvolutionL_pow {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (hk : Integrable φ μ)
    (hk' : ∀ v, Integrable (fun x ↦ fderiv ℝ φ x v) μ) {n : ℕ} (v : Fin n → E) (u : Lp F p μ) :
    HasWeakIteratedLineDerivOn μ ⊤ ((Lp.addConvolutionL μ p (hk.toL1 _) ^ n) u)
      (((List.ofFn v).reverse.map fun w ↦
        Lp.addConvolutionL μ p ((hk' w).toL1 _)).prod u) v := by
  induction n generalizing u with
  | zero =>
    simpa using hasWeakIteratedLineDerivOn_self
      (((Lp.memLp u).locallyIntegrable Fact.out).locallyIntegrableOn _) v
  | succ n ih =>
    have hcomm := ((commute_addConvolutionL_fderiv (F := F) (p := p) hφ hφc (v 0) hk
      (hk' (v 0))).pow_right n).eq
    have h1 := hasWeakLineDerivOn_addConvolutionL (hφ.of_le (by simp)) hφc (v 0) hk
      (hk' (v 0)) ((Lp.addConvolutionL μ p (hk.toL1 _) ^ n) u)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hcomm, ← pow_succ'] at h1
    have h := HasWeakIteratedLineDerivOn.cons h1 (ih (Fin.tail v)
      (Lp.addConvolutionL μ p ((hk' (v 0)).toL1 _) u))
    rw [Fin.cons_self_tail] at h
    simpa [List.ofFn_succ, Fin.tail_def] using h

end SmoothKernel

end TauCeti
