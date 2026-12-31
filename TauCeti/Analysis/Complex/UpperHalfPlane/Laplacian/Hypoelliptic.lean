/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.TestFunction
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Energy
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure
import TauCeti.Analysis.Distribution.WaveFrontSet.DivergenceForm
import TauCeti.MeasureTheory.Function.LocalRepresentative

/-!
# Hypoellipticity of the hyperbolic Laplacian on the upper half-plane

Let `Δ = -y² (∂ₓ² + ∂ᵧ²)` be the hyperbolic Laplacian on `ℍ`, `V` a smooth real function and `f` a
smooth complex function on `ℍ`. If a locally integrable function `u` solves `Δ u + V u = f` in the
sense of distributions, that is, `∫ u · conj (Δ φ + V φ) dμ = ∫ f · conj φ dμ` for every test
function `φ` on `ℍ`, then `u` agrees almost everywhere with a smooth function, which solves the
equation pointwise. In particular, for constant `V` and `f = 0`, a locally integrable eigenfunction
of `Δ` in the sense of distributions is smooth.

In the coordinates of `ℂ` the equation is `-(∂ₓ² + ∂ᵧ²) u + y⁻² V u = y⁻² f`, an elliptic equation
in divergence form with coefficients smooth on the open upper half-plane, to which
`MeasureTheory.LocallyIntegrableOn.exists_contDiffOn_ae_eq_of_divergenceForm` applies near each
point.

## Main results

* `TauCeti.UpperHalfPlane.hyperbolicLaplacian_add_mul_eq_of_forall_integral`: a weak solution of
  class `C²` of `Δ u + V u = f`, with `V` and `f` continuous, is a classical solution.
* `MeasureTheory.LocallyIntegrable.exists_isSmooth_ae_eq_of_hyperbolicLaplacian`:
  a locally integrable weak solution with `V` and `f` smooth is smooth.
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace Topology
open UpperHalfPlane hiding I
open scoped ComplexConjugate ContDiff Distributions InnerProductSpace Laplacian

namespace TauCeti.UpperHalfPlane

/-- **Weak solutions of class `C²` are classical solutions.** Let `g` be of class `C²` and `V`, `f`
continuous on `ℍ`. If `∫ g · conj (Δ φ + V φ) dμ = ∫ f · conj φ dμ` for every test function `φ`,
then `Δ g + V g = f` at every point. -/
theorem hyperbolicLaplacian_add_mul_eq_of_forall_integral {V : ℍ → ℝ} (hV : Continuous V)
    {g f : ℍ → ℂ} (hg : ContDiffOn ℝ 2 (g ∘ ofComplex) upperHalfPlaneSet) (hf : Continuous f)
    (h : ∀ φ : 𝓓(upperHalfPlaneOpens, ℂ),
      ∫ z, g z * conj (hyperbolicLaplacianTestFunction φ z + V z * φ z) =
        ∫ z, f z * conj (φ z)) (z : ℍ) :
    hyperbolicLaplacian g z + V z * g z = f z := by
  have hgc := continuous_of_contDiffOn_comp_ofComplex hg
  have hΔg := continuous_hyperbolicLaplacian hg
  have hVg : Continuous fun z ↦ (V z : ℂ) * g z := (continuous_ofReal.comp hV).mul hgc
  have hv : Continuous fun z ↦ hyperbolicLaplacian g z + V z * g z - f z :=
    (hΔg.add hVg).sub hf
  suffices H : ∀ᵐ z : ℍ, hyperbolicLaplacian g z + V z * g z - f z = 0 from
    sub_eq_zero.1 (congrFun ((hv.ae_eq_iff_eq volume continuous_const).1 H) z)
  refine ae_eq_zero_of_forall_integral_mul_conj_testFunction_eq_zero hv.locallyIntegrable fun φ ↦ ?_
  have hφ := integrable_mul_conj hf (restrictTestFunction φ)
  have hφΔ := integrable_mul_conj hΔg (restrictTestFunction φ)
  have hφV := integrable_mul_conj hVg (restrictTestFunction φ)
  have hgΔ := integrable_mul_conj hgc (hyperbolicLaplacianTestFunction φ)
  have hsymm := integral_hyperbolicLaplacian_mul_conj_eq_integral_mul_conj_hyperbolicLaplacian
    (fun z _ ↦ hg.contDiffAt_coe_upperHalfPlane z)
    (contDiffOn_two_restrictTestFunction_comp_ofComplex φ)
    (restrictTestFunction φ).hasCompactSupport
  simp only [restrictTestFunction_apply, ← hyperbolicLaplacianTestFunction_apply] at *
  calc ∫ z, (hyperbolicLaplacian g z + V z * g z - f z) * conj (φ z)
      = (∫ z, hyperbolicLaplacian g z * conj (φ z)) + (∫ z, V z * g z * conj (φ z)) -
          ∫ z, f z * conj (φ z) := by
        rw [← integral_add hφΔ hφV, ← integral_sub (hφΔ.fun_add hφV) hφ]
        simp only [add_mul, sub_mul]
    _ = 0 := by
        rw [hsymm, ← integral_add hgΔ hφV, ← h φ, sub_eq_zero]
        congr 1 with z
        simp only [map_add, map_mul, conj_ofReal]
        ring

/-- The operator with coefficients `δᵢⱼ` in the coordinates `x`, `y` is elliptic. -/
private theorem sum_ite_mul_inner_ne_zero {ξ : ℂ} (hξ : ξ ≠ 0) :
    ∑ i, ∑ j, (if i = j then 1 else 0) *
      (⟪orthonormalBasisOneI i, ξ⟫_ℝ * ⟪orthonormalBasisOneI j, ξ⟫_ℝ) ≠ 0 := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← sq]
  rw [orthonormalBasisOneI.sum_sq_inner_right ξ]
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)

/-- **The equation `Δ u + V u = f` in the coordinates of `ℂ`.** A weak solution on `ℍ`, read on an
open set `Ω` of the upper half-plane, is a weak solution of
`-(∂ₓ² + ∂ᵧ²) u + y⁻² V u = y⁻² f`. -/
private theorem integral_divergenceFormCLM_smul_comp_ofComplex {V : ℍ → ℝ} {u f : ℍ → ℂ}
    (h : ∀ φ : 𝓓(upperHalfPlaneOpens, ℂ),
      ∫ z, u z * conj (hyperbolicLaplacianTestFunction φ z + V z * φ z) =
        ∫ z, f z * conj (φ z))
    {Ω : Opens ℂ} (hΩ : (Ω : Set ℂ) ⊆ upperHalfPlaneSet) {W : ℂ → ℝ} (hW : ContDiff ℝ ∞ W)
    (hWΩ : ∀ w ∈ Ω, W w = (w.im ^ 2)⁻¹ * V (ofComplex w)) (φ : 𝓓(Ω, ℝ)) :
    ∫ w, TestFunction.divergenceFormCLM Ω orthonormalBasisOneI
        (fun i j _ ↦ if i = j then 1 else 0) W φ w • (u ∘ ofComplex) w =
      ∫ w, φ w • ((w.im ^ 2)⁻¹ • (f ∘ ofComplex) w) := by
  have hzero (ψ : 𝓓(Ω, ℝ)) (w : ℂ) (hw : w ∉ (Ω : Set ℂ)) : ψ w = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hw (ψ.tsupport_subset hmem)
  -- The complex test function on `ℍ` given by `φ`.
  let Φ : 𝓓(upperHalfPlaneOpens, ℂ) := ⟨fun w ↦ (φ w : ℂ), ofRealCLM.contDiff.comp φ.contDiff,
    φ.hasCompactSupport.comp_left ofReal_zero,
    ((tsupport_comp_subset ofReal_zero φ).trans φ.tsupport_subset).trans
      (hΩ.trans coe_upperHalfPlaneOpens.superset)⟩
  have hΦ (w : ℂ) : Φ w = φ w := congrFun TestFunction.coe_mk w
  have hΔ (w : ℂ) : Δ ⇑Φ w = (Δ ⇑φ w : ℂ) := by
    have h2 : ContDiffAt ℝ 2 φ w := φ.contDiff.contDiffAt.of_le (by simp)
    rw [show (Φ : ℂ → ℂ) = ofRealCLM ∘ φ from funext hΦ, h2.laplacian_CLM_comp_left]
    simp
  have hU : MeasurableSet upperHalfPlaneSet := isOpen_upperHalfPlaneSet.measurableSet
  calc _ = ∫ w in upperHalfPlaneSet, TestFunction.divergenceFormCLM Ω orthonormalBasisOneI
          (fun i j _ ↦ if i = j then 1 else 0) W φ w • (u ∘ ofComplex) w :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
          rw [hzero _ w fun h ↦ hw (hΩ h), zero_smul]).symm
    _ = ∫ z, u z * conj (hyperbolicLaplacianTestFunction Φ z + V z * Φ z) := by
        rw [integral_eq_setIntegral_inv_im_sq_smul]
        refine setIntegral_congr_fun hU fun w hw ↦ ?_
        have hw0 : w.im ≠ 0 := ne_of_gt hw
        have hWw : W w * φ w = (w.im ^ 2)⁻¹ * V (ofComplex w) * φ w := by
          by_cases hwΩ : w ∈ Ω
          · rw [hWΩ w hwΩ]
          · rw [hzero φ w hwΩ, mul_zero, mul_zero]
        simp only [TestFunction.divergenceFormCLM_orthonormalBasis_apply _ hW, hWw,
          hyperbolicLaplacianTestFunction_eq_laplacian, Function.comp_apply]
        simp only [ofComplex_apply_of_im_pos hw, mk_im, hΦ, hΔ, map_add, map_mul, map_neg, map_pow,
          conj_ofReal, real_smul]
        push_cast
        have : (w.im : ℂ) ≠ 0 := ofReal_ne_zero.2 hw0
        field_simp
    _ = ∫ z, f z * conj (Φ z) := h Φ
    _ = ∫ w in upperHalfPlaneSet, φ w • ((w.im ^ 2)⁻¹ • (f ∘ ofComplex) w) := by
        rw [integral_eq_setIntegral_inv_im_sq_smul]
        refine setIntegral_congr_fun hU fun w hw ↦ ?_
        simp only [ofComplex_apply_of_im_pos hw, hΦ, conj_ofReal, real_smul, Function.comp_apply]
        ring
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
        rw [hzero _ w fun h ↦ hw (hΩ h), zero_smul]

/-- **The hyperbolic Laplacian with a smooth potential is hypoelliptic.** Let `V` and `f` be smooth
on `ℍ` and let `u` be locally integrable with
`∫ u · conj (Δ φ + V φ) dμ = ∫ f · conj φ dμ` for every test function `φ` on `ℍ`. Then `u` agrees
almost everywhere with a smooth function `g`, and `Δ g + V g = f` at every point. -/
theorem _root_.MeasureTheory.LocallyIntegrable.exists_isSmooth_ae_eq_of_hyperbolicLaplacian
    {V : ℍ → ℝ} (hV : ContDiffOn ℝ ∞ (V ∘ ofComplex) upperHalfPlaneSet) {u f : ℍ → ℂ}
    (hu : LocallyIntegrable u) (hf : IsSmoothOnUpperHalfPlane f)
    (h : ∀ φ : 𝓓(upperHalfPlaneOpens, ℂ),
      ∫ z, u z * conj (hyperbolicLaplacianTestFunction φ z + V z * φ z) =
        ∫ z, f z * conj (φ z)) :
    ∃ g : ℍ → ℂ, IsSmoothOnUpperHalfPlane g ∧ u =ᵐ[volume] g ∧
      ∀ z, hyperbolicLaplacian g z + V z * g z = f z := by
  have hinv : ContDiffOn ℝ ∞ (fun w : ℂ ↦ (w.im ^ 2)⁻¹) upperHalfPlaneSet :=
    (imCLM.contDiff.pow 2).contDiffOn.inv fun w hw ↦ pow_ne_zero 2 (ne_of_gt hw)
  have hu' := locallyIntegrable_iff_locallyIntegrableOn_comp_ofComplex.1 hu
  obtain ⟨G, hG, huG⟩ : ∃ G : ℂ → ℂ, ContDiffOn ℝ ∞ G upperHalfPlaneSet ∧
      u ∘ ofComplex =ᵐ[volume.restrict upperHalfPlaneSet] G := by
    refine exists_contDiffOn_ae_eq_of_locally fun w hw ↦ ?_
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (isOpen_upperHalfPlaneSet.mem_nhds hw)
    -- Replace the potential `y⁻² V` by a smooth function on `ℂ` that agrees with it near `w`.
    obtain ⟨W, hW, -, -, -, hWr⟩ := (hinv.mul hV).exists_contDiff_eventuallyEq_on_isCompact
      (isCompact_closedBall w r) isOpen_upperHalfPlaneSet hrU
    let Ω : Opens ℂ := ⟨Metric.ball w r, Metric.isOpen_ball⟩
    have hΩ : (Ω : Set ℂ) ⊆ upperHalfPlaneSet := Metric.ball_subset_closedBall.trans hrU
    obtain ⟨g, hg, hug⟩ := (hu'.mono_set hΩ).exists_contDiffOn_ae_eq_of_divergenceForm
      orthonormalBasisOneI (fun _ _ ↦ contDiff_const) hW (fun _ _ _ ↦ sum_ite_mul_inner_ne_zero)
      ((hinv.smul ((isSmoothOnUpperHalfPlane_iff f).1 hf)).mono hΩ)
      (integral_divergenceFormCLM_smul_comp_ofComplex h hΩ hW fun x hx ↦
        (hWr x (Metric.ball_subset_closedBall hx)).self_of_nhds)
    exact ⟨Metric.ball w r, Metric.ball_mem_nhds w hr, g, hg, hug⟩
  have hsmooth : IsSmoothOnUpperHalfPlane fun z ↦ G z :=
    (isSmoothOnUpperHalfPlane_iff _).2 <| hG.congr fun w hw ↦ by
      simp [ofComplex_apply_of_im_pos (show 0 < w.im from hw)]
  have hae : u =ᵐ[volume] fun z ↦ G z := by
    rw [Filter.EventuallyEq, ae_restrict_iff' isOpen_upperHalfPlaneSet.measurableSet] at huG
    have hG' : ∀ᵐ z : ℍ, (z : ℂ) ∈ upperHalfPlaneSet → (u ∘ ofComplex) z = G z :=
      mem_ae_iff.2 (volume_preimage_coe_null (mem_ae_iff.1 huG))
    filter_upwards [hG'] with z hz
    simpa using hz z.im_pos
  refine ⟨_, hsmooth, hae, hyperbolicLaplacian_add_mul_eq_of_forall_integral ?_
    (((isSmoothOnUpperHalfPlane_iff _).1 hsmooth).of_le (by simp)) hf.continuous fun φ ↦ ?_⟩
  · simpa [Function.comp_def] using
      hV.continuousOn.comp_continuous continuous_coe fun z ↦ z.im_pos
  · rw [← h φ]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz]

end TauCeti.UpperHalfPlane
