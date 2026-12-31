/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Smoothness
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
public import TauCeti.Analysis.Distribution.TestFunction.Integral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Energy
import TauCeti.Analysis.Distribution.TestFunction.Inner

/-!
# The hyperbolic Laplacian of test functions on the upper half-plane

A test function `φ ∈ 𝓓(ℍ, ℂ)`, a smooth function on `ℂ` with compact support in the upper
half-plane, restricts to a compactly supported continuous function on `ℍ`, and so does its
hyperbolic Laplacian `Δ φ = -y² (∂ₓ² + ∂ᵧ²) φ`. This file packages both as linear maps
`𝓓(ℍ, ℂ) → C_c(ℍ, ℂ)`.

## Main declarations

* `TauCeti.UpperHalfPlane.restrictTestFunction`: a test function on `ℍ` as a compactly supported
  continuous function on `ℍ`.
* `TauCeti.UpperHalfPlane.exists_restrictTestFunction_eq`: every smooth function on `ℍ` with
  compact support arises in this way.
* `TauCeti.UpperHalfPlane.hyperbolicLaplacianTestFunction`: the hyperbolic Laplacian of a test
  function, as a compactly supported continuous function on `ℍ`.
* `TauCeti.UpperHalfPlane.integral_hyperbolicLaplacian_mul_conj_testFunction`: the symmetry
  `∫ Δ g · conj φ = ∫ g · conj (Δ φ)` for `g` of class `C²` and a test function `φ`.
* `TauCeti.UpperHalfPlane.ae_eq_zero_of_forall_integral_mul_conj_testFunction_eq_zero`: a locally
  integrable function `v` on `ℍ` with `∫ v * conj φ = 0` for every test function `φ` vanishes
  almost everywhere.
* `TauCeti.UpperHalfPlane.exists_testFunction_hyperbolicLaplacian_eq`: near every point `z₀` there
  is a test function with `Δ φ (z₀) = -2 (im z₀)²`.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, second edition, Graduate Studies in
  Mathematics 53, American Mathematical Society, 2002, §1.2.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open UpperHalfPlane hiding I
open scoped ComplexConjugate Distributions CompactlySupported Laplacian

namespace TauCeti.UpperHalfPlane

variable {n : ℕ∞}

/-- **A test function on `ℍ` as a compactly supported continuous function on `ℍ`**: the
restriction `z ↦ φ z` of a test function `φ ∈ 𝓓^{n}(ℍ, ℂ)`, whose support is a compact subset
of the upper half-plane. It is `TestFunction.toCompactlySupportedContinuousMap` read on `ℍ`
through `TauCeti.homeomorphUpperHalfPlaneOpens`. -/
def restrictTestFunction : 𝓓^{n}(upperHalfPlaneOpens, ℂ) →ₗ[ℂ] C_c(ℍ, ℂ) where
  toFun φ := φ.toCompactlySupportedContinuousMap.comp homeomorphUpperHalfPlaneOpens.toCocompactMap
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- `TauCeti.UpperHalfPlane.restrictTestFunction` is the restriction to
`TauCeti.upperHalfPlaneOpens` given by `TestFunction.toCompactlySupportedContinuousMap`, transported
to `ℍ` along `TauCeti.homeomorphUpperHalfPlaneOpens`. -/
theorem restrictTestFunction_eq_comp (φ : 𝓓^{n}(upperHalfPlaneOpens, ℂ)) :
    restrictTestFunction φ =
      φ.toCompactlySupportedContinuousMap.comp homeomorphUpperHalfPlaneOpens.toCocompactMap :=
  (rfl)

@[simp]
theorem restrictTestFunction_apply (φ : 𝓓^{n}(upperHalfPlaneOpens, ℂ)) (z : ℍ) :
    restrictTestFunction φ z = φ z := by
  simp [restrictTestFunction_eq_comp]

/-- The restriction of a test function of class `Cⁿ` on `ℍ` is of class `Cⁿ` on `ℍ`: read through
`ofComplex`, it is the test function itself on the upper half-plane. -/
theorem contDiffOn_restrictTestFunction_comp_ofComplex (φ : 𝓓^{n}(upperHalfPlaneOpens, ℂ)) :
    ContDiffOn ℝ n (restrictTestFunction φ ∘ ofComplex) upperHalfPlaneSet :=
  φ.contDiff.contDiffOn.congr fun w hw ↦ by
    simp [ofComplex_apply_of_im_pos (show 0 < w.im from hw)]

/-- The restriction of a smooth test function on `ℍ` is of class `C²` on `ℍ`. -/
theorem contDiffOn_two_restrictTestFunction_comp_ofComplex
    (φ : 𝓓(upperHalfPlaneOpens, ℂ)) :
    ContDiffOn ℝ 2 (restrictTestFunction φ ∘ ofComplex) upperHalfPlaneSet :=
  (contDiffOn_restrictTestFunction_comp_ofComplex φ).of_le (by simp)

/-- **Every smooth function on `ℍ` with compact support is the restriction of a test function**:
extend it by zero to `ℂ`. -/
theorem exists_restrictTestFunction_eq {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f)
    (hfc : HasCompactSupport f) :
    ∃ φ : 𝓓(upperHalfPlaneOpens, ℂ), ⇑(restrictTestFunction φ) = f := by
  obtain ⟨G, hG, hGc, hGK, hGf⟩ := exists_contDiff_hasCompactSupport_eventuallyEq_comp_ofComplex
    ((isSmoothOnUpperHalfPlane_iff f).mp hf) hfc
  have hGU : tsupport G ⊆ upperHalfPlaneOpens := by
    rw [coe_upperHalfPlaneOpens]
    rintro _ hw
    obtain ⟨z, -, rfl⟩ := hGK hw
    exact z.im_pos
  refine ⟨⟨G, hG, hGc, hGU⟩, funext fun z ↦ ?_⟩
  rw [restrictTestFunction_apply, TestFunction.coe_mk, (hGf z z.im_pos).self_of_nhds,
    Function.comp_apply, ofComplex_apply]

/-- **The hyperbolic Laplacian of a test function on `ℍ`**, as a compactly supported continuous
function on `ℍ`: `Δ φ = -y² (∂ₓ² + ∂ᵧ²) φ` for a smooth `φ` with compact support in `ℍ`. -/
def hyperbolicLaplacianTestFunction : 𝓓(upperHalfPlaneOpens, ℂ) →ₗ[ℂ] C_c(ℍ, ℂ) where
  toFun φ :=
    ⟨⟨hyperbolicLaplacian (restrictTestFunction φ),
      continuous_hyperbolicLaplacian (contDiffOn_two_restrictTestFunction_comp_ofComplex φ)⟩,
      (restrictTestFunction φ).hasCompactSupport.hyperbolicLaplacian⟩
  map_add' φ ψ := by
    ext z
    rw [CompactlySupportedContinuousMap.add_apply]
    simp only [CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, map_add,
      CompactlySupportedContinuousMap.coe_add]
    exact hyperbolicLaplacian_add
      ((contDiffOn_two_restrictTestFunction_comp_ofComplex φ).contDiffAt_coe_upperHalfPlane z)
      ((contDiffOn_two_restrictTestFunction_comp_ofComplex ψ).contDiffAt_coe_upperHalfPlane z)
  map_smul' c φ := by
    ext z
    rw [CompactlySupportedContinuousMap.smul_apply]
    simp only [CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, map_smul,
      CompactlySupportedContinuousMap.coe_smul, RingHom.id_apply, smul_eq_mul]
    exact hyperbolicLaplacian_const_smul c
      ((contDiffOn_two_restrictTestFunction_comp_ofComplex φ).contDiffAt_coe_upperHalfPlane z)

@[simp]
theorem hyperbolicLaplacianTestFunction_apply (φ : 𝓓(upperHalfPlaneOpens, ℂ)) (z : ℍ) :
    hyperbolicLaplacianTestFunction φ z = hyperbolicLaplacian (restrictTestFunction φ) z :=
  (rfl)

theorem coe_hyperbolicLaplacianTestFunction (φ : 𝓓(upperHalfPlaneOpens, ℂ)) :
    ⇑(hyperbolicLaplacianTestFunction φ) = hyperbolicLaplacian (restrictTestFunction φ) :=
  (rfl)

/-- The hyperbolic Laplacian of a test function `φ` on `ℍ` in the coordinates of `ℂ`: it is `-y²`
times the Laplacian of `φ` as a function on `ℂ`. -/
theorem hyperbolicLaplacianTestFunction_eq_laplacian (φ : 𝓓(upperHalfPlaneOpens, ℂ)) (z : ℍ) :
    hyperbolicLaplacianTestFunction φ z = -(z.im : ℂ) ^ 2 * Δ ⇑φ (z : ℂ) := by
  have h : restrictTestFunction φ ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] φ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [ofComplex_apply_of_im_pos (show 0 < w.im from hw)]
  rw [hyperbolicLaplacianTestFunction_apply, hyperbolicLaplacian_apply,
    (InnerProductSpace.laplacian_congr_nhds h).self_of_nhds]

/-- The product of a continuous function on `ℍ` with the conjugate of a compactly supported one is
integrable. -/
theorem integrable_mul_conj {k : ℍ → ℂ} (hk : Continuous k) (θ : C_c(ℍ, ℂ)) :
    Integrable fun z ↦ k z * conj (θ z) :=
  (hk.mul (Complex.continuous_conj.comp θ.continuous)).integrable_of_hasCompactSupport
    (θ.hasCompactSupport.comp_left (map_zero _)).mul_left

/-- **The hyperbolic Laplacian is symmetric against test functions**:
`∫_ℍ (Δ g) · conj φ dμ = ∫_ℍ g · conj (Δ φ) dμ` for `g` of class `C²` on `ℍ` and a test function `φ`
on `ℍ`. -/
theorem integral_hyperbolicLaplacian_mul_conj_testFunction {g : ℍ → ℂ}
    (hg : ContDiffOn ℝ 2 (g ∘ ofComplex) upperHalfPlaneSet) (φ : 𝓓(upperHalfPlaneOpens, ℂ)) :
    ∫ z, hyperbolicLaplacian g z * conj (φ z) =
      ∫ z, g z * conj (hyperbolicLaplacianTestFunction φ z) := by
  simpa using integral_hyperbolicLaplacian_mul_conj_eq_integral_mul_conj_hyperbolicLaplacian
    (fun z _ ↦ hg.contDiffAt_coe_upperHalfPlane z)
    (contDiffOn_two_restrictTestFunction_comp_ofComplex φ)
    (restrictTestFunction φ).hasCompactSupport

/-- **The fundamental lemma of the calculus of variations on `ℍ`.** A locally integrable function
on `ℍ` that integrates to zero against every smooth compactly supported function vanishes almost
everywhere. -/
theorem ae_eq_zero_of_forall_integral_mul_conj_testFunction_eq_zero {v : ℍ → ℂ}
    (hv : LocallyIntegrable v) (h : ∀ φ : 𝓓(upperHalfPlaneOpens, ℂ), ∫ z, v z * conj (φ z) = 0) :
    ∀ᵐ z : ℍ, v z = 0 := by
  have hemb := UpperHalfPlane.measurableEmbedding_coe
  have hloc : LocallyIntegrableOn (v ∘ ofComplex) upperHalfPlaneOpens
      ((volume : Measure ℍ).map UpperHalfPlane.coe) := by
    rw [coe_upperHalfPlaneOpens]
    refine (locallyIntegrableOn_iff
      isOpen_upperHalfPlaneSet.isLocallyClosed).mpr fun K hKU hK ↦ ?_
    rw [hemb.integrableOn_map_iff]
    have hcomp : (v ∘ ofComplex) ∘ UpperHalfPlane.coe = v := by
      funext z
      simp
    rw [hcomp]
    exact hv.integrableOn_isCompact (isOpenEmbedding_coe.isInducing.isCompact_preimage' hK
      fun w hw ↦ ⟨⟨w, hKU hw⟩, rfl⟩)
  have hae := ae_eq_of_forall_integral_inner_eq_rclike (𝕜 := ℂ) hloc locallyIntegrableOn_zero
    fun φ ↦ by
      -- Pull the integral back to `ℍ`; the inner product of `ℂ` is `⟪z, w⟫ = w * conj z`.
      rw [hemb.integral_map]
      simp only [Function.comp_apply, ofComplex_apply, RCLike.inner_apply, zero_mul,
        integral_zero]
      exact h φ
  rw [coe_upperHalfPlaneOpens, Filter.EventuallyEq,
    ae_restrict_iff' isOpen_upperHalfPlaneSet.measurableSet, hemb.ae_map_iff] at hae
  filter_upwards [hae] with z hz
  simpa using hz z.im_pos

/-- Around every point `z₀` of `ℍ`, inside any given neighbourhood, there is a test function with
`Δ φ (z₀) = -2 (im z₀)²`, for example a cutoff of `y²`. -/
theorem exists_testFunction_hyperbolicLaplacian_eq {z₀ : ℍ} {U : Set ℍ} (hU : U ∈ 𝓝 z₀) :
    ∃ φ : 𝓓(upperHalfPlaneOpens, ℂ), tsupport (restrictTestFunction φ) ⊆ U ∧
      hyperbolicLaplacianTestFunction φ z₀ = -2 * (z₀.im : ℂ) ^ 2 := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpenEmbedding_coe.isOpenMap.image_mem_nhds hU)
  let b : ContDiffBump (z₀ : ℂ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hsub : tsupport (fun w : ℂ ↦ (b w : ℂ) * (w.im : ℂ) ^ 2) ⊆ Metric.closedBall (z₀ : ℂ) r :=
    (tsupport_mul_subset_left.trans
      (_root_.closure_mono (Function.support_comp_subset Complex.ofReal_zero b))).trans
        b.tsupport_eq.subset
  let φ : 𝓓(upperHalfPlaneOpens, ℂ) :=
    ⟨fun w ↦ (b w : ℂ) * (w.im : ℂ) ^ 2,
      (Complex.ofRealCLM.contDiff.comp b.contDiff).mul
        ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).pow 2),
      .of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _) hsub,
      hsub.trans <| hrU.trans <| by
        rintro _ ⟨z, -, rfl⟩
        exact mem_upperHalfPlaneOpens.mpr z.im_pos⟩
  have hφ (w : ℂ) : φ w = (b w : ℂ) * (w.im : ℂ) ^ 2 := congrFun TestFunction.coe_mk w
  refine ⟨φ, ?_, ?_⟩
  · have hclosed : IsClosed (UpperHalfPlane.coe ⁻¹' Metric.closedBall (z₀ : ℂ) r) :=
      Metric.isClosed_closedBall.preimage UpperHalfPlane.continuous_coe
    refine (closure_minimal (fun z hz ↦ ?_) hclosed).trans fun z hz ↦ ?_
    · refine hsub (subset_tsupport _ ?_)
      simpa [hφ] using hz
    · obtain ⟨w, hw, hwz⟩ := hrU hz
      rwa [← UpperHalfPlane.ext hwz]
  · have hcongr : restrictTestFunction φ ∘ ofComplex =ᶠ[𝓝 (z₀ : ℂ)]
        (fun τ : ℍ ↦ (τ.im : ℂ) ^ (2 : ℂ)) ∘ ofComplex := by
      filter_upwards [b.eventuallyEq_one, isOpen_upperHalfPlaneSet.mem_nhds z₀.im_pos] with w hw hw0
      have hbw : b w = 1 := hw.trans (Pi.one_apply w)
      simp [hφ, hbw, ofComplex_apply_of_im_pos (show 0 < w.im from hw0)]
    rw [hyperbolicLaplacianTestFunction_apply, hyperbolicLaplacian_congr_nhds hcongr,
      hyperbolicLaplacian_im_cpow, ← Complex.cpow_ofNat]
    norm_num

end TauCeti.UpperHalfPlane
