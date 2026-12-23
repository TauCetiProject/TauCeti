/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Basic
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure
import TauCeti.Analysis.Complex.Coordinates
import TauCeti.Analysis.Complex.UpperHalfPlane.Smoothness
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# The energy of the hyperbolic Laplacian

For functions `f, g : ℍ → ℂ`, with `g` of class `C¹` with compact support in `ℍ` and `f` of class
`C²` near the support of `g`, the pairing of the hyperbolic Laplacian `Δ f = -y² (∂ₓ² + ∂ᵧ²) f`
with `g` against the invariant measure `dμ = dx dy / y²` is the Euclidean Dirichlet pairing of
their gradients:

`∫_ℍ (Δ f) · conj g dμ = ∫_ℍ (∂ₓ f · conj (∂ₓ g) + ∂ᵧ f · conj (∂ᵧ g)) dx dy`.

The density `y⁻²` of `dμ` cancels the factor `y²` of `Δ`, and an integration by parts in `x` and
in `y` produces the right side, with no boundary terms since `g` has compact support in `ℍ`.
Derivatives are those of `f ∘ ofComplex` and `g ∘ ofComplex` on `ℂ`, viewed as a real vector
space, and the right side is a Lebesgue integral over the open upper half-plane of `ℂ`.

Two consequences are the nonnegativity of `Δ` on compactly supported functions, whose quadratic
form `∫ (Δ f) · conj f dμ` is the Dirichlet energy `∫ (|∂ₓ f|² + |∂ᵧ f|²) dx dy`, and its
symmetry `∫ (Δ f) · conj g dμ = ∫ f · conj (Δ g) dμ` for `g` compactly supported and `C²` and `f`
`C²` near the support of `g`.
These are the identities from which the Laplacian of a quotient `Γ\ℍ` is built as a nonnegative
self-adjoint operator. On a quotient the energy is computed on a fundamental domain, which uses
that the Dirichlet integrand `y² (∂ₓ f · conj (∂ₓ g) + ∂ᵧ f · conj (∂ᵧ g))`, whose integral
against `dμ` is the right side above, is invariant under every Möbius transformation
`z ↦ g • z`, `g ∈ PSL(2, ℝ)`: the holomorphic map multiplies both gradients by its derivative
`g'(z)`, and `Im (g • z) = |g'(z)| Im z`.

## Main results

* `TauCeti.UpperHalfPlane.integral_hyperbolicLaplacian_mul_conj`: the energy identity
  `∫ (Δ f) · conj g dμ = ∫ (∂ₓ f · conj (∂ₓ g) + ∂ᵧ f · conj (∂ᵧ g)) dx dy`.
* `TauCeti.UpperHalfPlane.integral_hyperbolicLaplacian_mul_conj_self`: the quadratic form
  `∫ (Δ f) · conj f dμ` is the real Dirichlet energy `∫ (|∂ₓ f|² + |∂ᵧ f|²) dx dy`.
* `integral_hyperbolicLaplacian_mul_conj_eq_integral_mul_conj_hyperbolicLaplacian` (in
  `TauCeti.UpperHalfPlane`): the symmetry `∫ (Δ f) · conj g dμ = ∫ f · conj (Δ g) dμ`.
* `TauCeti.UpperHalfPlane.dirichletIntegrand`: the hyperbolic Dirichlet integrand, with
  `TauCeti.UpperHalfPlane.integral_dirichletIntegrand` identifying its invariant integral with the
  Euclidean Dirichlet pairing and `TauCeti.UpperHalfPlane.dirichletIntegrand_comp_psl_smul` its
  Möbius invariance.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open UpperHalfPlane hiding I
open scoped ComplexConjugate Laplacian

namespace TauCeti.UpperHalfPlane

variable {f g : ℍ → ℂ}

/-- A function on `ℍ` with compact support that is `C¹` in the coordinates of `ℂ` extends by zero
to a compactly supported `C¹` function on `ℂ`, whose support lies in the image of that of `g`. -/
private theorem exists_contDiff_hasCompactSupport_eventuallyEq
    (hg : ContDiffOn ℝ 1 (g ∘ ofComplex) upperHalfPlaneSet) (hgc : HasCompactSupport g) :
    ∃ G : ℂ → ℂ, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧ tsupport G ⊆ (↑) '' tsupport g ∧
      ∀ w ∈ upperHalfPlaneSet, G =ᶠ[𝓝 w] g ∘ ofComplex := by
  set K : Set ℂ := (↑) '' tsupport g
  have hK : IsCompact K := hgc.isCompact.image continuous_coe
  have hKU : K ⊆ upperHalfPlaneSet := by
    rintro _ ⟨z, -, rfl⟩
    exact z.im_pos
  have hgK : upperHalfPlaneSet ∩ Function.support (g ∘ ofComplex) ⊆ K := fun w ⟨hw, hgw⟩ ↦
    ⟨_, subset_tsupport _ hgw, by rw [ofComplex_apply_of_im_pos hw, coe_mk]⟩
  have hGK : tsupport (upperHalfPlaneSet.indicator (g ∘ ofComplex)) ⊆ K :=
    closure_minimal (support_indicator.trans_subset hgK) hK.isClosed
  refine ⟨_, hg.contDiff_indicator_of_isClosed isOpen_upperHalfPlaneSet hK.isClosed hKU hgK,
    hK.of_isClosed_subset isClosed_closure hGK, hGK, fun w hw ↦ ?_⟩
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with x hx using indicator_of_mem hx _

/-- **The energy identity for the hyperbolic Laplacian.** For `g : ℍ → ℂ` of class `C¹` with
compact support in `ℍ` and `f : ℍ → ℂ` of class `C²` near the support of `g`,
`∫_ℍ (Δ f) · conj g dμ = ∫_ℍ (∂ₓ f · conj (∂ₓ g) + ∂ᵧ f · conj (∂ᵧ g)) dx dy`, where
`dμ = dx dy / y²` is the invariant measure and the derivatives are those of `f ∘ ofComplex` and
`g ∘ ofComplex` in the directions `1` and `I`. Nothing is assumed about `f` beyond smoothness
near the support of `g`. -/
theorem integral_hyperbolicLaplacian_mul_conj
    (hf : ∀ z ∈ tsupport g, ContDiffAt ℝ 2 (f ∘ ofComplex) z)
    (hg : ContDiffOn ℝ 1 (g ∘ ofComplex) upperHalfPlaneSet) (hgc : HasCompactSupport g) :
    ∫ z, hyperbolicLaplacian f z * conj (g z) =
      ∫ w in upperHalfPlaneSet,
        (fderiv ℝ (f ∘ ofComplex) w 1 * conj (fderiv ℝ (g ∘ ofComplex) w 1) +
          fderiv ℝ (f ∘ ofComplex) w I * conj (fderiv ℝ (g ∘ ofComplex) w I)) := by
  obtain ⟨G, hG, hGc, hGK, hGg⟩ := exists_contDiff_hasCompactSupport_eventuallyEq hg hgc
  have hGU : tsupport G ⊆ upperHalfPlaneSet := by
    rintro _ hw
    obtain ⟨z, -, rfl⟩ := hGK hw
    exact z.im_pos
  -- Green's first identity on `ℂ` for the pairing `(a, b) ↦ a * conj b`, against `G`.
  set B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).bilinearComp (ContinuousLinearMap.id ℝ ℂ)
      conjCLE.toContinuousLinearMap
  have hB (a b : ℂ) : B a b = a * conj b := by simp [B]
  have hgreen := integral_bilinear_laplacian_eq_neg_integral_sum_fderiv (μ := volume)
    orthonormalBasisOneI B (u := f ∘ ofComplex)
    (fun w hw ↦ by obtain ⟨z, hz, rfl⟩ := hGK hw; exact hf z hz) hG hGc
  have hU : MeasurableSet upperHalfPlaneSet := isOpen_upperHalfPlaneSet.measurableSet
  have hG0 (w : ℂ) (hw : w ∉ upperHalfPlaneSet) : w ∉ tsupport G := fun h ↦ hw (hGU h)
  have hfG (w : ℂ) (hw : w ∈ upperHalfPlaneSet) :
      (w.im ^ 2)⁻¹ • (hyperbolicLaplacian f (ofComplex w) * conj (g (ofComplex w))) =
        -B (Δ (f ∘ ofComplex) w) (G w) := by
    have hw' : (w.im : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hw)
    rw [hyperbolicLaplacian_apply, ofComplex_apply_of_im_pos hw, hB, coe_mk, mk_im,
      (hGg w hw).self_of_nhds, Function.comp_apply, ofComplex_apply_of_im_pos hw, real_smul]
    push_cast
    field_simp
  calc ∫ z, hyperbolicLaplacian f z * conj (g z)
      = ∫ w in upperHalfPlaneSet, -B (Δ (f ∘ ofComplex) w) (G w) := by
        rw [integral_eq_setIntegral_inv_im_sq_smul]
        exact setIntegral_congr_fun hU hfG
    _ = ∫ w, -B (Δ (f ∘ ofComplex) w) (G w) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
          simp [image_eq_zero_of_notMem_tsupport (hG0 w hw)]
    _ = ∫ w, ∑ i, B (fderiv ℝ (f ∘ ofComplex) w (orthonormalBasisOneI i))
          (fderiv ℝ G w (orthonormalBasisOneI i)) := by
        rw [integral_neg, hgreen, neg_neg]
    _ = ∫ w in upperHalfPlaneSet, ∑ i, B (fderiv ℝ (f ∘ ofComplex) w (orthonormalBasisOneI i))
          (fderiv ℝ G w (orthonormalBasisOneI i)) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
          simp [fderiv_of_notMem_tsupport ℝ (hG0 w hw)]).symm
    _ = _ := setIntegral_congr_fun hU fun w hw ↦ by
        simp [Fin.sum_univ_two, hB, (hGg w hw).fderiv_eq]

/-- **The Dirichlet energy.** For `f : ℍ → ℂ` of class `C²` with compact support in `ℍ`, the
quadratic form `∫_ℍ (Δ f) · conj f dμ` of the hyperbolic Laplacian is the real number
`∫_ℍ (|∂ₓ f|² + |∂ᵧ f|²) dx dy`, the integral of a nonnegative function. -/
theorem integral_hyperbolicLaplacian_mul_conj_self
    (hf : ContDiffOn ℝ 2 (f ∘ ofComplex) upperHalfPlaneSet) (hfc : HasCompactSupport f) :
    ∫ z, hyperbolicLaplacian f z * conj (f z) =
      ((∫ w in upperHalfPlaneSet,
        (‖fderiv ℝ (f ∘ ofComplex) w 1‖ ^ 2 + ‖fderiv ℝ (f ∘ ofComplex) w I‖ ^ 2) : ℝ) : ℂ) := by
  have hf' (z : ℍ) (_ : z ∈ tsupport f) : ContDiffAt ℝ 2 (f ∘ ofComplex) z :=
    hf.contDiffAt_coe_upperHalfPlane z
  rw [integral_hyperbolicLaplacian_mul_conj hf' (hf.of_le one_le_two) hfc,
    ← integral_complex_ofReal]
  push_cast
  simp only [mul_conj']

/-- A function on `ℍ` of class `C²` near the compact support of `g` agrees near that support with
a compactly supported function on `ℍ` of class `C²`. -/
private theorem exists_contDiffOn_hasCompactSupport_eventuallyEq
    (hf : ∀ z ∈ tsupport g, ContDiffAt ℝ 2 (f ∘ ofComplex) z) (hgc : HasCompactSupport g) :
    ∃ f₀ : ℍ → ℂ, ContDiffOn ℝ 2 (f₀ ∘ ofComplex) upperHalfPlaneSet ∧ HasCompactSupport f₀ ∧
      ∀ z ∈ tsupport g, f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] f₀ ∘ ofComplex := by
  set K : Set ℂ := (↑) '' tsupport g
  have hK : IsCompact K := hgc.isCompact.image continuous_coe
  have hfK : ∀ w ∈ K, ContDiffAt ℝ 2 (f ∘ ofComplex) w := by
    rintro _ ⟨z, hz, rfl⟩
    exact hf z hz
  obtain ⟨U, hU, hKU, hfU⟩ := TauCeti.exists_isOpen_superset_contDiffOn (by simp) hfK
  have hKH : K ⊆ upperHalfPlaneSet := by rintro _ ⟨z, -, rfl⟩; exact z.im_pos
  obtain ⟨F, hF, hFc, hFU, -, hFf⟩ :=
    (hfU.mono inter_subset_left).exists_contDiff_eventuallyEq_on_isCompact hK
      (hU.inter isOpen_upperHalfPlaneSet) (subset_inter hKU hKH)
  have hF₀ (w : ℂ) (hw : w ∈ upperHalfPlaneSet) : (F ∘ (↑) : ℍ → ℂ) (ofComplex w) = F w := by
    simp [ofComplex_apply_of_im_pos hw]
  refine ⟨F ∘ (↑), hF.contDiffOn.congr fun w hw ↦ hF₀ w hw,
    (isEmbedding_coe.isInducing.isCompact_preimage' hFc fun w hw ↦ ⟨⟨w, (hFU hw).2⟩, rfl⟩)
      |>.of_isClosed_subset isClosed_closure (tsupport_comp_subset_preimage F continuous_coe),
    fun z hz ↦ ?_⟩
  filter_upwards [hFf _ ⟨z, hz, rfl⟩, isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw hwH
  rw [← hw, Function.comp_apply, hF₀ w hwH]

/-- **The hyperbolic Laplacian is symmetric**: for `g : ℍ → ℂ` of class `C²` with compact support
in `ℍ` and `f : ℍ → ℂ` of class `C²` near the support of `g`,
`∫_ℍ (Δ f) · conj g dμ = ∫_ℍ f · conj (Δ g) dμ`. Both sides only see `f` near the support of `g`,
so `f` is first replaced by a compactly supported `C²` function agreeing with it there. -/
theorem integral_hyperbolicLaplacian_mul_conj_eq_integral_mul_conj_hyperbolicLaplacian
    (hf : ∀ z ∈ tsupport g, ContDiffAt ℝ 2 (f ∘ ofComplex) z)
    (hg : ContDiffOn ℝ 2 (g ∘ ofComplex) upperHalfPlaneSet) (hgc : HasCompactSupport g) :
    ∫ z, hyperbolicLaplacian f z * conj (g z) = ∫ z, f z * conj (hyperbolicLaplacian g z) := by
  obtain ⟨f₀, hf₀, hf₀c, hff₀⟩ := exists_contDiffOn_hasCompactSupport_eventuallyEq hf hgc
  have hf₀' (z : ℍ) (_ : z ∈ tsupport g) : ContDiffAt ℝ 2 (f₀ ∘ ofComplex) z :=
    hf₀.contDiffAt_coe_upperHalfPlane z
  have hg' (z : ℍ) (_ : z ∈ tsupport f₀) : ContDiffAt ℝ 2 (g ∘ ofComplex) z :=
    hg.contDiffAt_coe_upperHalfPlane z
  calc ∫ z, hyperbolicLaplacian f z * conj (g z)
      = ∫ z, hyperbolicLaplacian f₀ z * conj (g z) := integral_congr_ae <| ae_of_all _ fun z ↦ by
        by_cases hz : z ∈ tsupport g
        · simp only [hyperbolicLaplacian_congr_nhds (hff₀ z hz)]
        · simp [image_eq_zero_of_notMem_tsupport hz]
    _ = conj (∫ z, hyperbolicLaplacian g z * conj (f₀ z)) := by
        rw [integral_hyperbolicLaplacian_mul_conj hf₀' (hg.of_le one_le_two) hgc,
          integral_hyperbolicLaplacian_mul_conj hg' (hf₀.of_le one_le_two) hf₀c, ← integral_conj]
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        simp only [map_add, map_mul, conj_conj]
        ring
    _ = ∫ z, f₀ z * conj (hyperbolicLaplacian g z) := by
        rw [← integral_conj]
        simp [mul_comm]
    _ = ∫ z, f z * conj (hyperbolicLaplacian g z) := integral_congr_ae <| ae_of_all _ fun z ↦ by
        by_cases hz : z ∈ tsupport g
        · simpa [ofComplex_apply] using congrArg (· * conj (hyperbolicLaplacian g z))
            (hff₀ z hz).self_of_nhds.symm
        · simp [hyperbolicLaplacian_eq_zero_of_notMem_tsupport hz]

section Conformal

open scoped MatrixGroups

/-- The hyperbolic Dirichlet integrand `y² (∂ₓ u · conj (∂ₓ v) + ∂ᵧ u · conj (∂ᵧ v))` of
`u, v : ℍ → ℂ`, with derivatives read through `ofComplex`. Its integral against the invariant
measure is the Euclidean Dirichlet pairing (`TauCeti.UpperHalfPlane.integral_dirichletIntegrand`).
-/
def dirichletIntegrand (u v : ℍ → ℂ) (z : ℍ) : ℂ :=
  (z.im : ℂ) ^ 2 * (fderiv ℝ (u ∘ ofComplex) z 1 * conj (fderiv ℝ (v ∘ ofComplex) z 1) +
    fderiv ℝ (u ∘ ofComplex) z I * conj (fderiv ℝ (v ∘ ofComplex) z I))

/-- The value of the Dirichlet integrand, `y² (∂ₓ u · conj (∂ₓ v) + ∂ᵧ u · conj (∂ᵧ v))`. -/
theorem dirichletIntegrand_apply (u v : ℍ → ℂ) (z : ℍ) :
    dirichletIntegrand u v z =
      (z.im : ℂ) ^ 2 * (fderiv ℝ (u ∘ ofComplex) z 1 * conj (fderiv ℝ (v ∘ ofComplex) z 1) +
        fderiv ℝ (u ∘ ofComplex) z I * conj (fderiv ℝ (v ∘ ofComplex) z I)) :=
  (rfl)

/-- The Dirichlet integrand of `u` against `v` vanishes off the topological support of `v`. -/
theorem dirichletIntegrand_eq_zero_of_notMem_tsupport {u v : ℍ → ℂ} {z : ℍ}
    (hz : z ∉ tsupport v) : dirichletIntegrand u v z = 0 := by
  rw [dirichletIntegrand_apply,
    ((notMem_tsupport_iff_eventuallyEq.1 hz).comp_ofComplex).fderiv_eq]
  simp [Function.comp_def]

/-- The Dirichlet integrand of two functions of class `C¹` on `ℍ` is continuous. -/
theorem continuous_dirichletIntegrand {u v : ℍ → ℂ}
    (hu : ContDiffOn ℝ 1 (u ∘ ofComplex) upperHalfPlaneSet)
    (hv : ContDiffOn ℝ 1 (v ∘ ofComplex) upperHalfPlaneSet) :
    Continuous (dirichletIntegrand u v) := by
  have hd {w : ℍ → ℂ} (hw : ContDiffOn ℝ 1 (w ∘ ofComplex) upperHalfPlaneSet) (e : ℂ) :
      Continuous fun z : ℍ ↦ fderiv ℝ (w ∘ ofComplex) z e :=
    ((hw.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet le_rfl).comp_continuous
      UpperHalfPlane.continuous_coe fun z ↦ z.im_pos).clm_apply continuous_const
  have := hd hu 1
  have := hd hu I
  have := hd hv 1
  have := hd hv I
  have := UpperHalfPlane.continuous_im
  simp only [funext (dirichletIntegrand_apply u v)]
  fun_prop

/-- The norm of the Dirichlet integrand of `u` against itself is `y² (|∂ₓ u|² + |∂ᵧ u|²)`. -/
theorem norm_dirichletIntegrand_self (u : ℍ → ℂ) (z : ℍ) :
    ‖dirichletIntegrand u u z‖ = z.im ^ 2 *
      (‖fderiv ℝ (u ∘ ofComplex) z 1‖ ^ 2 + ‖fderiv ℝ (u ∘ ofComplex) z I‖ ^ 2) := by
  rw [dirichletIntegrand_apply, mul_conj', mul_conj']
  norm_cast
  exact Real.norm_of_nonneg (by positivity)

/-- The Dirichlet integrand of a function of class `C¹` on `ℍ` against a compactly supported one
of class `C¹` is integrable for the invariant measure. -/
theorem integrable_dirichletIntegrand {u v : ℍ → ℂ}
    (hu : ContDiffOn ℝ 1 (u ∘ ofComplex) upperHalfPlaneSet)
    (hv : ContDiffOn ℝ 1 (v ∘ ofComplex) upperHalfPlaneSet) (hvc : HasCompactSupport v) :
    Integrable (dirichletIntegrand u v) :=
  (continuous_dirichletIntegrand hu hv).integrable_of_hasCompactSupport
    (hvc.mono' (Function.support_subset_iff'.2 fun _ ↦
      dirichletIntegrand_eq_zero_of_notMem_tsupport))

/-- Integrated against the invariant measure `dx dy / y²`, the Dirichlet integrand gives the
Euclidean Dirichlet pairing `∫ (∂ₓ u · conj (∂ₓ v) + ∂ᵧ u · conj (∂ᵧ v)) dx dy`. -/
theorem integral_dirichletIntegrand (u v : ℍ → ℂ) :
    ∫ z, dirichletIntegrand u v z = ∫ w in upperHalfPlaneSet,
      (fderiv ℝ (u ∘ ofComplex) w 1 * conj (fderiv ℝ (v ∘ ofComplex) w 1) +
        fderiv ℝ (u ∘ ofComplex) w I * conj (fderiv ℝ (v ∘ ofComplex) w I)) := by
  rw [integral_eq_setIntegral_inv_im_sq_smul]
  refine setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun w hw ↦ ?_
  have hw' : (w.im : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hw)
  simp only [dirichletIntegrand_apply, ofComplex_apply_of_im_pos hw, UpperHalfPlane.mk_im]
  rw [real_smul]
  push_cast
  field_simp

/-- **Conformal invariance of the hyperbolic Dirichlet integrand.** For `g ∈ PSL(2, ℝ)` and
functions `u, v : ℍ → ℂ` that are differentiable at `g • z`, read through `ofComplex`, the
Dirichlet integrand of `τ ↦ u (g • τ)` and `τ ↦ v (g • τ)` at `z` is that of `u` and `v` at
`g • z`: the holomorphic map multiplies both gradients by its derivative `g'(z)`, and
`Im (g • z) = |g'(z)| Im z`. Integrated against the invariant measure, it gives the Dirichlet
energy, which is therefore invariant under every Möbius transformation. -/
theorem dirichletIntegrand_comp_psl_smul (g : PSL(2, ℝ)) {u v : ℍ → ℂ} {z : ℍ}
    (hu : DifferentiableAt ℝ (u ∘ ofComplex) (g • z : ℍ))
    (hv : DifferentiableAt ℝ (v ∘ ofComplex) (g • z : ℍ)) :
    dirichletIntegrand (fun τ ↦ u (g • τ)) (fun τ ↦ v (g • τ)) z =
      dirichletIntegrand u v (g • z) := by
  induction g using QuotientGroup.induction_on with | _ a =>
  simp only [pslMk_smul, ← Matrix.SpecialLinearGroup.mapGL_smul] at hu hv ⊢
  set γ := Matrix.SpecialLinearGroup.mapGL ℝ a
  -- the real derivative of the Möbius map is multiplication by `c = smulFDeriv γ z 1`
  set c := smulFDeriv γ z 1
  have hL (e : ℂ) : smulFDeriv γ z e = e * c := by
    simp [c, smulFDeriv, σ, γ]
  have hz : ((γ • ofComplex (z : ℂ) : ℍ) : ℂ) = ((γ • z : ℍ) : ℂ) := by rw [ofComplex_apply]
  have hfd {f : ℍ → ℂ} (hf : DifferentiableAt ℝ (f ∘ ofComplex) (γ • z : ℍ)) (e : ℂ) :
      fderiv ℝ ((fun τ ↦ f (γ • τ)) ∘ ofComplex) z e =
        fderiv ℝ (f ∘ ofComplex) (γ • z : ℍ) (e * c) := by
    rw [← hz] at hf
    rw [← comp_ofComplex_comp_coe_smul_ofComplex,
      (hf.hasFDerivAt.comp (z : ℂ) (hasStrictFDerivAt_smul γ z).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, hL, hz]
  -- its squared modulus is the squared ratio of heights
  have hc : (normSq c : ℂ) = ((γ • z).im : ℂ) ^ 2 / (z.im : ℂ) ^ 2 := by
    rw [normSq_eq_norm_sq, Matrix.GeneralLinearGroup.norm_smulFDeriv_apply, norm_one, mul_one]
    push_cast
    ring
  have hz0 : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.2 z.im_ne_zero
  rw [dirichletIntegrand_apply, dirichletIntegrand_apply, hfd hu, hfd hu, hfd hv, hfd hv,
    one_mul,
    ContinuousLinearMap.apply_mul_conj_add_apply_mul_conj_comp_mul, hc]
  field_simp

end Conformal

end TauCeti.UpperHalfPlane
