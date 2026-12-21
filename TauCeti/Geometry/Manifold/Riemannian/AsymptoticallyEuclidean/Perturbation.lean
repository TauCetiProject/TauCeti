/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Flux
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Geometry.Euclidean.Volume.Divergence
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vanishing ADM flux of a linearized diffeomorphism

Under an asymptotic coordinate perturbation `F(x) = x + ξ(x)` of Euclidean space, the first-order
variation of the Euclidean metric `δ` is the symmetric derivative `h_{ij} = ∂_i ξ_j + ∂_j ξ_i`.
This file shows that for any vector field `ξ : ℝⁿ → ℝⁿ` of class `C²` near the coordinate sphere
of radius `r`, the sphere integral of the ADM flux density of `h` vanishes
(`TauCeti.setIntegral_sphere_coordinateFluxIntegrand_fderiv_add_fderiv_eq_zero`), and hence its
normalized ADM flux vanishes (`TauCeti.normalizedCoordinateFlux_fderiv_add_fderiv_eq_zero`).

Because `ξ` is only required to be `C²` near the sphere of radius `r`, no extension of `ξ` across
the interior ball is needed; this applies directly on exterior charts of asymptotically Euclidean
ends.

## The argument

Consider the tangential vector field `W_i(x) = ∑_j (∂_i ξ_j - ∂_j ξ_i) x_j`. Since the matrix
`∂_i ξ_j - ∂_j ξ_i` is skew-symmetric, `W` is orthogonal to `x` everywhere, so its flux through
every coordinate sphere vanishes. Where `ξ` is `C²`, `W` is `C¹` and by symmetry of mixed partial
derivatives its divergence `tr (DW)` equals `‖x‖` times `TauCeti.coordinateFluxIntegrand h`.
Applying the shell divergence theorem (`TauCeti.integral_divergence_ball_sdiff_closedBall`) and
polar integration over spherical shells
(`TauCeti.setIntegral_ball_sdiff_closedBall_eq_integral_Ioo_setIntegral_sphere`) shows that the
radial integral of `s ↦ s * ∫_{‖x‖ = s} coordinateFluxIntegrand h dS` vanishes on every subshell
within a neighborhood of `r`. Differentiating this vanishing radial integral at `r` gives zero
flux at radius `r`.

## Main results

* `TauCeti.setIntegral_sphere_coordinateFluxIntegrand_fderiv_add_fderiv_eq_zero`: the sphere
  integral of the ADM flux density of `∂_i ξ_j + ∂_j ξ_i` vanishes when `ξ` is `C²` near the
  sphere.
* `TauCeti.normalizedCoordinateFlux_fderiv_add_fderiv_eq_zero`: the normalized ADM flux of
  `∂_i ξ_j + ∂_j ξ_i` vanishes when `ξ` is `C²` near the sphere.

## References

* R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. 39 (1986),
  §3–§4.
* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §9.
-/

public section

noncomputable section

open MeasureTheory Measure Metric Set
open scoped ContDiff InnerProductSpace Matrix

namespace TauCeti

variable {n : ℕ}

/-- The skew-symmetric derivative matrix `(∂_i ξ_j - ∂_j ξ_i)_{i,j}` of a vector field `ξ`. -/
private def skewDerivative (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ ξ y j) x (EuclideanSpace.single i 1) -
    fderiv ℝ (fun y ↦ ξ y i) x (EuclideanSpace.single j 1)

/-- The tangential vector field `W_i(x) = ∑_j (∂_i ξ_j - ∂_j ξ_i) x_j` built from a vector field
`ξ`: it is orthogonal to `x` everywhere, `C¹` where `ξ` is `C²`, and its divergence is `‖x‖`
times the ADM flux density of `∂_i ξ_j + ∂_j ξ_i`. -/
private def antisymmFluxField (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (skewDerivative ξ x *ᵥ x.ofLp)

private lemma inner_antisymmFluxField_self
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪antisymmFluxField ξ x, x⟫_ℝ = 0 := by
  have hK : skewDerivative ξ x ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ) := by
    rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext i j
    simp [skewDerivative]
  have h := skewAdjoint.mem_iff.mp
    (Matrix.star_dotProduct_mulVec_self_mem_skewAdjoint hK x.ofLp)
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, antisymmFluxField, WithLp.ofLp_toLp] at h ⊢
  linarith

private lemma contDiffAt_antisymmFluxField
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hξ : ContDiffAt ℝ 2 ξ x) : ContDiffAt ℝ 1 (antisymmFluxField ξ) x := by
  have hD (k l : Fin n) : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ (fun z ↦ ξ z k) y
      (EuclideanSpace.single l 1)) x :=
    (((contDiffAt_piLp 2).1 hξ k).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  refine contDiffAt_piLp' 2 fun i ↦ ?_
  simp only [antisymmFluxField, PiLp.toLp_apply, Matrix.mulVec_apply, dotProduct]
  exact ContDiffAt.sum fun j _ ↦
    ((hD j i).sub (hD i j)).mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt

private lemma sum_fderiv_antisymmFluxField
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hS : ∀ i j, DifferentiableAt ℝ (fun y ↦ skewDerivative ξ y i j) x) :
    ∑ i, fderiv ℝ (fun y ↦ antisymmFluxField ξ y i) x (EuclideanSpace.single i 1) =
      ∑ j, x j * ∑ i, fderiv ℝ (fun y ↦ skewDerivative ξ y i j) x
        (EuclideanSpace.single i 1) := by
  have hproj (j : Fin n) : (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) = EuclideanSpace.proj j :=
    funext fun y ↦ (PiLp.proj_apply 2 (fun _ ↦ ℝ) j y).symm
  have hM : Matrix.of (fun j i : Fin n ↦
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) x (EuclideanSpace.single i 1)) = 1 := by
    ext j i
    rw [Matrix.of_apply, hproj, ContinuousLinearMap.fderiv, PiLp.proj_apply, PiLp.single_apply,
      Matrix.one_apply]
  have htr : (skewDerivative ξ x).trace = 0 := by simp [Matrix.trace, skewDerivative]
  simpa only [hM, Matrix.mul_one, htr, zero_add, antisymmFluxField, PiLp.toLp_apply] using
    Matrix.sum_fderiv_mulVec_eq_trace_add (skewDerivative ξ) (fun y ↦ y.ofLp)
      (fun i ↦ EuclideanSpace.single i 1) x hS
      (fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt)

private lemma trace_fderiv_antisymmFluxField
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hξ : ContDiffAt ℝ 2 ξ x) :
    LinearMap.trace ℝ _ (fderiv ℝ (antisymmFluxField ξ) x :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      ‖x‖ * coordinateFluxIntegrand
        (fun z i j ↦ fderiv ℝ (fun y ↦ ξ y j) z (EuclideanSpace.single i 1) +
          fderiv ℝ (fun y ↦ ξ y i) z (EuclideanSpace.single j 1)) x := by
  have hcoord (j : Fin n) : ContDiffAt ℝ 2 (fun y ↦ ξ y j) x := (contDiffAt_piLp 2).1 hξ j
  have hD (k l : Fin n) : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z k) y
      (EuclideanSpace.single l 1)) x :=
    (((hcoord k).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  have hS (i j : Fin n) : DifferentiableAt ℝ (fun y ↦ skewDerivative ξ y i j) x :=
    (hD j i).fun_sub (hD i j)
  rw [trace_fderiv_eq_sum_fderiv_apply_single
      ((contDiffAt_antisymmFluxField hξ).differentiableAt one_ne_zero),
    sum_fderiv_antisymmFluxField hS]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hDadd (i j k : Fin n) :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1) +
          fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) x (EuclideanSpace.single k 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single k 1) +
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single k 1) := by
    rw [fderiv_fun_add (hD j i) (hD i j), _root_.add_apply]
  rw [coordinateFluxIntegrand_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hx), mul_comm]
  refine congrArg (· * _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [skewDerivative, Matrix.of_apply]
  rw [fderiv_fun_sub (hD j i) (hD i j), _root_.sub_apply,
    hDadd i j i, hDadd i i j, fderiv_fderiv_apply_comm (hcoord i) (by simp)
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)]
  ring

private lemma continuousOn_trace_fderiv_antisymmFluxField
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hξ : ∀ x ∈ s, ContDiffAt ℝ 2 ξ x) :
    ContinuousOn (fun x ↦ LinearMap.trace ℝ _ (fderiv ℝ (antisymmFluxField ξ) x :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) s :=
  ContinuousOn.congr (f := fun x ↦ ∑ i, fderiv ℝ (fun y ↦ antisymmFluxField ξ y i) x
      (EuclideanSpace.single i 1))
    (continuousOn_finsetSum _ fun i _ x hx ↦
      ((((contDiffAt_piLp 2).1 (contDiffAt_antisymmFluxField (hξ x hx)) i).fderiv_right
        (m := 0) le_rfl).clm_apply contDiffAt_const).continuousAt.continuousWithinAt)
    fun x hx ↦ trace_fderiv_eq_sum_fderiv_apply_single
      ((contDiffAt_antisymmFluxField (hξ x hx)).differentiableAt one_ne_zero)

/-- Vanishing of the radial integral of `s * ∫_{S_s} coordinateFluxIntegrand (∂_i ξ_j + ∂_j ξ_i)`
over any spherical shell `(r₁, r₂)` on whose closure `ξ` is `C²`. -/
private lemma setIntegral_Ioo_mul_setIntegral_sphere_fderiv_add_fderiv_eq_zero
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ}
    (hξ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, ContDiffAt ℝ 2 ξ x) :
    ∫ s in Ioo r₁ r₂, s * ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) s,
      coordinateFluxIntegrand
        (fun z i j ↦ fderiv ℝ (fun y ↦ ξ y j) z (EuclideanSpace.single i 1) +
          fderiv ℝ (fun y ↦ ξ y i) z (EuclideanSpace.single j 1)) x ∂μHE[n - 1] = 0 := by
  set h := fun z i j ↦ fderiv ℝ (fun y ↦ ξ y j) z (EuclideanSpace.single i 1) +
    fderiv ℝ (fun y ↦ ξ y i) z (EuclideanSpace.single j 1)
  have hnonpos {s : ℝ} (hs : s ≤ 0) :
      s * ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) s,
        coordinateFluxIntegrand h x ∂μHE[n - 1] = 0 := by
    rw [setIntegral_sphere_eq_zero_of_nonpos _ _ hs (by simp), mul_zero]
  rcases le_or_gt r₂ (max r₁ 0) with hr₂ | hr₂
  · exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
      hnonpos (by rcases le_max_iff.1 hr₂ with h1 | h2 <;> linarith [hs.1, hs.2])
  set r₁' := max r₁ 0
  have hξ' : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁',
      ContDiffAt ℝ 2 ξ x := fun x hx ↦
    hξ x ⟨hx.1, fun hmem ↦ hx.2 (ball_subset_ball (le_max_left r₁ 0) hmem)⟩
  have hsub := sdiff_subset_sdiff (ball_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
    (ε := r₂)) (ball_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := r₁'))
  have hdiv_pt : EqOn (fun x ↦ ‖x‖ * coordinateFluxIntegrand h x)
      (fun x ↦ LinearMap.trace ℝ _ (fderiv ℝ (antisymmFluxField ξ) x :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
      (ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ closedBall 0 r₁') :=
    fun x hx ↦ (trace_fderiv_antisymmFluxField (hξ' x (hsub hx))).symm
  have hc : IntegrableOn (fun x ↦ ‖x‖ * coordinateFluxIntegrand h x)
      (ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ closedBall 0 r₁') :=
    (((continuousOn_trace_fderiv_antisymmFluxField hξ').integrableOn_compact
      ((isCompact_closedBall 0 r₂).diff isOpen_ball)).mono_set hsub).congr_fun
      (fun x hx ↦ (hdiv_pt hx).symm) (measurableSet_ball.diff measurableSet_closedBall)
  calc _ = ∫ s in Ioo r₁' r₂, s * ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) s,
            coordinateFluxIntegrand h x ∂μHE[n - 1] :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
          (Ioo_subset_Ioo_left (le_max_left r₁ 0)) fun s hs ↦ hnonpos <| by
            by_contra hgt; exact hs.2 ⟨max_lt hs.1.1 (not_le.1 hgt), hs.1.2⟩
    _ = ∫ s in Ioo r₁' r₂, ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) s,
          ‖y‖ * coordinateFluxIntegrand h y ∂μHE[n - 1] :=
        setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦
            congrArg (· * _) (mem_sphere_zero_iff_norm.1 hy).symm
    _ = ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ closedBall 0 r₁',
          ‖x‖ * coordinateFluxIntegrand h x := by
        simpa only [finrank_euclideanSpace_fin] using
          (setIntegral_ball_sdiff_closedBall_eq_integral_Ioo_setIntegral_sphere
            (0 : EuclideanSpace ℝ (Fin n)) (le_max_right r₁ 0) hc).symm
    _ = 0 := by
        rw [setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall) hdiv_pt,
          integral_divergence_ball_sdiff_closedBall (le_max_right r₁ 0) hr₂.le fun x hx ↦
            contDiffAt_antisymmFluxField (hξ' x hx)]
        simp [inner_antisymmFluxField_self]

/-- **Vanishing sphere integral of the ADM flux density of a linearized diffeomorphism.** For any
vector field `ξ` of class `C²` near the sphere of radius `r`, the integral over `sphere 0 r` of
the ADM flux density of `∂_i ξ_j + ∂_j ξ_i` vanishes. -/
theorem setIntegral_sphere_coordinateFluxIntegrand_fderiv_add_fderiv_eq_zero
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hξ : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, ContDiffAt ℝ 2 ξ x) :
    ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      coordinateFluxIntegrand
        (fun z i j ↦ fderiv ℝ (fun y ↦ ξ y j) z (EuclideanSpace.single i 1) +
          fderiv ℝ (fun y ↦ ξ y i) z (EuclideanSpace.single j 1)) x ∂μHE[n - 1] = 0 := by
  set h := fun z i j ↦ fderiv ℝ (fun y ↦ ξ y j) z (EuclideanSpace.single i 1) +
    fderiv ℝ (fun y ↦ ξ y i) z (EuclideanSpace.single j 1)
  rcases le_or_gt r 0 with hr | hr
  · exact setIntegral_sphere_eq_zero_of_nonpos _ _ hr (by simp)
  have hfib := (isClosedMap_dist (0 : EuclideanSpace ℝ (Fin n))).eventually_nhds_fiber r
    fun x hx ↦ (hξ x (by simpa [dist_comm] using hx)).eventually (by simp)
  obtain ⟨δ₀, hδ₀, hshell₀⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hfib
  set δ := min δ₀ (r / 2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hr)
  have hδr : δ ≤ r / 2 := min_le_right _ _
  have hshell : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + δ) \ ball 0 (r - δ),
      ContDiffAt ℝ 2 ξ x := fun x hx ↦
    hshell₀ (x := ‖x‖) (by
      rw [Real.closedBall_eq_Icc]
      exact ⟨by linarith [not_lt.1 (by simpa using hx.2 : ¬‖x‖ < r - δ), min_le_left δ₀ (r / 2)],
        by linarith [mem_closedBall_zero_iff.1 hx.1, min_le_left δ₀ (r / 2)]⟩) x (by simp)
  have hcont_h : ContinuousOn (coordinateFluxIntegrand h)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + δ) \ ball 0 (r - δ)) := by
    refine continuousOn_coordinateFluxIntegrand (fun h0 ↦ by
      linarith [show r - δ ≤ 0 by simpa using h0.2]) fun i j x hx ↦ ?_
    have hD (k l : Fin n) := (((contDiffAt_piLp 2).1 (hshell x hx) k).fderiv_right (m := 1)
      (by norm_num)).clm_apply (contDiffAt_const (c := EuclideanSpace.single l (1 : ℝ)))
    exact (((hD j i).add (hD i j)).fderiv_right (m := 0) (by norm_num)).continuousAt
      |>.continuousWithinAt
  have hcont_F : ContinuousOn (fun s : ℝ ↦ s * ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) s,
      coordinateFluxIntegrand h x ∂μHE[n - 1]) (Icc (r - δ) (r + δ)) := by
    have hsp := hcont_h.setIntegral_sphere (by linarith)
    simp only [finrank_euclideanSpace_fin] at hsp
    exact continuousOn_id.mul hsp
  have hderiv : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
      (r * ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) r,
        coordinateFluxIntegrand h x ∂μHE[n - 1]) r :=
    hcont_F.hasDerivAt_of_eq_add_integral ⟨by linarith, by linarith⟩ fun t ht ↦ by
      rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_Ioo_mul_setIntegral_sphere_fderiv_add_fderiv_eq_zero fun x hx ↦
          hshell x (sdiff_subset_sdiff (closedBall_subset_closedBall ht.2.le) Subset.rfl hx),
        add_zero]
  exact (mul_eq_zero.1 (hderiv.unique (hasDerivAt_const r (0 : ℝ)))).resolve_left hr.ne'

/-- **Vanishing ADM flux of a linearized diffeomorphism.** For any vector field `ξ` of class `C²`
near the sphere of radius `r`, the symmetric derivative `h_{ij} = ∂_i ξ_j + ∂_j ξ_i` has zero
normalized ADM flux at radius `r`. -/
theorem normalizedCoordinateFlux_fderiv_add_fderiv_eq_zero
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hξ : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, ContDiffAt ℝ 2 ξ x) :
    normalizedCoordinateFlux
      (fun z i j ↦ fderiv ℝ (fun y ↦ ξ y j) z (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y ↦ ξ y i) z (EuclideanSpace.single j 1)) r = 0 := by
  rw [normalizedCoordinateFlux_def,
    setIntegral_sphere_coordinateFluxIntegrand_fderiv_add_fderiv_eq_zero hξ, zero_div]

end TauCeti
