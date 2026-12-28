/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Coordinate.Basic
import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.InnerProductSpace.Gram.ChangeOfFamily
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Translation
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Asymptotically Euclidean ends

An asymptotically Euclidean end of order `t` of a Riemannian manifold `M` is a smooth
parametrization `φ` of an open subset of `M` by the exterior `{x ∈ ℝⁿ : R < ‖x‖}`, `n > 0`, of a
closed ball, injective with invertible differential there, such that the coefficients
`g_ij(x) = g(dφ_x eᵢ, dφ_x eⱼ)` of the pulled-back metric in the standard basis satisfy
`|∂^α (g_ij - δ_ij)| ≤ C ‖x‖^(-t-|α|)` for `|α| ≤ 2`. A manifold is finite-ended
asymptotically Euclidean when finitely many, and at least one, such ends have pairwise disjoint
images whose union has compact complement.

These are the asymptotic structures on which the ADM mass and the Riemannian positive mass
theorem are stated: the mass of an end is the limit of a flux integral of the derivatives of the
coefficients `g_ij` over large coordinate spheres, and it exists when `t > (n - 2) / 2` and the
scalar curvature is integrable. The decay is only a condition on the metric; integrability of the
scalar curvature is a separate hypothesis wherever a mass is asserted.

The definitions are predicates on the parametrization and the radius, so that the values of `φ`
inside the ball carry no data. The size of the derivatives is measured by the operator norm of
`iteratedFDeriv`, which is equivalent to the maximum of the partial derivatives `∂^α` with
`|α| = k`.

## Main definitions

* `TauCeti.pullbackMetricCoeff`: the matrix of coefficients `g(dφ_x eᵢ, dφ_x eⱼ)` of the metric
  pulled back along a map from `EuclideanSpace ℝ (Fin n)`, as a `Matrix.gram`.
* `TauCeti.IsAsymptoticallyEuclideanEnd`: `φ` is an asymptotically Euclidean end of order `t`
  on the exterior of the closed ball of radius `R`.
* `TauCeti.IsFiniteEndedAsymptoticallyEuclidean`: a finite nonempty family of such ends with
  pairwise disjoint images and compact remainder.
* `TauCeti.IsAsymptoticallyEuclideanEnd.toPartialDiffeomorph`: an end as a diffeomorphism from
  the exterior of the ball onto its open image.

## Main results

* `TauCeti.norm_mfderiv_sq_eq_sum_pullbackMetricCoeff`: the squared length `‖dφ_x v‖²` is the
  quadratic form `Σᵢⱼ g_ij(x) vᵢ vⱼ` of the pulled-back metric coefficients, and
  `TauCeti.inner_mfderiv_eq_inner_toEuclideanCLM_pullbackMetricCoeff` its polarization
  `⟪dφ_x v, dφ_x w⟫ = Σᵢⱼ vᵢ g_ij(x) wⱼ`.
* `TauCeti.pullbackMetricCoeff_comp_eq_coordinatePullback`: reparametrizing `φ` by a map `ψ`
  differentiable at `x`, when `φ` is manifold-differentiable at `ψ x`, pulls back the metric
  coefficients via `TauCeti.coordinatePullback` (adapted from
  https://github.com/TauCetiProject/TauCeti/pull/59837), and
  `TauCeti.pullbackMetricCoeff_comp_continuousLinearMap` is its entrywise case of a continuous
  linear map.
* `TauCeti.IsAsymptoticallyEuclideanEnd.isOpen_image_of_subset`: an end maps open subsets of the
  exterior of its ball to open subsets of `M`.
* `TauCeti.IsAsymptoticallyEuclideanEnd.toPartialDiffeomorph_symm_apply_apply`,
  `TauCeti.IsAsymptoticallyEuclideanEnd.toPartialDiffeomorph_symm_mem`,
  `TauCeti.IsAsymptoticallyEuclideanEnd.apply_toPartialDiffeomorph_symm_apply`, and
  `TauCeti.IsAsymptoticallyEuclideanEnd.contMDiffAt_toPartialDiffeomorph_symm`: the inverse of an
  end, as a partial diffeomorphism, maps its image back to the exterior of its ball, is a
  two-sided inverse there, and is smooth on its image.
* `TauCeti.IsAsymptoticallyEuclideanEnd.eventually_notMem_image_compl_closedBall`: every point of
  `M` lies outside the image of the exterior of all large balls.
* `TauCeti.IsAsymptoticallyEuclideanEnd.isOpen_image` and
  `TauCeti.IsAsymptoticallyEuclideanEnd.isPathConnected_image`: in dimension at least two, the
  image of an end is open and path-connected.
* `TauCeti.isAsymptoticallyEuclideanEnd_comp_iff` and
  `TauCeti.isFiniteEndedAsymptoticallyEuclidean_comp_iff`: both notions are invariant under
  Riemannian isometries.
* `TauCeti.IsAsymptoticallyEuclideanEnd.congr`: an end only depends on its parametrization on the
  exterior of its ball, and `TauCeti.pullbackMetricCoeff_congr_of_eventuallyEq`: the coefficients
  at a point only depend on the parametrization near that point.
* `TauCeti.pullbackMetricCoeff_comp_add_right`: translating the parametrization translates the
  coefficients.
* `TauCeti.IsAsymptoticallyEuclideanEnd.of_comp`: a map smooth on the exterior of the ball whose
  composite with a local Riemannian isometry is an end is itself an end; this is how ends lift to
  Riemannian coverings. Its lift has the coefficients of the end below
  (`TauCeti.pullbackMetricCoeff_eqOn_of_eqOn_comp`).
* `TauCeti.isAsymptoticallyEuclideanEnd_id` and
  `TauCeti.isFiniteEndedAsymptoticallyEuclidean_id`: the identity parametrization of flat
  Euclidean space of positive dimension is an end of every order, and a finite-ended structure
  with one end.
* `TauCeti.not_isAsymptoticallyEuclideanEnd_two_smul`: the parametrization `x ↦ 2 • x` of flat
  Euclidean space, whose pulled-back coefficients are `4 δ_ij`, is not an end of any positive
  order, although its coefficients are bounded.

## References

* S. Cecchini, R. Zeidler, *The positive mass theorem and distance estimates in the spin
  setting*, arXiv:2108.11972, Definitions 2.1 and 2.3.
* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §8 and §9.
-/

public section

open Bundle Function Manifold Metric Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-! ### Pulled-back metric coefficients -/

variable (I) in
/-- The matrix of coefficients `g_ij(x) = g(dφ_x eᵢ, dφ_x eⱼ)` of the Riemannian metric of `M`
pulled back along a map `φ` from Euclidean space, in the standard basis `eᵢ` of
`EuclideanSpace ℝ (Fin n)`: the Gram matrix of the partial derivatives `dφ_x eᵢ`. -/
def pullbackMetricCoeff (φ : EuclideanSpace ℝ (Fin n) → M) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.gram ℝ fun i ↦
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ x (EuclideanSpace.basisFun (Fin n) ℝ i)

/-- The pulled-back metric coefficients are the Gram matrix of the partial derivatives
`dφ_x eᵢ` for the metric of `M`. -/
theorem pullbackMetricCoeff_def (φ : EuclideanSpace ℝ (Fin n) → M)
    (x : EuclideanSpace ℝ (Fin n)) :
    pullbackMetricCoeff I φ x = Matrix.gram ℝ fun i ↦
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ x (EuclideanSpace.basisFun (Fin n) ℝ i) :=
  (rfl)

/-- An entry of the pulled-back metric coefficients is the inner product of two partial
derivatives. -/
@[simp]
theorem pullbackMetricCoeff_apply (φ : EuclideanSpace ℝ (Fin n) → M)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    pullbackMetricCoeff I φ x i j =
      inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ x (EuclideanSpace.basisFun (Fin n) ℝ i))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ x (EuclideanSpace.basisFun (Fin n) ℝ j)) :=
  (rfl)

/-- The squared length of the image of a vector `v` under the differential of `φ` is the quadratic
form of the pulled-back metric coefficients: `‖dφ_x v‖² = Σᵢⱼ g_ij(x) vᵢ vⱼ`. -/
theorem norm_mfderiv_sq_eq_sum_pullbackMetricCoeff (φ : EuclideanSpace ℝ (Fin n) → M)
    (x v : EuclideanSpace ℝ (Fin n)) :
    ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ x v‖ ^ 2 =
      ∑ i, ∑ j, pullbackMetricCoeff I φ x i j * v i * v j := by
  set L := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ x
  have hv : L v = ∑ i, v i • L (EuclideanSpace.basisFun (Fin n) ℝ i) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
    exact (map_sum L _ _).trans (Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _)
  rw [← real_inner_self_eq_norm_sq, hv, pullbackMetricCoeff_def,
    ← Matrix.star_dotProduct_gram_mulVec, star_trivial]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The inner product of the images of two vectors under the differential of `φ` is the bilinear
form of the pulled-back metric coefficients: `⟪dφ_x v, dφ_x w⟫ = Σᵢⱼ vᵢ g_ij(x) wⱼ`. -/
theorem inner_mfderiv_eq_inner_toEuclideanCLM_pullbackMetricCoeff
    (φ : EuclideanSpace ℝ (Fin n) → M) (x v w : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ x v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ x w) =
      inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (pullbackMetricCoeff I φ x) w) := by
  set L := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ x
  have hL (u : EuclideanSpace ℝ (Fin n)) :
      L u = ∑ i, u i • L (EuclideanSpace.basisFun (Fin n) ℝ i) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u]
    exact (map_sum L _ _).trans (Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _)
  rw [Matrix.inner_toEuclideanCLM, hL v, hL w, pullbackMetricCoeff_def,
    ← Matrix.star_dotProduct_gram_mulVec, star_trivial]

/-- Reparametrizing `φ` by a map `ψ` differentiable at `x` pulls back the metric coefficients by
its coordinate derivative, when `φ` is manifold-differentiable at `ψ x`. -/
theorem pullbackMetricCoeff_comp_eq_coordinatePullback {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → M}
    {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin m)}
    (hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ (ψ x))
    (hψ : DifferentiableAt ℝ ψ x) :
    pullbackMetricCoeff I (φ ∘ ψ) x = coordinatePullback ψ (pullbackMetricCoeff I φ) x := by
  set L := (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ (ψ x)).comp
    (NormedSpace.fromTangentSpace (ψ x)).symm.toContinuousLinearMap
  set J := Matrix.toEuclideanLin.symm (fderiv ℝ ψ x).toLinearMap
  have hvec (p : Fin m) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I (φ ∘ ψ) x (EuclideanSpace.basisFun (Fin m) ℝ p) =
        ∑ k, J.transpose p k • mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ (ψ x)
          (EuclideanSpace.basisFun (Fin n) ℝ k) := by
    have hcomp : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I (φ ∘ ψ) x
        ((NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin m) ℝ p)) =
        L (fderiv ℝ ψ x (EuclideanSpace.single p 1)) := by
      rw [mfderiv_comp x hφ hψ.mdifferentiableAt, mfderiv_eq_fderiv]
      simp [L]
    rw [NormedSpace.fromTangentSpace_symm_apply] at hcomp
    rw [hcomp, L.apply_eq_sum_single]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [L, J, Matrix.toEuclideanLin_symm_apply, NormedSpace.fromTangentSpace_symm_apply]
  rw [pullbackMetricCoeff_def, funext hvec, Matrix.gram_sum_smul,
    coordinatePullback_eq_transpose_mul_mul]
  have hconj : J.transpose.map (starRingEnd ℝ) = J.transpose := by ext; simp
  simp [pullbackMetricCoeff_def, hconj, J]

/-- Composing with a local Riemannian isometry does not change the pulled-back metric
coefficients at a point where the parametrization is differentiable. -/
theorem pullbackMetricCoeff_comp {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {φ : EuclideanSpace ℝ (Fin n) → M} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ x) :
    pullbackMetricCoeff J (f ∘ φ) x = pullbackMetricCoeff I φ x := by
  ext i j
  rw [pullbackMetricCoeff_apply, mfderiv_comp x (hf.mdifferentiableAt (φ x)) hφ]
  exact hf.inner_mfderiv _ _ _

/-- **Pulled-back coefficients in linearly changed coordinates.** For a continuous linear map `L`
from `ℝᵐ` to `ℝⁿ` with matrix `aₖᵢ = (L eᵢ)ₖ`, the metric coefficients pulled back along `φ ∘ L`
at `x` are `g'ᵢⱼ = Σₖₗ aₖᵢ gₖₗ(L x) aₗⱼ`, where `g` are those pulled back along `φ`, when `φ` is
differentiable at `L x`. -/
theorem pullbackMetricCoeff_comp_continuousLinearMap {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {φ : EuclideanSpace ℝ (Fin n) → M} {x : EuclideanSpace ℝ (Fin m)}
    (hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ (L x)) (i j : Fin m) :
    pullbackMetricCoeff I (φ ∘ L) x i j = ∑ k, ∑ l,
      L (EuclideanSpace.single i 1) k * pullbackMetricCoeff I φ (L x) k l *
        L (EuclideanSpace.single j 1) l := by
  rw [pullbackMetricCoeff_comp_eq_coordinatePullback hφ L.differentiableAt,
    coordinatePullback_apply, L.fderiv]

/-- The pulled-back metric coefficients at `x` only depend on the parametrization near `x`. -/
theorem pullbackMetricCoeff_congr_of_eventuallyEq {φ ψ : EuclideanSpace ℝ (Fin n) → M}
    {x : EuclideanSpace ℝ (Fin n)} (h : φ =ᶠ[𝓝 x] ψ) :
    pullbackMetricCoeff I φ x = pullbackMetricCoeff I ψ x := by
  ext i j
  simp only [pullbackMetricCoeff_apply]
  -- The derivative of `φ` at `x` is that of `ψ`, read through the identification
  -- `tangentSpaceCast` of the tangent spaces at the equal points `ψ x` and `φ x`, which is the
  -- identity map by definition.
  congr 1
  · rw [h.eq_of_nhds]
  all_goals rw [h.mfderiv_eq]; rfl

/-- Translating the parametrization translates the pulled-back metric coefficients: the
coefficients of `y ↦ φ (y + c)` at `x` are those of `φ` at `x + c`. -/
theorem pullbackMetricCoeff_comp_add_right (φ : EuclideanSpace ℝ (Fin n) → M)
    (c x : EuclideanSpace ℝ (Fin n)) :
    pullbackMetricCoeff I (fun y ↦ φ (y + c)) x = pullbackMetricCoeff I φ (x + c) := by
  ext i j
  rw [pullbackMetricCoeff_apply, pullbackMetricCoeff_apply, mfderiv_comp_add_right]
  -- The two sides differ only in the base point `(fun y ↦ φ (y + c)) x` of the tangent space
  -- carrying the inner product, which is `φ (x + c)` after beta reduction.
  rfl

/-- If a map `ψ`, differentiable on an open set `s`, lifts `φ` through a local Riemannian isometry
`f` on `s`, that is `f ∘ ψ = φ` on `s`, then `ψ` and `φ` have the same pulled-back metric
coefficients on `s`. -/
theorem pullbackMetricCoeff_eqOn_of_eqOn_comp {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {ψ : EuclideanSpace ℝ (Fin n) → M} {φ : EuclideanSpace ℝ (Fin n) → N}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s)
    (hψ : MDifferentiableOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ψ s) (h : EqOn (f ∘ ψ) φ s) :
    EqOn (pullbackMetricCoeff I ψ) (pullbackMetricCoeff J φ) s := fun _ hx ↦
  (pullbackMetricCoeff_comp hf (hψ.mdifferentiableAt (hs.mem_nhds hx))).symm.trans
    (pullbackMetricCoeff_congr_of_eventuallyEq (eventuallyEq_of_mem (hs.mem_nhds hx) h))

/-- For a map into a real inner product space with its flat metric, the pulled-back metric
coefficients are the Gram matrix of the partial derivatives `∂ᵢφ = Dφ(x) eᵢ`. -/
theorem pullbackMetricCoeff_eq_gram_fderiv {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] (φ : EuclideanSpace ℝ (Fin n) → G) (x : EuclideanSpace ℝ (Fin n)) :
    pullbackMetricCoeff 𝓘(ℝ, G) φ x =
      Matrix.gram ℝ fun i ↦ fderiv ℝ φ x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  ext i j
  rw [pullbackMetricCoeff_apply, Matrix.gram_apply, Manifold.inner_tangentSpace_vectorSpace]
  -- Read each partial derivative in `G` as the vector-valued derivative, then as `fderiv`.
  congr 1 <;> exact (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ _ _).symm.trans
    (mvfderiv_eq_fderiv_apply _ _ _)

/-- For the flat metric of Euclidean space, the coefficients pulled back along the identity are
the identity matrix. -/
@[simp]
theorem pullbackMetricCoeff_id (x : EuclideanSpace ℝ (Fin n)) :
    pullbackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) id x = 1 := by
  rw [pullbackMetricCoeff_eq_gram_fderiv, fderiv_id]
  exact Matrix.gram_eq_one_iff_orthonormal.2 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal

/-! ### Asymptotically Euclidean ends -/

variable (I) in
/-- `φ` is an **asymptotically Euclidean end** of order `t` of `M`, parametrized by the exterior
`{x | R < ‖x‖}` of the closed ball of radius `R > 0` in `EuclideanSpace ℝ (Fin n)` with `n > 0`,
so that this exterior is nonempty: on that open set `φ` is smooth and injective with invertible
differential, the pulled-back metric coefficients `g_ij` are `C²`, and for some constant `C` the
derivatives of order `k ≤ 2` of the entries `g_ij - δ_ij` of `g - 1` are bounded by
`C ‖x‖^(-t-k)`.

Only the decay of the metric is asked for; integrability of the scalar curvature, needed for the
mass to exist, is a separate hypothesis. The `C²` regularity of the coefficients is automatic for a
smooth metric, and is asked for since a `RiemannianBundle` alone carries no regularity. The values
of `φ` on the closed ball are irrelevant. -/
structure IsAsymptoticallyEuclideanEnd (t R : ℝ) (φ : EuclideanSpace ℝ (Fin n) → M) : Prop where
  /-- The radius of the excised ball is positive. -/
  radius_pos : 0 < R
  /-- The dimension of the parametrizing space is positive, so the exterior of the ball is
  nonempty. -/
  dim_pos : 0 < n
  /-- The parametrization is smooth on the exterior of the ball. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ φ (closedBall 0 R)ᶜ
  /-- The parametrization is injective on the exterior of the ball. -/
  injOn : InjOn φ (closedBall 0 R)ᶜ
  /-- The differential of the parametrization is invertible on the exterior of the ball. -/
  isInvertible_mfderiv (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ (closedBall 0 R)ᶜ) :
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ x).IsInvertible
  /-- The pulled-back metric coefficients are twice continuously differentiable on the exterior
  of the ball. -/
  contDiffOn_pullbackMetricCoeff (i j : Fin n) :
    ContDiffOn ℝ 2 (pullbackMetricCoeff I φ · i j) (closedBall 0 R)ᶜ
  /-- The derivatives of order `k ≤ 2` of `g_ij - δ_ij` decay like `‖x‖^(-t-k)`. -/
  exists_norm_iteratedFDeriv_le : ∃ C : ℝ, ∀ k ≤ 2, ∀ (i j : Fin n),
    ∀ x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, ‖iteratedFDeriv ℝ k
      (fun y ↦ (pullbackMetricCoeff I φ y - 1) i j) x‖ ≤
        C * ‖x‖ ^ (-t - k)

namespace IsAsymptoticallyEuclideanEnd

variable {t R : ℝ} {φ : EuclideanSpace ℝ (Fin n) → M}

/-- An end parametrized by the exterior of a ball is also an end on the exterior of every larger
ball. -/
theorem mono_radius (h : IsAsymptoticallyEuclideanEnd I t R φ) {R' : ℝ} (hR : R ≤ R') :
    IsAsymptoticallyEuclideanEnd I t R' φ := by
  have hsub : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R')ᶜ ⊆ (closedBall 0 R)ᶜ :=
    compl_subset_compl.2 (closedBall_subset_closedBall hR)
  obtain ⟨C, hC⟩ := h.exists_norm_iteratedFDeriv_le
  exact
    { radius_pos := h.radius_pos.trans_le hR
      dim_pos := h.dim_pos
      contMDiffOn := h.contMDiffOn.mono hsub
      injOn := h.injOn.mono hsub
      isInvertible_mfderiv := fun x hx ↦ h.isInvertible_mfderiv x (hsub hx)
      contDiffOn_pullbackMetricCoeff := fun i j ↦ (h.contDiffOn_pullbackMetricCoeff i j).mono hsub
      exists_norm_iteratedFDeriv_le :=
        ⟨C, fun k hk i j x hx ↦ hC k hk i j x (hsub hx)⟩ }

/-- An end of order `t` is an end of every smaller order. -/
theorem mono_order (h : IsAsymptoticallyEuclideanEnd I t R φ) {t' : ℝ} (ht : t' ≤ t) :
    IsAsymptoticallyEuclideanEnd I t' R φ := by
  obtain ⟨C, hC⟩ := h.exists_norm_iteratedFDeriv_le
  refine
    { h with
      exists_norm_iteratedFDeriv_le := ⟨|C| * R ^ (t' - t), fun k hk i j x hx ↦ ?_⟩ }
  have hxR : R < ‖x‖ := by simpa using hx
  have hx0 : 0 < ‖x‖ := h.radius_pos.trans hxR
  -- Split `‖x‖^(-t-k)` as `‖x‖^(t'-t) ‖x‖^(-t'-k)` and bound the first factor by `R^(t'-t)`.
  calc _ ≤ C * ‖x‖ ^ (-t - k) := hC k hk i j x hx
    _ ≤ |C| * (‖x‖ ^ (t' - t) * ‖x‖ ^ (-t' - k)) := by
      rw [← Real.rpow_add hx0, show t' - t + (-t' - k) = -t - k by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hx0.le _)
    _ ≤ |C| * (R ^ (t' - t) * ‖x‖ ^ (-t' - k)) := by
      gcongr ?_ * (?_ * _)
      exact Real.rpow_le_rpow_of_nonpos h.radius_pos hxR.le (sub_nonpos.2 ht)
    _ = |C| * R ^ (t' - t) * ‖x‖ ^ (-t' - k) := (mul_assoc _ _ _).symm

/-- The metric coefficients of an end are differentiable at infinity. -/
theorem eventually_differentiableAt_pullbackMetricCoeff (h : IsAsymptoticallyEuclideanEnd I t R φ) :
    ∀ᶠ x in Bornology.cobounded _, ∀ i j,
      DifferentiableAt ℝ (fun y ↦ pullbackMetricCoeff I φ y i j) x := by
  filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop R)] with x hx i j
  exact ((h.contDiffOn_pullbackMetricCoeff i j).contDiffAt
    (isClosed_closedBall.isOpen_compl.mem_nhds (by simpa using hx))).differentiableAt
      (by norm_num)

/-- The image of an end is nonempty, since the exterior of a ball in positive dimension is. -/
theorem nonempty_image (h : IsAsymptoticallyEuclideanEnd I t R φ) :
    (φ '' (closedBall 0 R)ᶜ).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, h.dim_pos⟩⟩
  obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm ℝ (EuclideanSpace ℝ (Fin n)) R
  exact ⟨φ x, x, by simpa using hx, rfl⟩

/-- Every point of `M` lies outside the image of the exterior of all large balls: by injectivity
of the end, a point `φ z` of its image is not the image of a point outside the ball of radius
`‖z‖`. -/
theorem eventually_notMem_image_compl_closedBall (h : IsAsymptoticallyEuclideanEnd I t R φ)
    (p : M) : ∀ᶠ a in atTop, p ∉ φ '' (closedBall 0 a)ᶜ := by
  by_cases hp : p ∈ φ '' (closedBall 0 R)ᶜ
  · obtain ⟨z, hz, rfl⟩ := hp
    filter_upwards [eventually_ge_atTop ‖z‖] with a ha ⟨y, hy, hyz⟩
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy hz
    have hyR : y ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ := by
      simpa using hz.trans (ha.trans_lt hy)
    rw [h.injOn hyR (by simpa using hz) hyz] at hy
    linarith
  · filter_upwards [eventually_ge_atTop R] with a ha
    exact fun hpa ↦ hp (image_mono (compl_subset_compl.2 (closedBall_subset_closedBall ha)) hpa)

/-- An end is a local diffeomorphism on the exterior of its ball, by the inverse function
theorem. -/
theorem isLocalDiffeomorphOn [IsManifold I ∞ M] (h : IsAsymptoticallyEuclideanEnd I t R φ) :
    IsLocalDiffeomorphOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ φ (closedBall 0 R)ᶜ := by
  rintro ⟨x, hx⟩
  obtain ⟨e, he⟩ := h.isInvertible_mfderiv x hx
  exact isLocalDiffeomorphAt_of_mfderiv_eq h.contMDiffOn isClosed_closedBall.isOpen_compl hx
    BoundarylessManifold.isInteriorPoint (by simp) he

/-- The image of an open subset of the exterior of the ball of an end is open. -/
theorem isOpen_image_of_subset [IsManifold I ∞ M] (h : IsAsymptoticallyEuclideanEnd I t R φ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hUR : U ⊆ (closedBall 0 R)ᶜ) :
    IsOpen (φ '' U) :=
  (h.isLocalDiffeomorphOn.isLocalHomeomorphOn.mono hUR).isOpen_image hU

/-- The image of an end is open. -/
theorem isOpen_image [IsManifold I ∞ M] (h : IsAsymptoticallyEuclideanEnd I t R φ) :
    IsOpen (φ '' (closedBall 0 R)ᶜ) :=
  h.isOpen_image_of_subset isClosed_closedBall.isOpen_compl subset_rfl

/-- An end as a diffeomorphism from the exterior of its ball onto its open image. -/
def toPartialDiffeomorph [IsManifold I ∞ M] (h : IsAsymptoticallyEuclideanEnd I t R φ) :
    PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (EuclideanSpace ℝ (Fin n)) M ∞ :=
  h.isLocalDiffeomorphOn.partialDiffeomorphOfInjOn isClosed_closedBall.isOpen_compl h.injOn

/-- The source of an end, as a partial diffeomorphism, is the exterior of its ball. -/
@[simp]
theorem toPartialDiffeomorph_source [IsManifold I ∞ M]
    (h : IsAsymptoticallyEuclideanEnd I t R φ) :
    h.toPartialDiffeomorph.source = (closedBall 0 R)ᶜ :=
  h.isLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source _ _

/-- The target of an end, as a partial diffeomorphism, is its image. -/
@[simp]
theorem toPartialDiffeomorph_target [IsManifold I ∞ M]
    (h : IsAsymptoticallyEuclideanEnd I t R φ) :
    h.toPartialDiffeomorph.target = φ '' (closedBall 0 R)ᶜ :=
  h.isLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target _ _

/-- An end, as a partial diffeomorphism, evaluates as its parametrization. -/
@[simp]
theorem coe_toPartialDiffeomorph [IsManifold I ∞ M]
    (h : IsAsymptoticallyEuclideanEnd I t R φ) : ⇑h.toPartialDiffeomorph = φ :=
  h.isLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _

/-- The inverse of an end, as a partial diffeomorphism, undoes the end on the exterior of its
ball. -/
theorem toPartialDiffeomorph_symm_apply_apply [IsManifold I ∞ M]
    (h : IsAsymptoticallyEuclideanEnd I t R φ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (closedBall 0 R)ᶜ) : h.toPartialDiffeomorph.symm (φ y) = y := by
  simpa using h.toPartialDiffeomorph.left_inv (x := y) (by simpa using hy)

/-- The inverse of an end, as a partial diffeomorphism, maps its image into the exterior of its
ball. -/
theorem toPartialDiffeomorph_symm_mem [IsManifold I ∞ M]
    (h : IsAsymptoticallyEuclideanEnd I t R φ) {p : M}
    (hp : p ∈ φ '' (closedBall 0 R)ᶜ) :
    h.toPartialDiffeomorph.symm p ∈ (closedBall 0 R)ᶜ := by
  simpa using h.toPartialDiffeomorph.map_target (by simpa using hp)

/-- Applying an end to its inverse recovers every point of its image. -/
theorem apply_toPartialDiffeomorph_symm_apply [IsManifold I ∞ M]
    (h : IsAsymptoticallyEuclideanEnd I t R φ) {p : M}
    (hp : p ∈ φ '' (closedBall 0 R)ᶜ) :
    φ (h.toPartialDiffeomorph.symm p) = p := by
  simpa using h.toPartialDiffeomorph.right_inv (by simpa using hp)

/-- The inverse of an end, as a partial diffeomorphism, is smooth at every point of its image. -/
theorem contMDiffAt_toPartialDiffeomorph_symm [IsManifold I ∞ M]
    (h : IsAsymptoticallyEuclideanEnd I t R φ) {p : M}
    (hp : p ∈ φ '' (closedBall 0 R)ᶜ) :
    ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ h.toPartialDiffeomorph.symm p :=
  h.toPartialDiffeomorph.symm.contMDiffOn.contMDiffAt (by
    rwa [PartialDiffeomorph.symm_toPartialEquiv, PartialEquiv.symm_source,
      toPartialDiffeomorph_target, h.isOpen_image.mem_nhds_iff])

/-- In dimension at least two the image of an end is path-connected, as the image of the
path-connected exterior of a ball. -/
theorem isPathConnected_image (h : IsAsymptoticallyEuclideanEnd I t R φ) (hn : 1 < n) :
    IsPathConnected (φ '' (closedBall 0 R)ᶜ) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  exact (isPathConnected_compl_closedBall hrank 0 R).image' h.contMDiffOn.continuousOn

/-- An end transfers to any map that is smooth and injective with invertible differential on the
exterior of the same ball, and whose pulled-back metric coefficients there are those of the end. -/
theorem of_eqOn_pullbackMetricCoeff (h : IsAsymptoticallyEuclideanEnd I t R φ)
    {ψ : EuclideanSpace ℝ (Fin n) → N}
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J ∞ ψ (closedBall 0 R)ᶜ)
    (hinj : InjOn ψ (closedBall 0 R)ᶜ)
    (hinv : ∀ x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J ψ x).IsInvertible)
    (hcoeff : EqOn (pullbackMetricCoeff J ψ) (pullbackMetricCoeff I φ) (closedBall 0 R)ᶜ) :
    IsAsymptoticallyEuclideanEnd J t R ψ := by
  obtain ⟨C, hC⟩ := h.exists_norm_iteratedFDeriv_le
  refine
    { radius_pos := h.radius_pos
      dim_pos := h.dim_pos
      contMDiffOn := hψ
      injOn := hinj
      isInvertible_mfderiv := hinv
      contDiffOn_pullbackMetricCoeff := fun i j ↦
        (h.contDiffOn_pullbackMetricCoeff i j).congr fun _ hy ↦
          congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j) (hcoeff hy)
      exists_norm_iteratedFDeriv_le := ⟨C, fun k hk i j x hx ↦ ?_⟩ }
  -- The coefficients of `ψ` and of `φ` agree on the open exterior, hence near each of its points.
  have hev : (fun y ↦ (pullbackMetricCoeff J ψ y - 1) i j) =ᶠ[𝓝 x]
      fun y ↦ (pullbackMetricCoeff I φ y - 1) i j := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    exact congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (A - 1) i j) (hcoeff hy)
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  exact hC k hk i j x hx

/-- An end is differentiable at each point of the exterior of its ball. -/
theorem mdifferentiableAt (h : IsAsymptoticallyEuclideanEnd I t R φ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (closedBall 0 R)ᶜ) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ x :=
  (h.contMDiffOn.contMDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds hx)).mdifferentiableAt
    (by simp)

/-- An end only depends on its parametrization on the exterior of its ball: a map agreeing with
an end there is an end of the same order. -/
theorem congr (h : IsAsymptoticallyEuclideanEnd I t R φ) {ψ : EuclideanSpace ℝ (Fin n) → M}
    (hψ : EqOn φ ψ (closedBall 0 R)ᶜ) : IsAsymptoticallyEuclideanEnd I t R ψ := by
  have hev (x) (hx : x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ) : φ =ᶠ[𝓝 x] ψ :=
    eventuallyEq_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx) hψ
  refine h.of_eqOn_pullbackMetricCoeff (h.contMDiffOn.congr fun x hx ↦ (hψ hx).symm)
    (h.injOn.congr hψ) (fun x hx ↦ ?_)
    fun x hx ↦ (pullbackMetricCoeff_congr_of_eventuallyEq (hev x hx)).symm
  rw [(hev x hx).symm.mfderiv_eq]
  exact ContinuousLinearMap.isInvertible_equiv_comp.2 (h.isInvertible_mfderiv x hx)

/-- Composing an end with a local Riemannian isometry that is injective on its image gives an end
of the same order. -/
theorem comp {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    (hinj : InjOn f (φ '' (closedBall 0 R)ᶜ)) (h : IsAsymptoticallyEuclideanEnd I t R φ) :
    IsAsymptoticallyEuclideanEnd J t R (f ∘ φ) := by
  refine h.of_eqOn_pullbackMetricCoeff (hf.contMDiff.comp_contMDiffOn h.contMDiffOn)
    (hinj.comp h.injOn (mapsTo_image _ _)) (fun x hx ↦ ?_)
    fun x hx ↦ pullbackMetricCoeff_comp hf (h.mdifferentiableAt hx)
  rw [mfderiv_comp x (hf.mdifferentiableAt (φ x)) (h.mdifferentiableAt hx)]
  exact (hf.isInvertible_mfderiv (φ x)).comp (h.isInvertible_mfderiv x hx)

/-- Conversely, a map smooth on the exterior of the ball whose composite with a local Riemannian
isometry is an end is itself an end of the same order. -/
theorem of_comp {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {ψ : EuclideanSpace ℝ (Fin n) → M}
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ ψ (closedBall 0 R)ᶜ)
    (h : IsAsymptoticallyEuclideanEnd J t R (f ∘ ψ)) : IsAsymptoticallyEuclideanEnd I t R ψ := by
  have hdiff (x) (hx : x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ) :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ψ x :=
    (hψ.contMDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds hx)).mdifferentiableAt (by simp)
  refine h.of_eqOn_pullbackMetricCoeff hψ h.injOn.of_comp (fun x hx ↦ ?_)
    fun x hx ↦ (pullbackMetricCoeff_comp hf (hdiff x hx)).symm
  have hcomp := h.isInvertible_mfderiv x hx
  rw [mfderiv_comp x (hf.mdifferentiableAt (ψ x)) (hdiff x hx)] at hcomp
  obtain ⟨A, hA⟩ := hf.isInvertible_mfderiv (ψ x)
  rw [← hA] at hcomp
  exact ContinuousLinearMap.isInvertible_equiv_comp.1 hcomp

end IsAsymptoticallyEuclideanEnd

/-- Composing with a Riemannian isometry neither creates nor destroys asymptotically Euclidean
ends. -/
theorem isAsymptoticallyEuclideanEnd_comp_iff (Φ : RiemannianIsometry I J M N) {t R : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → M} :
    IsAsymptoticallyEuclideanEnd J t R (Φ ∘ φ) ↔ IsAsymptoticallyEuclideanEnd I t R φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp Φ.isLocalRiemannianIsometry Φ.injective.injOn⟩
  have h' := h.comp Φ.symm.isLocalRiemannianIsometry Φ.symm.injective.injOn
  rwa [← comp_assoc, Φ.symm_comp_self, id_comp] at h'

/-- The identity parametrization of flat Euclidean space is an asymptotically Euclidean end of
every order on the exterior of every ball, in positive dimension: its coefficients are exactly
`δ_ij`. -/
theorem isAsymptoticallyEuclideanEnd_id (hn : 0 < n) (t : ℝ) {R : ℝ} (hR : 0 < R) :
    IsAsymptoticallyEuclideanEnd 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) t R
      (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) where
  radius_pos := hR
  dim_pos := hn
  contMDiffOn := contMDiffOn_id
  injOn := injOn_id _
  isInvertible_mfderiv x _ := by
    rw [mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  contDiffOn_pullbackMetricCoeff i j := by
    simpa only [pullbackMetricCoeff_id] using contDiffOn_const
  exists_norm_iteratedFDeriv_le := ⟨0, fun k _ i j x _ ↦ by
    simp only [pullbackMetricCoeff_id, sub_self, Matrix.zero_apply, zero_mul]
    rw [← Pi.zero_def, iteratedFDeriv_zero]
    simp⟩

/-- The pulled-back coefficients of the dilation `x ↦ 2 • x` of flat Euclidean space are
`4 δ_ij`. -/
private theorem pullbackMetricCoeff_two_smul (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    pullbackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun y ↦ (2 : ℝ) • y) x i j =
      4 * if i = j then 1 else 0 := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) • y)
      ((2 : ℝ) • ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).const_smul (2 : ℝ)
  rw [pullbackMetricCoeff_eq_gram_fderiv, hd.fderiv, Matrix.gram_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq]
  rw [real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i j]
  ring

/-- The dilation `x ↦ 2 • x` of flat Euclidean space is not an asymptotically Euclidean end of
any positive order: its coefficients `4 δ_ij` are bounded, but `g_ii - 1 = 3` does not
decay. -/
theorem not_isAsymptoticallyEuclideanEnd_two_smul {t : ℝ} (ht : 0 < t) (R : ℝ) :
    ¬ IsAsymptoticallyEuclideanEnd 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) t R
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) • y) := by
  intro h
  obtain ⟨C, hC⟩ := h.exists_norm_iteratedFDeriv_le
  let i : Fin n := ⟨0, h.dim_pos⟩
  -- For large `s`, the point `s • eᵢ` lies outside the ball and `C s^(-t) < 3`.
  obtain ⟨s, hsR, hs0, hsC⟩ := (eventually_gt_atTop R).and ((eventually_gt_atTop 0).and
    (((tendsto_rpow_neg_atTop ht).const_mul C).eventually
      (gt_mem_nhds (show C * 0 < 3 by norm_num)))) |>.exists
  have hnorm : ‖s • EuclideanSpace.basisFun (Fin n) ℝ i‖ = s := by
    rw [norm_smul, (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i, mul_one,
      Real.norm_of_nonneg hs0.le]
  have h0 := hC 0 (by norm_num) i i (s • EuclideanSpace.basisFun (Fin n) ℝ i)
    (by rwa [mem_compl_iff, mem_closedBall_zero_iff, not_le, hnorm])
  rw [norm_iteratedFDeriv_zero, Matrix.sub_apply, pullbackMetricCoeff_two_smul, Matrix.one_apply,
    hnorm] at h0
  norm_num at h0 hsC
  linarith

/-! ### Finite-ended asymptotically Euclidean manifolds -/

variable (I) in
/-- `M` is **finite-ended asymptotically Euclidean** of order `t` with the ends `φ e`, indexed by
a finite nonempty type, on the exteriors of the balls of radii `R e`: each `φ e` is an
asymptotically Euclidean end of order `t`, their images are pairwise disjoint, and the complement
of the union of their images is compact. -/
structure IsFiniteEndedAsymptoticallyEuclidean {ι : Type*} (t : ℝ) (R : ι → ℝ)
    (φ : ι → EuclideanSpace ℝ (Fin n) → M) : Prop where
  /-- There are finitely many ends. -/
  finite : Finite ι
  /-- There is at least one end. -/
  nonempty : Nonempty ι
  /-- Each parametrization is an asymptotically Euclidean end of order `t`. -/
  isAsymptoticallyEuclideanEnd (e : ι) : IsAsymptoticallyEuclideanEnd I t (R e) (φ e)
  /-- The images of distinct ends are disjoint. -/
  pairwise_disjoint :
    Pairwise fun e e' ↦ Disjoint (φ e '' (closedBall 0 (R e))ᶜ) (φ e' '' (closedBall 0 (R e'))ᶜ)
  /-- The complement of the union of the images of the ends is compact. -/
  isCompact_compl_iUnion : IsCompact (⋃ e, φ e '' (closedBall 0 (R e))ᶜ)ᶜ

namespace IsFiniteEndedAsymptoticallyEuclidean

variable {ι : Type*} {t : ℝ} {R : ι → ℝ} {φ : ι → EuclideanSpace ℝ (Fin n) → M}

/-- A finite-ended structure of order `t` is one of every smaller order. -/
theorem mono_order (h : IsFiniteEndedAsymptoticallyEuclidean I t R φ) {t' : ℝ} (ht : t' ≤ t) :
    IsFiniteEndedAsymptoticallyEuclidean I t' R φ :=
  { h with
    isAsymptoticallyEuclideanEnd := fun e ↦ (h.isAsymptoticallyEuclideanEnd e).mono_order ht }

/-- Composing every end with a Riemannian isometry gives a finite-ended structure of the same
order on the target. -/
theorem comp (Φ : RiemannianIsometry I J M N) (h : IsFiniteEndedAsymptoticallyEuclidean I t R φ) :
    IsFiniteEndedAsymptoticallyEuclidean J t R (fun e ↦ Φ ∘ φ e) where
  finite := h.finite
  nonempty := h.nonempty
  isAsymptoticallyEuclideanEnd e := (isAsymptoticallyEuclideanEnd_comp_iff Φ).2
    (h.isAsymptoticallyEuclideanEnd e)
  pairwise_disjoint e e' hee' := by
    simp only [image_comp]
    exact (disjoint_image_iff (EquivLike.injective Φ)).2 (h.pairwise_disjoint hee')
  isCompact_compl_iUnion := by
    rw [show (⋃ e, (Φ ∘ φ e) '' (closedBall 0 (R e))ᶜ) =
        Φ '' ⋃ e, φ e '' (closedBall 0 (R e))ᶜ by simp only [image_comp, image_iUnion],
      ← image_compl_eq (EquivLike.bijective Φ)]
    exact h.isCompact_compl_iUnion.image Φ.mdifferentiable.continuous

end IsFiniteEndedAsymptoticallyEuclidean

/-- Composing every end with a Riemannian isometry neither creates nor destroys finite-ended
asymptotically Euclidean structures. -/
theorem isFiniteEndedAsymptoticallyEuclidean_comp_iff (Φ : RiemannianIsometry I J M N) {ι : Type*}
    {t : ℝ} {R : ι → ℝ} {φ : ι → EuclideanSpace ℝ (Fin n) → M} :
    IsFiniteEndedAsymptoticallyEuclidean J t R (fun e ↦ Φ ∘ φ e) ↔
      IsFiniteEndedAsymptoticallyEuclidean I t R φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp Φ⟩
  have h' := h.comp Φ.symm
  simp only [← comp_assoc, Φ.symm_comp_self, id_comp] at h'
  exact h'

/-- Flat Euclidean space of positive dimension, with the identity parametrization of the exterior
of a ball of positive radius as its only end, is finite-ended asymptotically Euclidean of every
order. -/
theorem isFiniteEndedAsymptoticallyEuclidean_id (hn : 0 < n) (t : ℝ) {R : ℝ} (hR : 0 < R) :
    IsFiniteEndedAsymptoticallyEuclidean 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) t (fun _ : Unit ↦ R)
      (fun _ ↦ (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) where
  finite := inferInstance
  nonempty := inferInstance
  isAsymptoticallyEuclideanEnd _ := isAsymptoticallyEuclideanEnd_id hn t hR
  pairwise_disjoint e e' hee' := (hee' (Subsingleton.elim e e')).elim
  isCompact_compl_iUnion := by
    simpa only [iUnion_const, image_id, compl_compl] using isCompact_closedBall 0 R

end TauCeti
