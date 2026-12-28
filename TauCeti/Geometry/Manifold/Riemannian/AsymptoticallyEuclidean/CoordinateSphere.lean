/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Decay
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Determinant
import TauCeti.Analysis.InnerProductSpace.UnitVector

/-!
# Unit normals and area densities of coordinate spheres

Let `A` be the matrix of coefficients of a Riemannian metric `g(v, w) = ⟪v, A w⟫` on `ℝⁿ` at a
point `x ≠ 0`, for instance the pulled-back metric coefficients `TauCeti.pullbackMetricCoeff` of
an asymptotically Euclidean end. The coordinate sphere through `x` is the level set of `|x|`, so
its tangent space at `x` is `x^⊥` and its `g`-normal direction is that of the `g`-gradient
`A⁻¹ x / |x|` of `|x|`. This file defines

* `TauCeti.coordinateSphereNormal A x = A⁻¹ x / √⟪x, A⁻¹ x⟫`, the outward `g`-unit normal of the
  coordinate sphere at `x`;
* `TauCeti.coordinateSphereAreaDensity A x = √(det A) √⟪x, A⁻¹ x⟫ / |x|`, the density of the
  `g`-area of the coordinate sphere with respect to its Euclidean area.

For the Euclidean metric they are the radial unit vector `x / |x|` and `1`
(`TauCeti.coordinateSphereNormal_one`, `TauCeti.coordinateSphereAreaDensity_one`).

## Characterizations

For positive definite `A` and `x ≠ 0`, the normal is a `g`-unit vector
(`TauCeti.inner_coordinateSphereNormal_toEuclideanCLM`), `g`-orthogonal to every vector tangent
to the sphere (`TauCeti.inner_toEuclideanCLM_coordinateSphereNormal_eq_zero`, since `A N` is a
multiple of `x` by `TauCeti.toEuclideanCLM_coordinateSphereNormal`), and points
outwards (`TauCeti.inner_coordinateSphereNormal_pos`), and for invertible `A` it is the only
vector with these three properties (`TauCeti.eq_coordinateSphereNormal`). Pushed forward by the
differential of a parametrization `φ` of a Riemannian manifold, it is a unit vector orthogonal to
the image of the sphere (`TauCeti.norm_mfderiv_coordinateSphereNormal`,
`TauCeti.inner_mfderiv_coordinateSphereNormal_eq_zero`).

The `g`-area form of the sphere is the contraction `ι_N dV_g` of the Riemannian volume form
`dV_g = √(det A) dx` with the unit normal `N`, and its Euclidean area form is `ι_{x/|x|} dx`. On
tangent vectors the first is the area density times the second
(`TauCeti.sqrt_det_mul_det_update_coordinateSphereNormal`): the area density is the ratio of the
two area forms.

## Decay on an asymptotically Euclidean end

If the entries of `g - 1` are symbols of negative order `ℓ` at infinity, then so are the
deviations `N - x / |x|` of the unit normal and `σ - 1` of the area density from their Euclidean
values (`TauCeti.isSymbolAtInfinity_coordinateSphereNormal_sub`,
`TauCeti.isSymbolAtInfinity_coordinateSphereAreaDensity_sub_one`). The radial unit vector
`x / |x|` is homogeneous of degree `0`, hence a symbol of order `0`, and `N` and `σ` are smooth
functions of `g⁻¹ - 1`, `√(det g) - 1` and `x / |x|`. For an asymptotically Euclidean end of order
`t > 0`, the unit normals and area densities of its coordinate spheres therefore differ from the
Euclidean ones by `O₂(|x|^(-t))`
(`TauCeti.IsAsymptoticallyEuclideanEnd.isSymbolAtInfinity_coordinateSphereNormal_sub`,
`TauCeti.IsAsymptoticallyEuclideanEnd.isSymbolAtInfinity_coordinateSphereAreaDensity_sub_one`).

## References

* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §8 and §9.
* S. Cecchini, R. Zeidler, *The positive mass theorem and distance estimates in the spin
  setting*, arXiv:2108.11972, proof of Proposition 2.5.
-/

public section

noncomputable section

open Asymptotics Bornology Bundle Filter Function Manifold Module Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Definitions -/

/-- The outward unit normal at `x`, for the metric `g(v, w) = ⟪v, A w⟫` with coefficient matrix
`A`, of the coordinate sphere through `x`: the vector `A⁻¹ x / √⟪x, A⁻¹ x⟫`, the `g`-gradient of
`|x|` normalized to `g`-length one. -/
def coordinateSphereNormal (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (√⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x⟫)⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x

/-- The area density at `x`, for the metric `g(v, w) = ⟪v, A w⟫` with coefficient matrix `A`, of
the coordinate sphere through `x` with respect to its Euclidean area: `√(det A) √⟪x, A⁻¹ x⟫ / |x|`,
the volume density `√(det A)` times the Euclidean component `⟪N, x / |x|⟫` of the unit normal
`N`. -/
def coordinateSphereAreaDensity (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  √A.det * √⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x⟫ / ‖x‖

/-- The unit normal of the coordinate sphere through `x` is `A⁻¹ x / √⟪x, A⁻¹ x⟫`. -/
theorem coordinateSphereNormal_def (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    coordinateSphereNormal A x =
      (√⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x⟫)⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x :=
  (rfl)

/-- The area density of the coordinate sphere through `x` is `√(det A) √⟪x, A⁻¹ x⟫ / |x|`. -/
theorem coordinateSphereAreaDensity_def (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    coordinateSphereAreaDensity A x = √A.det * √⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x⟫ / ‖x‖ :=
  (rfl)

/-- For the Euclidean metric, the unit normal of the coordinate sphere through `x` is the radial
unit vector `x / |x|`. -/
@[simp]
theorem coordinateSphereNormal_one (x : EuclideanSpace ℝ ι) :
    coordinateSphereNormal 1 x = ‖x‖⁻¹ • x := by
  simp [coordinateSphereNormal]

/-- For the Euclidean metric, the area density of a coordinate sphere is `1`. -/
theorem coordinateSphereAreaDensity_one {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    coordinateSphereAreaDensity 1 x = 1 := by
  simp [coordinateSphereAreaDensity, hx]

/-- The unit normal of a coordinate sphere for fixed coefficients `A` only depends on the direction
of `x`. -/
theorem coordinateSphereNormal_smul (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) {c : ℝ}
    (hc : 0 < c) : coordinateSphereNormal A (c • x) = coordinateSphereNormal A x := by
  simp only [coordinateSphereNormal, map_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg c),
    Real.sqrt_mul_self hc.le, mul_inv, smul_smul]
  rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- The area density of a coordinate sphere for fixed coefficients `A` only depends on the line
through `x`. -/
theorem coordinateSphereAreaDensity_smul (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) {c : ℝ}
    (hc : c ≠ 0) : coordinateSphereAreaDensity A (c • x) = coordinateSphereAreaDensity A x := by
  simp only [coordinateSphereAreaDensity, map_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg c),
    Real.sqrt_mul_self_eq_abs, norm_smul, Real.norm_eq_abs]
  rw [mul_comm _ |c|, mul_assoc |c|, mul_div_mul_left _ _ (abs_ne_zero.2 hc)]

/-! ### Characterizations -/

section Characterization

variable {A : Matrix ι ι ℝ} {x : EuclideanSpace ℝ ι}

/-- The Euclidean component of the unit normal along `x` is `√⟪x, A⁻¹ x⟫`. -/
theorem inner_coordinateSphereNormal_self (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪coordinateSphereNormal A x, x⟫ = √⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x⟫ := by
  rw [coordinateSphereNormal, real_inner_smul_left, real_inner_comm, inv_mul_eq_div,
    Real.div_sqrt]

/-- **The unit normal points outwards**: its Euclidean component along `x` is positive. -/
theorem inner_coordinateSphereNormal_pos (hA : A.PosDef) (hx : x ≠ 0) :
    0 < ⟪coordinateSphereNormal A x, x⟫ := by
  rw [inner_coordinateSphereNormal_self, Real.sqrt_pos, Matrix.inner_toEuclideanCLM]
  simpa using hA.inv.dotProduct_mulVec_pos (x := WithLp.ofLp x) (by simpa using hx)

/-- The metric `A` maps the unit normal to `x / √⟪x, A⁻¹ x⟫`: the `g`-dual of the unit normal is
a multiple of `x`. -/
theorem toEuclideanCLM_coordinateSphereNormal (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A (coordinateSphereNormal A x) =
      (√⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x⟫)⁻¹ • x := by
  by_cases hA : IsUnit A.det
  · rw [coordinateSphereNormal, map_smul, ← mul_apply_eq_comp, ← map_mul,
      Matrix.mul_nonsing_inv A hA, map_one, one_apply_eq_self]
  · simp [coordinateSphereNormal, Matrix.nonsing_inv_apply_not_isUnit A hA]

/-- **The unit normal is orthogonal to the sphere**: for every `v` tangent to the coordinate
sphere through `x`, that is `⟪v, x⟫ = 0`, the metric `g(v, N) = ⟪v, A N⟫` vanishes. -/
theorem inner_toEuclideanCLM_coordinateSphereNormal_eq_zero (A : Matrix ι ι ℝ)
    {v : EuclideanSpace ℝ ι} (hv : ⟪v, x⟫ = 0) :
    ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A (coordinateSphereNormal A x)⟫ = 0 := by
  rw [toEuclideanCLM_coordinateSphereNormal, real_inner_smul_right, hv, mul_zero]

/-- **The unit normal has unit length**: `g(N, N) = ⟪N, A N⟫ = 1`. -/
theorem inner_coordinateSphereNormal_toEuclideanCLM (hA : A.PosDef) (hx : x ≠ 0) :
    ⟪coordinateSphereNormal A x,
      Matrix.toEuclideanCLM (𝕜 := ℝ) A (coordinateSphereNormal A x)⟫ = 1 := by
  have hq := inner_coordinateSphereNormal_pos hA hx
  rw [inner_coordinateSphereNormal_self] at hq
  rw [toEuclideanCLM_coordinateSphereNormal, real_inner_smul_right,
    inner_coordinateSphereNormal_self, inv_mul_cancel₀ hq.ne']

/-- **Uniqueness of the unit normal.** For invertible `A`, a vector of `g`-length one which is
`g`-orthogonal to the coordinate sphere through `x` and points outwards is its unit normal. -/
theorem eq_coordinateSphereNormal (hA : IsUnit A.det) {w : EuclideanSpace ℝ ι}
    (hw : ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) A w⟫ = 1)
    (hwv : ∀ v, ⟪v, x⟫ = 0 → ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A w⟫ = 0)
    (hwx : 0 < ⟪w, x⟫) : w = coordinateSphereNormal A x := by
  -- `A w` is orthogonal to `x^⊥`, so it is a multiple `c x` of `x`.
  have hy : Matrix.toEuclideanCLM (𝕜 := ℝ) A w ∈ (ℝ ∙ x) := by
    rw [← Submodule.orthogonal_orthogonal (ℝ ∙ x), Submodule.mem_orthogonal]
    intro u hu
    exact hwv u (by rwa [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm] at hu)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy
  have hwc : w = c • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x := by
    rw [← map_smul, hc, ← mul_apply_eq_comp, ← map_mul, Matrix.nonsing_inv_mul A hA, map_one,
      one_apply_eq_self]
  -- Writing `q = ⟪x, A⁻¹ x⟫`, the conditions read `c² q = 1` and `c q > 0`, so `q > 0`.
  rw [← hc, hwc, real_inner_smul_left, real_inner_smul_right, real_inner_comm] at hw
  rw [hwc, real_inner_smul_left, real_inner_comm] at hwx
  have hq : 0 < ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x⟫ := by
    by_contra! hq
    nlinarith [mul_self_nonneg c]
  have hc0 : 0 < c := pos_of_mul_pos_left hwx hq.le
  have hcs : c * √⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x⟫ = 1 := by
    have h1 : (c * √⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x⟫) ^ 2 = 1 := by
      rw [mul_pow, Real.sq_sqrt hq.le]
      linear_combination hw
    exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h1
  rw [hwc, coordinateSphereNormal, eq_inv_of_mul_eq_one_left hcs]

/-- The determinant of the vectors `v` with `v i` replaced by `w`, when the other `v j` are
orthogonal to `x ≠ 0`, only sees the component of `w` along `x`. -/
private theorem det_update_eq_inner_mul_det_update {x : EuclideanSpace ℝ ι} (hx : x ≠ 0)
    {v : ι → EuclideanSpace ℝ ι} {i : ι} (hv : ∀ j ≠ i, ⟪v j, x⟫ = 0) (w : EuclideanSpace ℝ ι) :
    (EuclideanSpace.basisFun ι ℝ).toBasis.det (update v i w) =
      ⟪‖x‖⁻¹ • x, w⟫ * (EuclideanSpace.basisFun ι ℝ).toBasis.det (update v i (‖x‖⁻¹ • x)) := by
  set e := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := norm_smul_inv_norm hx
  -- The tangential part `w - ⟪e, w⟫ e` and the `v j`, `j ≠ i`, lie in the hyperplane `e^⊥`, of
  -- dimension one less than the space, so these vectors are linearly dependent.
  have hT : (EuclideanSpace.basisFun ι ℝ).toBasis.det (update v i (w - ⟪e, w⟫ • e)) = 0 := by
    refine AlternatingMap.map_linearDependent _ _ fun hli ↦ ?_
    have hmem : ∀ j, update v i (w - ⟪e, w⟫ • e) j ∈ (ℝ ∙ e)ᗮ := fun j ↦ by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      rcases eq_or_ne j i with rfl | hj
      · rw [update_self]
        exact inner_sub_inner_smul_self_eq_zero he w
      · rw [update_of_ne hj, real_inner_smul_left, real_inner_comm, hv j hj, mul_zero]
    have hK := (LinearIndependent.of_comp (ℝ ∙ e)ᗮ.subtype (v := fun j ↦
      (⟨_, hmem j⟩ : (ℝ ∙ e)ᗮ)) hli).fintype_card_le_finrank
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    rw [finrank_span_singleton (norm_ne_zero_iff.1 (he.trans_ne one_ne_zero)),
      finrank_euclideanSpace] at hsum
    omega
  have hsplit : w = ⟪e, w⟫ • e + (w - ⟪e, w⟫ • e) := by abel
  conv_lhs => rw [hsplit]
  rw [AlternatingMap.map_update_add, AlternatingMap.map_update_smul, hT, add_zero, smul_eq_mul]

/-- **The area density is the ratio of the area forms.** On vectors `v j`, `j ≠ i`, tangent to the
coordinate sphere through `x`, the `g`-area form `ι_N dV_g`, the contraction of the Riemannian
volume form `√(det A) dx` with the unit normal `N`, is the area density times the Euclidean area
form `ι_{x / |x|} dx`. -/
theorem sqrt_det_mul_det_update_coordinateSphereNormal (A : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) {v : ι → EuclideanSpace ℝ ι} {i : ι} (hv : ∀ j ≠ i, ⟪v j, x⟫ = 0) :
    √A.det * (EuclideanSpace.basisFun ι ℝ).toBasis.det (update v i (coordinateSphereNormal A x)) =
      coordinateSphereAreaDensity A x *
        (EuclideanSpace.basisFun ι ℝ).toBasis.det (update v i (‖x‖⁻¹ • x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [coordinateSphereNormal, coordinateSphereAreaDensity]
  rw [det_update_eq_inner_mul_det_update hx hv, real_inner_smul_left, real_inner_comm,
    inner_coordinateSphereNormal_self, coordinateSphereAreaDensity]
  ring

end Characterization

/-! ### Unit normals on a Riemannian manifold -/

section Manifold

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {φ : EuclideanSpace ℝ (Fin n) → M} {x : EuclideanSpace ℝ (Fin n)}

/-- The image under `dφ_x` of the unit normal of the pulled-back metric coefficients is orthogonal
in `M` to the image of every vector tangent to the coordinate sphere through `x`. -/
theorem inner_mfderiv_coordinateSphereNormal_eq_zero {v : EuclideanSpace ℝ (Fin n)}
    (hv : ⟪v, x⟫ = 0) :
    ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ x
        (coordinateSphereNormal (pullbackMetricCoeff I φ x) x),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ x v⟫ = 0 := by
  rw [real_inner_comm, inner_mfderiv_eq_inner_toEuclideanCLM_pullbackMetricCoeff]
  exact inner_toEuclideanCLM_coordinateSphereNormal_eq_zero _ hv

/-- Where the pulled-back metric coefficients are positive definite, for instance on the exterior
of the ball of an asymptotically Euclidean end
(`TauCeti.IsAsymptoticallyEuclideanEnd.posDef_pullbackMetricCoeff`), the image under `dφ_x` of
the unit normal of the coordinate sphere through `x ≠ 0` is a unit vector of `M`. -/
theorem norm_mfderiv_coordinateSphereNormal (hg : (pullbackMetricCoeff I φ x).PosDef)
    (hx : x ≠ 0) :
    ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ x
        (coordinateSphereNormal (pullbackMetricCoeff I φ x) x)‖ = 1 := by
  have h := inner_coordinateSphereNormal_toEuclideanCLM hg hx
  rw [← inner_mfderiv_eq_inner_toEuclideanCLM_pullbackMetricCoeff,
    real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

end Manifold

/-! ### Decay at infinity -/

section Decay

variable {k : ℕ} {ℓ : ℝ} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}

/-- If the entries of `g - 1` are symbols of negative order `ℓ`, then so is the Euclidean operator
of `g⁻¹` minus the identity. -/
private theorem isSymbolAtInfinity_toEuclideanCLM_inv_sub_one
    (hg : ∀ i j, IsSymbolAtInfinity k ℓ fun x ↦ (g x - 1) i j) (hℓ : ℓ < 0) :
    IsSymbolAtInfinity k ℓ fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g x)⁻¹ - 1 :=
  isSymbolAlong_toEuclideanCLM_sub_one_iff.2 fun i j ↦ by
    simpa only [Matrix.sub_apply] using isSymbolAtInfinity_inv_sub_one hg hℓ i j

/-- On the radial unit vector `x / |x|`, the quadratic form of `g⁻¹` differs from `1` by a symbol
of the order of `g - 1`. -/
private theorem isSymbolAtInfinity_inner_toEuclideanCLM_inv_sub_one
    (hg : ∀ i j, IsSymbolAtInfinity k ℓ fun x ↦ (g x - 1) i j) (hℓ : ℓ < 0) :
    IsSymbolAtInfinity k ℓ fun x ↦
      ⟪‖x‖⁻¹ • x, Matrix.toEuclideanCLM (𝕜 := ℝ) (g x)⁻¹ (‖x‖⁻¹ • x)⟫ - 1 := by
  have hu := isSymbolAtInfinity_norm_inv_smul (E := EuclideanSpace ℝ ι) k
  have hBu := (isSymbolAtInfinity_toEuclideanCLM_inv_sub_one hg hℓ).bilinear hu
    (ContinuousLinearMap.id ℝ _)
  refine IsSymbolAtInfinity.congr (IsSymbolAtInfinity.mono (hu.bilinear hBu (innerSL ℝ))
    (by simp)) ?_
  filter_upwards [eventually_ne_cobounded 0] with x hx
  have hn : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
  have he : ⟪‖x‖⁻¹ • x, ‖x‖⁻¹ • x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  rw [ContinuousLinearMap.id_apply, innerSL_apply_apply, sub_apply, one_apply_eq_self,
    inner_sub_right, he]

/-- **Decay of the unit normals.** If the entries of `g - 1` are symbols of negative order `ℓ` and
regularity `k` at infinity, then so is the difference `N - x / |x|` between the unit normal of the
coordinate sphere through `x` for the coefficients `g x` and the Euclidean one. -/
theorem isSymbolAtInfinity_coordinateSphereNormal_sub
    (hg : ∀ i j, IsSymbolAtInfinity k ℓ fun x ↦ (g x - 1) i j) (hℓ : ℓ < 0) :
    IsSymbolAtInfinity k ℓ fun x ↦ coordinateSphereNormal (g x) x - ‖x‖⁻¹ • x := by
  have hu := isSymbolAtInfinity_norm_inv_smul (E := EuclideanSpace ℝ ι) k
  have hBu : IsSymbolAtInfinity k ℓ fun x ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (g x)⁻¹ - 1) (‖x‖⁻¹ • x) :=
    IsSymbolAtInfinity.mono ((isSymbolAtInfinity_toEuclideanCLM_inv_sub_one hg hℓ).bilinear hu
      (ContinuousLinearMap.id ℝ _)) (by simp)
  -- `(√q)⁻¹ - 1` has order `ℓ`, where `q = ⟪x / |x|, g⁻¹ (x / |x|)⟫` tends to `1`.
  have hs := (isSymbolAtInfinity_inner_toEuclideanCLM_inv_sub_one hg hℓ).comp_sub hℓ
    (g := fun s : ℝ ↦ (√s)⁻¹) ((Real.contDiffAt_sqrt one_ne_zero).inv (by simp))
  simp only [Real.sqrt_one, inv_one] at hs
  -- `g⁻¹ (x / |x|)` has order `0`.
  have hB : IsSymbolAtInfinity k 0 fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g x)⁻¹ (‖x‖⁻¹ • x) :=
    IsSymbolAtInfinity.congr (hu.add (IsSymbolAtInfinity.mono hBu hℓ.le))
      (.of_forall fun x ↦ by dsimp only; rw [sub_apply, one_apply_eq_self, add_sub_cancel])
  refine IsSymbolAtInfinity.congr ((IsSymbolAtInfinity.mono (hs.smul hB) (by simp)).add hBu) ?_
  filter_upwards [eventually_ne_cobounded 0] with x hx
  rw [← coordinateSphereNormal_smul (g x) x (inv_pos.2 (norm_pos_iff.2 hx)),
    coordinateSphereNormal, sub_apply, one_apply_eq_self, sub_smul, one_smul]
  abel

/-- **Decay of the area densities.** If the entries of `g - 1` are symbols of negative order `ℓ`
and regularity `k` at infinity, then so is `σ - 1`, where `σ` is the area density of the coordinate
sphere through `x` for the coefficients `g x`. -/
theorem isSymbolAtInfinity_coordinateSphereAreaDensity_sub_one
    (hg : ∀ i j, IsSymbolAtInfinity k ℓ fun x ↦ (g x - 1) i j) (hℓ : ℓ < 0) :
    IsSymbolAtInfinity k ℓ fun x ↦ coordinateSphereAreaDensity (g x) x - 1 := by
  -- `√q - 1` has order `ℓ`, where `q = ⟪x / |x|, g⁻¹ (x / |x|)⟫` tends to `1`.
  have hs := (isSymbolAtInfinity_inner_toEuclideanCLM_inv_sub_one hg hℓ).comp_sub hℓ
    (g := fun s : ℝ ↦ √s) (Real.contDiffAt_sqrt one_ne_zero)
  simp only [Real.sqrt_one] at hs
  have hd := isSymbolAtInfinity_sqrt_det_sub_one hg hℓ
  have hs0 := (IsSymbolAtInfinity.mono hs hℓ.le).add (isSymbolAlong_const (1 : ℝ))
  refine IsSymbolAtInfinity.congr ((IsSymbolAtInfinity.mono (hd.mul hs0) (by simp)).add hs) ?_
  filter_upwards [eventually_ne_cobounded 0] with x hx
  have hn : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
  rw [← coordinateSphereAreaDensity_smul (g x) x (inv_ne_zero (norm_ne_zero_iff.2 hx)),
    coordinateSphereAreaDensity, hn, div_one]
  ring

end Decay

/-! ### Asymptotically Euclidean ends -/

namespace IsAsymptoticallyEuclideanEnd

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {t R : ℝ} {φ : EuclideanSpace ℝ (Fin n) → M}

/-- **The unit normals of the coordinate spheres of an end.** For an end of order `t > 0`, the
outward unit normal of the coordinate sphere through `x` for the pulled-back metric coefficients
differs from the Euclidean one `x / |x|` by `O₂(‖x‖ ^ (-t))`. -/
theorem isSymbolAtInfinity_coordinateSphereNormal_sub (h : IsAsymptoticallyEuclideanEnd I t R φ)
    (ht : 0 < t) :
    IsSymbolAtInfinity 2 (-t) fun x ↦
      coordinateSphereNormal (pullbackMetricCoeff I φ x) x - ‖x‖⁻¹ • x :=
  TauCeti.isSymbolAtInfinity_coordinateSphereNormal_sub
    h.isSymbolAtInfinity_pullbackMetricCoeff_sub_one (neg_neg_of_pos ht)

/-- **The area densities of the coordinate spheres of an end.** For an end of order `t > 0`, the
density of the area of the coordinate sphere through `x` for the pulled-back metric coefficients
with respect to its Euclidean area differs from `1` by `O₂(‖x‖ ^ (-t))`. -/
theorem isSymbolAtInfinity_coordinateSphereAreaDensity_sub_one
    (h : IsAsymptoticallyEuclideanEnd I t R φ) (ht : 0 < t) :
    IsSymbolAtInfinity 2 (-t) fun x ↦
      coordinateSphereAreaDensity (pullbackMetricCoeff I φ x) x - 1 :=
  TauCeti.isSymbolAtInfinity_coordinateSphereAreaDensity_sub_one
    h.isSymbolAtInfinity_pullbackMetricCoeff_sub_one (neg_neg_of_pos ht)

end IsAsymptoticallyEuclideanEnd

end TauCeti
