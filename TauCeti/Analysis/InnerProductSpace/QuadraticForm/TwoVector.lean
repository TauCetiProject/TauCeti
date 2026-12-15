/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Fable 5
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Two-vector quadratic-form identities in real or complex inner-product spaces

Eight elementary lemmas useful for block-operator perturbation estimates and planar motions:

* `LinearMap.IsSymmetric.re_inner_map_symm`: the real mixed coefficients agree for symmetric maps;
* `LinearMap.re_inner_smul_add_smul_map`: expand the real quadratic form of a two-vector
  real-linear combination;
* `LinearMap.norm_inner_map_sub_inner_map_le`: bound the change of a quadratic form
  in terms of a bound on the operator;
* `TauCeti.abs_re_inner_le_of_norm_le`: `‖w‖ ≤ ε * ‖v‖` bounds `|re ⟪u, w⟫|` by `‖u‖ * ‖v‖ * ε`,
  so an operator bound `‖H v‖ ≤ ε * ‖v‖` bounds the real part of every coefficient `⟪u, H v⟫`;
* `TauCeti.abs_re_inner_le_mul_norm_of_norm_le`: `‖v‖ ≤ B` bounds `|re ⟪v, w⟫|` by `B * ‖w‖`;
* `TauCeti.norm_smul_add_smul_sq`: the Pythagorean norm formula for a two-vector
  real-linear combination when the real part of the mixed inner product vanishes;
* `TauCeti.norm_smul_add_smul_eq_one_iff`: its unit-circle case: for unit vectors `y, z` with
  `re ⟪y, z⟫ = 0`, `‖γ y + σ z‖ = 1` exactly when `γ² + σ² = 1`;
* `TauCeti.norm_add_norm_le_two_mul_norm_smul_add_smul`: for orthonormal `x, y`, the norm of a
  `𝕜`-linear combination controls both coefficients, `‖a‖ + ‖b‖ ≤ 2 ‖a x + b y‖`.

No finite-dimensionality, spectral-gap, or eigenvector assumptions are needed. The results
are used by the per-eigenvector double-angle estimates in `DoubleAngle.Vector`, by the
circular motions of the central-force radial reduction, by the slice pairings of
`Sobolev.Cylinder.Slice.Basic` and by the pencils of pseudoholomorphic discs of
`JHolomorphic.Disc.Pencil`.

Adapted from the Apache-2.0 DKPS formalization (Kitware, Inc.).
-/

public section

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {H : E →ₗ[𝕜] E}

namespace LinearMap.IsSymmetric

/-- Real parts of the two mixed entries of a symmetric operator agree; the
reason no complex phase alignment is needed anywhere in this file. -/
theorem re_inner_map_symm (hH : H.IsSymmetric) (y z : E) :
    RCLike.re ⟪z, H y⟫_𝕜 = RCLike.re ⟪y, H z⟫_𝕜 := by
  rw [← hH z y, inner_re_symm]

end LinearMap.IsSymmetric

namespace LinearMap

/-- Quadratic form of an operator at a real linear combination of two vectors,
expanded into the four scalar entries. -/
theorem re_inner_smul_add_smul_map (H : E →ₗ[𝕜] E) (y z : E) (γ σ : ℝ) :
    RCLike.re ⟪(γ : 𝕜) • y + (σ : 𝕜) • z, H ((γ : 𝕜) • y + (σ : 𝕜) • z)⟫_𝕜
      = γ ^ 2 * RCLike.re ⟪y, H y⟫_𝕜 + σ ^ 2 * RCLike.re ⟪z, H z⟫_𝕜
        + γ * σ * (RCLike.re ⟪y, H z⟫_𝕜 + RCLike.re ⟪z, H y⟫_𝕜) := by
  simp only [map_add, LinearMap.map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
  ring

/-- A bound on a linear map controls the change of its quadratic form between two vectors.
The map need not be symmetric. -/
theorem norm_inner_map_sub_inner_map_le (T : E →ₗ[𝕜] E) {c : ℝ}
    (hT : ∀ v, ‖T v‖ ≤ c * ‖v‖) (a b : E) :
    ‖⟪a, T a⟫_𝕜 - ⟪b, T b⟫_𝕜‖ ≤ c * ‖a - b‖ * (‖a‖ + ‖b‖) := by
  have h : ⟪a, T a⟫_𝕜 - ⟪b, T b⟫_𝕜 = ⟪a - b, T a⟫_𝕜 + ⟪b, T (a - b)⟫_𝕜 := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  have h₁ := (norm_inner_le_norm (𝕜 := 𝕜) (a - b) (T a)).trans
    (mul_le_mul_of_nonneg_left (hT a) (norm_nonneg _))
  have h₂ := (norm_inner_le_norm (𝕜 := 𝕜) b (T (a - b))).trans
    (mul_le_mul_of_nonneg_left (hT (a - b)) (norm_nonneg _))
  linarith

end LinearMap

namespace TauCeti

/-- If `‖w‖ ≤ ε * ‖v‖`, then `|re ⟪u, w⟫| ≤ ‖u‖ * ‖v‖ * ε`. For `w = H v` this says that an
operator bound `‖H v‖ ≤ ε * ‖v‖` bounds the real part of every coefficient `⟪u, H v⟫`. -/
theorem abs_re_inner_le_of_norm_le (u : E) {v w : E} {ε : ℝ} (hw : ‖w‖ ≤ ε * ‖v‖) :
    |RCLike.re ⟪u, w⟫_𝕜| ≤ ‖u‖ * ‖v‖ * ε :=
  calc |RCLike.re ⟪u, w⟫_𝕜| ≤ ‖⟪u, w⟫_𝕜‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖u‖ * ‖w‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (ε * ‖v‖) := by gcongr
    _ = ‖u‖ * ‖v‖ * ε := by ring

/-- If `‖v‖ ≤ B`, then `|re ⟪v, w⟫| ≤ B * ‖w‖`. -/
theorem abs_re_inner_le_mul_norm_of_norm_le {v : E} (w : E) {B : ℝ} (hv : ‖v‖ ≤ B) :
    |RCLike.re ⟪v, w⟫_𝕜| ≤ B * ‖w‖ :=
  ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _))

/-- Squared norm of a real linear combination of two vectors orthogonal with respect
to the real part of the inner product. -/
theorem norm_smul_add_smul_sq {y z : E} (hyz : RCLike.re ⟪y, z⟫_𝕜 = 0) (γ σ : ℝ) :
    ‖(γ : 𝕜) • y + (σ : 𝕜) • z‖ ^ 2 = γ ^ 2 * ‖y‖ ^ 2 + σ ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := 𝕜)]
  simp [inner_smul_left, inner_smul_right, hyz, norm_smul, mul_pow, sq_abs]

/-- For unit vectors `y, z` orthogonal with respect to the real part of the inner product, the
real linear combination `γ y + σ z` is a unit vector exactly when `γ² + σ² = 1`; this is
`norm_smul_add_smul_sq` read on the unit circle. -/
theorem norm_smul_add_smul_eq_one_iff {y z : E} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hyz : RCLike.re ⟪y, z⟫_𝕜 = 0) {γ σ : ℝ} :
    ‖(γ : 𝕜) • y + (σ : 𝕜) • z‖ = 1 ↔ γ ^ 2 + σ ^ 2 = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_smul_add_smul_sq hyz, hy, hz]
  simp only [one_pow, mul_one]

/-- For orthonormal `x, y`, the norm of a linear combination controls both coefficients:
`‖a‖ + ‖b‖ ≤ 2 ‖a x + b y‖`. -/
theorem norm_add_norm_le_two_mul_norm_smul_add_smul {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫_𝕜 = 0) (a b : 𝕜) : ‖a‖ + ‖b‖ ≤ 2 * ‖a • x + b • y‖ := by
  have hab : ⟪a • x, b • y⟫_𝕜 = 0 := by simp [inner_smul_left, inner_smul_right, hxy]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hab
  rw [norm_smul, norm_smul, hx, hy, mul_one, mul_one] at hp
  have hsq : (‖a‖ + ‖b‖) ^ 2 ≤ (2 * ‖a • x + b • y‖) ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq

end TauCeti
