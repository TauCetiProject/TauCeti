/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Quaternionic inner-product spaces

This file develops basic facts about a real seminormed inner-product space with a norm-compatible
right action by the quaternions. Right multiplication by quaternions scales inner products. For a
unit vector in a seminormed module, it gives a linear isometry from the quaternions onto the
corresponding quaternionic line, without requiring an inner product. The file also records the
real dimension of a finite quaternionic coordinate space and its real coordinates, finds unit
vectors orthogonal to a quaternionic line in real dimension above four, and packages the standard
basis `1, i, j, k` of the quaternions as an orthonormal basis.

## Main declarations

* `TauCeti.inner_op_smul_op_smul`: right multiplication by quaternions scales inner products.
* `TauCeti.inner_op_smul_self_left_eq_zero_iff`: multiplication by a quaternion is orthogonal to a
  vector with nonzero seminorm exactly when the quaternion is purely imaginary.
* `TauCeti.quaternionLineIsometry`: the quaternionic line through a unit vector is linearly
  isometric to the quaternions.
* `TauCeti.orthonormal_op_smul`: right multiplication of a unit vector carries orthonormal
  families of quaternions to orthonormal families.
* `TauCeti.exists_norm_eq_one_forall_inner_op_smul_eq_zero`: in real dimension greater than four,
  every quaternionic line has an orthogonal unit vector.
* `TauCeti.finrank_piLp_quaternion`: a finite quaternionic coordinate space has real dimension
  four times the number of coordinates.
* `TauCeti.finrank_piLp_quaternion_fin_succ`: `ℍᵏ⁺¹` has real dimension `(4k + 3) + 1`.
* `TauCeti.quaternionPiLpRealCoords`: the real coordinates `ℍⁱ ≃L[ℝ] ℝ⁴ⁱ`, listing the
  coordinates `re, imI, imJ, imK` of each quaternionic coordinate in turn, with
  `TauCeti.quaternionPiLpRealCoords_apply` and `TauCeti.quaternionPiLpRealCoords_symm_apply`
  computing it and its inverse.
* `Quaternion.orthonormalBasisOneIJK`: the basis `1, i, j, k` of `ℍ` as an orthonormal basis.
* `Quaternion.normSq_inv_norm_smul_star`, `Quaternion.norm_inv_norm_smul_star`,
  `Quaternion.mul_inv_norm_smul_star`: for nonzero `q`, normalizing `star q` by `‖q‖⁻¹` gives a
  unit quaternion, and right multiplication by it sends any `q` to the nonnegative real quaternion
  `‖q‖`.
* `Quaternion.mul_inv_norm_smul_star_mul`, `Quaternion.continuousAt_inv_norm_smul_star`: the unit
  quaternion `‖q‖⁻¹ • star q` changes by `star c` on the left when `q` is multiplied on the right
  by a unit quaternion `c`, and depends continuously on nonzero `q`.
-/

public section

open Module MulOpposite Quaternion
open scoped RealInnerProductSpace RightActions ENNReal

/-- The basis `1, i, j, k` of the quaternions, as an orthonormal basis for the real inner
product. Its coordinate isometry is `Quaternion.linearIsometryEquivTuple`. -/
noncomputable def Quaternion.orthonormalBasisOneIJK : OrthonormalBasis (Fin 4) ℝ ℍ :=
  .ofRepr linearIsometryEquivTuple

@[simp]
theorem Quaternion.orthonormalBasisOneIJK_repr :
    orthonormalBasisOneIJK.repr = linearIsometryEquivTuple :=
  (rfl)

@[simp]
theorem Quaternion.coe_orthonormalBasisOneIJK :
    (orthonormalBasisOneIJK : Fin 4 → ℍ) = ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩] := by
  ext n : 1
  rw [← orthonormalBasisOneIJK.repr_symm_single, orthonormalBasisOneIJK_repr]
  fin_cases n <;> ext <;> simp

@[simp]
theorem Quaternion.toBasis_orthonormalBasisOneIJK :
    orthonormalBasisOneIJK.toBasis = QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) := by
  refine Module.Basis.eq_of_apply_eq fun n ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, coe_orthonormalBasisOneIJK]
  fin_cases n <;> ext <;> simp [QuaternionAlgebra.basisOneIJK, Module.Basis.coe_ofEquivFun]

/-- For any nonzero Hamilton quaternion `q`, `(‖q‖⁻¹ : ℝ) • star q` has unit norm square. -/
theorem Quaternion.normSq_inv_norm_smul_star {q : ℍ} (hq : q ≠ 0) :
    normSq ((‖q‖⁻¹ : ℝ) • star q) = 1 := by
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  rw [normSq_smul, normSq_star, normSq_eq_norm_mul_self]
  field_simp

/-- Multiplying a Hamilton quaternion `q` on the right by `(‖q‖⁻¹ : ℝ) • star q` yields the
nonnegative real quaternion `‖q‖`. -/
theorem Quaternion.mul_inv_norm_smul_star (q : ℍ) :
    q * ((‖q‖⁻¹ : ℝ) • star q) = ((‖q‖ : ℝ) : ℍ) := by
  by_cases hq : q = 0
  · simp [hq]
  · have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
    rw [mul_smul_comm, self_mul_star, normSq_eq_norm_mul_self, ← coe_mul_eq_smul, ← coe_mul,
      ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- For any nonzero Hamilton quaternion `q`, `(‖q‖⁻¹ : ℝ) • star q` is a unit quaternion. -/
theorem Quaternion.norm_inv_norm_smul_star {q : ℍ} (hq : q ≠ 0) :
    ‖(‖q‖⁻¹ : ℝ) • star q‖ = 1 := by
  rw [norm_smul, norm_star, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)]

/-- Multiplying a Hamilton quaternion `q` on the right by a unit quaternion `c` multiplies
`(‖q‖⁻¹ : ℝ) • star q` on the left by `c⁻¹ = star c`. -/
theorem Quaternion.mul_inv_norm_smul_star_mul {c : ℍ} (hc : ‖c‖ = 1) (q : ℍ) :
    c * ((‖q * c‖⁻¹ : ℝ) • star (q * c)) = (‖q‖⁻¹ : ℝ) • star q := by
  have hcc : c * star c = 1 := by
    rw [self_mul_star, normSq_eq_norm_mul_self, hc, mul_one, coe_one]
  rw [norm_mul, hc, mul_one, star_mul, mul_smul_comm, ← mul_assoc, hcc, one_mul]

/-- For a positive real number `r`, `(‖r‖⁻¹ : ℝ) • star r = 1` in the Hamilton quaternions. -/
theorem Quaternion.inv_norm_smul_star_coe {r : ℝ} (hr : 0 < r) :
    (‖(r : ℍ)‖⁻¹ : ℝ) • star (r : ℍ) = 1 := by
  rw [norm_coe, Real.norm_of_nonneg hr.le, star_coe, ← coe_smul, smul_eq_mul,
    inv_mul_cancel₀ hr.ne', coe_one]

/-- `q ↦ (‖q‖⁻¹ : ℝ) • star q` is continuous at every nonzero Hamilton quaternion. -/
theorem Quaternion.continuousAt_inv_norm_smul_star {q : ℍ} (hq : q ≠ 0) :
    ContinuousAt (fun q : ℍ ↦ (‖q‖⁻¹ : ℝ) • star q) q :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hq)).smul continuous_star.continuousAt

namespace TauCeti

variable {E : Type*}
variable [SeminormedAddCommGroup E] [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E]

section InnerProductSpace

variable [InnerProductSpace ℝ E]

/-- Right multiplication by quaternions scales inner products by the square of the norm:
`⟪x <• p, x <• q⟫ = ‖x‖ ^ 2 * ⟪p, q⟫`. -/
@[simp]
theorem inner_op_smul_op_smul (x : E) (p q : ℍ) :
    ⟪x <• p, x <• q⟫ = ‖x‖ ^ 2 * ⟪p, q⟫ := by
  have hnorm (r : ℍ) : ‖x <• r‖ = ‖r‖ * ‖x‖ := by rw [norm_smul, norm_op]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two p q,
    ← add_smul, ← op_add, hnorm, hnorm, hnorm]
  ring

/-- The inner product of `x <• q` with `x` is `‖x‖ ^ 2` times the real part of `q`. -/
@[simp]
theorem inner_op_smul_self_left (x : E) (q : ℍ) : ⟪x <• q, x⟫ = ‖x‖ ^ 2 * q.re := by
  simpa [inner_def] using inner_op_smul_op_smul x q 1

/-- Right multiplication of a vector `x` with nonzero seminorm by `q` is orthogonal to `x` exactly
when `q` is purely imaginary. -/
theorem inner_op_smul_self_left_eq_zero_iff {x : E} (hx : ‖x‖ ≠ 0) (q : ℍ) :
    ⟪x <• q, x⟫ = 0 ↔ q.re = 0 := by
  simp [hx]

/-- Right multiplication of a unit vector carries an orthonormal family of quaternions to an
orthonormal family of vectors. -/
theorem orthonormal_op_smul {x : E} (hx : ‖x‖ = 1) {ι : Type*} {v : ι → ℍ}
    (hv : Orthonormal ℝ v) : Orthonormal ℝ fun i ↦ x <• v i := by
  classical
  simpa [orthonormal_iff_ite, hx] using hv

end InnerProductSpace

section LineIsometry

variable [Module ℝ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

/-- For a unit vector `x`, right multiplication `q ↦ x <• q` is a linear isometry from the
quaternions onto the quaternionic line through `x`. -/
noncomputable def quaternionLineIsometry {x : E} (hx : ‖x‖ = 1) : ℍ →ₗᵢ[ℝ] E where
  toLinearMap := (opLinearEquiv ℝ).toLinearMap.smulRight x
  norm_map' q := by simp [norm_smul, norm_op, hx]

@[simp]
theorem quaternionLineIsometry_apply {x : E} (hx : ‖x‖ = 1) (q : ℍ) :
    quaternionLineIsometry hx q = x <• q :=
  (rfl)

end LineIsometry

section OrthogonalLine

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Module ℍᵐᵒᵖ F]
  [IsScalarTower ℝ ℍᵐᵒᵖ F]

/-- In real dimension greater than four, every quaternionic line `{x <• a}` has an orthogonal unit
vector: the line is the image of the four-dimensional space `ℍ` under a real-linear map, so its
orthogonal complement is nontrivial. -/
theorem exists_norm_eq_one_forall_inner_op_smul_eq_zero (h : 4 < Module.rank ℝ F) (x : F) :
    ∃ w : F, ‖w‖ = 1 ∧ ∀ a : ℍ, ⟪x <• a, w⟫ = 0 := by
  let L : ℍ →ₗ[ℝ] F := (opLinearEquiv ℝ).toLinearMap.smulRight x
  let K := LinearMap.range L
  obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := Kᗮ) fun hK ↦ by
    have hle : Module.rank ℝ F ≤ 4 := by
      rw [← rank_top ℝ F, ← Submodule.orthogonal_eq_bot_iff.1 hK, ← Module.finrank_eq_rank]
      exact_mod_cast L.finrank_range_le.trans_eq Quaternion.finrank_eq_four
    exact (h.trans_le hle).false
  refine ⟨(‖w‖⁻¹ : ℝ) • w, norm_smul_inv_norm hw₀, fun a ↦ ?_⟩
  have hL : L a = x <• a := by simp [L, LinearMap.smulRight_apply]
  rw [inner_smul_right, ← hL,
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self L a) hw, mul_zero]

end OrthogonalLine

/-- The quaternionic coordinate space `PiLp p (fun _ : ι ↦ ℍ)` has real dimension
`4 * Fintype.card ι` for every `p`. -/
theorem finrank_piLp_quaternion (p : ℝ≥0∞) (ι : Type*) [Fintype ι] :
    finrank ℝ (PiLp p fun _ : ι ↦ ℍ) = 4 * Fintype.card ι := by
  rw [(WithLp.linearEquiv p ℝ _).finrank_eq, Module.finrank_pi_fintype]
  simp [Quaternion.finrank_eq_four, mul_comm]

/-- The real dimension of `ℍᵏ⁺¹` is `4k + 4`, written as `(4k + 3) + 1` so that its unit sphere,
of dimension `4k + 3`, is visibly a sphere of a space of dimension one more. -/
theorem finrank_piLp_quaternion_fin_succ (p : ℝ≥0∞) (k : ℕ) :
    finrank ℝ (PiLp p fun _ : Fin (k + 1) ↦ ℍ) = 4 * k + 3 + 1 := by
  rw [finrank_piLp_quaternion, Fintype.card_fin]
  omega

/-- **The real coordinates of `ℍⁱ`**, for `m = 4i`: the vector `v` of
`PiLp p (fun _ : Fin i ↦ ℍ)` goes to the real vector listing the four coordinates
`re, imI, imJ, imK` of `v 0`, then those of `v 1`, and so on
(`TauCeti.quaternionPiLpRealCoords_apply`). It is the coordinate isomorphism of the `ℝ`-basis
`{eⱼ, i • eⱼ, j • eⱼ, k • eⱼ}` of `ℍⁱ`, indexed in this order. -/
noncomputable def quaternionPiLpRealCoords (p : ℝ≥0∞) [Fact (1 ≤ p)] {i m : ℕ} (hm : 4 * i = m) :
    (PiLp p fun _ : Fin i ↦ ℍ) ≃L[ℝ] (Fin m → ℝ) :=
  (((QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)).smulTower (PiLp.basisFun p ℍ (Fin i))).reindex
    ((Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (by omega))))).equivFun
    |>.toContinuousLinearEquiv

/-- The coordinates `4j, 4j + 1, 4j + 2, 4j + 3` of `quaternionPiLpRealCoords p hm v` are the
coordinates `re, imI, imJ, imK` of `v j`. -/
@[simp]
theorem quaternionPiLpRealCoords_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] {i m : ℕ} (hm : 4 * i = m)
    (v : PiLp p fun _ : Fin i ↦ ℍ) (j : Fin i) (a : Fin 4) :
    quaternionPiLpRealCoords p hm v (Fin.cast (by omega) (finProdFinEquiv (j, a))) =
      ![(v j).re, (v j).imI, (v j).imJ, (v j).imK] a := by
  simp [quaternionPiLpRealCoords, Module.Basis.smulTower_repr]

/-- The coordinate `j` of `(quaternionPiLpRealCoords p hm).symm x` is the quaternion whose
coordinates `re, imI, imJ, imK` are the coordinates `4j, 4j + 1, 4j + 2, 4j + 3` of `x`. -/
@[simp]
theorem quaternionPiLpRealCoords_symm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] {i m : ℕ} (hm : 4 * i = m)
    (x : Fin m → ℝ) (j : Fin i) :
    (quaternionPiLpRealCoords p hm).symm x j =
      ⟨x (Fin.cast (by omega) (finProdFinEquiv (j, (0 : Fin 4)))),
        x (Fin.cast (by omega) (finProdFinEquiv (j, (1 : Fin 4)))),
        x (Fin.cast (by omega) (finProdFinEquiv (j, (2 : Fin 4)))),
        x (Fin.cast (by omega) (finProdFinEquiv (j, (3 : Fin 4))))⟩ := by
  conv_rhs => rw [← (quaternionPiLpRealCoords p hm).apply_symm_apply x]
  simp only [quaternionPiLpRealCoords_apply]
  rfl

end TauCeti
