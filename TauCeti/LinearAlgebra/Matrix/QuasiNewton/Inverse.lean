/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.QuasiNewton.Basic

/-!
# The inverses of the BFGS and DFP updates

The inverse of the BFGS update of a Hessian approximation `B` is the inverse BFGS update of
`B⁻¹`, and the same holds for DFP. The identity behind both is
`bfgsUpdate B s y * bfgsInvUpdate H s y = 1` for every right inverse `H` of `B`, under the
conditions `sᵀ y ≠ 0` and `sᵀ B s ≠ 0` of the secant equation. The DFP statement follows by the
duality `dfpInvUpdate H s y = bfgsUpdate H y s`. No symmetry of `B` is needed.

## Main results

* `Matrix.bfgsUpdate_mul_bfgsInvUpdate`: if `B H = 1`, `sᵀ y ≠ 0` and `sᵀ B s ≠ 0`, then
  `bfgsUpdate B s y * bfgsInvUpdate H s y = 1`.
* `Matrix.inv_bfgsUpdate`: for `B` invertible, `sᵀ y ≠ 0` and `sᵀ B s ≠ 0`,
  `(bfgsUpdate B s y)⁻¹ = bfgsInvUpdate B⁻¹ s y`.
* `Matrix.inv_dfpUpdate`: for `sᵀ y ≠ 0` and `yᵀ B⁻¹ y ≠ 0`,
  `(dfpUpdate B s y)⁻¹ = dfpInvUpdate B⁻¹ s y`.

## References

* J. E. Dennis and J. J. Moré, *Quasi-Newton methods, motivation and theory*, SIAM Review 19
  (1977), 46-89: Theorems 7.7 and 7.8.
-/

public section

namespace Matrix

variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

/-- The BFGS update times the inverse BFGS update of a right inverse is the identity: if
`B * H = 1`, `sᵀ y ≠ 0` and `sᵀ B s ≠ 0`, then `bfgsUpdate B s y * bfgsInvUpdate H s y = 1`. -/
theorem bfgsUpdate_mul_bfgsInvUpdate {B H : Matrix ι ι 𝕜} (hBH : B * H = 1) {s y : ι → 𝕜}
    (hsy : s ⬝ᵥ y ≠ 0) (hsBs : s ⬝ᵥ (B *ᵥ s) ≠ 0) :
    bfgsUpdate B s y * bfgsInvUpdate H s y = 1 := by
  have hρ : (y ⬝ᵥ s)⁻¹ * (s ⬝ᵥ y) = 1 := by rw [dotProduct_comm y s, inv_mul_cancel₀ hsy]
  have hsec := bfgsUpdate_mulVec B hsy hsBs
  -- `B₊ P = B - (sᵀ B s)⁻¹ (B s)(sᵀ B)`, by the secant equation `B₊ s = y`.
  have h1 : bfgsUpdate B s y * (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec s y) =
      B - (s ⬝ᵥ (B *ᵥ s))⁻¹ • vecMulVec (B *ᵥ s) (s ᵥ* B) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec, hsec, bfgsUpdate_def,
      add_sub_cancel_right]
  -- `(B - (sᵀ B s)⁻¹ (B s)(sᵀ B)) H = 1 - (sᵀ B s)⁻¹ (B s) sᵀ`, since `B H = 1`.
  have h2 : (B - (s ⬝ᵥ (B *ᵥ s))⁻¹ • vecMulVec (B *ᵥ s) (s ᵥ* B)) * H =
      1 - (s ⬝ᵥ (B *ᵥ s))⁻¹ • vecMulVec (B *ᵥ s) s := by
    rw [Matrix.sub_mul, hBH, Matrix.smul_mul, vecMulVec_mul, vecMul_vecMul, hBH, vecMul_one]
  -- `sᵀ (1 - ρ y sᵀ) = 0`, since `ρ sᵀ y = 1`, so the rank-one term of `h2` dies in `h3`.
  have hz : s ᵥ* (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec y s) = 0 := by
    rw [vecMul_sub, vecMul_one, vecMul_smul, vecMul_vecMulVec, smul_smul, hρ, one_smul, sub_self]
  have h3 : (1 - (s ⬝ᵥ (B *ᵥ s))⁻¹ • vecMulVec (B *ᵥ s) s) * (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec y s) =
      1 - (y ⬝ᵥ s)⁻¹ • vecMulVec y s := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, vecMulVec_mul, hz, vecMulVec_zero,
      smul_zero, sub_zero]
  -- `B₊ (ρ s sᵀ) = ρ y sᵀ`, by the secant equation.
  have h4 : bfgsUpdate B s y * ((y ⬝ᵥ s)⁻¹ • vecMulVec s s) = (y ⬝ᵥ s)⁻¹ • vecMulVec y s := by
    rw [Matrix.mul_smul, mul_vecMulVec, hsec]
  -- `bfgsInvUpdate H s y = P H Pᵀ + ρ s sᵀ` with `P = 1 - ρ s yᵀ`.
  rw [bfgsInvUpdate_def, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, h2, h3, h4,
    sub_add_cancel]

/-- **The inverse of the BFGS update.** If `B` is invertible, `sᵀ y ≠ 0` and `sᵀ B s ≠ 0`, then
the inverse of `bfgsUpdate B s y` is the inverse BFGS update `bfgsInvUpdate B⁻¹ s y`. -/
theorem inv_bfgsUpdate {B : Matrix ι ι 𝕜} (hB : IsUnit B.det) {s y : ι → 𝕜} (hsy : s ⬝ᵥ y ≠ 0)
    (hsBs : s ⬝ᵥ (B *ᵥ s) ≠ 0) : (bfgsUpdate B s y)⁻¹ = bfgsInvUpdate B⁻¹ s y :=
  inv_eq_right_inv (bfgsUpdate_mul_bfgsInvUpdate (mul_nonsing_inv B hB) hsy hsBs)

/-- **The inverse of the DFP update.** If `sᵀ y ≠ 0` and `yᵀ B⁻¹ y ≠ 0`, then the inverse of
`dfpUpdate B s y` is the inverse DFP update `dfpInvUpdate B⁻¹ s y`. The second condition forces
`B` to be invertible, since otherwise `B⁻¹ = 0`. -/
theorem inv_dfpUpdate {B : Matrix ι ι 𝕜} {s y : ι → 𝕜} (hsy : s ⬝ᵥ y ≠ 0)
    (hyBy : y ⬝ᵥ (B⁻¹ *ᵥ y) ≠ 0) : (dfpUpdate B s y)⁻¹ = dfpInvUpdate B⁻¹ s y := by
  have hB : IsUnit B.det := by
    by_contra h
    exact hyBy (by simp [nonsing_inv_apply_not_isUnit B h])
  -- The duality turns the BFGS identity for `B⁻¹`, `y` and `s` into `H₊ B₊ = 1`.
  have hys : y ⬝ᵥ s ≠ 0 := by rwa [dotProduct_comm]
  have h := bfgsUpdate_mul_bfgsInvUpdate (nonsing_inv_mul B hB) hys hyBy
  rw [bfgsInvUpdate_eq_dfpUpdate, ← dfpInvUpdate_eq_bfgsUpdate] at h
  exact inv_eq_left_inv h

end Matrix
