/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# The BFGS and DFP updates, their secant equations and the quadratic form of DFP

A quasi-Newton method keeps a matrix `B` that approximates a Hessian, or a matrix `H` that
approximates an inverse Hessian, and corrects it after a step `s` with gradient change `y`. The
corrected matrix `B₊` should satisfy the secant equation `B₊ s = y`, and the corrected inverse
`H₊` the inverse secant equation `H₊ y = s`. This file defines the updates of
Broyden-Fletcher-Goldfarb-Shanno (BFGS) and of Davidon-Fletcher-Powell (DFP), in direct and in
inverse form. With `ρ = (yᵀ s)⁻¹` they are

* `bfgsUpdate B s y = B - (sᵀ B s)⁻¹ (B s)(sᵀ B) + ρ y yᵀ`;
* `bfgsInvUpdate H s y = (1 - ρ s yᵀ) H (1 - ρ y sᵀ) + ρ s sᵀ`;
* `dfpUpdate B s y = (1 - ρ y sᵀ) B (1 - ρ s yᵀ) + ρ y yᵀ`;
* `dfpInvUpdate H s y = H - (yᵀ H y)⁻¹ (H y)(yᵀ H) + ρ s sᵀ`.

Reciprocals of zero are zero, as everywhere in Mathlib, so the updates are defined for all
arguments. For instance, both direct updates return `B` when `s = 0`. The updates are rational
expressions in the entries, so they are stated over an arbitrary field `𝕜`; quasi-Newton methods
use `𝕜 = ℝ`.

The inverse form of each method is the direct form of the other method with `s` and `y`
interchanged, and the file defines it in this way. This duality turns the secant equations of
the direct updates into the inverse secant equations, and the symmetry of the direct updates into
that of the inverse updates.

A change of variables `z = P z'` in the minimized function replaces a Hessian approximation `B`
by `Pᵀ B P`, a step `s` by `P⁻¹ s` and a gradient change `y` by `Pᵀ y`; both direct updates commute
with it. Nocedal and Wright use this with `P = ∇²f(x⋆)^(-1/2)` in the proof that BFGS converges
superlinearly.

The DFP update is also the congruence `Qᵀ B Q` of `B` by `Q = 1 - ρ s yᵀ` plus the rank-one term
`ρ y yᵀ`. Its quadratic form is therefore `xᵀ B₊ x = zᵀ B z + ρ (yᵀ x)²` with `z = Q x`, which is
what positive definiteness of the update rests on.

## Main definitions

* `Matrix.bfgsUpdate`, `Matrix.bfgsInvUpdate`: the BFGS update of a Hessian approximation and of
  an inverse Hessian approximation.
* `Matrix.dfpUpdate`, `Matrix.dfpInvUpdate`: the DFP update of a Hessian approximation and of an
  inverse Hessian approximation.

## Main results

* `Matrix.bfgsUpdate_mulVec`, `Matrix.dfpUpdate_mulVec`: the secant equations `B₊ s = y`.
* `Matrix.bfgsInvUpdate_eq_dfpUpdate`, `Matrix.dfpInvUpdate_eq_bfgsUpdate`: the duality between
  the two methods.
* `Matrix.bfgsInvUpdate_mulVec`, `Matrix.dfpInvUpdate_mulVec`: the inverse secant equations
  `H₊ y = s`.
* `Matrix.IsSymm.bfgsUpdate`, `Matrix.IsSymm.dfpUpdate`, `Matrix.IsSymm.bfgsInvUpdate`,
  `Matrix.IsSymm.dfpInvUpdate`: the updates of a symmetric matrix are symmetric.
* `Matrix.bfgsUpdate_zero`, `Matrix.dfpUpdate_zero`: with the step `s = 0` both direct updates
  return `B`.
* `Matrix.bfgsInvUpdate_zero`, `Matrix.dfpInvUpdate_zero`: with the gradient change `y = 0` both
  inverse updates return `H`.
* `Matrix.bfgsUpdate_transpose_mul_mul`, `Matrix.dfpUpdate_transpose_mul_mul`: the direct updates
  commute with the change of variables `B ↦ Pᵀ B P`, `s ↦ P⁻¹ s`, `y ↦ Pᵀ y`, stated without
  inverting `P`; `Matrix.bfgsInvUpdate_transpose_mul_mul` and
  `Matrix.dfpInvUpdate_transpose_mul_mul` are the inverse forms.
* `Matrix.dfpUpdate_eq_transpose_mul_mul_add`: the DFP update is `Qᵀ B Q + ρ y yᵀ` with
  `Q = 1 - ρ s yᵀ`.
* `Matrix.dotProduct_dfpUpdate_mulVec`: the quadratic form of the DFP update,
  `xᵀ B₊ x = zᵀ B z + ρ (yᵀ x)²` with `z = x - ρ (yᵀ x) s`.

## References

* J. E. Dennis and J. J. Moré, *Quasi-Newton methods, motivation and theory*, SIAM Review 19
  (1977), 46-89: equations (7.18), (7.19) and (7.25), Theorem 7.8, and the duality (7.30).
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, proof of
  Theorem 6.6, p. 158: the change of variables.
-/

public section

namespace Matrix

variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι]

/-- The BFGS update `B - (sᵀ B s)⁻¹ (B s)(sᵀ B) + (yᵀ s)⁻¹ y yᵀ` of a Hessian approximation `B`
along a step `s` with gradient change `y`. -/
def bfgsUpdate (B : Matrix ι ι 𝕜) (s y : ι → 𝕜) : Matrix ι ι 𝕜 :=
  B - (s ⬝ᵥ (B *ᵥ s))⁻¹ • vecMulVec (B *ᵥ s) (s ᵥ* B) + (y ⬝ᵥ s)⁻¹ • vecMulVec y y

variable [DecidableEq ι] in
/-- The DFP update `(1 - ρ y sᵀ) B (1 - ρ s yᵀ) + ρ y yᵀ`, with `ρ = (yᵀ s)⁻¹`, of a Hessian
approximation `B` along a step `s` with gradient change `y`. -/
def dfpUpdate (B : Matrix ι ι 𝕜) (s y : ι → 𝕜) : Matrix ι ι 𝕜 :=
  (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec y s) * B * (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec s y) +
    (y ⬝ᵥ s)⁻¹ • vecMulVec y y

variable [DecidableEq ι] in
/-- The BFGS update `(1 - ρ s yᵀ) H (1 - ρ y sᵀ) + ρ s sᵀ`, with `ρ = (yᵀ s)⁻¹`, of an inverse
Hessian approximation `H` along a step `s` with gradient change `y`. It is the DFP update with `s`
and `y` interchanged. -/
def bfgsInvUpdate (H : Matrix ι ι 𝕜) (s y : ι → 𝕜) : Matrix ι ι 𝕜 :=
  dfpUpdate H y s

/-- The DFP update `H - (yᵀ H y)⁻¹ (H y)(yᵀ H) + (sᵀ y)⁻¹ s sᵀ` of an inverse Hessian
approximation `H` along a step `s` with gradient change `y`. It is the BFGS update with `s` and `y`
interchanged. -/
def dfpInvUpdate (H : Matrix ι ι 𝕜) (s y : ι → 𝕜) : Matrix ι ι 𝕜 :=
  bfgsUpdate H y s

section Defs

variable (B H : Matrix ι ι 𝕜) (s y : ι → 𝕜)

/-- The defining formula of `bfgsUpdate`. -/
theorem bfgsUpdate_def : bfgsUpdate B s y =
    B - (s ⬝ᵥ (B *ᵥ s))⁻¹ • vecMulVec (B *ᵥ s) (s ᵥ* B) + (y ⬝ᵥ s)⁻¹ • vecMulVec y y := (rfl)

variable [DecidableEq ι] in
/-- The defining formula of `dfpUpdate`. -/
theorem dfpUpdate_def : dfpUpdate B s y =
    (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec y s) * B * (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec s y) +
      (y ⬝ᵥ s)⁻¹ • vecMulVec y y := (rfl)

variable [DecidableEq ι] in
/-- The DFP update is a congruence of `B` plus a rank-one term: with `ρ = (yᵀ s)⁻¹` and
`Q = 1 - ρ s yᵀ`, `dfpUpdate B s y = Qᵀ B Q + ρ y yᵀ`. -/
theorem dfpUpdate_eq_transpose_mul_mul_add : dfpUpdate B s y =
    (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec s y)ᵀ * B * (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec s y) +
      (y ⬝ᵥ s)⁻¹ • vecMulVec y y := by
  rw [dfpUpdate_def]
  simp only [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

variable [DecidableEq ι] in
/-- The explicit formula of `bfgsInvUpdate`. -/
theorem bfgsInvUpdate_def : bfgsInvUpdate H s y =
    (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec s y) * H * (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec y s) +
      (y ⬝ᵥ s)⁻¹ • vecMulVec s s := by
  rw [bfgsInvUpdate, dfpUpdate_def, dotProduct_comm s y]

/-- The explicit formula of `dfpInvUpdate`. -/
theorem dfpInvUpdate_def : dfpInvUpdate H s y =
    H - (y ⬝ᵥ (H *ᵥ y))⁻¹ • vecMulVec (H *ᵥ y) (y ᵥ* H) + (s ⬝ᵥ y)⁻¹ • vecMulVec s s := by
  rw [dfpInvUpdate, bfgsUpdate_def]

end Defs

/-! ### Duality -/

variable [DecidableEq ι] in
/-- The inverse BFGS update is the DFP update with the step and the gradient change
interchanged. -/
theorem bfgsInvUpdate_eq_dfpUpdate (H : Matrix ι ι 𝕜) (s y : ι → 𝕜) :
    bfgsInvUpdate H s y = dfpUpdate H y s := (rfl)

/-- The inverse DFP update is the BFGS update with the step and the gradient change
interchanged. -/
theorem dfpInvUpdate_eq_bfgsUpdate (H : Matrix ι ι 𝕜) (s y : ι → 𝕜) :
    dfpInvUpdate H s y = bfgsUpdate H y s := (rfl)

/-! ### The secant equations -/

/-- The secant equation for the BFGS update: if `sᵀ y ≠ 0` and `sᵀ B s ≠ 0`, then
`bfgsUpdate B s y` sends `s` to `y`. -/
@[simp]
theorem bfgsUpdate_mulVec (B : Matrix ι ι 𝕜) {s y : ι → 𝕜} (hsy : s ⬝ᵥ y ≠ 0)
    (hsBs : s ⬝ᵥ (B *ᵥ s) ≠ 0) : bfgsUpdate B s y *ᵥ s = y := by
  have := dotProduct_comm s y ▸ hsy
  simp [bfgsUpdate_def, add_mulVec, sub_mulVec, smul_mulVec, vecMulVec_mulVec,
    ← dotProduct_mulVec, smul_smul, hsBs, this]

variable [DecidableEq ι] in
/-- The secant equation for the DFP update: if `sᵀ y ≠ 0`, then `dfpUpdate B s y` sends `s`
to `y`, for every square matrix `B`. -/
@[simp]
theorem dfpUpdate_mulVec (B : Matrix ι ι 𝕜) {s y : ι → 𝕜} (hsy : s ⬝ᵥ y ≠ 0) :
    dfpUpdate B s y *ᵥ s = y := by
  have := dotProduct_comm s y ▸ hsy
  simp [dfpUpdate_def, add_mulVec, ← mulVec_mulVec, one_sub_smul_vecMulVec_mulVec, smul_mulVec,
    vecMulVec_mulVec, smul_smul, this]

variable [DecidableEq ι] in
/-- The inverse secant equation for the inverse BFGS update: if `sᵀ y ≠ 0`, then
`bfgsInvUpdate H s y` sends `y` to `s`, for every square matrix `H`. -/
@[simp]
theorem bfgsInvUpdate_mulVec (H : Matrix ι ι 𝕜) {s y : ι → 𝕜} (hsy : s ⬝ᵥ y ≠ 0) :
    bfgsInvUpdate H s y *ᵥ y = s := by
  rw [bfgsInvUpdate_eq_dfpUpdate, dfpUpdate_mulVec H (dotProduct_comm s y ▸ hsy)]

/-- The inverse secant equation for the inverse DFP update: if `sᵀ y ≠ 0` and `yᵀ H y ≠ 0`,
then `dfpInvUpdate H s y` sends `y` to `s`. -/
@[simp]
theorem dfpInvUpdate_mulVec (H : Matrix ι ι 𝕜) {s y : ι → 𝕜} (hsy : s ⬝ᵥ y ≠ 0)
    (hyHy : y ⬝ᵥ (H *ᵥ y) ≠ 0) : dfpInvUpdate H s y *ᵥ y = s := by
  rw [dfpInvUpdate_eq_bfgsUpdate, bfgsUpdate_mulVec H (dotProduct_comm s y ▸ hsy) hyHy]

/-! ### The step zero and the gradient change zero -/

/-- With the step `s = 0` the BFGS update returns `B`, since both reciprocals vanish. -/
@[simp]
theorem bfgsUpdate_zero (B : Matrix ι ι 𝕜) (y : ι → 𝕜) : bfgsUpdate B 0 y = B := by
  simp [bfgsUpdate_def]

variable [DecidableEq ι] in
/-- With the step `s = 0` the DFP update returns `B`, since the reciprocal vanishes. -/
@[simp]
theorem dfpUpdate_zero (B : Matrix ι ι 𝕜) (y : ι → 𝕜) : dfpUpdate B 0 y = B := by
  simp [dfpUpdate_def]

variable [DecidableEq ι] in
/-- With the gradient change `y = 0` the inverse BFGS update returns `H`. -/
@[simp]
theorem bfgsInvUpdate_zero (H : Matrix ι ι 𝕜) (s : ι → 𝕜) : bfgsInvUpdate H s 0 = H := by
  rw [bfgsInvUpdate_eq_dfpUpdate, dfpUpdate_zero]

/-- With the gradient change `y = 0` the inverse DFP update returns `H`. -/
@[simp]
theorem dfpInvUpdate_zero (H : Matrix ι ι 𝕜) (s : ι → 𝕜) : dfpInvUpdate H s 0 = H := by
  rw [dfpInvUpdate_eq_bfgsUpdate, bfgsUpdate_zero]

/-! ### Symmetry -/

/-- The BFGS update of a symmetric matrix is symmetric. -/
theorem IsSymm.bfgsUpdate {B : Matrix ι ι 𝕜} (hB : B.IsSymm) (s y : ι → 𝕜) :
    (B.bfgsUpdate s y).IsSymm := by
  have hBs : s ᵥ* B = B *ᵥ s := by rw [← vecMul_transpose, hB.eq]
  rw [bfgsUpdate_def, hBs]
  exact (hB.sub ((isSymm_vecMulVec_self _).smul _)).add ((isSymm_vecMulVec_self y).smul _)

variable [DecidableEq ι] in
/-- The DFP update of a symmetric matrix is symmetric. -/
theorem IsSymm.dfpUpdate {B : Matrix ι ι 𝕜} (hB : B.IsSymm) (s y : ι → 𝕜) :
    (B.dfpUpdate s y).IsSymm := by
  have hQ := hB.mul_mul_transpose (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec s y)ᵀ
  rw [transpose_transpose] at hQ
  rw [dfpUpdate_eq_transpose_mul_mul_add]
  exact hQ.add ((isSymm_vecMulVec_self y).smul _)

variable [DecidableEq ι] in
/-- The inverse BFGS update of a symmetric matrix is symmetric. -/
theorem IsSymm.bfgsInvUpdate {H : Matrix ι ι 𝕜} (hH : H.IsSymm) (s y : ι → 𝕜) :
    (H.bfgsInvUpdate s y).IsSymm := by
  rw [bfgsInvUpdate_eq_dfpUpdate]
  exact hH.dfpUpdate y s

/-- The inverse DFP update of a symmetric matrix is symmetric. -/
theorem IsSymm.dfpInvUpdate {H : Matrix ι ι 𝕜} (hH : H.IsSymm) (s y : ι → 𝕜) :
    (H.dfpInvUpdate s y).IsSymm := by
  rw [dfpInvUpdate_eq_bfgsUpdate]
  exact hH.bfgsUpdate y s

/-! ### Changes of variables -/

/-- **The BFGS update commutes with changes of variables.** Replacing the matrix `B` by the
congruent matrix `Pᵀ B P`, the step `P s` by `s` and the gradient change `y` by `Pᵀ y` turns the
update into its congruence by `P`: `bfgsUpdate (Pᵀ B P) s (Pᵀ y) = Pᵀ (bfgsUpdate B (P s) y) P`.
No invertibility of `P` is needed. -/
theorem bfgsUpdate_transpose_mul_mul (B P : Matrix ι ι 𝕜) (s y : ι → 𝕜) :
    bfgsUpdate (Pᵀ * B * P) s (Pᵀ *ᵥ y) = Pᵀ * bfgsUpdate B (P *ᵥ s) y * P := by
  have hBs : (Pᵀ * B * P) *ᵥ s = Pᵀ *ᵥ (B *ᵥ (P *ᵥ s)) := by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hsB : s ᵥ* (Pᵀ * B * P) = ((P *ᵥ s) ᵥ* B) ᵥ* P := by
    simp only [← vecMul_transpose, vecMul_vecMul, Matrix.mul_assoc]
  have hsBs : s ⬝ᵥ ((Pᵀ * B * P) *ᵥ s) = (P *ᵥ s) ⬝ᵥ (B *ᵥ (P *ᵥ s)) := by
    rw [hBs, dotProduct_mulVec, vecMul_transpose]
  have hys : (Pᵀ *ᵥ y) ⬝ᵥ s = y ⬝ᵥ (P *ᵥ s) := by
    rw [mulVec_transpose, dotProduct_mulVec]
  rw [bfgsUpdate_def, bfgsUpdate_def, hsBs, hys, hBs, hsB, Matrix.mul_add, Matrix.mul_sub,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul]
  simp only [mul_vecMulVec, vecMulVec_mul, mulVec_transpose]

variable [DecidableEq ι] in
/-- **The DFP update commutes with changes of variables**:
`dfpUpdate (Pᵀ B P) s (Pᵀ y) = Pᵀ (dfpUpdate B (P s) y) P`, for every matrix `P`. -/
theorem dfpUpdate_transpose_mul_mul (B P : Matrix ι ι 𝕜) (s y : ι → 𝕜) :
    dfpUpdate (Pᵀ * B * P) s (Pᵀ *ᵥ y) = Pᵀ * dfpUpdate B (P *ᵥ s) y * P := by
  have hys : (Pᵀ *ᵥ y) ⬝ᵥ s = y ⬝ᵥ (P *ᵥ s) := by
    rw [mulVec_transpose, dotProduct_mulVec]
  -- The two factors `1 - ρ y sᵀ` and `1 - ρ s yᵀ` move across `Pᵀ` and `P`.
  have hl (M : Matrix ι ι 𝕜) : (1 - (y ⬝ᵥ (P *ᵥ s))⁻¹ • vecMulVec (Pᵀ *ᵥ y) s) * (Pᵀ * M) =
      Pᵀ * ((1 - (y ⬝ᵥ (P *ᵥ s))⁻¹ • vecMulVec y (P *ᵥ s)) * M) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul, mul_vecMulVec,
      vecMul_transpose]
  have hr : P * (1 - (y ⬝ᵥ (P *ᵥ s))⁻¹ • vecMulVec s (Pᵀ *ᵥ y)) =
      (1 - (y ⬝ᵥ (P *ᵥ s))⁻¹ • vecMulVec (P *ᵥ s) y) * P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, vecMulVec_mul, mul_vecMulVec, mulVec_transpose]
  rw [dfpUpdate_def, dfpUpdate_def, hys, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul]
  simp only [Matrix.mul_assoc]
  rw [hr, hl, mulVec_transpose]

variable [DecidableEq ι] in
/-- **The inverse BFGS update commutes with changes of variables**:
`bfgsInvUpdate (Pᵀ H P) (Pᵀ s) y = Pᵀ (bfgsInvUpdate H s (P y)) P`, for every matrix `P`. -/
theorem bfgsInvUpdate_transpose_mul_mul (H P : Matrix ι ι 𝕜) (s y : ι → 𝕜) :
    bfgsInvUpdate (Pᵀ * H * P) (Pᵀ *ᵥ s) y = Pᵀ * bfgsInvUpdate H s (P *ᵥ y) * P :=
  dfpUpdate_transpose_mul_mul H P y s

/-- **The inverse DFP update commutes with changes of variables**:
`dfpInvUpdate (Pᵀ H P) (Pᵀ s) y = Pᵀ (dfpInvUpdate H s (P y)) P`, for every matrix `P`. -/
theorem dfpInvUpdate_transpose_mul_mul (H P : Matrix ι ι 𝕜) (s y : ι → 𝕜) :
    dfpInvUpdate (Pᵀ * H * P) (Pᵀ *ᵥ s) y = Pᵀ * dfpInvUpdate H s (P *ᵥ y) * P :=
  bfgsUpdate_transpose_mul_mul H P y s

/-! ### The quadratic form of the DFP update -/

variable [DecidableEq ι] in
/-- The quadratic form of the DFP update: with `ρ = (yᵀ s)⁻¹` and `z = x - ρ (yᵀ x) s`,
`xᵀ (dfpUpdate B s y) x = zᵀ B z + ρ (yᵀ x)²`. -/
theorem dotProduct_dfpUpdate_mulVec (B : Matrix ι ι 𝕜) (s y x : ι → 𝕜) :
    x ⬝ᵥ (dfpUpdate B s y *ᵥ x) =
      (x - ((y ⬝ᵥ s)⁻¹ * (y ⬝ᵥ x)) • s) ⬝ᵥ (B *ᵥ (x - ((y ⬝ᵥ s)⁻¹ * (y ⬝ᵥ x)) • s)) +
        (y ⬝ᵥ s)⁻¹ * (y ⬝ᵥ x) ^ 2 := by
  -- The congruence term is `(Q x)ᵀ B (Q x)` by `dotProduct_transpose_mul_mul_mulVec`,
  -- with `Q x = z`.
  have hQx : (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec s y) *ᵥ x = x - ((y ⬝ᵥ s)⁻¹ * (y ⬝ᵥ x)) • s := by
    rw [one_sub_smul_vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  -- The rank-one term.
  have hyy : x ⬝ᵥ (((y ⬝ᵥ s)⁻¹ • vecMulVec y y) *ᵥ x) = (y ⬝ᵥ s)⁻¹ * (y ⬝ᵥ x) ^ 2 := by
    simp only [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm x y]
    ring
  rw [dfpUpdate_eq_transpose_mul_mul_add, add_mulVec, dotProduct_add]
  rw [dotProduct_transpose_mul_mul_mulVec, hQx, hyy]

end Matrix
