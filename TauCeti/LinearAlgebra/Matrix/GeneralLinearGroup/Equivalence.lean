/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Two-sided invertible equivalence of matrices

Matrices related by `L * A * R` with `L` and `R` invertible. Rows and columns are transformed
independently, so the two index types are separate. Over a field, right multiplication
by an invertible matrix can also be combined with nonzero scalar multiplication.

## Main results

* `Matrix.GeneralLinearGroup.inv_mul_mul_inv_eq_iff_mul_mul_eq`: inverting a two-sided
  invertible transformation.
* `Matrix.GeneralLinearGroup.inv_mul_mul_eq_iff_eq_of_mul_eq_mul`: if `g * P = P * h`, the
  transformation `X ↦ g⁻¹ * X * h` sends exactly `P` to `P`.
* `Matrix.GeneralLinearGroup.det_mulRightMatrixLinearEquiv`: right multiplication by `g` on `m × n`
  matrices has determinant `(det g) ^ m`.
* `Matrix.smulMulRightInvLinearEquiv`: scalar multiplication followed by right
  multiplication by the image of an inverse matrix.
* `Matrix.exists_mul_eq_one_units_mul_units_iff`: a two-sided invertible transformation
  preserves the existence of a left inverse.
* `Equiv.reindexGL`: reindexing the rows and columns of a general linear group along an
  equivalence of index types, with identity, inverse, and composition laws, membership in the
  image of a subgroup (`Equiv.mem_map_reindexGL_iff`), and invariance of the determinant over a
  commutative ring.
-/

namespace Matrix.GeneralLinearGroup

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

public section

/-- **Inverting a two-sided invertible transformation.** `L⁻¹ * B * R⁻¹ = A` exactly when
`L * A * R = B`. The rows and columns are transformed independently, so they need not share an
index type. -/
theorem inv_mul_mul_inv_eq_iff_mul_mul_eq {S : Type*} [Semiring S]
    {A B : Matrix ι κ S} (L : GeneralLinearGroup ι S) (R : GeneralLinearGroup κ S) :
    (↑L⁻¹ : Matrix ι ι S) * B * (↑R⁻¹ : Matrix κ κ S) = A ↔
      (L : Matrix ι ι S) * A * (R : Matrix κ κ S) = B := by
  -- the rectangular products are not monoid products, so the unit cancellations are reached by
  -- reassociating: first to cancel the left factors, then to cancel the right ones
  constructor <;> rintro rfl <;> simp [← Matrix.mul_assoc] <;> simp [Matrix.mul_assoc]

/-- **The fixed point of an intertwining transformation.** If the invertible matrices `g` and `h`
intertwine `P`, that is `g * P = P * h`, then `g⁻¹ * X * h = P` exactly when `X = P`. -/
theorem inv_mul_mul_eq_iff_eq_of_mul_eq_mul {S : Type*} [Semiring S] {P X : Matrix ι κ S}
    (g : GeneralLinearGroup ι S) (h : GeneralLinearGroup κ S)
    (hP : (g : Matrix ι ι S) * P = P * (h : Matrix κ κ S)) :
    (↑g⁻¹ : Matrix ι ι S) * X * (h : Matrix κ κ S) = P ↔ X = P := by
  have key := inv_mul_mul_inv_eq_iff_mul_mul_eq (A := P) (B := X) g h⁻¹
  rw [inv_inv, hP, Matrix.mul_assoc P, h.mul_inv, Matrix.mul_one] at key
  exact key.trans eq_comm

section MulRight

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Type*} [Semiring A]
  (m R : Type*) [Semiring R] [Module R A] [IsScalarTower R A A]

/-- Right multiplication by an invertible matrix is a linear equivalence on rectangular
matrices with the same column index. -/
def mulRightMatrixLinearEquiv (B : GL n A) : Matrix m n A ≃ₗ[R] Matrix m n A :=
  LinearEquiv.ofLinearMap (f := mulRightLinearMap m R B.val)
    (g := mulRightLinearMap m R B⁻¹.val)
    (LinearMap.ext fun X ↦ by simp [Matrix.mul_assoc])
    (LinearMap.ext fun X ↦ by simp [Matrix.mul_assoc])

/-- The forward map is right multiplication. -/
@[simp]
theorem mulRightMatrixLinearEquiv_apply (B : GL n A) (X : Matrix m n A) :
    mulRightMatrixLinearEquiv m R B X = X * B.val := (rfl)

/-- The inverse map is right multiplication by the inverse matrix. -/
@[simp]
theorem mulRightMatrixLinearEquiv_symm_apply (B : GL n A) (X : Matrix m n A) :
    (mulRightMatrixLinearEquiv m R B).symm X = X * B⁻¹.val := (rfl)

/-- Right multiplication by `g` on `m × n` matrices acts by `g` on each of the `m` rows, so its
determinant is `(det g) ^ m`. -/
@[simp]
theorem det_mulRightMatrixLinearEquiv {m R : Type*} [Fintype m] [CommRing R] (g : GL n R) :
    LinearEquiv.det (mulRightMatrixLinearEquiv m R g) = det g ^ Fintype.card m := by
  let e := Matrix.ofLinearEquiv (m := m) (n := n) (α := R) R
  have h : (mulRightMatrixLinearEquiv m R g : Matrix m n R →ₗ[R] Matrix m n R) =
      e.toLinearMap ∘ₗ (LinearMap.pi fun i ↦
        Matrix.vecMulLinear (g : Matrix n n R) ∘ₗ LinearMap.proj i) ∘ₗ e.symm.toLinearMap :=
    LinearMap.ext fun X ↦ Matrix.ext fun i j ↦ by
      simp [e, Matrix.mul_apply_eq_vecMul, Matrix.row_def]
  refine Units.ext ?_
  rw [LinearEquiv.coe_det, h, LinearMap.det_conj, LinearMap.det_pi, Finset.prod_const,
    Finset.card_univ, ← Matrix.mulVecLin_transpose, Matrix.det_mulVecLin, Matrix.det_transpose,
    Units.val_pow_eq_pow_val, val_det_apply]

end MulRight

end

end Matrix.GeneralLinearGroup

namespace Matrix

public section

section SmulMulRightInv

variable {K L β : Type*} [CommRing K] [Field L] [Algebra K L] [Fintype β] [DecidableEq β]

/-- The `K`-linear equivalence `X ↦ z • X * B⁻¹.val.map (algebraMap K L)` for a nonzero
scalar `z` in `L` and an invertible matrix `B` over `K`. -/
def smulMulRightInvLinearEquiv (α : Type*) (z : L) (hz : z ≠ 0)
    (B : GeneralLinearGroup β K) :
    Matrix α β L ≃ₗ[K] Matrix α β L :=
  ((LinearEquiv.smulOfNeZero L (Matrix α β L) z hz).restrictScalars K).trans
    ((B⁻¹.map (algebraMap K L)).mulRightMatrixLinearEquiv α K)

variable {α : Type*}

@[simp] theorem smulMulRightInvLinearEquiv_apply (z : L) (hz : z ≠ 0) (B : GeneralLinearGroup β K)
    (X : Matrix α β L) :
    smulMulRightInvLinearEquiv α z hz B X = z • X * B⁻¹.val.map (algebraMap K L) := by
  simp only [smulMulRightInvLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.smulOfNeZero_apply, GeneralLinearGroup.mulRightMatrixLinearEquiv_apply,
    GeneralLinearGroup.val_map_apply]

/-- The inverse multiplies on the right by the image of `B` and scales by `z⁻¹`. -/
@[simp] theorem smulMulRightInvLinearEquiv_symm_apply (z : L) (hz : z ≠ 0)
    (B : GeneralLinearGroup β K) (Y : Matrix α β L) :
    (smulMulRightInvLinearEquiv α z hz B).symm Y = z⁻¹ • (Y * B.val.map (algebraMap K L)) := by
  simp only [smulMulRightInvLinearEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.restrictScalars_symm_apply, LinearEquiv.smulOfNeZero_symm_apply,
    GeneralLinearGroup.mulRightMatrixLinearEquiv_symm_apply, ← GeneralLinearGroup.map_inv,
    inv_inv, GeneralLinearGroup.val_map_apply, Units.smul_def, Units.val_inv_eq_inv_val,
    Units.val_mk0]

end SmulMulRightInv


/-- A rectangular matrix has a left inverse in the changed bases exactly when it has one in
its original bases. -/
theorem exists_mul_eq_one_units_mul_units_iff {R m n : Type*} [Semiring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (M : Matrix m n R)
    (u : GL m R) (v : GL n R) :
    (∃ L : Matrix n m R, L * (u.val * M * v.val) = 1) ↔ ∃ L : Matrix n m R, L * M = 1 := by
  constructor
  · rintro ⟨L, hL⟩
    have h := congrArg (fun A : Matrix n n R ↦ v.val * A * v⁻¹.val) hL
    refine ⟨v.val * L * u.val, ?_⟩
    simpa [Matrix.mul_assoc, ← Matrix.mul_assoc M] using h
  · rintro ⟨L, hL⟩
    refine ⟨v⁻¹.val * L * u⁻¹.val, ?_⟩
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc u⁻¹.val, ← Matrix.mul_assoc L, hL]

end

end Matrix

namespace Equiv

public section

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  (e : n ≃ p) (R : Type*) [Semiring R]

/-- Reindexing along an equivalence of index types, as a group isomorphism of general linear
groups. -/
def reindexGL : GL n R ≃* GL p R :=
  Units.mapEquiv (Matrix.reindexRingEquiv R e).toMulEquiv

@[simp]
theorem coe_reindexGL (M : GL n R) :
    (reindexGL e R M : Matrix p p R) = (M : Matrix n n R).submatrix e.symm e.symm :=
  (rfl)

/-- Reindexing along the identity equivalence is the identity. -/
@[simp]
theorem reindexGL_refl : (Equiv.refl n).reindexGL R = MulEquiv.refl (GL n R) :=
  (rfl)

/-- The inverse of reindexing is reindexing along the inverse equivalence. -/
@[simp]
theorem reindexGL_symm : (e.reindexGL R).symm = e.symm.reindexGL R :=
  (rfl)

/-- Successive reindexings compose according to the equivalences of index types. -/
@[simp]
theorem reindexGL_trans_reindexGL {q : Type*} [Fintype q] [DecidableEq q] (e' : p ≃ q) :
    (e.reindexGL R).trans (e'.reindexGL R) = (e.trans e').reindexGL R :=
  (rfl)

/-- Reindexing back after reindexing recovers the original invertible matrix. -/
@[simp]
theorem reindexGL_symm_apply_reindexGL (M : GL n R) :
    e.symm.reindexGL R (e.reindexGL R M) = M := by
  rw [← reindexGL_symm, MulEquiv.symm_apply_apply]

/-- Reindexing after reindexing back recovers the original invertible matrix. -/
@[simp]
theorem reindexGL_apply_symm_reindexGL (M : GL p R) :
    e.reindexGL R (e.symm.reindexGL R M) = M := by
  rw [← reindexGL_symm, MulEquiv.apply_symm_apply]

variable {e R} in
/-- An invertible matrix lies in the reindexed image of a subgroup exactly when reindexing it back
lands in the subgroup. -/
theorem mem_map_reindexGL_iff {H : Subgroup (GL n R)} {M : GL p R} :
    M ∈ H.map (e.reindexGL R) ↔ e.symm.reindexGL R M ∈ H := by
  rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, reindexGL_symm]

/-- Over a commutative ring, reindexing does not change the determinant. -/
@[simp]
theorem det_reindexGL {S : Type*} [CommRing S] (M : GL n S) :
    Matrix.GeneralLinearGroup.det (e.reindexGL S M) = Matrix.GeneralLinearGroup.det M :=
  Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply])

end

end Equiv
