/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# The matrices `1 - u ⊗ v`

This file develops the matrix calculus for the rank-one perturbations `1 - vecMulVec u v` of the
identity: their products, the commutation and braid relations, the quadratic relation, the
inverse, the determinant, and the resulting element of the general linear group. Everything is
stated for plain pairs of vectors, and apart from the annihilation hypothesis `l ᵥ* x = 0` below,
every hypothesis is a value of one of the pairings `v ⬝ᵥ u` of the vectors involved.

The products, the commutation and braid relations, the two-sided inverse, the general linear
group element and the action on row vectors hold over an arbitrary ring, where the scalar of a
product sits between the two vectors: `vecMulVec u (c • v)` has entries `u i * c * v j`. The
quadratic relation, the determinant, the matrix inverse `⁻¹` and the induced linear automorphisms
are stated over a commutative ring. The action of a scaled perturbation `1 - c • vecMulVec v w` on
a column vector is computed for vectors in any algebra over a commutative ring. The file also
computes leading block minors of rank-one perturbations of a diagonal matrix, and shows that over
any semiring multiplication by `1 + vecMulVec u l` adds multiples of `l ᵥ* x` to the rows of a
matrix `x`, and so fixes `x` when `l ᵥ* x = 0`.

## Main definitions

* `TauCeti.oneSubVecMulVecGL`: `1 - vecMulVec u v` as an element of the general linear group, when
  its self-pairing `v ⬝ᵥ u` is `t + 1` for a unit `t`.

## Main results

* `TauCeti.one_sub_vecMulVec_mul_comm` and `TauCeti.one_sub_vecMulVec_braid`: the commutation and
  braid relations, from the values of the pairings.
* `TauCeti.one_sub_vecMulVec_mul_self`: the quadratic relation.
* `TauCeti.det_one_sub_vecMulVec`, `TauCeti.det_one_add_smul_vecMulVec`, and
  `TauCeti.inv_one_sub_vecMulVec`: the determinants of `1 - vecMulVec u v` and
  `1 + c • vecMulVec u v`, and the inverse.
* `TauCeti.one_sub_vecMulVec_mulVec`, `TauCeti.oneSubVecMulVecGL_toLinearEquiv_apply`, and its
  inverse counterpart compute the matrix-vector product and induced linear automorphism on column
  vectors, and `TauCeti.vecMul_one_sub_vecMulVec` the vector-matrix product on row vectors.
* `Matrix.one_add_vecMulVec_mul_eq_self`: if the row `l` annihilates `x`, then
  `(1 + vecMulVec u l) * x = x` for every column `u`.
* `Matrix.one_add_vecMulVec_mul_apply` and `Matrix.isUnit_one_add_vecMulVec`: the rows of
  `(1 + vecMulVec u v) * A`, and the invertibility of `1 + vecMulVec u v` when `v ⬝ᵥ u = 0`.
* `Matrix.GeneralLinearGroup.coe_mul_one_add_vecMulVec_mul_inv`: conjugating `1 + u vᵀ` by `g`
  gives `1 + (g u) (vᵀ g⁻¹)`.
* `Matrix.GeneralLinearGroup.coe_mul_one_add_single_mul_inv`: the case of an elementary matrix
  `1 + c Eᵢⱼ`.
* `Matrix.one_sub_smul_vecMulVec_mulVec`: the matrix `1 - c v wᵀ`, such as a Householder
  reflection, sends `x` to `x - c v (w ⬝ᵥ x)`.
* `Matrix.det_toSquareBlockProp_diagonal_sub_smul_vecMulVec`: leading block determinant of
  `diagonal d - c • (diagonal d * vecMulVec v w * diagonal d)`.
-/

public section

open Matrix

namespace TauCeti

variable {R α : Type*} [Fintype α] [DecidableEq α]

section Ring

variable [Ring R]

/-- The product of two rank-one perturbations of the identity. -/
theorem one_sub_vecMulVec_mul_one_sub_vecMulVec (u₁ v₁ u₂ v₂ : α → R) :
    (1 - vecMulVec u₁ v₁) * (1 - vecMulVec u₂ v₂) =
      1 - vecMulVec u₁ v₁ - vecMulVec u₂ v₂ + vecMulVec u₁ ((v₁ ⬝ᵥ u₂) • v₂) := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, vecMulVec_mul_vecMulVec]
  abel

/-- Two rank-one perturbations of the identity commute when their cross-pairings vanish. -/
theorem one_sub_vecMulVec_mul_comm {u₁ v₁ u₂ v₂ : α → R} (h₁₂ : v₁ ⬝ᵥ u₂ = 0)
    (h₂₁ : v₂ ⬝ᵥ u₁ = 0) :
    (1 - vecMulVec u₁ v₁) * (1 - vecMulVec u₂ v₂) =
      (1 - vecMulVec u₂ v₂) * (1 - vecMulVec u₁ v₁) := by
  simp only [one_sub_vecMulVec_mul_one_sub_vecMulVec, h₁₂, h₂₁, zero_smul, vecMulVec_zero]
  abel

/-- Two rank-one perturbations of the identity obey the braid relation when each self-pairing
equals one plus the product of the cross-pairings, taken in the order starting with its own
row vector. -/
theorem one_sub_vecMulVec_braid {u₁ v₁ u₂ v₂ : α → R}
    (h₁ : v₁ ⬝ᵥ u₁ = 1 + (v₁ ⬝ᵥ u₂) * (v₂ ⬝ᵥ u₁))
    (h₂ : v₂ ⬝ᵥ u₂ = 1 + (v₂ ⬝ᵥ u₁) * (v₁ ⬝ᵥ u₂)) :
    (1 - vecMulVec u₁ v₁) * (1 - vecMulVec u₂ v₂) * (1 - vecMulVec u₁ v₁) =
      (1 - vecMulVec u₂ v₂) * (1 - vecMulVec u₁ v₁) * (1 - vecMulVec u₂ v₂) := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, vecMulVec_mul_vecMulVec, smul_dotProduct,
    smul_eq_mul, h₁, h₂, add_smul, one_smul, vecMulVec_add]
  abel

/-- A right inverse for a rank-one perturbation of the identity whose self-pairing is `t + 1`. -/
theorem one_sub_vecMulVec_mul_inv (t : Rˣ) {u v : α → R} (h : v ⬝ᵥ u = (t : R) + 1) :
    (1 - vecMulVec u v) * (1 - vecMulVec u (((t⁻¹ : Rˣ) : R) • v)) = 1 := by
  simp only [one_sub_vecMulVec_mul_one_sub_vecMulVec, h, smul_smul, add_mul, one_mul,
    Units.mul_inv, add_smul, one_smul, vecMulVec_add]
  abel

/-- A left inverse for a rank-one perturbation of the identity whose self-pairing is `t + 1`. -/
theorem one_sub_vecMulVec_inv_mul (t : Rˣ) {u v : α → R} (h : v ⬝ᵥ u = (t : R) + 1) :
    (1 - vecMulVec u (((t⁻¹ : Rˣ) : R) • v)) * (1 - vecMulVec u v) = 1 := by
  simp only [one_sub_vecMulVec_mul_one_sub_vecMulVec, smul_dotProduct, smul_eq_mul, h, mul_add,
    Units.inv_mul, mul_one, add_smul, one_smul, vecMulVec_add]
  abel

/-- A rank-one perturbation of the identity as an element of the general linear group, when its
self-pairing is `t + 1`. -/
def oneSubVecMulVecGL (t : Rˣ) (u v : α → R) (h : v ⬝ᵥ u = (t : R) + 1) : GL α R where
  val := 1 - vecMulVec u v
  inv := 1 - vecMulVec u (((t⁻¹ : Rˣ) : R) • v)
  val_inv := one_sub_vecMulVec_mul_inv t h
  inv_val := one_sub_vecMulVec_inv_mul t h

/-- The matrix underlying `TauCeti.oneSubVecMulVecGL`. -/
@[simp]
theorem coe_oneSubVecMulVecGL (t : Rˣ) (u v : α → R) (h : v ⬝ᵥ u = (t : R) + 1) :
    (oneSubVecMulVecGL t u v h : Matrix α α R) = 1 - vecMulVec u v :=
  (rfl)

/-- The matrix underlying the inverse of `TauCeti.oneSubVecMulVecGL`. -/
@[simp]
theorem coe_oneSubVecMulVecGL_inv (t : Rˣ) (u v : α → R) (h : v ⬝ᵥ u = (t : R) + 1) :
    (↑(oneSubVecMulVecGL t u v h)⁻¹ : Matrix α α R) = 1 - vecMulVec u (((t⁻¹ : Rˣ) : R) • v) :=
  (rfl)

/-- A rank-one perturbation of the identity subtracts the column pairing in the row direction:
`w (1 - u vᵀ) = w - (w ⬝ᵥ u) vᵀ`, the row counterpart of `TauCeti.one_sub_vecMulVec_mulVec`. -/
theorem vecMul_one_sub_vecMulVec (u v w : α → R) :
    w ᵥ* (1 - vecMulVec u v) = w - (w ⬝ᵥ u) • v := by
  rw [vecMul_sub, vecMul_one, vecMul_vecMulVec]

end Ring

variable [CommRing R]

/-- A rank-one perturbation of the identity subtracts the row pairing in the column direction. -/
theorem one_sub_vecMulVec_mulVec (u v x : α → R) :
    (1 - vecMulVec u v) *ᵥ x = x - (v ⬝ᵥ x) • u := by
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

/-- The quadratic relation for a rank-one perturbation of the identity whose self-pairing is
`t + 1`. -/
theorem one_sub_vecMulVec_mul_self (t : R) {u v : α → R} (h : v ⬝ᵥ u = t + 1) :
    (1 - vecMulVec u v) * (1 - vecMulVec u v) = (1 - t) • (1 - vecMulVec u v) + t • 1 := by
  rw [one_sub_vecMulVec_mul_one_sub_vecMulVec, h, vecMulVec_smul]
  module

/-- The determinant of a rank-one perturbation of the identity in terms of its self-pairing. -/
@[simp]
theorem det_one_sub_vecMulVec (u v : α → R) : (1 - vecMulVec u v).det = 1 - v ⬝ᵥ u := by
  rw [sub_eq_add_neg, ← neg_vecMulVec, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_neg]
  ring

/-- The determinant of a scaled rank-one perturbation `1 + c • vecMulVec u v` of the identity in
terms of its self-pairing. -/
@[simp]
theorem det_one_add_smul_vecMulVec (c : R) (u v : α → R) :
    (1 + c • vecMulVec u v).det = 1 + c * (v ⬝ᵥ u) := by
  rw [← sub_neg_eq_add, ← neg_smul, ← smul_vecMulVec, det_one_sub_vecMulVec, dotProduct_smul,
    smul_eq_mul]
  ring

/-- The inverse of a rank-one perturbation of the identity whose self-pairing is `t + 1`.

This is not a `simp` lemma: the unit `t` occurs only in the right-hand side and in the
hypothesis, so `simp` cannot infer it from the left-hand side. Consumers that fix `t` — such as
`TauCeti.KnotTheory.inv_reducedBurauColMatrix` — carry the `simp` attribute instead. -/
theorem inv_one_sub_vecMulVec (t : Rˣ) {u v : α → R} (h : v ⬝ᵥ u = (t : R) + 1) :
    (1 - vecMulVec u v)⁻¹ = 1 - ((t⁻¹ : Rˣ) : R) • vecMulVec u v :=
  Matrix.inv_eq_right_inv <| by rw [← vecMulVec_smul, one_sub_vecMulVec_mul_inv t h]

/-- The induced linear automorphism subtracts the row pairing in the column direction. -/
@[simp]
theorem oneSubVecMulVecGL_toLinearEquiv_apply (t : Rˣ) (u v x : α → R)
    (h : v ⬝ᵥ u = (t : R) + 1) :
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R (α → R)
      (Matrix.GeneralLinearGroup.toLin (oneSubVecMulVecGL t u v h))) x =
        x - (v ⬝ᵥ x) • u := by
  simp only [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
    Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply, coe_oneSubVecMulVecGL,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]

/-- The inverse induced automorphism rescales the same row pairing by the inverse unit. -/
@[simp]
theorem oneSubVecMulVecGL_toLinearEquiv_symm_apply (t : Rˣ) (u v x : α → R)
    (h : v ⬝ᵥ u = (t : R) + 1) :
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R (α → R)
      (Matrix.GeneralLinearGroup.toLin (oneSubVecMulVecGL t u v h))).symm x =
        x - ((↑t⁻¹ : R) * (v ⬝ᵥ x)) • u := by
  rw [LinearEquiv.symm_apply_eq, oneSubVecMulVecGL_toLinearEquiv_apply]
  have ht : (↑t⁻¹ : R) * (v ⬝ᵥ x) * t = v ⬝ᵥ x := by rw [mul_right_comm, Units.inv_mul, one_mul]
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, h, mul_add, mul_one, ht]
  module

end TauCeti

namespace Matrix

variable {n R α : Type*} [Fintype n] [DecidableEq n] [CommRing R] [Ring α] [Algebra R α]

/-- **Shears fixing a matrix.** If the row `l` annihilates `x`, then `(1 + u l) x = x` for every
column `u`. -/
theorem one_add_vecMulVec_mul_eq_self {S r : Type*} [Semiring S] {x : Matrix n r S} {l : n → S}
    (hl : l ᵥ* x = 0) (u : n → S) : (1 + vecMulVec u l) * x = x := by
  rw [Matrix.add_mul, Matrix.one_mul, vecMulVec_mul, hl, vecMulVec_zero, add_zero]

/-- **Rank-one row operations.** Multiplication on the left by `1 + u vᵀ` adds `u i` times the
combination `vᵀ A` of the rows to the row `i` of `A`. -/
theorem one_add_vecMulVec_mul_apply {S r : Type*} [Semiring S] (u v : n → S) (A : Matrix n r S)
    (i : n) : ((1 + vecMulVec u v) * A : Matrix n r S) i = A i + u i • (v ᵥ* A) := by
  ext j
  simp [Matrix.add_mul, vecMulVec_mul, vecMulVec_apply]

/-- The matrix `1 + u vᵀ` is invertible when `v ⬝ᵥ u = 0`; its inverse is `1 - u vᵀ`. -/
theorem isUnit_one_add_vecMulVec {S : Type*} [Ring S] {u v : n → S} (h : v ⬝ᵥ u = 0) :
    IsUnit (1 + vecMulVec u v) := by
  have hu := (TauCeti.oneSubVecMulVecGL (-1) u (-v) (by simp [h])).isUnit
  rwa [TauCeti.coe_oneSubVecMulVecGL, vecMulVec_neg, sub_neg_eq_add] at hu

/-- **Conjugating a rank-one perturbation of the identity.** Conjugating `1 + u vᵀ` by an
invertible matrix `g` gives `1 + (g u) (vᵀ g⁻¹)`. -/
theorem GeneralLinearGroup.coe_mul_one_add_vecMulVec_mul_inv {S : Type*} [Semiring S]
    (g : GL n S) (u v : n → S) :
    (g : Matrix n n S) * (1 + vecMulVec u v) * ((g⁻¹ : GL n S) : Matrix n n S) =
      1 + vecMulVec ((g : Matrix n n S) *ᵥ u) (v ᵥ* ((g⁻¹ : GL n S) : Matrix n n S)) := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Units.mul_inv, mul_vecMulVec, vecMulVec_mul]

/-- **Conjugating an elementary matrix.** Conjugating `1 + c Eᵢⱼ` by an invertible matrix `g` gives
`1 + u (c v)`, where `u` is the `i`-th column of `g` and `v` is the `j`-th row of `g⁻¹`. -/
theorem GeneralLinearGroup.coe_mul_one_add_single_mul_inv {S : Type*} [Semiring S]
    (g : GL n S) (i j : n) (c : S) :
    (g : Matrix n n S) * (1 + single i j c) * ((g⁻¹ : GL n S) : Matrix n n S) =
      1 + vecMulVec ((g : Matrix n n S).col i) (c • ((g⁻¹ : GL n S) : Matrix n n S).row j) := by
  rw [← one_mul c, ← vecMulVec_single_single, coe_mul_one_add_vecMulVec_mul_inv, mulVec_single_one,
    single_vecMul, one_mul]

/-- The matrix `1 - c v wᵀ` sends `x` to `x - c v (w ⬝ᵥ x)`, with the scalar `w ⬝ᵥ x` acting on
the right of `v`. -/
theorem one_sub_smul_vecMulVec_mulVec (c : R) (v w x : n → α) :
    (1 - c • vecMulVec v w) *ᵥ x = x - c • MulOpposite.op (w ⬝ᵥ x) • v := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]

/-- Leading block determinant of a rank-one diagonal perturbation
`diagonal d - c • (diagonal d * vecMulVec v w * diagonal d)` on any predicate `P : n → Prop`. -/
theorem det_toSquareBlockProp_diagonal_sub_smul_vecMulVec (d v w : n → R) (c : R) (P : n → Prop)
    [DecidablePred P] :
    ((diagonal d - c • (diagonal d * vecMulVec v w * diagonal d)).toBlock P P).det =
      (∏ i : {i // P i}, d i) * (1 - c * ∑ l ∈ Finset.univ.filter P, w l * d l * v l) := by
  let J_P : Matrix {i // P i} {i // P i} R := diagonal fun i ↦ d i
  let v_P : {i // P i} → R := fun i ↦ v i
  let w_P : {i // P i} → R := fun i ↦ w i * d i
  have hblk : (diagonal d - c • (diagonal d * vecMulVec v w * diagonal d)).toBlock P P =
      J_P * (1 + (-c) • vecMulVec v_P w_P) := by
    ext i j
    by_cases hij : i = j <;>
      simp [J_P, v_P, w_P, vecMulVec_apply, Subtype.val_inj,
        hij] <;> ring
  have hdot : w_P ⬝ᵥ v_P = ∑ l ∈ Finset.univ.filter P, w l * d l * v l := by
    simp only [w_P, v_P, dotProduct,
      Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ Finset.mem_filter_univ _)]
  rw [hblk, Matrix.det_mul, Matrix.det_diagonal, TauCeti.det_one_add_smul_vecMulVec, hdot]
  ring

end Matrix
