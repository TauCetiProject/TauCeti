/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The determinant of two rows in the plane

For vectors `v w : Fin 2 → R` over a commutative ring, `Matrix.of ![v, w]` is the `2 × 2` matrix
with rows `v` and `w`, and its determinant is the area form `v₀ w₁ - v₁ w₀`
(`Matrix.det_fin_two`). This file records how that determinant changes when the two rows are
rescaled, or are both moved by the same matrix, as for representatives of points of the projective
line. The second statement is `Matrix.mulVec_area_fin_two` read through `Matrix.det_fin_two`.
Since `(-v₁, v₀) ⬝ᵥ w` is the determinant of the rows `v` and `w`, it also has a form in the single
vector `v`, for its quarter turn `(-v₁, v₀)`.
Over a linearly ordered ring, scaling a whole `2 × 2` matrix by the sign of a nonzero element keeps
its determinant, since the sign squares to one. If `M` and `N` are `2 × 2` matrices whose products
in both orders are the same scalar, the determinant with rows two entries of `M` and the same two
entries of `adj N` vanishes.
The diagonal matrix of a unit and its inverse, indexed by the booleans, has determinant one.

## Main definitions

* `TauCeti.planeDetForm` is the alternating determinant bilinear form on `Fin 2 → R`.

## Main results

* `Matrix.det_of_smul_smul`: rescaling the rows to `s v` and `t w` multiplies the determinant by
  `s t`.
* `Matrix.det_of_swap`, `Matrix.det_of_mul_det_of_sub`: antisymmetry and the three-term Plücker
  relation.
* `Matrix.det_of_ne_zero_or`: without zero divisors, a nonzero vector has nonzero determinant with
  one of two vectors whose determinant is nonzero.
* `Matrix.det_of_mul_det_of_ne_zero_or`: without zero divisors, for two pairs of vectors with
  nonzero determinants, the two products of mixed determinants do not both vanish.
* `Matrix.det_of_mulVec_mulVec`: applying a matrix `A` to both rows multiplies the determinant by
  `det A`.
* `Matrix.transpose_mulVec_quarterTurn_mulVec`: the transpose of a matrix `A` sends the quarter turn
  of `A v` to `det A` times the quarter turn of `v`.
* `Matrix.det_sign_smul_fin_two`: scaling a `2 × 2` matrix by the sign of a nonzero element,
  such as its trace, keeps its determinant.
* `Matrix.IsSymm.det_fin_two`: the determinant of a symmetric `2 × 2` matrix over a commutative
  ring is `A 0 0 * A 1 1 - A 0 1 ^ 2`.
* `Matrix.det_of_apply_adjugate_apply_eq_zero`: if `M N = N M = c`, then the `2 × 4`
  matrix with rows the entries of `M` and of `adj N` has vanishing `2 × 2` minors.
* `Matrix.det_diagonal_bool_units`: for a unit `α`, the matrix `diag(α, α⁻¹)` indexed by the
  booleans has determinant one.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The determinant of two rescaled rows is the determinant of the rows times both scalars. -/
theorem det_of_smul_smul (s t : R) (v w : Fin 2 → R) :
    (of ![s • v, t • w]).det = s * t * (of ![v, w]).det := by
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exchanging two rows of the plane changes the sign of their determinant. -/
theorem det_of_swap (v w : Fin 2 → R) : (of ![w, v]).det = -(of ![v, w]).det := by
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
  ring

/-- The three-term Plücker relation between the determinants of four vectors of the plane. -/
theorem det_of_mul_det_of_sub (u v w z : Fin 2 → R) :
    (of ![z, v]).det * (of ![w, u]).det - (of ![z, u]).det * (of ![w, v]).det =
      (of ![z, w]).det * (of ![v, u]).det := by
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
  ring

/-- Over a ring without zero divisors, a nonzero vector of the plane has nonzero determinant with
one of two vectors `u, v` whose determinant is nonzero. -/
theorem det_of_ne_zero_or [NoZeroDivisors R] {u v z : Fin 2 → R} (huv : (of ![u, v]).det ≠ 0)
    (hz : z ≠ 0) : (of ![z, u]).det ≠ 0 ∨ (of ![z, v]).det ≠ 0 := by
  by_contra! h
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one] at h huv
  refine hz (funext (Fin.forall_fin_two.2
    ⟨(mul_eq_zero.1 ?_).resolve_left huv, (mul_eq_zero.1 ?_).resolve_left huv⟩))
  · linear_combination u 0 * h.2 - v 0 * h.1
  · linear_combination u 1 * h.2 - v 1 * h.1

/-- Over a ring without zero divisors, write `[u, v]` for the determinant with rows `u` and `v`. If
`[u, v]` and `[w, z]` are nonzero, then the products `[z, u] [w, v]` and `[z, v] [w, u]` do not both
vanish. -/
theorem det_of_mul_det_of_ne_zero_or [NoZeroDivisors R] {u v w z : Fin 2 → R}
    (huv : (of ![u, v]).det ≠ 0) (hwz : (of ![w, z]).det ≠ 0) :
    (of ![z, u]).det * (of ![w, v]).det ≠ 0 ∨ (of ![z, v]).det * (of ![w, u]).det ≠ 0 := by
  by_contra! h
  have := det_of_mul_det_of_sub u v w z
  rw [h.1, h.2, sub_zero, det_of_swap w z, det_of_swap u v, neg_mul_neg] at this
  exact mul_ne_zero hwz huv this.symm

open scoped Matrix in
/-- The determinant of the images of two rows under a matrix `A` is their determinant times
`det A`. -/
theorem det_of_mulVec_mulVec (A : Matrix (Fin 2) (Fin 2) R) (v w : Fin 2 → R) :
    (of ![A *ᵥ v, A *ᵥ w]).det = A.det * (of ![v, w]).det := by
  simpa only [det_fin_two, of_apply, cons_val_zero, cons_val_one] using mulVec_area_fin_two A v w

open scoped Matrix in
/-- For the quarter turn `(-v₁, v₀)` of a vector `v` of the plane, `Aᵀ` sends the quarter turn of
`A v` to `det A` times the quarter turn of `v`. -/
theorem transpose_mulVec_quarterTurn_mulVec (A : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R) :
    Aᵀ *ᵥ ![-(A *ᵥ v) 1, (A *ᵥ v) 0] = A.det • ![-v 1, v 0] := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, det_fin_two] <;> ring

/-- Scaling a `2 × 2` matrix by the sign of a nonzero element does not change its determinant. -/
theorem det_sign_smul_fin_two [LinearOrder R] {a : R} (ha : a ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) R) : ((SignType.sign a : R) • A).det = A.det := by
  rw [det_smul, Fintype.card_fin, sq, ← SignType.coe_mul,
    SignType.mul_self_eq_one_iff.2 (sign_ne_zero.2 ha), SignType.coe_one, one_mul]

/-- The determinant of a symmetric `2 × 2` matrix `A` over a commutative ring is
`A₀₀ A₁₁ - A₀₁²`. -/
theorem IsSymm.det_fin_two {A : Matrix (Fin 2) (Fin 2) R} (hA : A.IsSymm) :
    A.det = A 0 0 * A 1 1 - A 0 1 ^ 2 := by
  rw [Matrix.det_fin_two, hA.apply 0 1, sq]

/-- If `M N = N M = c` for `2 × 2` matrices, then the `2 × 4` matrix whose two rows are the entries
of `M` and of `adj N`, in the same order, has vanishing `2 × 2` minors. If `c` is a unit, then
moreover `adj N` is the multiple `(det N / c) M` of `M`; here there is no hypothesis on `c`. -/
theorem det_of_apply_adjugate_apply_eq_zero {M N : Matrix (Fin 2) (Fin 2) R} {c : R}
    (h : M * N = c • 1) (h' : N * M = c • 1) (p p' : Fin 2 × Fin 2) :
    (of ![![M p.1 p.2, M p'.1 p'.2],
      ![adjugate N p.1 p.2, adjugate N p'.1 p'.2]]).det = 0 := by
  have e (i j) := congr_fun₂ h i j
  have e' (i j) := congr_fun₂ h' i j
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false,
    mul_one, mul_zero] at e e'
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := p'
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, det_fin_two, adjugate_fin_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one] <;> grind

/-- For a unit `α`, the diagonal matrix `diag(α, α⁻¹)` indexed by the booleans, with `false` the
first index, has determinant one. -/
theorem det_diagonal_bool_units {α : Rˣ} :
    (diagonal fun b : Bool ↦ if b then ((α⁻¹ : Rˣ) : R) else α).det = 1 := by
  simp

end Matrix

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The determinant bilinear form on `Fin 2 → R` sends `(a, b)` to `a₀ b₁ - a₁ b₀`. -/
def planeDetForm : LinearMap.BilinForm R (Fin 2 → R) :=
  (Matrix.detRowAlternating (R := R) (n := Fin 2)).toMultilinearMap.toBilinMap

/-- Evaluation of the determinant bilinear form on two vectors of length two. -/
@[simp]
theorem planeDetForm_apply (a b : Fin 2 → R) :
    planeDetForm a b = a 0 * b 1 - a 1 * b 0 :=
  (MultilinearMap.toBilinMap_apply _ a b).trans (Matrix.detRowAlternating_fin_two a b)

/-- The determinant bilinear form is alternating. -/
theorem isAlt_planeDetForm : (planeDetForm (R := R)).IsAlt :=
  Matrix.detRowAlternating.isAlt_toBilinMap

end TauCeti
