/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TriangleGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjJ.Basic
public import TauCeti.NumberTheory.Modular.Relations
import TauCeti.Algebra.Group.Conj
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Pinned generators of the modular triangle group

The integral matrices `R = S T` and `U = S T⁻¹` have different central signs:
`R³ = -I`, whereas `U³ = I`. Their projective classes both have order three.
Together with the class of `S` of order two and the infinite-order class of `T`,
these give the surjection `modularHom : TriangleGroup 3 2 0 →* PSL(2, ℤ)` sending
`x, y, z` to `U, S, T`. This convention makes the cusp generator the positive
translation and fixes the product relation `T S U = 1` projectively, as needed
for coset permutation triples.

We use Mathlib's quotient projection and coercion into `PSL(2, ℤ)` directly.
The center is already described by
`Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one`, and the
projective relations for `S` come from `TauCeti.NumberTheory.Modular.Relations`.
Projectively, `S * T = R` and `S * R = T`, and `S` and `R` have finite order.
Reduced to any commutative ring, `T`, `S` and `U` act on column vectors by
`(x, y) ↦ (x + y, y)`, `(x, y) ↦ (-y, x)` and `(x, y) ↦ (-y, x - y)`.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter VII, §1.
-/

public section

open Matrix
open scoped MatrixGroups

namespace TauCeti.ModularGroup

open _root_.ModularGroup

/-- The integral generator `R = S T`, whose cube is `-I`. -/
def R : SL(2, ℤ) := S * T

/-- The integral generator `U = S T⁻¹`, whose cube is `I`. -/
def U : SL(2, ℤ) := S * T⁻¹

/-- The pinned product convention for `R`. -/
theorem R_def : R = S * T := (rfl)

/-- The pinned product convention for `U`. -/
theorem U_def : U = S * T⁻¹ := (rfl)

/-- The matrix of `R = S T`. -/
@[simp]
theorem coe_R : (R : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 1] := by
  decide

/-- The matrix of `U = S T⁻¹`. -/
@[simp]
theorem coe_U : (U : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, -1] := by
  decide

/-! ### The generators acting on coordinates -/

section Coordinates

variable {A : Type*} [CommRing A] (w : Fin 2 → A)

/-- `T = !![1, 1; 0, 1]` sends `(x, y)` to `(x + y, y)`. -/
@[simp]
theorem map_T_smul : SpecialLinearGroup.map (Int.castRingHom A) T • w = ![w 0 + w 1, w 1] := by
  simp only [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coe_T]

/-- `S = !![0, -1; 1, 0]` sends `(x, y)` to `(-y, x)`. -/
@[simp]
theorem map_S_smul : SpecialLinearGroup.map (Int.castRingHom A) S • w = ![-w 1, w 0] := by
  simp only [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coe_S]

/-- `U = S T⁻¹ = !![0, -1; 1, -1]` sends `(x, y)` to `(-y, x - y)`. -/
@[simp]
theorem map_U_smul : SpecialLinearGroup.map (Int.castRingHom A) U • w = ![-w 1, w 0 - w 1] := by
  simp only [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coe_U, sub_eq_add_neg]

end Coordinates

/-- `R³ = -I`, so the integral lift `R` does not have order three. -/
@[simp]
theorem R_pow_three : R ^ 3 = (-1 : SL(2, ℤ)) := by
  decide

/-- `R⁶ = I` in the integral modular group. -/
theorem R_pow_six : R ^ 6 = 1 := by
  calc
    R ^ 6 = (R ^ 3) ^ 2 := pow_mul R 3 2
    _ = 1 := by rw [R_pow_three]; decide

/-- Unlike `R`, the integral lift `U` already satisfies `U³ = I`. -/
@[simp]
theorem U_pow_three : U ^ 3 = 1 := by
  decide

/-- The integral generators `R⁻¹` and `U` are conjugate up to sign. -/
theorem S_mul_R_inv_mul_S_inv : S * R⁻¹ * S⁻¹ = -U := by
  decide

/-- Coordinate reflection sends `R = S T` to `-U`. -/
@[simp]
theorem conjJ_R : SpecialLinearGroup.conjJ R = -U := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Conjugating `R⁻¹` by `S⁻¹` on the left and `S` on the right yields `conjJ R`. -/
theorem S_inv_mul_R_inv_mul_S : S⁻¹ * (R⁻¹ * S) = SpecialLinearGroup.conjJ R := by
  rw [conjJ_R]; decide

/-- The square of `R` is the rotation `T⁻¹ S` fixing `ρ`, with no central sign. -/
theorem R_sq : R ^ 2 = T⁻¹ * S := by
  decide

/-- Recovering the translation from `R`, with the inverse of `S`. -/
theorem S_inv_mul_R : S⁻¹ * R = T := by
  simp [R]

/-- Recovering the translation from `R`, with its central sign retained. -/
theorem neg_S_mul_R : -S * R = T := by
  rw [← S_inv, S_inv_mul_R]

/-- Recovering the inverse translation from `U`. -/
theorem S_inv_mul_U : S⁻¹ * U = T⁻¹ := by
  simp [U]

/-- Recovering the translation from `U` and `S`: `T = U⁻¹ S`. -/
theorem U_inv_mul_S : U⁻¹ * S = T := by
  simp [U]

/-- The product of the two generators gives a conjugate of the square translation. -/
theorem R_mul_U_inv : R * U⁻¹ = S * T ^ 2 * S⁻¹ := by
  simp [R, U, pow_two, mul_assoc]

/-- The integral reversed triangle product is `-I`, not `I`. -/
theorem T_mul_S_mul_U : T * S * U = (-1 : SL(2, ℤ)) := by
  decide

/-- The square of `T S` is `U`, with no central sign. -/
theorem T_mul_S_sq : (T * S) ^ 2 = U :=
  mul_left_cancel (a := T * S) (by rw [T_mul_S_mul_U, ← pow_succ', T_mul_S_pow_three])

/-- `T S = -U²`, from `T S U = -1` and `U³ = 1`. -/
theorem T_mul_S_eq_neg_U_sq : T * S = -U ^ 2 := by
  rw [← mul_one (T * S), ← U_pow_three, pow_succ' U 2, ← mul_assoc, T_mul_S_mul_U, neg_one_mul]

/-- The negative `-U = [[0, 1], [-1, 1]]` of `U` has order six: its cube is `-1`. -/
@[simp]
theorem neg_U_pow_three : (-U) ^ 3 = (-1 : SL(2, ℤ)) := by
  rw [Odd.neg_pow (by decide), U_pow_three]

/-- Recovering the translation from `-U` and `S`. -/
theorem neg_U_inv_mul_S_inv : (-U)⁻¹ * S⁻¹ = T := by
  decide

/-- `-U` is the product `T (S T S⁻¹)` of the unipotent generators `[[1, 1], [0, 1]]` and
`[[1, 0], [-1, 1]]`. -/
theorem T_mul_S_mul_T_mul_S_inv : T * (S * T * S⁻¹) = -U := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]

/-- The projective class of `R` has cube one. -/
@[simp]
theorem coe_R_pow_three : (R : PSL(2, ℤ)) ^ 3 = 1 := by
  rw [← QuotientGroup.mk_pow, R_pow_three, QuotientGroup.eq_one_iff]
  simp

/-- The projective class of `U` has cube one. -/
@[simp]
theorem coe_U_pow_three : (U : PSL(2, ℤ)) ^ 3 = 1 := by
  rw [← QuotientGroup.mk_pow, U_pow_three, QuotientGroup.mk_one]

/-- Projectively, the square of `R` is its inverse. -/
theorem coe_R_sq : (R : PSL(2, ℤ)) ^ 2 = (R : PSL(2, ℤ))⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_succ, coe_R_pow_three])

/-- In `PSL(2, ℤ)`, the inverse of the order-three generator `U = S T⁻¹` is `U²`. -/
theorem coe_U_inv : (U : PSL(2, ℤ))⁻¹ = (U : PSL(2, ℤ)) ^ 2 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', coe_U_pow_three])

/-- In `PSL(2, ℤ)`, the square of `U⁻¹` is `U`. -/
theorem coe_U_inv_sq : (U : PSL(2, ℤ))⁻¹ ^ 2 = U := by
  rw [inv_pow, inv_eq_iff_mul_eq_one, ← pow_succ, coe_U_pow_three]

/-- The triangle relation in the convention with positive cusp translation. -/
theorem coe_T_mul_coe_S_mul_coe_U : (T : PSL(2, ℤ)) * S * U = 1 := by
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, T_mul_S_mul_U,
    QuotientGroup.eq_one_iff]
  simp

/-- Projectively, `U` is conjugate to the inverse of `R` by `S`. -/
theorem coe_S_mul_coe_R_inv_mul_coe_S_inv :
    (S : PSL(2, ℤ)) * (R : PSL(2, ℤ))⁻¹ * (S : PSL(2, ℤ))⁻¹ = U := by
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, S_mul_R_inv_mul_S_inv]
  apply QuotientGroup.eq.mpr
  simp [SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]

/-- Projectively, `R` is conjugate to the inverse of `U` by `S`. -/
theorem coe_S_mul_coe_U_inv_mul_coe_S :
    (S : PSL(2, ℤ)) * (U : PSL(2, ℤ))⁻¹ * S = R := by
  rw [R_def, U_def, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    _root_.mul_inv_rev, inv_inv, coe_S_inv, ← mul_assoc (S : PSL(2, ℤ)) T S,
    _root_.Matrix.ProjectiveSpecialLinearGroup.mul_coe_S_mul_coe_S]

/-- In `PSL(2, ℤ)`, `U = S T⁻¹` is conjugate to `R² = (S T)⁻¹` (namely by `S`). -/
@[simp high]
theorem isConj_coe_U_coe_R_sq : IsConj (U : PSL(2, ℤ)) ((R : PSL(2, ℤ)) ^ 2) := by
  rw [coe_R_sq]
  exact (isConj_iff.mpr ⟨(S : PSL(2, ℤ)), coe_S_mul_coe_R_inv_mul_coe_S_inv⟩).symm

/-- In `PSL(2, ℤ)`, `R = S T` is conjugate to `U² = (S T⁻¹)⁻¹` (namely by `S`). -/
@[simp high]
theorem isConj_coe_R_coe_U_sq : IsConj (R : PSL(2, ℤ)) ((U : PSL(2, ℤ)) ^ 2) := by
  have h : IsConj (U : PSL(2, ℤ))⁻¹ ((R : PSL(2, ℤ))⁻¹)⁻¹ :=
    TauCeti.isConj_inv_iff.mpr (coe_R_sq ▸ isConj_coe_U_coe_R_sq)
  simpa [coe_U_inv] using h.symm

/-- The projective class of `R` has exact order three. -/
@[simp]
theorem orderOf_coe_R : orderOf (R : PSL(2, ℤ)) = 3 := by
  apply orderOf_eq_prime coe_R_pow_three
  rw [ne_eq, QuotientGroup.eq_one_iff,
    SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  decide

/-- The projective class of `U` has exact order three. -/
@[simp]
theorem orderOf_coe_U : orderOf (U : PSL(2, ℤ)) = 3 := by
  apply orderOf_eq_prime coe_U_pow_three
  rw [ne_eq, QuotientGroup.eq_one_iff,
    SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  decide

/-- Projective decomposition `S * T = R`. -/
theorem coe_S_mul_coe_T : (S : PSL(2, ℤ)) * T = R := by
  rw [R_def, QuotientGroup.mk_mul]

/-- Projective recovery `S * R = T`. -/
@[simp]
theorem coe_S_mul_coe_R : (S : PSL(2, ℤ)) * R = T := by
  rw [← coe_S_mul_coe_T, ← mul_assoc, ← sq, coe_S_sq, one_mul]

/-- `S` has finite order in `PSL(2, ℤ)`. -/
theorem isOfFinOrder_coe_S : IsOfFinOrder (S : PSL(2, ℤ)) :=
  orderOf_pos_iff.mp (by simp)

/-- `R` has finite order in `PSL(2, ℤ)`. -/
theorem isOfFinOrder_coe_R : IsOfFinOrder (R : PSL(2, ℤ)) :=
  orderOf_pos_iff.mp (by simp)

/-- The modular triangle homomorphism with `x ↦ U`, `y ↦ S` and `z ↦ T`. -/
def modularHom : TriangleGroup 3 2 0 →* PSL(2, ℤ) :=
  TriangleGroup.lift (U : PSL(2, ℤ)) S T coe_U_pow_three coe_S_sq (pow_zero _)
    coe_T_mul_coe_S_mul_coe_U

/-- The order-three triangle generator maps to `U`. -/
@[simp]
theorem modularHom_x : modularHom (TriangleGroup.x 3 2 0) = (U : PSL(2, ℤ)) :=
  TriangleGroup.lift_x ..

/-- The order-two triangle generator maps to `S`. -/
@[simp]
theorem modularHom_y : modularHom (TriangleGroup.y 3 2 0) = (S : PSL(2, ℤ)) :=
  TriangleGroup.lift_y ..

/-- The cusp triangle generator maps to the positive translation `T`. -/
@[simp]
theorem modularHom_z : modularHom (TriangleGroup.z 3 2 0) = (T : PSL(2, ℤ)) :=
  TriangleGroup.lift_z ..

/-- The modular triangle homomorphism is surjective. -/
theorem modularHom_surjective : Function.Surjective modularHom := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_coe_S_coe_T, Subgroup.closure_le]
  exact Set.pair_subset ⟨TriangleGroup.y 3 2 0, modularHom_y⟩
    ⟨TriangleGroup.z 3 2 0, modularHom_z⟩

end TauCeti.ModularGroup
