/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Negative reflections of matrices

A square matrix `J` over a ring `R` is a **negative reflection** (`Matrix.IsNegReflection J`) if
`J = vecMulVec u w - 1` with `w ⬝ᵥ u = 2`. Unconditionally over any ring, `J` is an involution
(`Matrix.IsNegReflection.mul_self`); over a field of characteristic different from `2` (more
generally when `2` is invertible in `R`), `J + 1` has rank one and `J` fixes a line while negating
a complementary hyperplane.

We prove that negative reflections are involutions (`Matrix.IsNegReflection.mul_self`), are
preserved by conjugation in `GL n R` (`Matrix.IsNegReflection.conj`,
`Matrix.isNegReflection_conj_iff`), include the standard
diagonal negative reflections `diagonal (Pi.single i 2) - 1`
(`Matrix.isNegReflection_diagonal_single_sub_one`), and over a commutative ring without zero
divisors and `(2 : R) ≠ 0` are classified among matrices commuting with an injective diagonal
matrix (`Matrix.IsNegReflection.exists_eq_diagonal_single_sub_one_of_commute_diagonal`).

## References

* lsernau/grh-lean (`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0),
  `src/Lib/Shimura/Transfer/MarkedPairs.lean`: `New.Variety.IsReflection`, generalized to
  arbitrary rings.
-/

public section

open Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix `J` is a **negative reflection** if `J = vecMulVec u w - 1` with `w ⬝ᵥ u = 2`
(so `J + 1` has rank at most one and `J * J = 1`; over a field of characteristic different from `2`,
`J + 1` has rank one and `J` fixes a line while negating a complementary hyperplane). -/
def IsNegReflection {R : Type*} [Ring R] (J : Matrix n n R) : Prop :=
  ∃ u w : n → R, w ⬝ᵥ u = 2 ∧ J = vecMulVec u w - 1

/-- Characterization of `Matrix.IsNegReflection` in terms of outer-product witnesses. -/
theorem isNegReflection_iff {R : Type*} [Ring R] {J : Matrix n n R} :
    IsNegReflection J ↔ ∃ u w : n → R, w ⬝ᵥ u = 2 ∧ J = vecMulVec u w - 1 :=
  Iff.rfl

/-- Every negative reflection is an involution: `J * J = 1`. -/
@[simp]
theorem IsNegReflection.mul_self {R : Type*} [Ring R] {J : Matrix n n R}
    (hJ : IsNegReflection J) : J * J = 1 := by
  rcases isNegReflection_iff.mp hJ with ⟨u, w, hdot, rfl⟩
  have h := TauCeti.one_sub_vecMulVec_mul_inv (1 : Rˣ)
    (by simpa only [Units.val_one, one_add_one_eq_two] using hdot)
  simpa only [inv_one, Units.val_one, one_smul, ← neg_sub (1 : Matrix n n R), neg_mul_neg] using h

/-- Negative reflections are preserved by conjugation in `GL n R`. -/
theorem IsNegReflection.conj {R : Type*} [Ring R] {J : Matrix n n R}
    (hJ : IsNegReflection J) (P : GL n R) :
    IsNegReflection (P.val * J * (P⁻¹).val) := by
  rcases isNegReflection_iff.mp hJ with ⟨u, w, hdot, rfl⟩
  refine isNegReflection_iff.mpr ⟨P.val *ᵥ u, w ᵥ* (P⁻¹).val, ?_, ?_⟩
  · rw [dotProduct_mulVec, vecMul_vecMul, Units.inv_mul, vecMul_one, hdot]
  · rw [mul_sub, sub_mul, mul_one, mul_vecMulVec, vecMulVec_mul, Units.mul_inv]

/-- A conjugate of `J` in `GL n R` is a negative reflection if and only if `J` is. -/
@[simp]
theorem isNegReflection_conj_iff {R : Type*} [Ring R] {J : Matrix n n R} (P : GL n R) :
    IsNegReflection (P.val * J * (P⁻¹).val) ↔ IsNegReflection J := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj P⟩
  have h' := h.conj P⁻¹
  rwa [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv P⁻¹, Matrix.mul_one,
    ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at h'

/-- The diagonal negative reflection `diagonal (Pi.single i 2) - 1` is a negative reflection. -/
theorem isNegReflection_diagonal_single_sub_one {R : Type*} [Ring R] (i : n) :
    IsNegReflection (diagonal (Pi.single i (2 : R)) - 1) := by
  refine isNegReflection_iff.mpr
    ⟨Pi.single i 1, Pi.single i 2, by simp [dotProduct, Pi.single_apply], ?_⟩
  congr 1; ext a b; by_cases ha : a = i <;> by_cases hb : b = i <;>
    simp [ha, hb, Ne.symm, diagonal_apply, vecMulVec_apply]

/-- Over a commutative ring without zero divisors and `(2 : R) ≠ 0`, any negative reflection
commuting with `diagonal ρ` (for injective `ρ`) equals `diagonal (Pi.single i 2) - 1` for some `i`.
-/
theorem IsNegReflection.exists_eq_diagonal_single_sub_one_of_commute_diagonal
    {R : Type*} [CommRing R] [NoZeroDivisors R] {ρ : n → R} {J : Matrix n n R}
    (h2 : (2 : R) ≠ 0) (hρ : Function.Injective ρ) (hJ : IsNegReflection J)
    (hcomm : Commute (diagonal ρ) J) :
    ∃ i : n, J = diagonal (Pi.single i (2 : R)) - 1 := by
  rcases isNegReflection_iff.mp hJ with ⟨u, w, hdot, rfl⟩
  have hcomm_uw : Commute (diagonal ρ) (vecMulVec u w) := by
    simpa only [Commute, SemiconjBy, mul_sub, sub_mul, mul_one, one_mul, sub_left_inj] using hcomm
  have hd : (vecMulVec u w).IsDiag := TauCeti.isDiag_of_commute_diagonal hρ hcomm_uw
  have hdiag_uw (a b : n) : a = b ∨ u a = 0 ∨ w b = 0 := by
    by_cases hab : a = b
    · exact Or.inl hab
    · exact Or.inr (mul_eq_zero.mp (hd hab))
  obtain ⟨i, -, hwu_ne⟩ := exists_ne_zero_of_sum_ne_zero (hdot.trans_ne h2)
  have hu0 (a : n) (ha : a ≠ i) : u a = 0 :=
    ((hdiag_uw a i).resolve_left ha).resolve_right (left_ne_zero_of_mul hwu_ne)
  have hw0 (b : n) (hb : b ≠ i) : w b = 0 :=
    ((hdiag_uw i b).resolve_left hb.symm).resolve_left (right_ne_zero_of_mul hwu_ne)
  have hwu2 : w i * u i = 2 := by
    rw [← hdot, dotProduct, Fintype.sum_eq_single i fun b hb ↦ by rw [hw0 b hb, zero_mul]]
  refine ⟨i, congrArg (· - 1) ?_⟩
  ext a b; by_cases ha : a = i <;> by_cases hb : b = i
  · subst ha hb; rw [vecMulVec_apply, mul_comm, hwu2]; simp
  · simp [vecMulVec_apply, ha, Ne.symm hb, hw0 b hb]
  · simp [vecMulVec_apply, ha, hb, hu0 a ha]
  · simp [vecMulVec_apply, diagonal_apply, ha, hu0 a ha]

end Matrix
