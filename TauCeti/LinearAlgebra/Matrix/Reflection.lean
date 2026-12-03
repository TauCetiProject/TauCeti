/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Negative reflections of matrices

A square matrix `J` over a ring `R` is a **negative reflection** (`Matrix.IsNegReflection J`) if
`J = vecMulVec u w - 1` with `w ⬝ᵥ u = 2` (so `J + 1` has rank at most one, `J` fixes a line and
negates a complementary hyperplane, and `J * J = 1`).

We prove that negative reflections are involutions (`Matrix.IsNegReflection.mul_self`), are
preserved by conjugation in `GL n R` (`Matrix.IsNegReflection.conj`), include the standard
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

/-- A matrix `J` is a **negative reflection** if `J = vecMulVec u w - 1` with `w ⬝ᵥ u = 2`,
so `J + 1` is a rank-one operator and `J` negates a hyperplane while fixing a line. -/
def IsNegReflection {R : Type*} [Ring R] (J : Matrix n n R) : Prop :=
  ∃ u w : n → R, w ⬝ᵥ u = 2 ∧ J = vecMulVec u w - 1

/-- Characterization of `Matrix.IsNegReflection` in terms of rank-one witnesses. -/
theorem isNegReflection_iff {R : Type*} [Ring R] {J : Matrix n n R} :
    IsNegReflection J ↔ ∃ u w : n → R, w ⬝ᵥ u = 2 ∧ J = vecMulVec u w - 1 :=
  Iff.rfl

/-- Every negative reflection is an involution: `J * J = 1`. -/
@[simp]
theorem IsNegReflection.mul_self {R : Type*} [Ring R] {J : Matrix n n R}
    (hJ : IsNegReflection J) : J * J = 1 := by
  rcases hJ with ⟨u, w, hdot, rfl⟩
  have hsq : vecMulVec u w * vecMulVec u w = vecMulVec u w + vecMulVec u w := by
    ext a b
    rw [Matrix.mul_apply, Matrix.add_apply, vecMulVec_apply]
    calc ∑ k, vecMulVec u w a k * vecMulVec u w k b
        = ∑ k, u a * (w k * u k * w b) := by simp only [vecMulVec_apply, mul_assoc]
      _ = u a * ((∑ k, w k * u k) * w b) := by rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = u a * (2 * w b) := by rw [← dotProduct, hdot]
      _ = u a * w b + u a * w b := by rw [two_mul, mul_add]
  rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul, one_mul, hsq]
  abel

/-- Negative reflections are preserved by conjugation in `GL n R`. -/
theorem IsNegReflection.conj {R : Type*} [Ring R] {J : Matrix n n R}
    (hJ : IsNegReflection J) (P : GL n R) :
    IsNegReflection (P.val * J * (P⁻¹).val) := by
  rcases hJ with ⟨u, w, hdot, rfl⟩
  refine ⟨P.val *ᵥ u, w ᵥ* (P⁻¹).val, ?_, ?_⟩
  · have hinv : (P⁻¹).val * P.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [dotProduct_mulVec, vecMul_vecMul, hinv, vecMul_one, hdot]
  · rw [mul_sub, sub_mul, mul_one, mul_vecMulVec, vecMulVec_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one]

/-- The diagonal negative reflection `diagonal (Pi.single i 2) - 1` is a negative reflection. -/
theorem isNegReflection_diagonal_single_sub_one {R : Type*} [Ring R] (i : n) :
    IsNegReflection (diagonal (Pi.single i (2 : R)) - 1) := by
  refine ⟨Pi.single i 1, Pi.single i 2, by simp [dotProduct, Pi.single_apply], ?_⟩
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
  rcases hJ with ⟨u, w, hdot, rfl⟩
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
