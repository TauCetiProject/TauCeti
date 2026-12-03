/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.Charpoly.Separable
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Eigenline reflections of a matrix with distinct eigenvalues

A matrix `J` over a ring `R` is a **rank-one reflection** (`Matrix.IsRankOneReflection J`) if
`J = vecMulVec u w - 1` with `w ⬝ᵥ u = 2`; this property is preserved by `GL`-conjugation
(`Matrix.IsRankOneReflection.conj`).

For a matrix `A` over a field `K` with distinct eigenvalues `ρ : n → K`, the **eigenline
reflection** `Matrix.eigenlineReflection A ρ i` is the Lagrange interpolation polynomial taking `1`
at `ρ i` and `-1` at `ρ j` (`j ≠ i`), evaluated at `A`. Simultaneously diagonalizing `A` and its
eigenline reflections (`Matrix.exists_conj_diagonal_and_eigenlineReflection`) shows each is a
rank-one reflection (`Matrix.isRankOneReflection_eigenlineReflection`), and when `(2 : K) ≠ 0`
every rank-one reflection commuting with `A` equals a unique `eigenlineReflection A ρ i` with
`A * (J + 1) = ρ i • (J + 1)` (`Matrix.exists_eq_eigenlineReflection_of_commute`).

## References

* lsernau/grh-lean (`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0),
  `src/Lib/Shimura/Transfer/MarkedPairs.lean`: `New.Variety.IsReflection`,
  `New.Variety.exists_conj_diagonal_markedReflection`, `New.Variety.isReflection_markedReflection`,
  and `New.Variety.exists_eq_markedReflection_iff_of_ratConj_eq`, generalized to arbitrary rings
  and fields.
-/

public section

open Finset Polynomial

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix `J` is a **rank-one reflection** if `J = vecMulVec u w - 1` with `w ⬝ᵥ u = 2`. -/
def IsRankOneReflection {R : Type*} [Ring R] (J : Matrix n n R) : Prop :=
  ∃ u w : n → R, w ⬝ᵥ u = 2 ∧ J = vecMulVec u w - 1

/-- Rank-one reflections are preserved by conjugation in `GL n R`. -/
theorem IsRankOneReflection.conj {R : Type*} [Ring R] {J : Matrix n n R}
    (hJ : IsRankOneReflection J) (P : GL n R) :
    IsRankOneReflection (P.val * J * (P⁻¹).val) := by
  rcases hJ with ⟨u, w, hdot, rfl⟩
  refine ⟨P.val *ᵥ u, w ᵥ* (P⁻¹).val, ?_, ?_⟩
  · have hinv : (P⁻¹).val * P.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [dotProduct_mulVec, vecMul_vecMul, hinv, vecMul_one, hdot]
  · rw [mul_sub, sub_mul, mul_one, mul_vecMulVec, vecMulVec_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one]

/-- The diagonal reflection `diagonal (Pi.single i 2) - 1` is a rank-one reflection. -/
theorem isRankOneReflection_diagonal_single_sub_one {R : Type*} [Ring R] (i : n) :
    IsRankOneReflection (diagonal (Pi.single i (2 : R)) - 1) := by
  refine ⟨Pi.single i 1, Pi.single i 2, by simp [dotProduct, Pi.single_apply], ?_⟩
  congr 1; ext a b; by_cases ha : a = i <;> by_cases hb : b = i <;>
    simp [ha, hb, Ne.symm, diagonal_apply, vecMulVec_apply]

/-- Over a commutative ring without zero divisors and `(2 : R) ≠ 0`, any rank-one reflection
commuting with `diagonal ρ` (for injective `ρ`) equals `diagonal (Pi.single i 2) - 1` for some `i`.
-/
theorem IsRankOneReflection.exists_eq_diagonal_single_sub_one_of_commute_diagonal
    {R : Type*} [CommRing R] [NoZeroDivisors R] {ρ : n → R} {J : Matrix n n R}
    (h2 : (2 : R) ≠ 0) (hρ : Function.Injective ρ) (hJ : IsRankOneReflection J)
    (hcomm : Commute (diagonal ρ) J) :
    ∃ i : n, J = diagonal (Pi.single i (2 : R)) - 1 := by
  rcases hJ with ⟨u, w, hdot, rfl⟩
  have hcomm_uw : diagonal ρ * vecMulVec u w = vecMulVec u w * diagonal ρ := by
    simpa only [mul_sub, sub_mul, mul_one, one_mul, sub_left_inj] using hcomm.eq
  have hdiag_uw (a b : n) : a = b ∨ u a = 0 ∨ w b = 0 := by
    have hentry : ρ a * (u a * w b) = u a * w b * ρ b := by
      simpa only [diagonal_mul, mul_diagonal, vecMulVec_apply] using congrFun₂ hcomm_uw a b
    have hprod : (ρ a - ρ b) * (u a * w b) = 0 := by linear_combination hentry
    exact (mul_eq_zero.1 hprod).imp (fun h ↦ hρ (sub_eq_zero.1 h)) mul_eq_zero.1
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

section Field

variable {K : Type*} [Field K]

/-- The **eigenline reflection** of `A` at `ρ i`: the Lagrange interpolation polynomial taking `1`
at `ρ i` and `-1` at `ρ j` (`j ≠ i`), evaluated at `A`. -/
noncomputable def eigenlineReflection (A : Matrix n n K) (ρ : n → K) (i : n) : Matrix n n K :=
  aeval A (Lagrange.interpolate univ ρ fun j ↦ if j = i then (1 : K) else -1)

/-- A matrix `A` with distinct prescribed eigenvalues `ρ : n → K` is simultaneously conjugate to
`diagonal ρ` and has each `eigenlineReflection A ρ i` conjugate to `diagonal (Pi.single i 2) - 1`.
-/
theorem exists_conj_diagonal_and_eigenlineReflection {A : Matrix n n K} {ρ : n → K}
    (hρ : Function.Injective ρ) (hA : ∀ i, A.charpoly.IsRoot (ρ i)) :
    ∃ P : GL n K, A = P.val * diagonal ρ * (P⁻¹).val ∧
      ∀ i : n, eigenlineReflection A ρ i =
        P.val * (diagonal (Pi.single i (2 : K)) - 1) * (P⁻¹).val := by
  obtain ⟨P, hP⟩ := A.exists_mul_eq_mul_diagonal_of_isRoot_charpoly hρ hA
  have hPPinv : P.val * (P⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine ⟨P, by rw [← hP, Matrix.mul_assoc, hPPinv, mul_one], fun i ↦ ?_⟩
  set q : K[X] := Lagrange.interpolate univ ρ fun j ↦ if j = i then (1 : K) else -1
  have hq : aeval (diagonal ρ) q = diagonal (Pi.single i (2 : K)) - 1 := by
    rw [aeval_diagonal, ← diagonal_one, diagonal_sub]
    congr 1; ext j
    rw [Lagrange.eval_interpolate_at_node _ hρ.injOn (mem_univ j)]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, Pi.single_eq_same]; ring
    · simp only [hji, ↓reduceIte, Pi.single_eq_of_ne hji, zero_sub]
  rw [eigenlineReflection, ← hq, ← mul_one (aeval A q), ← hPPinv, ← Matrix.mul_assoc,
    aeval_mul_eq_mul_aeval hP]

/-- Every eigenline reflection of `A` is a rank-one reflection. -/
theorem isRankOneReflection_eigenlineReflection {A : Matrix n n K} {ρ : n → K}
    (hρ : Function.Injective ρ) (hA : ∀ i, A.charpoly.IsRoot (ρ i)) (i : n) :
    IsRankOneReflection (eigenlineReflection A ρ i) := by
  obtain ⟨P, -, hP⟩ := exists_conj_diagonal_and_eigenlineReflection hρ hA
  rw [hP i]; exact (isRankOneReflection_diagonal_single_sub_one i).conj P

/-- Over a field of characteristic not `2`, every rank-one reflection `J` commuting with `A`
equals `eigenlineReflection A ρ i` for a unique `i`, with `A * (J + 1) = ρ i • (J + 1)`. -/
theorem exists_eq_eigenlineReflection_of_commute {A : Matrix n n K} {ρ : n → K}
    (h2 : (2 : K) ≠ 0) (hρ : Function.Injective ρ) (hA : ∀ i, A.charpoly.IsRoot (ρ i))
    {J : Matrix n n K} (hJ : IsRankOneReflection J) (hcomm : Commute A J) :
    ∃ i : n, A * (J + 1) = ρ i • (J + 1) ∧
      ∀ j : n, J = eigenlineReflection A ρ j ↔ i = j := by
  obtain ⟨P, hdiag, heig⟩ := exists_conj_diagonal_and_eigenlineReflection hρ hA
  have hPPinv : P.val * (P⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hPinvP : (P⁻¹).val * P.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hcancel {X Y : Matrix n n K}
      (h : P.val * X * (P⁻¹).val = P.val * Y * (P⁻¹).val) : X = Y := by
    have h' := congrArg (fun M ↦ (P⁻¹).val * M * P.val) h
    simpa only [Matrix.mul_assoc, hPinvP, mul_one, ← Matrix.mul_assoc (P⁻¹).val P.val,
      one_mul] using h'
  set J' := (P⁻¹).val * J * (P⁻¹⁻¹).val
  have hJconj : P.val * J' * (P⁻¹).val = J := by
    rw [show J' = (P⁻¹).val * J * P.val by simp only [J', inv_inv], ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hPPinv, one_mul, Matrix.mul_assoc, hPPinv, mul_one]
  have hcomm' : Commute (diagonal ρ) J' := by
    refine hcancel ?_
    have hc := hcomm.eq
    rw [hdiag, ← hJconj] at hc
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc (P⁻¹).val P.val, hPinvP, one_mul] using hc
  obtain ⟨i, hi⟩ := (hJ.conj P⁻¹).exists_eq_diagonal_single_sub_one_of_commute_diagonal h2 hρ hcomm'
  have hJeq : J = P.val * (diagonal (Pi.single i (2 : K)) - 1) * (P⁻¹).val := by rw [← hi, hJconj]
  refine ⟨i, ?_, fun j ↦ ?_⟩
  · have hJ1 : J + 1 = P.val * diagonal (Pi.single i (2 : K)) * (P⁻¹).val := by
      rw [hJeq, mul_sub, sub_mul, mul_one, hPPinv, sub_add_cancel]
    have hρdiag : diagonal ρ * diagonal (Pi.single i (2 : K)) =
        ρ i • diagonal (Pi.single i (2 : K)) := by
      rw [diagonal_mul_diagonal, ← diagonal_smul]; congr 1; ext a; by_cases ha : a = i <;> simp [ha]
    rw [hdiag, hJ1]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (P⁻¹).val P.val, hPinvP, one_mul]
    rw [← Matrix.mul_assoc (diagonal ρ), hρdiag, smul_mul_assoc, mul_smul_comm]
  · refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by rw [hJeq, heig j, h]⟩
    rw [hJeq, heig j] at h
    have hdiag_eq : diagonal (Pi.single i (2 : K)) = diagonal (Pi.single j (2 : K)) :=
      sub_left_inj.1 (hcancel h)
    exact h2 (by simpa only [Pi.single_eq_same, Pi.single_eq_of_ne hne] using
      (congrFun (diagonal_injective hdiag_eq) i))

end Field

end Matrix
