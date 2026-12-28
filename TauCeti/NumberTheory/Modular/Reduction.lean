/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.NumberTheory.Modular
import TauCeti.Data.Int.Progression
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Reduction and Euclidean induction in `SL₂(ℤ)`

This file collects positive-entry induction in `SL₂(ℤ)` and centered Euclidean reduction
for integral matrices of any fixed determinant and either sign of the lower-left entry:

* `Matrix.SpecialLinearGroup.exists_pos_odd_T_zpow_mul`: translating on the left by a nonnegative
  multiple of any natural divisor of the lower-left entry produces a positive odd upper-left entry.
* `Matrix.SpecialLinearGroup.induction_on_of_c_pos`: Euclidean induction on
  `{γ ∈ SL₂(ℤ) | 0 < γ 1 0}` from the base case `γ 1 0 = 1`, right translation `γ ↦ γ T`, and
  right inversion `γ ↦ γ S` when `0 < γ 1 1`.

## References

* B. Schoeneberg, *Elliptic Modular Functions*, Chapter IX.
* W. Ebeling, *Lattices and Codes*, third edition, Chapter 3.
-/

public section

open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-- If `m` divides the positive lower-left entry of `A`, a nonnegative multiple of `m`
translates its upper-left entry to a positive odd integer. -/
theorem exists_pos_odd_T_zpow_mul (A : SL(2, ℤ)) {m : ℕ}
    (hmc : (m : ℤ) ∣ A 1 0) (hc : 0 < A 1 0) :
    ∃ j : ℕ, 0 < (T ^ ((j : ℤ) * m) * A) 0 0 ∧
      Odd ((T ^ ((j : ℤ) * m) * A) 0 0) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm ↦ hc.ne' (by simpa [hm] using hmc)
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [det_fin_two] using A.det_coe
  have hodd : Odd (A 0 0) ∨ Odd ((m : ℤ) * A 1 0) := by
    by_cases ha : Odd (A 0 0)
    · exact Or.inl ha
    · right
      have hcodd : Odd (A 1 0) := by
        by_contra hn
        have heven := ((Int.not_odd_iff_even.mp ha).mul_right (A 1 1)).sub
          ((Int.not_odd_iff_even.mp hn).mul_left (A 0 1))
        rw [hdet] at heven
        exact Int.not_even_one heven
      have hmodd : Odd (m : ℤ) := by
        obtain ⟨t, ht⟩ := hmc
        rw [ht] at hcodd
        exact (Int.odd_mul.mp hcodd).1
      exact hmodd.mul hcodd
  obtain ⟨j, hj, hjodd⟩ := Int.exists_nat_add_mul_pos_odd (A 0 0)
    (mul_pos (Int.natCast_pos.mpr hm) hc) hodd
  refine ⟨j, ?_⟩
  simpa [coe_mul, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two,
    mul_assoc] using And.intro hj hjodd

/-- **Euclidean induction on `SL(2, ℤ)` with positive lower-left entry.** A property of matrices
`γ ∈ SL(2, ℤ)` with `0 < γ 1 0` holds whenever it holds at `γ 1 0 = 1`, is invariant under right
multiplication by `T`, and passes from `γ * S` back to `γ` when `0 < γ 1 1`. -/
theorem induction_on_of_c_pos (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) {P : SL(2, ℤ) → Prop}
    (h_one : ∀ γ : SL(2, ℤ), γ 1 0 = 1 → P γ)
    (h_T : ∀ γ : SL(2, ℤ), 0 < γ 1 0 → (P (γ * T) ↔ P γ))
    (h_S : ∀ γ : SL(2, ℤ), 0 < γ 1 0 → 0 < γ 1 1 → P (γ * S) → P γ) :
    P γ := by
  have h_Tzpow (δ : SL(2, ℤ)) (hδ : 0 < δ 1 0) (n : ℤ) : P (δ * T ^ n) ↔ P δ := by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [_root_.zpow_add_one, ← mul_assoc,
        h_T _ (by rw [TauCeti.ModularGroup.mul_T_zpow_apply_apply_zero]; exact hδ), ih]
    | pred k ih =>
      have hsub : δ * T ^ (-(k : ℤ) - 1) * T = δ * T ^ (-(k : ℤ)) := by
        rw [mul_assoc, ← _root_.zpow_add_one]
        simp
      rw [← h_T (δ * T ^ (-(k : ℤ) - 1))
          (by rw [TauCeti.ModularGroup.mul_T_zpow_apply_apply_zero]; exact hδ),
        hsub, ih]
  suffices ∀ n : ℕ, ∀ γ : SL(2, ℤ), 0 < γ 1 0 → (γ 1 0).toNat = n → P γ from
    this (γ 1 0).toNat γ hc rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro γ hc hn
    by_cases h1 : γ 1 0 = 1
    · exact h_one γ h1
    set q : ℤ := γ 1 1 / γ 1 0
    set γ' : SL(2, ℤ) := γ * T ^ (-q)
    have hγ'_c : γ' 1 0 = γ 1 0 := TauCeti.ModularGroup.mul_T_zpow_apply_apply_zero γ (-q) 1
    have hγ'_d : γ' 1 1 = γ 1 1 % γ 1 0 := by
      have hval : γ' 1 1 = γ 1 0 * (-q) + γ 1 1 :=
        TauCeti.ModularGroup.mul_T_zpow_apply_apply_one γ (-q) 1
      rw [hval, Int.emod_def]
      ring
    have hd_nonneg : 0 ≤ γ' 1 1 := hγ'_d ▸ Int.emod_nonneg _ hc.ne'
    have hd_lt : γ' 1 1 < γ 1 0 := hγ'_d ▸ Int.emod_lt_of_pos _ hc
    have hd_ne : γ' 1 1 ≠ 0 := by
      intro h0
      have hunit := (γ'.isCoprime_row 1).isUnit_of_dvd (h0 ▸ dvd_zero _)
      have h1' : γ' 1 0 = 1 := (Int.isUnit_iff.mp hunit).resolve_right (by omega)
      exact h1 (hγ'_c ▸ h1')
    have hd_pos : 0 < γ' 1 1 := lt_of_le_of_ne hd_nonneg hd_ne.symm
    have hS_c : (γ' * S) 1 0 = γ' 1 1 := TauCeti.ModularGroup.mul_S_apply_apply_zero γ' 1
    have hPS : P (γ' * S) := ih (γ' 1 1).toNat (by omega) (γ' * S) (by omega) (by rw [hS_c])
    have hγ_eq : γ = γ' * T ^ q := by simp [γ', mul_assoc]
    rw [hγ_eq, h_Tzpow γ' (by omega) q]
    exact h_S γ' (by omega) hd_pos hPS

end Matrix.SpecialLinearGroup

namespace TauCeti

/-- The alternating `S T^n` word attached to a list of translation exponents. -/
def modularBlockWord (ns : List ℤ) : SL(2, ℤ) :=
  (ns.map fun n ↦ S * T ^ n).prod

@[simp]
theorem modularBlockWord_nil : modularBlockWord [] = 1 := by rfl

@[simp]
theorem modularBlockWord_cons (n : ℤ) (ns : List ℤ) :
    modularBlockWord (n :: ns) = (S * T ^ n) * modularBlockWord ns := by rfl

@[simp]
theorem modularBlockWord_append (xs ys : List ℤ) :
    modularBlockWord (xs ++ ys) = modularBlockWord xs * modularBlockWord ys := by
  simp only [modularBlockWord, List.map_append, List.prod_append]

end TauCeti

open TauCeti

namespace Int

/-- Balanced division by a signed integer, using its absolute value as the divisor. -/
def centeredQuotient (a c : ℤ) : ℤ := a.bdiv c.natAbs * c.sign

/-- The signed balanced quotient uses the absolute divisor and its sign. -/
theorem centeredQuotient_def (a c : ℤ) :
    centeredQuotient a c = a.bdiv c.natAbs * c.sign := (rfl)

end Int

namespace FixedDetMatrix

variable {D : ℤ}

/-- One centered Euclidean matrix step, using balanced division in the construction of
Mathlib's `FixedDetMatrices.reduceStep`. -/
def centeredReduceStep (A : FixedDetMatrix (Fin 2) ℤ D) :
    FixedDetMatrix (Fin 2) ℤ D :=
  S • (T ^ (-Int.centeredQuotient (A.val 0 0) (A.val 1 0))) • A

/-- The centered step acts by the balanced signed translation followed by inversion. -/
theorem centeredReduceStep_def (A : FixedDetMatrix (Fin 2) ℤ D) :
    centeredReduceStep A =
      S • (T ^ (-Int.centeredQuotient (A.val 0 0) (A.val 1 0))) • A := (rfl)

/-- The new lower-left entry is the balanced remainder of the entries of the first column. -/
@[simp]
theorem centeredReduceStep_apply_one_zero (A : FixedDetMatrix (Fin 2) ℤ D) :
    (centeredReduceStep A).val 1 0 = (A.val 0 0).bmod (A.val 1 0).natAbs := by
  rw [Int.bmod_eq_self_sub_bdiv_mul]
  simp [centeredReduceStep, FixedDetMatrices.smul_coe, coe_T_zpow, vecMul, vecHead, vecTail,
    Int.centeredQuotient, sub_eq_add_neg, mul_assoc, Int.sign_mul_self]

/-- A centered step reduces a nonzero entry to at most half its absolute value. -/
theorem two_mul_abs_centeredReduceStep_le (A : FixedDetMatrix (Fin 2) ℤ D)
    (h : A.val 1 0 ≠ 0) :
    2 * |(centeredReduceStep A).val 1 0| ≤ |A.val 1 0| := by
  rw [centeredReduceStep_apply_one_zero, Int.abs_eq_natAbs (A.val 1 0)]
  set m := (A.val 1 0).natAbs
  have hc : 0 < m := Int.natAbs_pos.mpr h
  have hlo := (A.val 0 0).le_bmod hc
  have hhi := (A.val 0 0).bmod_lt hc
  rw [Int.abs_eq_natAbs]
  omega

/-- A centered step strictly decreases the absolute value of a nonzero lower-left entry. -/
theorem abs_centeredReduceStep_lt (A : FixedDetMatrix (Fin 2) ℤ D)
    (h : A.val 1 0 ≠ 0) :
    |(centeredReduceStep A).val 1 0| < |A.val 1 0| := by
  have hhalf := two_mul_abs_centeredReduceStep_le A h
  have hpos : 0 < |A.val 1 0| := abs_pos.mpr h
  have hnew : 0 ≤ |(centeredReduceStep A).val 1 0| := abs_nonneg _
  linarith [hnew]

/-- Natural-number form of the centered-step halving estimate. -/
theorem two_mul_natAbs_centeredReduceStep_le (A : FixedDetMatrix (Fin 2) ℤ D)
    (h : A.val 1 0 ≠ 0) :
    2 * Int.natAbs ((centeredReduceStep A).val 1 0) ≤ Int.natAbs (A.val 1 0) := by
  have hhalf := two_mul_abs_centeredReduceStep_le A h
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hhalf
  exact_mod_cast hhalf

/-- The negated centered Euclidean quotients, namely the translation exponents for the
reduction steps. Like Mathlib's `FixedDetMatrices.reduce_rec`, this recurses on the
lower-left entry, and retains the exponents produced along the way. -/
noncomputable def modularEuclidQuotients :
    FixedDetMatrix (Fin 2) ℤ D → List ℤ := fun A ↦
  if _h : A.val 1 0 = 0 then []
  else (-Int.centeredQuotient (A.val 0 0) (A.val 1 0)) ::
    modularEuclidQuotients (centeredReduceStep A)
termination_by A => Int.natAbs (A.val 1 0)
decreasing_by
  zify
  exact abs_centeredReduceStep_lt _ (by assumption)

@[simp]
theorem modularEuclidQuotients_of_lowerLeft_eq_zero
    (A : FixedDetMatrix (Fin 2) ℤ D)
    (h : A.val 1 0 = 0) : modularEuclidQuotients A = [] := by
  rw [modularEuclidQuotients]
  simp [h]

theorem modularEuclidQuotients_of_lowerLeft_ne_zero
    (A : FixedDetMatrix (Fin 2) ℤ D)
    (h : A.val 1 0 ≠ 0) :
    modularEuclidQuotients A = (-Int.centeredQuotient (A.val 0 0) (A.val 1 0)) ::
      modularEuclidQuotients (centeredReduceStep A) := by
  rw [modularEuclidQuotients]
  simp [h]

/-- The centered quotient list has logarithmic length: its power-of-two size is controlled by
the original lower-left entry. -/
theorem pow_length_modularEuclidQuotients_le
    (A : FixedDetMatrix (Fin 2) ℤ D) :
    2 ^ (modularEuclidQuotients A).length ≤
      max 1 (2 * Int.natAbs (A.val 1 0)) := by
  by_cases h : A.val 1 0 = 0
  · rw [modularEuclidQuotients_of_lowerLeft_eq_zero A h]
    simp
  · rw [modularEuclidQuotients_of_lowerLeft_ne_zero A h, List.length_cons, pow_succ]
    let A' := centeredReduceStep A
    by_cases h' : A'.val 1 0 = 0
    · rw [modularEuclidQuotients_of_lowerLeft_eq_zero A' h']
      have hcpos : 0 < Int.natAbs (A.val 1 0) := Int.natAbs_pos.mpr h
      simp only [List.length_nil, pow_zero, one_mul]
      omega
    · have ih := pow_length_modularEuclidQuotients_le A'
      have hhalf := two_mul_natAbs_centeredReduceStep_le A h
      have hcpos : 0 < Int.natAbs (A.val 1 0) := Int.natAbs_pos.mpr h
      have hc'pos : 0 < Int.natAbs (A'.val 1 0) := Int.natAbs_pos.mpr h'
      rw [max_eq_right (by omega : 1 ≤ 2 * Int.natAbs (A'.val 1 0))] at ih
      rw [max_eq_right (by omega : 1 ≤ 2 * Int.natAbs (A.val 1 0))]
      nlinarith
termination_by Int.natAbs (A.val 1 0)
decreasing_by
  zify
  exact abs_centeredReduceStep_lt _ h

/-- Any fixed exponential block bound becomes polynomial after centered Euclidean reduction. -/
theorem _root_.Real.exists_pow_modularEuclidQuotients_length_le (B : ℝ) (hB : 0 ≤ B) :
    ∃ m : ℕ, ∀ A : FixedDetMatrix (Fin 2) ℤ D,
      B ^ (modularEuclidQuotients A).length ≤
        ((max 1 (2 * Int.natAbs (A.val 1 0)) : ℕ) : ℝ) ^ m := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  refine ⟨m, fun A ↦ ?_⟩
  have hlength := pow_length_modularEuclidQuotients_le A
  have hlengthR : (2 : ℝ) ^ (modularEuclidQuotients A).length ≤
      ((max 1 (2 * Int.natAbs (A.val 1 0)) : ℕ) : ℝ) := by
    exact_mod_cast hlength
  calc
    B ^ (modularEuclidQuotients A).length ≤
        ((2 : ℝ) ^ m) ^ (modularEuclidQuotients A).length := by
      gcongr
    _ = ((2 : ℝ) ^ (modularEuclidQuotients A).length) ^ m := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ ((max 1 (2 * Int.natAbs (A.val 1 0)) : ℕ) : ℝ) ^ m := by
      gcongr

/-- The terminal matrix from balanced Euclidean reduction, the analogue of
Mathlib's `FixedDetMatrices.reduce`. -/
noncomputable def modularEuclidReduced (A : FixedDetMatrix (Fin 2) ℤ D) :
    FixedDetMatrix (Fin 2) ℤ D :=
  modularBlockWord (modularEuclidQuotients A).reverse • A

@[simp]
theorem modularEuclidReduced_of_lowerLeft_eq_zero
    (A : FixedDetMatrix (Fin 2) ℤ D) (h : A.val 1 0 = 0) :
    modularEuclidReduced A = A := by
  rw [modularEuclidReduced]
  simp [h]

theorem modularEuclidReduced_of_lowerLeft_ne_zero
    (A : FixedDetMatrix (Fin 2) ℤ D) (h : A.val 1 0 ≠ 0) :
    modularEuclidReduced A = modularEuclidReduced (centeredReduceStep A) := by
  rw [modularEuclidReduced, modularEuclidQuotients_of_lowerLeft_ne_zero A h,
    List.reverse_cons, modularBlockWord_append, modularBlockWord_cons, modularBlockWord_nil]
  simp only [mul_one, mul_smul, modularEuclidReduced, centeredReduceStep]

/-- Euclidean reduction always terminates at a matrix with zero lower-left entry. -/
@[simp]
theorem modularEuclidReduced_lowerLeft_eq_zero
    (A : FixedDetMatrix (Fin 2) ℤ D) : (modularEuclidReduced A).val 1 0 = 0 := by
  by_cases h : A.val 1 0 = 0
  · rw [modularEuclidReduced_of_lowerLeft_eq_zero A h]
    exact h
  · rw [modularEuclidReduced_of_lowerLeft_ne_zero A h]
    exact modularEuclidReduced_lowerLeft_eq_zero (centeredReduceStep A)
termination_by Int.natAbs (A.val 1 0)
decreasing_by
  zify
  exact abs_centeredReduceStep_lt _ (by assumption)

/-- The reversed quotient block word carries the original matrix to its Euclidean reduction. -/
theorem modularEuclidReduced_eq_blockWord_smul
    (A : FixedDetMatrix (Fin 2) ℤ D) :
    modularEuclidReduced A = modularBlockWord (modularEuclidQuotients A).reverse • A := (rfl)

/-- Regard a determinant-one fixed matrix as an element of the special linear group. -/
def fixedDetOneToSL (A : FixedDetMatrix (Fin 2) ℤ 1) : SL(2, ℤ) :=
  ⟨A.val, A.property⟩

@[simp]
theorem fixedDetOneToSL_apply (A : FixedDetMatrix (Fin 2) ℤ 1) (i j : Fin 2) :
    fixedDetOneToSL A i j = A.val i j := by rfl

end FixedDetMatrix

namespace Matrix.SpecialLinearGroup

open FixedDetMatrix

/-- The explicit fixed-determinant realization of a modular matrix. -/
def toFixedDetMatrix (A : SL(2, ℤ)) : FixedDetMatrix (Fin 2) ℤ 1 :=
  FixedDetMatrix.mk A.val A.property

@[simp]
theorem toFixedDetMatrix_val (A : SL(2, ℤ)) : A.toFixedDetMatrix.val = A.val := (rfl)

/-- Left action on determinant-one matrices agrees with group multiplication. -/
theorem fixedDetOneToSL_smul (B : SL(2, ℤ)) (A : FixedDetMatrix (Fin 2) ℤ 1) :
    fixedDetOneToSL (B • A) = B * fixedDetOneToSL A := by
  ext i j
  rw [fixedDetOneToSL_apply]
  have h : (B • A).val = (B * fixedDetOneToSL A).val := by
    rw [FixedDetMatrices.smul_coe, coe_mul]
    rfl
  exact congrFun (congrFun h i) j

/-- Solving the centered Euclidean reduction identity recovers the original modular matrix. -/
theorem eq_blockWord_inv_mul_modularEuclidReduced (A : SL(2, ℤ)) :
    A = (modularBlockWord (modularEuclidQuotients A.toFixedDetMatrix).reverse)⁻¹ *
      fixedDetOneToSL (modularEuclidReduced A.toFixedDetMatrix) := by
  let A₀ := A.toFixedDetMatrix
  let W := modularBlockWord (modularEuclidQuotients A₀).reverse
  have hgroup : fixedDetOneToSL (modularEuclidReduced A₀) = W * A := by
    rw [modularEuclidReduced_eq_blockWord_smul, fixedDetOneToSL_smul]
    rfl
  calc
    A = W⁻¹ * (W * A) := by simp
    _ = W⁻¹ * fixedDetOneToSL (modularEuclidReduced A₀) := by rw [hgroup]

end Matrix.SpecialLinearGroup
