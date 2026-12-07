/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Companion matrices from coefficients

A companion matrix shifts the standard basis vectors and uses the negated coefficients in its
last column. If the constant coefficient is a unit, the matrix has an explicit two-sided inverse
even over a noncommutative ring.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [Ring R]

/-- The companion matrix for the coefficients of a monic polynomial or operator: the nonfinal
columns shift `eⱼ ↦ e_{j+1}`, and the final column is `-c`. -/
def companionMatrix {n : ℕ} (c : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i.val = j.val + 1 then 1 else if j.val + 1 = n then -c i else 0

/-- Entries of a companion matrix, expressed according to whether the column is the last one. -/
@[simp]
theorem companionMatrix_apply {n : ℕ} (c : Fin n → R) (i j : Fin n) :
    companionMatrix c i j =
      if j.val + 1 < n then (if i.val = j.val + 1 then 1 else 0) else -c i := by
  simp only [companionMatrix, Matrix.of_apply]
  by_cases hj : j.val + 1 < n
  · simp [hj, hj.ne]
  · have hlast : j.val + 1 = n := by omega
    have hij : i.val ≠ j.val + 1 := by omega
    rw [ite_eq_right hij, ite_eq_left hlast, ite_eq_right hj]

/-- The explicit inverse of `companionMatrix c` when `n > 0` and `c₀` is a unit: for `l > 0`
column `l` is `e_{l - 1}`, while column `0` encodes division by `-c₀`. -/
noncomputable def companionMatrixInv {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun k l ↦
    if l.val = 0 then
      if hk : k.val + 1 < n then -(c ⟨k.val + 1, hk⟩ * (↑hc.unit⁻¹ : R))
      else -(↑hc.unit⁻¹ : R)
    else if k.val + 1 = l.val then 1 else 0

/-- Entries of the inverse companion matrix, with a separate formula for its first column. -/
@[simp]
theorem companionMatrixInv_apply {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) (k l : Fin n) :
    companionMatrixInv hn c hc k l =
      if l.val = 0 then
        if hk : k.val + 1 < n then -(c ⟨k.val + 1, hk⟩ * (↑hc.unit⁻¹ : R))
        else -(↑hc.unit⁻¹ : R)
      else if k.val + 1 = l.val then 1 else 0 :=
  (rfl)

private theorem companionMatrixInv_mul_companionMatrix_last {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) (k j : Fin n) (hj : ¬ j.val + 1 < n) :
    ∑ l : Fin n, companionMatrixInv hn c hc k l * companionMatrix c l j =
      if k = j then 1 else 0 := by
  have hunit_mul : (↑hc.unit⁻¹ : R) * c ⟨0, hn⟩ = 1 :=
    (congrArg ((↑hc.unit⁻¹ : R) * ·) hc.unit_spec.symm).trans
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn⟩)]
  by_cases hk : k.val + 1 < n
  · have hfirst : companionMatrixInv hn c hc k ⟨0, hn⟩ * companionMatrix c ⟨0, hn⟩ j =
        c ⟨k.val + 1, hk⟩ := by
      simp only [companionMatrixInv_apply, companionMatrix_apply, hj, hk, ↓reduceIte,
        ↓reduceDIte]
      rw [neg_mul_neg, mul_assoc, hunit_mul, mul_one]
    have hkj : k ≠ j := fun h ↦ absurd (h ▸ hk) hj
    simp only [hfirst, hkj, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨k.val + 1, hk⟩]
    · simp [companionMatrixInv_apply, companionMatrix_apply, hj]
    · intro l hl_mem hl
      have hl0 : l.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hl_mem).1 (Fin.ext h)
      have hlk : k.val + 1 ≠ l.val := fun h ↦ hl (Fin.ext h.symm)
      simp [companionMatrixInv_apply, hl0, hlk]
    · simp
  · have hfirst : companionMatrixInv hn c hc k ⟨0, hn⟩ * companionMatrix c ⟨0, hn⟩ j = 1 := by
      simp only [companionMatrixInv_apply, companionMatrix_apply, hj, hk, ↓reduceIte,
        ↓reduceDIte]
      rw [neg_mul_neg, hunit_mul]
    have hkj : k = j := Fin.ext (by omega)
    rw [hfirst, Finset.sum_eq_zero, add_zero]
    · simp only [hkj, ↓reduceIte]
    · intro l hl
      have hl0 : l.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h)
      have hlk : k.val + 1 ≠ l.val := by omega
      simp [companionMatrixInv_apply, hl0, hlk]

/-- Left inverse relation `companionMatrixInv hn c hc * companionMatrix c = 1`. -/
theorem companionMatrixInv_mul_companionMatrix {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) :
    companionMatrixInv hn c hc * companionMatrix c = 1 := by
  ext k j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hj : j.val + 1 < n
  · rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
    · have hj0 : (⟨j.val + 1, hj⟩ : Fin n).val ≠ 0 := by dsimp; omega
      simp only [companionMatrixInv_apply, companionMatrix_apply, hj, hj0, ↓reduceIte,
        mul_one]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hne : k.val ≠ j.val := Fin.val_ne_of_ne hkj
        simp [hkj, hne]
    · intro l _ hl
      have hlj : l.val ≠ j.val + 1 := Fin.val_ne_of_ne hl
      simp [companionMatrix_apply, hj, hlj]
    · simp
  · exact companionMatrixInv_mul_companionMatrix_last hn c hc k j hj

private theorem companionMatrix_mul_companionMatrixInv_zero {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) (i l : Fin n) (hl : l.val = 0) :
    ∑ k : Fin n, companionMatrix c i k * companionMatrixInv hn c hc k l =
      if i = l then 1 else 0 := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hlast_val : last.val = n - 1 := (rfl)
  have hlast_not : ¬ last.val + 1 < n := by omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
  have hfirst : companionMatrix c i last * companionMatrixInv hn c hc last l =
      c i * (↑hc.unit⁻¹ : R) := by
    simp only [companionMatrix_apply, companionMatrixInv_apply, hl, ↓reduceIte, hlast_not,
      dite_false, neg_mul_neg]
  rw [hfirst]
  by_cases hi : i.val = 0
  · have hil : i = l := Fin.ext (hi.trans hl.symm)
    have hl0 : l = ⟨0, hn⟩ := Fin.ext hl
    simp only [hil, ↓reduceIte]
    rw [Finset.sum_eq_zero, add_zero]
    · rw [hl0]
      exact (congrArg (· * (↑hc.unit⁻¹ : R)) hc.unit_spec.symm).trans
        (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    · intro k hk
      have hklast : k.val ≠ last.val := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      have hkn : k.val + 1 < n := by omega
      have hne : l.val ≠ k.val + 1 := by omega
      simp [companionMatrix_apply, hkn, hne]
  · have hil : i ≠ l := fun h ↦ hi (h ▸ hl)
    simp only [hil, ↓reduceIte]
    have him : i.val - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨i.val - 1, him⟩]
    · have hk1 : (⟨i.val - 1, him⟩ : Fin n).val + 1 < n := by dsimp; omega
      have hk2 : (⟨i.val - 1, him⟩ : Fin n).val + 1 = i.val := by dsimp; omega
      have hkfin : (⟨(⟨i.val - 1, him⟩ : Fin n).val + 1, hk1⟩ : Fin n) = i := Fin.ext hk2
      have hcm : companionMatrix c i ⟨i.val - 1, him⟩ = 1 := by
        simp [companionMatrix_apply, hk2]
      have hcmi : companionMatrixInv hn c hc ⟨i.val - 1, him⟩ l = -(c i * (↑hc.unit⁻¹ : R)) := by
        simp [companionMatrixInv_apply, hl, hk1, hkfin]
      rw [hcm, hcmi, one_mul, add_neg_cancel]
    · intro k hk hki
      have hklast : k.val ≠ last.val := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      have hkn : k.val + 1 < n := by omega
      have hne : i.val ≠ k.val + 1 := fun h ↦ hki (Fin.ext (by dsimp; omega))
      simp only [companionMatrix_apply, hkn, hne, ↓reduceIte, zero_mul]
    · intro hmem
      exfalso
      exact hmem (Finset.mem_erase.mpr
        ⟨fun h ↦ absurd (congrArg Fin.val h) (by dsimp [last]; omega), Finset.mem_univ _⟩)

/-- Right inverse relation `companionMatrix c * companionMatrixInv hn c hc = 1`. -/
theorem companionMatrix_mul_companionMatrixInv {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) :
    companionMatrix c * companionMatrixInv hn c hc = 1 := by
  ext i l
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hl : l.val = 0
  · exact companionMatrix_mul_companionMatrixInv_zero hn c hc i l hl
  · have hlm : l.val - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨l.val - 1, hlm⟩]
    · have hk2 : (⟨l.val - 1, hlm⟩ : Fin n).val + 1 = l.val := by dsimp; omega
      simp only [companionMatrix_apply, companionMatrixInv_apply, hl, hk2, ↓reduceIte,
        mul_one]
      by_cases hil : i = l
      · subst hil; simp [i.isLt]
      · have hne : i.val ≠ l.val := Fin.val_ne_of_ne hil
        simp [hil, hne]
    · intro k _ hkl
      have hkne : k.val + 1 ≠ l.val := fun h ↦ hkl (Fin.ext (by dsimp; omega))
      simp [companionMatrixInv_apply, hl, hkne]
    · simp

/-- The inverse companion matrix in `GL (Fin n) R` for `n > 0` and unit constant term `c₀`.
Its underlying matrix is
`companionMatrixInv hn c hc`, whose inverse is `companionMatrix c`. -/
noncomputable def companionSystemMatrix {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) : GL (Fin n) R where
  val := companionMatrixInv hn c hc
  inv := companionMatrix c
  val_inv := companionMatrixInv_mul_companionMatrix hn c hc
  inv_val := companionMatrix_mul_companionMatrixInv hn c hc

@[simp]
theorem companionSystemMatrix_val {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) :
    (companionSystemMatrix hn c hc).val = companionMatrixInv hn c hc := (rfl)

@[simp]
theorem companionSystemMatrix_inv {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) :
    ((companionSystemMatrix hn c hc)⁻¹).val = companionMatrix c := (rfl)

end TauCeti
