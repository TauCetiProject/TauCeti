/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Data.Fintype.Fiber
import Mathlib.Tactic.FieldSimp
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# A complex frame for a graded Hermitian form

Each reversed pair of string vectors gives one negative and one positive direction. Normalize
its difference and sum by `√2`, and normalize the negative middle vector of an odd string by
`√N`. The resulting frame identifies the graded form with a diagonal form of signs and is
unitary for the ordinary Euclidean form when `N = 1`.

The frame follows `New.Seesaw.exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix` in
`New/UpperBound/Seesaw/AdmissibleCombinations.lean` of lsernau/grh-lean at `72fead1`.
-/

open Matrix

namespace TauCeti

private noncomputable def stringFrameBlock {s : ℕ} (N : ℝ) : Matrix (Fin s) (Fin s) ℂ :=
  of fun i j ↦ if j = j.rev then (if i = j then ((√N : ℝ) : ℂ)⁻¹ else 0)
    else (if i = j then (if j < j.rev then -1 else 1) * ((√2 : ℝ) : ℂ)⁻¹ else 0) +
      if i = j.rev then ((√2 : ℝ) : ℂ)⁻¹ else 0

public section

variable (X : Type*) [DecidableEq X] (s : ℕ)

/-- The identity on `X`, the normalized difference and sum on each reversal pair, and the
middle vector divided by `√N` when the string has odd length. -/
noncomputable def gradedStringFrame (N : ℝ) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) ℂ :=
  fromBlocks 1 0 0 (stringFrameBlock N)

/-- The frame fixes each column of the definite part. -/
@[simp] theorem gradedStringFrame_inl (N : ℝ) (i : X ⊕ Fin s) (x : X) :
    gradedStringFrame X s N i (.inl x) = if i = .inl x then 1 else 0 := by
  cases i <;> simp [gradedStringFrame, Matrix.one_apply]

/-- A string column is zero on the definite part. -/
@[simp] theorem gradedStringFrame_inl_inr (N : ℝ) (x : X) (j : Fin s) :
    gradedStringFrame X s N (.inl x) (.inr j) = 0 := (rfl)

/-- The explicit entries of the frame on the string. -/
theorem gradedStringFrame_inr_inr (N : ℝ) (i j : Fin s) :
    gradedStringFrame X s N (.inr i) (.inr j) =
      if j = j.rev then (if i = j then ((√N : ℝ) : ℂ)⁻¹ else 0)
      else (if i = j then (if j < j.rev then -1 else 1) * ((√2 : ℝ) : ℂ)⁻¹ else 0) +
        if i = j.rev then ((√2 : ℝ) : ℂ)⁻¹ else 0 := (rfl)

end

private theorem stringFrameBlock_conjTranspose_mul_apply {s : ℕ} (N : ℝ)
    (M : Matrix (Fin s) (Fin s) ℂ) (i j : Fin s) :
    ((stringFrameBlock (s := s) N)ᴴ * M : Matrix (Fin s) (Fin s) ℂ) i j =
      if i = i.rev then ((√N : ℝ) : ℂ)⁻¹ * M i j
      else (if i < i.rev then -1 else 1) * ((√2 : ℝ) : ℂ)⁻¹ * M i j +
        ((√2 : ℝ) : ℂ)⁻¹ * M i.rev j := by
  by_cases hi : i = i.rev
  · simp [Matrix.mul_apply, conjTranspose_apply, stringFrameBlock, ite_eq_left hi, apply_ite star,
      ite_mul]
  · simp [Matrix.mul_apply, conjTranspose_apply, stringFrameBlock, hi, apply_ite star,
      add_mul, ite_mul, Finset.sum_add_distrib]

private theorem stringFrameBlock_off_pair {s : ℕ} (N : ℝ) {i j : Fin s}
    (hij : i ≠ j) (hrev : i ≠ j.rev) :
    stringFrameBlock N i j = 0 ∧ stringFrameBlock N i.rev j = 0 := by
  have hrj : i.rev ≠ j := fun h ↦ hrev (Fin.rev_eq_iff.mp h)
  have hrr : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_injective h)
  simp [stringFrameBlock, hij, hrev, hrj, hrr]

private theorem inv_sqrt_two_mul_self :
    (((√2 : ℝ) : ℂ)⁻¹) * ((√2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem stringFrameBlock_conjTranspose_mul_gram_mul {s : ℕ} {N : ℝ} (hN : 0 < N) :
    (stringFrameBlock (s := s) N)ᴴ *
      (of fun a b ↦ (if a.rev = b then if a = b then -(N : ℂ) else 1 else 0)) *
      stringFrameBlock N = diagonal (fun i : Fin s ↦ if i ≤ i.rev then -1 else 1) := by
  have hmid : ((√N : ℝ) : ℂ)⁻¹ * (-(N : ℂ) * ((√N : ℝ) : ℂ)⁻¹) = -1 := by
    have hs : ((√N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hN).ne'
    have hs2 : ((√N : ℝ) : ℂ) * ((√N : ℝ) : ℂ) = N := by
      exact_mod_cast Real.mul_self_sqrt hN.le
    field_simp
    rw [pow_two, hs2]
  let G : Matrix (Fin s) (Fin s) ℂ :=
    of fun a b ↦ if a.rev = b then if a = b then -(N : ℂ) else 1 else 0
  have hG (i j : Fin s) : (G * stringFrameBlock N : Matrix (Fin s) (Fin s) ℂ) i j =
      (if i = i.rev then -(N : ℂ) else 1) * stringFrameBlock N i.rev j := by
    simp [G, Matrix.mul_apply, ite_mul]
  rw [Matrix.mul_assoc]
  ext i j
  rw [stringFrameBlock_conjTranspose_mul_apply, hG, hG, diagonal_apply]
  by_cases hi : i = i.rev
  · rw [ite_eq_left hi, ite_eq_left hi, ← hi]
    by_cases hij : i = j
    · subst j
      simpa [stringFrameBlock, ite_eq_left hi, ite_eq_left (le_of_eq hi)] using hmid
    · have h' : i ≠ j.rev := fun h ↦ hij (hi.trans (Fin.rev_eq_iff.mpr h))
      simp [stringFrameBlock, hij, h']
  · have hir : i.rev ≠ i := Ne.symm hi
    rcases eq_or_ne i j with rfl | hij
    · rcases lt_or_gt_of_ne hi with h | h
      · norm_num [stringFrameBlock, hi, hir, h, h.le, inv_sqrt_two_mul_self]
      · norm_num [stringFrameBlock, hi, hir, h.not_ge, h.not_gt, inv_sqrt_two_mul_self]
    · by_cases hrev : i = j.rev
      · subst i
        have hj : j ≠ j.rev := Ne.symm hij
        rcases lt_or_gt_of_ne hj with h | h <;> simp [stringFrameBlock, hj, hij, h, h.not_gt]
      · obtain ⟨h₀, h₁⟩ := stringFrameBlock_off_pair N hij hrev
        simp [h₀, h₁, hij]

private theorem stringFrameBlock_one_conjTranspose_mul_self (s : ℕ) :
    (stringFrameBlock (s := s) 1)ᴴ * stringFrameBlock 1 = 1 := by
  ext i j
  rw [stringFrameBlock_conjTranspose_mul_apply, Matrix.one_apply]
  by_cases hi : i = i.rev
  · by_cases hij : i = j
    · subst j
      simp [stringFrameBlock, ite_eq_left hi]
    · have h' : i ≠ j.rev := fun h ↦ hij (hi.trans (Fin.rev_eq_iff.mpr h))
      simp [stringFrameBlock, ite_eq_left hi, hij, h']
  · have hir : i.rev ≠ i := Ne.symm hi
    rcases eq_or_ne i j with rfl | hij
    · rcases lt_or_gt_of_ne hi with h | h
      · norm_num [stringFrameBlock, hi, hir, h, inv_sqrt_two_mul_self]
      · norm_num [stringFrameBlock, hi, hir, h.not_gt, inv_sqrt_two_mul_self]
    · by_cases hrev : i = j.rev
      · subst i
        have hj : j ≠ j.rev := Ne.symm hij
        rcases lt_or_gt_of_ne hj with h | h <;> simp [stringFrameBlock, hj, hij, h, h.not_gt]
      · obtain ⟨h₀, h₁⟩ := stringFrameBlock_off_pair 1 hij hrev
        simp [h₀, h₁, hij]

public section

variable {X : Type*} [Fintype X] [DecidableEq X] {s : ℕ}

/-- In the string frame the form is positive on `X` and on the second half of the string,
and negative on the first half including the middle when present. -/
theorem conjTranspose_gradedStringFrame_mul_gradedGram_mul {N : ℝ} (hN : 0 < N) :
    let B := gradedStringFrame X s N
    Bᴴ * gradedGram X s (N : ℂ) * B =
      diagonal (Sum.elim (fun _ : X ↦ (1 : ℂ)) (fun i : Fin s ↦ if i ≤ i.rev then -1 else 1)) := by
  have hblock : (gradedGram X s (N : ℂ)).toBlocks₂₂ =
      of (fun a b : Fin s ↦ if a.rev = b then if a = b then -(N : ℂ) else 1 else 0) := by
    ext i j
    simp [toBlocks₂₂]
  rw [gradedGram_eq_fromBlocks, hblock]
  simp only [gradedStringFrame, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
    fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    stringFrameBlock_conjTranspose_mul_gram_mul hN]
  rw [← diagonal_one (n := X), fromBlocks_diagonal]

/-- The change of coordinates is invertible for a positive middle scale. -/
theorem isUnit_gradedStringFrame {N : ℝ} (hN : 0 < N) : IsUnit (gradedStringFrame X s N) := by
  apply isUnit_of_mul_isUnit_right (x := (gradedStringFrame X s N)ᴴ * gradedGram X s (N : ℂ))
  rw [conjTranspose_gradedStringFrame_mul_gradedGram_mul hN, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  rintro (_ | i)
  · exact isUnit_one
  · simp only [Sum.elim_inr]
    split <;> simp

/-- With middle scale one, the string frame is Euclidean unitary. -/
theorem gradedStringFrame_one_mem_unitary :
    gradedStringFrame X s 1 ∈ unitary (Matrix (X ⊕ Fin s) (X ⊕ Fin s) ℂ) := by
  apply (isUnit_gradedStringFrame (by norm_num)).mem_unitary_of_star_mul_self
  simp [star_eq_conjTranspose, gradedStringFrame, fromBlocks_conjTranspose, fromBlocks_multiply,
    stringFrameBlock_one_conjTranspose_mul_self, fromBlocks_one]

end

private theorem occCount_neg_one_stringSigns (X : Type*) (s : ℕ) :
    Function.occCount (Sum.elim (fun _ : X ↦ (1 : ℤˣ))
      (fun i : Fin s ↦ if i ≤ i.rev then -1 else 1)) (-1) = (s + 1) / 2 := by
  have ht (i : Fin s) : i ≤ i.rev ↔ (i : ℕ) < (s + 1) / 2 := by
    simp only [Fin.le_iff_val_le_val, Fin.val_rev]
    omega
  let v : X ⊕ Fin s → ℤˣ := Sum.elim (fun _ ↦ 1) (fun i ↦ if i ≤ i.rev then -1 else 1)
  let e : {i : Fin s // (i : ℕ) < (s + 1) / 2} ≃ {i // v i = -1} :=
    Equiv.ofBijective (fun i ↦ ⟨.inr i, by simp [v, ht, i.property]⟩) (by
      constructor
      · intro i j h
        exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))
      · rintro ⟨i | i, hi⟩
        · simp [v] at hi
        · refine ⟨⟨i, ?_⟩, rfl⟩
          simpa [v, ht, apply_ite (· = (-1 : ℤˣ))] using hi)
  rw [Function.occCount_def v, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Fin.card_filter_val_lt.trans (min_eq_right (by omega))

public section

variable {X : Type*} [Fintype X] [DecidableEq X] {s : ℕ}

/-- Any placement of the `(s + 1) / 2` negative signs is obtained by relabelling the columns
of the string frame. At middle scale one the relabelled frame is still Euclidean unitary. -/
theorem exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix {N : ℝ} (hN : 0 < N)
    (ε : X ⊕ Fin s → ℤˣ) (hε : Function.occCount ε (-1) = (s + 1) / 2) :
    ∃ B : Matrix (X ⊕ Fin s) (X ⊕ Fin s) ℂ, IsUnit B ∧
      Bᴴ * gradedGram X s (N : ℂ) * B = diagonal (fun i ↦ ((ε i : ℤ) : ℂ)) ∧
      (N = 1 → B ∈ unitary (Matrix (X ⊕ Fin s) (X ⊕ Fin s) ℂ)) := by
  let v : X ⊕ Fin s → ℤˣ := Sum.elim (fun _ ↦ 1) (fun i ↦ if i ≤ i.rev then -1 else 1)
  have hneg : Function.occCount ε (-1) = Function.occCount v (-1) :=
    hε.trans (occCount_neg_one_stringSigns X s).symm
  have hall (a : ℤˣ) : Function.occCount ε a = Function.occCount v a := by
    rcases Int.units_eq_one_or a with rfl | rfl
    · have he := Function.sum_occCount_eq_card ε (T := {1, -1})
        (fun i ↦ by rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h])
      have hv := Function.sum_occCount_eq_card v (T := {1, -1})
        (fun i ↦ by rcases Int.units_eq_one_or (v i) with h | h <;> simp [h])
      simp at he hv
      omega
    · exact hneg
  obtain ⟨σ, hσ⟩ := Function.exists_perm_of_occCount_eq hall
  let P : Matrix (X ⊕ Fin s) (X ⊕ Fin s) ℂ := Matrix.permMatrixHom σ
  have hP : P ∈ unitary (Matrix (X ⊕ Fin s) (X ⊕ Fin s) ℂ) := by
    simpa only [P, permMatrixHom_apply, coe_permutationUnitary] using
      (Matrix.permutationUnitary (R := ℂ) σ).property
  refine ⟨gradedStringFrame X s N * P, (isUnit_gradedStringFrame hN).mul (Unitary.isUnit_coe
    (U := ⟨P, hP⟩)),
    ?_, ?_⟩
  · have hdiag := conjTranspose_gradedStringFrame_mul_gradedGram_mul (X := X) (s := s) hN
    have hcast : (fun i ↦ ((v i : ℤ) : ℂ)) =
        Sum.elim (fun _ : X ↦ (1 : ℂ)) (fun i : Fin s ↦ if i ≤ i.rev then -1 else 1) := by
      funext i
      cases i with
      | inl i => simp [v]
      | inr i => by_cases hi : i ≤ i.rev <;> simp [v, hi]
    have hpstar : Pᴴ = permMatrixHom (R := ℂ) σ⁻¹ := by
      simp [P, permMatrixHom_apply, conjTranspose_permMatrix]
    rw [conjTranspose_mul, Matrix.mul_assoc Pᴴ, Matrix.mul_assoc Pᴴ,
      ← Matrix.mul_assoc ((gradedStringFrame X s N)ᴴ * gradedGram X s (N : ℂ)), hdiag, ← hcast,
      hpstar, permMatrixHom_mul, mul_permMatrixHom, submatrix_submatrix]
    have hvalue (i : X ⊕ Fin s) : v (σ i) = ε i := congrFun hσ i
    simp [Equiv.Perm.inv_def, submatrix_diagonal_equiv, hvalue]
  · rintro rfl
    exact mul_mem gradedStringFrame_one_mem_unitary hP

end

end TauCeti
