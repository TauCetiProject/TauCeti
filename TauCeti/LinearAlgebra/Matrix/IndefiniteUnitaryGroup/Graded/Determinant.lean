/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Basic
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Determinant of a graded Hermitian form

Every reversed pair in a string contributes `-1` to its Gram determinant. An odd string also
has a middle line of norm `-N`. Thus only this line can obstruct unimodularity after changing
coefficients, for example upon reduction at a prime.
-/

public section

open Matrix

namespace TauCeti

/-- The determinant of a graded Gram matrix is the product of `-1` over the hyperbolic
pairs, and of `-N` over its middle line if present. -/
theorem det_gradedGram {X R : Type*} [Fintype X] [DecidableEq X] [CommRing R]
    (s : ℕ) (N : R) : (gradedGram X s N).det = (-1) ^ ((s + 1) / 2) * N ^ (s % 2) := by
  let d (a : Fin s) : R := if a.rev = a then -N else 1
  have hblock : (gradedGram X s N).toBlocks₂₂ = (diagonal d).submatrix id Fin.revPerm := by
    ext i j
    by_cases h : i.rev = j
    · subst j
      simp [toBlocks₂₂, d, eq_comm]
    · simp [toBlocks₂₂, h, Fin.rev_ne_iff.mp h]
  have hsign : (↑(↑(Equiv.Perm.sign (Fin.revPerm (n := s))) : ℤ) : R) = (-1) ^ (s / 2) := by
    simp [Fin.sign_revPerm, Nat.neg_one_pow_choose_two, Units.val_pow_eq_pow_val, Units.val_neg]
  calc
    (gradedGram X s N).det = (-1) ^ (s / 2) * ∏ a, d a := by
      rw [gradedGram_eq_fromBlocks, hblock, det_fromBlocks_zero₂₁, det_permute', det_diagonal]
      simp only [det_one, one_mul, hsign]
    _ = (-1) ^ ((s + 1) / 2) * N ^ (s % 2) := by
      rcases Nat.mod_two_eq_zero_or_one s with hs | hs
      · have h (a : Fin s) : a.rev ≠ a := by
          intro ha
          have hv := congrArg Fin.val ha
          simp only [Fin.val_rev] at hv
          omega
        have hhalf := Nat.succ_div_of_mod_ne_zero (by
          rw [Nat.succ_mod_two_eq_one_iff.mpr hs]
          exact Nat.one_ne_zero)
        simp [d, h, hs, hhalf]
      · let c : Fin s := ⟨s / 2, by omega⟩
        have h (a : Fin s) : a.rev = a ↔ a = c := by
          simp only [Fin.ext_iff, Fin.val_rev, c]
          omega
        have hhalf := Nat.succ_div_of_mod_eq_zero (Nat.succ_mod_two_eq_zero_iff.mpr hs)
        simp [d, h, hs, hhalf, pow_succ]

/-- A graded Gram matrix is unimodular exactly when it has no middle line or that line has
unit norm. -/
theorem isUnit_det_gradedGram_iff {X R : Type*} [Fintype X] [DecidableEq X] [CommRing R]
    (s : ℕ) (N : R) : IsUnit (gradedGram X s N).det ↔ Even s ∨ IsUnit N := by
  refine ⟨?_, fun h ↦ h.elim (fun hs ↦ isUnit_det_gradedGram_of_even hs N)
    isUnit_det_gradedGram⟩
  rw [det_gradedGram]
  have hu : IsUnit ((-1 : R) ^ ((s + 1) / 2)) := isUnit_one.neg.pow _
  rw [hu.mul_left_iff, Nat.even_iff]
  rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]

end TauCeti
