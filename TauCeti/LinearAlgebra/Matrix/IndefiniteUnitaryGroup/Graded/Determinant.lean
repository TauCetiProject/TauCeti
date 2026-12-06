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
  have hblock : gradedGram X s N =
      fromBlocks 1 0 0 ((diagonal d).submatrix id Fin.revPerm) := by
    ext (i | i) (j | j) <;> simp [d, diagonal_apply, eq_comm]
    by_cases h : i.rev = j
    · subst j
      simp
    · have h' : i ≠ j.rev := fun hij ↦ h (by rw [hij, Fin.rev_rev])
      simp [Ne.symm h, h']
  rw [hblock, det_fromBlocks_zero₂₁, det_one, one_mul, det_permute', det_diagonal,
    Fin.sign_revPerm, Nat.neg_one_pow_choose_two]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  rcases Nat.mod_two_eq_zero_or_one s with hs | hs
  · have h (a : Fin s) : a.rev ≠ a := by
      intro ha
      have hv := congrArg Fin.val ha
      simp only [Fin.val_rev] at hv
      omega
    have hhalf : (s + 1) / 2 = s / 2 := by omega
    simp [d, h, hs, hhalf]
  · let c : Fin s := ⟨s / 2, by omega⟩
    have h (a : Fin s) : a.rev = a ↔ a = c := by
      simp only [Fin.ext_iff, Fin.val_rev, c]
      omega
    simp only [d, h, Finset.prod_ite_eq', Finset.mem_univ, ite_true, hs, pow_one]
    have hhalf : (s + 1) / 2 = s / 2 + 1 := by omega
    rw [hhalf, pow_succ]
    ring

/-- A graded Gram matrix is unimodular exactly when it has no middle line or that line has
unit norm. -/
theorem isUnit_det_gradedGram_iff {X R : Type*} [Fintype X] [DecidableEq X] [CommRing R]
    (s : ℕ) (N : R) : IsUnit (gradedGram X s N).det ↔ Even s ∨ IsUnit N := by
  rw [det_gradedGram]
  have hu : IsUnit ((-1 : R) ^ ((s + 1) / 2)) := isUnit_one.neg.pow _
  rw [hu.mul_left_iff, Nat.even_iff]
  rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]

end TauCeti
