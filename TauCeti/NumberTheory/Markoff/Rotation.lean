/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.NumberTheory.Markoff.Hurwitz

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Rotations on Markoff conic sections

On the coefficient-one Markoff surface, swapping two coordinates and then applying a Vieta
move gives a rotation fixing the third coordinate. We restrict these rotations to
`markoffConic` and identify their action on the other two coordinates with
`markoffRotationMatrix`, whose characteristic polynomial governs the rotation periods.

See Bourgain, Gamburd and Sarnak, *Markoff Surfaces and Strong Approximation: 1*,
arXiv:1607.01530, §2.
-/

public section

namespace TauCeti

open scoped Matrix

variable {R : Type*} [CommRing R]

/-- Rotate around coordinate `i` by swapping the other coordinates, then mutating `i + 2`. -/
def markoffRotation (i : Fin 3) : Equiv.Perm (Fin 3 → R) :=
  markoffHurwitzMovePerm 1 (i + 2) *
    Equiv.piCongrLeft' (fun _ ↦ R) (Equiv.swap (i + 1) (i + 2))

/-- The rotation fixes the coordinate about which it rotates. -/
@[simp] theorem markoffRotation_apply_self (i : Fin 3) (x : Fin 3 → R) :
    markoffRotation i x i = x i := by
  have h₁ : ∀ j : Fin 3, j ≠ j + 1 := by decide
  have h₂ : ∀ j : Fin 3, j ≠ j + 2 := by decide
  simp only [markoffRotation, Equiv.Perm.mul_apply, markoffHurwitzMovePerm_apply,
    markoffHurwitzMove_apply_of_ne _ (h₂ i) _, Equiv.piCongrLeft'_apply, Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne (h₁ i) (h₂ i)]

/-- The rotation moves coordinate `i + 2` to coordinate `i + 1`. -/
@[simp] theorem markoffRotation_apply_add_one (i : Fin 3) (x : Fin 3 → R) :
    markoffRotation i x (i + 1) = x (i + 2) := by
  have h : ∀ j : Fin 3, j + 1 ≠ j + 2 := by decide
  simp only [markoffRotation, Equiv.Perm.mul_apply, markoffHurwitzMovePerm_apply,
    markoffHurwitzMove_apply_of_ne _ (h i) _, Equiv.piCongrLeft'_apply, Equiv.symm_swap,
    Equiv.swap_apply_left]

/-- The last rotated coordinate is the product of the fixed coordinate and the new next
coordinate, minus the original next coordinate. -/
@[simp] theorem markoffRotation_apply_add_two (i : Fin 3) (x : Fin 3 → R) :
    markoffRotation i x (i + 2) = x i * x (i + 2) - x (i + 1) := by
  have h₁ : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have h₂ : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  have h₃ : ∀ j : Fin 3, j ≠ j + 1 := by decide
  have h₄ : ∀ j : Fin 3, j ≠ j + 2 := by decide
  simp only [markoffRotation, Equiv.Perm.mul_apply, markoffHurwitzMovePerm_apply,
    markoffHurwitzMove_apply_self_fin_three, h₁ i, h₂ i, one_mul, Equiv.piCongrLeft'_apply,
    Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (h₃ i) (h₄ i), Equiv.swap_apply_left,
    Equiv.swap_apply_right]

/-- A Markoff rotation belongs to the coefficient-one Markoff–Hurwitz group. -/
theorem markoffRotation_mem_markoffHurwitzGroup (i : Fin 3) :
    (markoffRotation i : Equiv.Perm (Fin 3 → R)) ∈ markoffHurwitzGroup 3 1 := by
  exact mul_mem (markoffHurwitzMovePerm_mem_markoffHurwitzGroup 1 _)
    (markoffHurwitzNarrowGroup_le_markoffHurwitzGroup 3 1
      (piCongrLeft'_mem_markoffHurwitzNarrowGroup R _))

/-- The conic section of the nonzero coefficient-one Markoff surface with `x i = a`. -/
def markoffConic (i : Fin 3) (a : R) : Set (Fin 3 → R) :=
  {x | x ∈ markoffHurwitzSet 3 1 0 ∧ x ≠ 0 ∧ x i = a}

/-- Membership in the conic means being a nonzero Markoff point with the prescribed coordinate. -/
@[simp] theorem mem_markoffConic {i : Fin 3} {a : R} {x : Fin 3 → R} :
    x ∈ markoffConic i a ↔ x ∈ markoffHurwitzSet 3 1 0 ∧ x ≠ 0 ∧ x i = a := Iff.rfl

/-- The rotation about `i` preserves the nonzero conic at every value of coordinate `i`. -/
theorem markoffRotation_mem_markoffConic_iff (i : Fin 3) (a : R) (x : Fin 3 → R) :
    markoffRotation i x ∈ markoffConic i a ↔ x ∈ markoffConic i a := by
  have hzero : markoffRotation i (0 : Fin 3 → R) = 0 := by
    have hswap : Equiv.piCongrLeft' (fun _ ↦ R) (Equiv.swap (i + 1) (i + 2))
        (0 : Fin 3 → R) = 0 := by
      ext j
      simp only [Equiv.piCongrLeft'_apply, Pi.zero_apply]
    simp only [markoffRotation, Equiv.Perm.mul_apply, hswap, markoffHurwitzMovePerm_apply,
      markoffHurwitzMove_zero]
  have hne : markoffRotation i x ≠ 0 ↔ x ≠ 0 := by
    calc
      markoffRotation i x ≠ 0 ↔ markoffRotation i x ≠ markoffRotation i 0 := by rw [hzero]
      _ ↔ x ≠ 0 := not_congr (markoffRotation i).apply_eq_iff_eq
  rw [mem_markoffConic, mem_markoffConic, markoffRotation_apply_self, hne,
    apply_mem_markoffHurwitzSet_iff (markoffRotation_mem_markoffHurwitzGroup i)]

/-- The rotation as a permutation of the conic with coordinate `i` fixed at `a`. -/
def markoffConicRotation (i : Fin 3) (a : R) : Equiv.Perm (markoffConic i a) :=
  (markoffRotation i).subtypePerm (markoffRotation_mem_markoffConic_iff i a)

/-- The rotation on a conic acts by the ambient rotation on its underlying triple. -/
@[simp] theorem coe_markoffConicRotation_apply {i : Fin 3} {a : R} (x : markoffConic i a) :
    ↑(markoffConicRotation i a x) = markoffRotation i (x : Fin 3 → R) := (rfl)

/-- The matrix of a Markoff rotation on the two unfixed coordinates, in cyclic order. -/
def markoffRotationMatrix (a : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; -1, a]

/-- The entries of the rotation matrix in cyclic coordinate order. -/
theorem markoffRotationMatrix_def (a : R) :
    markoffRotationMatrix a = !![0, 1; -1, a] := (rfl)

/-- Multiplication by the rotation matrix gives the two unfixed coordinates after rotation. -/
theorem markoffRotationMatrix_mulVec (i : Fin 3) (x : Fin 3 → R) :
    markoffRotationMatrix (x i) *ᵥ ![x (i + 1), x (i + 2)] =
      ![markoffRotation i x (i + 1), markoffRotation i x (i + 2)] := by
  ext j
  fin_cases j <;>
    simp [markoffRotationMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg,
      add_comm]

/-- The rotation matrix has characteristic polynomial `X² - aX + 1`. -/
@[simp] theorem charpoly_markoffRotationMatrix (a : R) :
    (markoffRotationMatrix a).charpoly =
      Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1 := by
  nontriviality R
  rw [Matrix.charpoly_fin_two, markoffRotationMatrix_def, Matrix.trace_fin_two_of,
    Matrix.det_fin_two_of]
  simp

end TauCeti
