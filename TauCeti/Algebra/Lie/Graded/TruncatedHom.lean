/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.PositiveDegreeHom

/-!
# The graded quotient map to a Lie truncation

The quotient map to a finite Lie truncation respects the original degree indices, with the
homogeneous piece in the quotient given by the image of the corresponding original piece.
-/

public section

namespace TauCeti.PositiveDegrees

variable {Γ R L : Type*} [DecidableEq Γ] [AddCommMonoid Γ]
  [CommRing R] [LieRing L] [LieAlgebra R L]
  (d : PositiveDegrees Γ) (ℒ : Γ → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

/-- The canonical graded Lie homomorphism to the order-`k` truncation. -/
noncomputable def truncationHom (k : ℕ) :
    GradedLieHom (PositiveDegreeMap.id d) ℒ (d.truncatedGrading ℒ k) where
  toLieHom := (d.degreeIdeal ℒ k).mkQ
  map_mem {n x} hx := by
    rw [PositiveDegreeMap.id_apply, mem_truncatedGrading_iff]
    exact ⟨x, hx, rfl⟩

/-- The canonical graded Lie homomorphism takes a Lie element to its quotient class. -/
@[simp]
theorem truncationHom_apply (k : ℕ) (x : L) :
    d.truncationHom ℒ k x = (d.degreeIdeal ℒ k).mkQ x := (rfl)

end TauCeti.PositiveDegrees
