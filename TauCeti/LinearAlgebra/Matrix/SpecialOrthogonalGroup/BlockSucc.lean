/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.BlockSucc
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block

/-!
# Stabilization of special orthogonal matrices

The transition map for the stable special orthogonal group appends the fixed coordinate
at the end. Its image is the fibre of the last-column map over the last basis vector.
-/

public section

open Matrix

attribute [local instance] starRingOfComm

/-- Extending by a final identity block preserves and reflects special orthogonality. -/
@[simp]
theorem Matrix.blockSucc_mem_specialOrthogonalGroup_iff {R : Type*} [CommRing R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} :
    blockSucc M ∈ specialOrthogonalGroup (Fin (n + 1)) R ↔
      M ∈ specialOrthogonalGroup (Fin n) R := by
  simp [mem_specialOrthogonalGroup_iff]

namespace TauCeti

variable (R : Type*) [CommRing R] (n : ℕ)

/-- Stabilization of special orthogonal matrices by fixing the last coordinate. -/
def specialOrthogonalBlockSucc :
    specialOrthogonalGroup (Fin n) R →* specialOrthogonalGroup (Fin (n + 1)) R where
  toFun g := ⟨blockSucc g.val, blockSucc_mem_specialOrthogonalGroup_iff.mpr g.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp [blockSucc_mul])

/-- The matrix of the stabilized element is the upper-left block extension. -/
@[simp]
theorem coe_specialOrthogonalBlockSucc (g : specialOrthogonalGroup (Fin n) R) :
    (specialOrthogonalBlockSucc R n g).val = blockSucc g.val :=
  (rfl)

/-- Forgetting the determinant condition commutes with stabilization. -/
@[simp]
theorem toOrthogonalGroup_specialOrthogonalBlockSucc (g : specialOrthogonalGroup (Fin n) R) :
    specialOrthogonalGroup.toOrthogonalGroup (specialOrthogonalBlockSucc R n g) =
      orthogonalBlockSucc R n (specialOrthogonalGroup.toOrthogonalGroup g) :=
  Subtype.ext (by simp)

/-- Exchanging the two blocks moves the fixed coordinate from last to first. -/
theorem submatrix_specialOrthogonalBlockSucc_finAddFlip (g : specialOrthogonalGroup (Fin n) R) :
    (specialOrthogonalBlockSucc R n g).val.submatrix finAddFlip finAddFlip =
      (SpecialOrthogonalGroup.fromBlocksOne R 1 n g).val := by
  ext i j
  have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n := rfl
  have hcast (k : Fin n) : Fin.castAdd 1 k = k.castSucc := rfl
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [Subsingleton.elim _ (0 : Fin 1), hlast, hcast]

/-- Stabilization embeds the special orthogonal group into the next stage. -/
theorem specialOrthogonalBlockSucc_injective :
    Function.Injective (specialOrthogonalBlockSucc R n) := by
  intro g h e
  apply SpecialOrthogonalGroup.fromBlocksOne_injective R 1
  apply Subtype.ext
  rw [← submatrix_specialOrthogonalBlockSucc_finAddFlip,
    ← submatrix_specialOrthogonalBlockSucc_finAddFlip, e]

/-- The image of stabilization in the special orthogonal group is precisely the stabilizer
of the last basis vector. -/
theorem exists_specialOrthogonalBlockSucc_eq_iff_mulVec_single
    (g : specialOrthogonalGroup (Fin (n + 1)) R) :
    (∃ h, specialOrthogonalBlockSucc R n h = g) ↔
      g.val *ᵥ Pi.single (Fin.last n) 1 = Pi.single (Fin.last n) 1 := by
  rw [← specialOrthogonalGroup.coe_toOrthogonalGroup g,
    ← exists_orthogonalBlockSucc_eq_iff_mulVec_single R n
    (specialOrthogonalGroup.toOrthogonalGroup g)]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨specialOrthogonalGroup.toOrthogonalGroup h,
      (toOrthogonalGroup_specialOrthogonalBlockSucc R n h).symm⟩
  · rintro ⟨h, e⟩
    have he : blockSucc h.val = g.val := (coe_orthogonalBlockSucc R n h).symm.trans
      ((congrArg Subtype.val e).trans (specialOrthogonalGroup.coe_toOrthogonalGroup g))
    exact ⟨⟨h.val, blockSucc_mem_specialOrthogonalGroup_iff.mp (he.symm ▸ g.property)⟩,
      Subtype.ext he⟩

end TauCeti
