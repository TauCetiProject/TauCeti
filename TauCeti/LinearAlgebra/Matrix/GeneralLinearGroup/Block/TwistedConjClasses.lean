/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TwistedConjClasses.Pi
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal

/-!
# Block diagonal maps on twisted conjugacy classes

Applying a semiring endomorphism entrywise commutes with the block diagonal embedding.
This induces the map on twisted classes of a block Levi subgroup.
-/

public section

open Matrix MonoidHom
open scoped MatrixGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {R : Type*} [Semiring R] (σ : R →+* R)

variable (κ) in
/-- The block diagonal embedding intertwines the entrywise endomorphisms. -/
theorem TauCeti.blockDiagonal'GL_comp_piMap :
    (TauCeti.blockDiagonal'GL R κ).comp
        (piMap fun i ↦ Units.map (σ.mapMatrix (m := κ i)).toMonoidHom) =
      (Units.map σ.mapMatrix.toMonoidHom).comp (TauCeti.blockDiagonal'GL R κ) := by
  apply MonoidHom.ext
  intro g
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
  apply Units.ext
  simp only [TauCeti.coe_blockDiagonal'GL, Units.coe_map, RingHom.coe_toMonoidHom,
    RingHom.mapMatrix_apply, piMap_apply, blockDiagonal'_map _ _ (map_zero σ)]

namespace MonoidHom.TwistedConjClasses

variable (κ) in
/-- The map from the twisted classes of the factors of the block Levi to twisted classes
of the ambient general linear group. -/
noncomputable def blockDiagonal :
    (∀ i, (Units.map (σ.mapMatrix (m := κ i)).toMonoidHom).TwistedConjClasses) →
      (Units.map (σ.mapMatrix (m := Sigma κ)).toMonoidHom).TwistedConjClasses :=
  map (TauCeti.blockDiagonal'GL R κ) (TauCeti.blockDiagonal'GL_comp_piMap κ σ)
    ∘ (piEquiv fun i ↦ Units.map (σ.mapMatrix (m := κ i)).toMonoidHom).symm

variable (κ) in
/-- Assemble the product class, then apply the map induced by the block embedding. -/
theorem blockDiagonal_def :
    blockDiagonal κ σ =
      map (TauCeti.blockDiagonal'GL R κ) (TauCeti.blockDiagonal'GL_comp_piMap κ σ)
        ∘ (piEquiv fun i ↦ Units.map (σ.mapMatrix (m := κ i)).toMonoidHom).symm := (rfl)

/-- On representatives the Levi map takes the block diagonal matrix. -/
@[simp]
theorem blockDiagonal_mk (g : ∀ i, GL (κ i) R) :
    blockDiagonal κ σ (fun i ↦ mk (Units.map (σ.mapMatrix (m := κ i) : _ →* _)) (g i)) =
      mk (Units.map σ.mapMatrix.toMonoidHom) (TauCeti.blockDiagonal'GL R κ g) := by
  simp only [← RingHom.toMonoidHom_eq_coe]
  rw [blockDiagonal_def, Function.comp_apply, piEquiv_symm_mk, map_mk]

/-- The representative formula for classes twisted by `GeneralLinearGroup.map`. -/
@[simp]
theorem blockDiagonal_mk_map {R : Type*} [CommRing R] (σ : R →+* R) (g : ∀ i, GL (κ i) R) :
    blockDiagonal κ σ (fun i ↦ mk (GeneralLinearGroup.map σ) (g i)) =
      mk (GeneralLinearGroup.map σ) (TauCeti.blockDiagonal'GL R κ g) :=
  blockDiagonal_mk σ g

end MonoidHom.TwistedConjClasses
