/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Equivalence

/-!
# Diagonalizable group schemes over fields

`isDiagonalizable_iff_diagonalizableGroupSchemeProperty` compares scheme-level
diagonalizability with the Hopf-spectrum criterion over a field.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

open Opposite DiagonalizableGroup in
/-- Over a field `k`, `IsDiagonalizable` agrees with the Hopf-spectrum criterion
`diagonalizableGroupSchemeProperty`. -/
theorem isDiagonalizable_iff_diagonalizableGroupSchemeProperty {k : Type u} [Field k]
    {G : Grp (Over (Spec (CommRingCat.of k)))} :
    IsDiagonalizable G ↔ diagonalizableGroupSchemeProperty k G := by
  rw [← essImage_schemeFunctor]
  constructor
  · intro hG
    obtain ⟨M, _, _, ⟨e⟩⟩ := isDiagonalizable_iff.mp hG
    let D := FGCommGrpCat.of (Multiplicative M)
    exact ⟨op D, ⟨eqToIso (schemeFunctor_obj k (op D)) ≪≫
      (diagonalizableSpecIso M k).symm ≪≫ e.symm⟩⟩
  · rintro ⟨M, ⟨e⟩⟩
    let D := FGCommGrpCat.of (Multiplicative (Additive M.unop))
    have c : D ≅ M.unop :=
      ObjectProperty.isoMk CommGrpCat.isFG
        (MulEquiv.multiplicativeAdditive (H := M.unop)).toCommGrpIso
    exact (isDiagonalizable_diagonalizable (Additive M.unop)).of_iso
      (diagonalizableSpecIso (Additive M.unop) k ≪≫
        (eqToIso (schemeFunctor_obj k (op D))).symm ≪≫
        (schemeFunctor k).mapIso c.op.symm ≪≫ e)

end TauCeti.GroupScheme
