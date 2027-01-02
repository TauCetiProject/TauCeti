/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.AbelianSheafToGrpSheaf
public import TauCeti.CategoryTheory.Sites.Units.Basic

/-!
# The sheaf of groups of units

The units of a sheaf of commutative rings `R` form a sheaf of groups `U ↦ R(U)ˣ`. It is the sheaf of
groups underlying the sheaf of units in additive notation,
`CategoryTheory.Sheaf.additiveUnitsFunctor`, so that torsors under it can be compared with the
cohomology of that abelian sheaf.

## Main declarations

* `CategoryTheory.Sheaf.unitsGrpSheaf R`: the units of `R` as a sheaf of groups.
* `CategoryTheory.Sheaf.unitsGrpSheafObjEquiv`: its sections over `U` are the units of `R(U)`,
  compatibly with restriction.
-/

public noncomputable section

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

variable (R : Sheaf J CommRingCat.{w})

/-- The sheaf of groups `U ↦ R(U)ˣ` of units of a sheaf of commutative rings `R`: the sheaf of
groups underlying the additive sheaf of units `additiveUnitsFunctor`. -/
abbrev unitsGrpSheaf : Sheaf J GrpCat.{w} :=
  (abelianSheafToGrpSheaf J).obj ((additiveUnitsFunctor J).obj R)

/-- The sections of `unitsGrpSheaf R` over `U` are the units of `R(U)`. -/
def unitsGrpSheafObjEquiv (U : Cᵒᵖ) : (R.obj.obj U)ˣ ≃* (unitsGrpSheaf R).obj.obj U :=
  (MulEquiv.multiplicativeAdditive (R.obj.obj U)ˣ).symm.trans
    (abelianSheafToGrpSheafObjEquiv ((additiveUnitsFunctor J).obj R) U)

variable {R}

/-- A unit as a section of `unitsGrpSheaf R` is the section of the additive sheaf of units given by
this unit, in multiplicative notation. -/
lemma unitsGrpSheafObjEquiv_apply {U : Cᵒᵖ} (u : (R.obj.obj U)ˣ) :
    unitsGrpSheafObjEquiv R U u =
      abelianSheafToGrpSheafObjEquiv ((additiveUnitsFunctor J).obj R) U (.ofAdd (.ofMul u)) :=
  (rfl)

/-- The unit given by a section of the additive sheaf of units, in multiplicative notation. -/
lemma unitsGrpSheafObjEquiv_symm_abelianSheafToGrpSheafObjEquiv {U : Cᵒᵖ}
    (a : Multiplicative (((additiveUnitsFunctor J).obj R).obj.obj U)) :
    (unitsGrpSheafObjEquiv R U).symm
      (abelianSheafToGrpSheafObjEquiv ((additiveUnitsFunctor J).obj R) U a) =
        Additive.toMul (α := (R.obj.obj U)ˣ) a.toAdd :=
  (rfl)

/-- The restriction maps of `unitsGrpSheaf R` apply those of `R` to units. -/
@[simp]
lemma unitsGrpSheaf_map_unitsGrpSheafObjEquiv {U V : Cᵒᵖ} (f : U ⟶ V) (u : (R.obj.obj U)ˣ) :
    (unitsGrpSheaf R).obj.map f (unitsGrpSheafObjEquiv R U u) =
      unitsGrpSheafObjEquiv R V (Units.map (R.obj.map f).hom u) :=
  (rfl)

/-- Reading a section of `unitsGrpSheaf R` as a unit commutes with restriction. -/
@[simp]
lemma unitsGrpSheafObjEquiv_symm_map {U V : Cᵒᵖ} (f : U ⟶ V) (g : (unitsGrpSheaf R).obj.obj U) :
    (unitsGrpSheafObjEquiv R V).symm ((unitsGrpSheaf R).obj.map f g) =
      Units.map (R.obj.map f).hom ((unitsGrpSheafObjEquiv R U).symm g) :=
  (rfl)

/-- The restriction of a section of `unitsGrpSheaf R`, as an element of the ring, is the restriction
in `R` of that element. -/
lemma val_unitsGrpSheafObjEquiv_symm_map {U V : Cᵒᵖ} (f : U ⟶ V) (g : (unitsGrpSheaf R).obj.obj U) :
    ((unitsGrpSheafObjEquiv R V).symm ((unitsGrpSheaf R).obj.map f g)).val =
      R.obj.map f ((unitsGrpSheafObjEquiv R U).symm g).val := by
  rw [unitsGrpSheafObjEquiv_symm_map, Units.coe_map, MonoidHom.coe_ofClass]

end CategoryTheory.Sheaf
