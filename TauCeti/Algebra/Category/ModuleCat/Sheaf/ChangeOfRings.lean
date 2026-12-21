/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Sites.Adjunction
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.CategoryTheory.Sites.Whiskering

/-!
# Restriction of scalars for sheaves of modules

Restriction of scalars of module-valued sheaves is sectionwise restriction of the module
structures. It is a left adjoint to sectionwise coextension, by restricting the
module-category adjunction to sheaves. In conjunction with the sectionwise preservation
of finite limits, this proves that it is exact.

Restriction commutes with the underlying additive sheaf. Compatibility with sections is
provided by the existing `CategoryTheory.Sheaf.ΓCompIsoSheafComposeCompΓ`, applied to
`ModuleCat.restrictScalars`. The adjunction supplies preservation of finite colimits;
sectionwise finite-limit preservation then gives exactness of coefficient restriction.

The proofs are adapted from Paul-Lez/HodgeConjecture, PR 184, commit
8e2c6e031559b77a70734c30de60f6df95fc7eba,
`HodgeConjecture/Mathlib/Algebra/Category/ModuleCat/Sheaf/ChangeOfRings.lean`.
They use the native adjunctions and the existing Tau Ceti results about sheafified
postcomposition.
-/

public section

open CategoryTheory Limits

universe u₁ u₂ t w v

namespace CategoryTheory.GrothendieckTopology

open Sheaf

variable {C : Type w} [Category.{v} C] (J : GrothendieckTopology C)

/-- The sectionwise restriction and coextension of scalars on sheaves are adjoint,
by restriction of the module-category adjunction. -/
noncomputable def restrictCoextendScalarsAdj {R : Type u₁} {S : Type u₂}
    [Ring R] [Ring S] (f : R →+* S)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{max u₂ t} f)]
    [J.HasSheafCompose (ModuleCat.coextendScalars.{u₁, u₂, max u₂ t} f)] :
    sheafCompose J (ModuleCat.restrictScalars.{max u₂ t} f) ⊣
      sheafCompose J (ModuleCat.coextendScalars.{u₁, u₂, max u₂ t} f) :=
  ((ModuleCat.restrictCoextendScalarsAdj f).whiskerRight Cᵒᵖ).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf J _) (fullyFaithfulSheafToPresheaf J _)
    (Iso.refl _) (Iso.refl _)

/-- The unit on a sheaf is the sectionwise unit of the coefficient adjunction. -/
@[simp]
lemma restrictCoextendScalarsAdj_unit_app_hom
    {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{max u₂ t} f)]
    [J.HasSheafCompose (ModuleCat.coextendScalars.{u₁, u₂, max u₂ t} f)]
    (F : Sheaf J (ModuleCat.{max u₂ t} S)) :
    ((restrictCoextendScalarsAdj J f).unit.app F).hom =
      ((ModuleCat.restrictCoextendScalarsAdj f).whiskerRight Cᵒᵖ).unit.app F.obj := by
  rw [← ObjectProperty.ι_map]
  rw [restrictCoextendScalarsAdj, Adjunction.map_restrictFullyFaithful_unit_app]
  simp

/-- The counit on a sheaf is the sectionwise counit of the coefficient adjunction. -/
@[simp]
lemma restrictCoextendScalarsAdj_counit_app_hom
    {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{max u₂ t} f)]
    [J.HasSheafCompose (ModuleCat.coextendScalars.{u₁, u₂, max u₂ t} f)]
    (F : Sheaf J (ModuleCat.{max u₂ t} R)) :
    ((restrictCoextendScalarsAdj J f).counit.app F).hom =
      ((ModuleCat.restrictCoextendScalarsAdj f).whiskerRight Cᵒᵖ).counit.app F.obj := by
  rw [← ObjectProperty.ι_map]
  rw [restrictCoextendScalarsAdj, Adjunction.map_restrictFullyFaithful_counit_app]
  simp

/-- Restriction of scalars on module-valued sheaves is a left adjoint. In particular it
preserves colimits. -/
noncomputable instance isLeftAdjoint_sheafCompose_restrictScalars
    {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{max u₂ t} f)] :
    (sheafCompose J (ModuleCat.restrictScalars.{max u₂ t} f)).IsLeftAdjoint := by
  have : J.HasSheafCompose (ModuleCat.coextendScalars.{u₁, u₂, max u₂ t} f) :=
    hasSheafCompose_of_preservesLimitsOfSize _
  exact (restrictCoextendScalarsAdj J f).isLeftAdjoint

variable {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S)
  [J.HasSheafCompose (ModuleCat.restrictScalars.{max u₂ t} f)]
  [J.HasSheafCompose (forget₂ (ModuleCat.{max u₂ t} R) AddCommGrpCat.{max u₂ t})]
  [J.HasSheafCompose (forget₂ (ModuleCat.{max u₂ t} S) AddCommGrpCat.{max u₂ t})]

/-- Restriction of coefficients leaves the underlying additive sheaf unchanged,
with identity components. -/
noncomputable def sheafComposeRestrictScalarsCompForget₂Iso :
    sheafCompose J (ModuleCat.restrictScalars.{max u₂ t} f) ⋙
        sheafCompose J (forget₂ (ModuleCat.{max u₂ t} R) AddCommGrpCat.{max u₂ t}) ≅
      sheafCompose J (forget₂ (ModuleCat.{max u₂ t} S) AddCommGrpCat.{max u₂ t}) := Iso.refl _

/-- The forward comparison acts by the identity on the underlying additive sheaf. -/
@[simp]
lemma sheafComposeRestrictScalarsCompForget₂Iso_hom_app (X : Sheaf J (ModuleCat.{max u₂ t} S)) :
    (J.sheafComposeRestrictScalarsCompForget₂Iso f).hom.app X =
      𝟙 ((sheafCompose J (forget₂ (ModuleCat.{max u₂ t} R) AddCommGrpCat.{max u₂ t})).obj
        ((sheafCompose J (ModuleCat.restrictScalars.{max u₂ t} f)).obj X)) := (rfl)

/-- The inverse comparison acts by the identity on the underlying additive sheaf. -/
@[simp]
lemma sheafComposeRestrictScalarsCompForget₂Iso_inv_app (X : Sheaf J (ModuleCat.{max u₂ t} S)) :
    (J.sheafComposeRestrictScalarsCompForget₂Iso f).inv.app X =
      𝟙 ((sheafCompose J (forget₂ (ModuleCat.{max u₂ t} R) AddCommGrpCat.{max u₂ t})).obj
        ((sheafCompose J (ModuleCat.restrictScalars.{max u₂ t} f)).obj X)) := (rfl)

end CategoryTheory.GrothendieckTopology
