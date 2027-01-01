/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.CategoryTheory.Sites.SheafComposeAdjunction
public import TauCeti.CategoryTheory.Sites.Whiskering

/-!
# Restriction of scalars for sheaves of modules

Restriction of scalars of module-valued sheaves is sectionwise restriction of the module
structures. It is a left adjoint to sectionwise coextension, by
`CategoryTheory.Sheaf.sheafComposeAdjunction` applied to `ModuleCat.restrictCoextendScalarsAdj`;
the instance is `CategoryTheory.Sheaf.isLeftAdjoint_sheafCompose`. In conjunction with the
sectionwise preservation of finite limits, this proves that it is exact.

Sectionwise restriction along the identity is the identity functor
(`CategoryTheory.GrothendieckTopology.sheafComposeRestrictScalarsIdIso`), and sectionwise
restriction along a composite is the composite of the restrictions
(`CategoryTheory.GrothendieckTopology.sheafComposeRestrictScalarsCompIso`).

Restriction commutes with the underlying additive sheaf. Compatibility with sections is
provided by the existing `CategoryTheory.Sheaf.ΓCompIsoSheafComposeCompΓ`, applied to
`ModuleCat.restrictScalars`. The adjunction supplies preservation of finite colimits;
sectionwise finite-limit preservation then gives exactness of coefficient restriction.

The proofs are adapted from Paul-Lez/HodgeConjecture, PR 184, commit
8e2c6e031559b77a70734c30de60f6df95fc7eba,
`HodgeConjecture/Mathlib/Algebra/Category/ModuleCat/Sheaf/ChangeOfRings.lean`.
-/

public section

open CategoryTheory Limits

universe u₁ u₂ u₃ w v v'

namespace CategoryTheory.GrothendieckTopology

open Sheaf

variable {C : Type w} [Category.{v} C] (J : GrothendieckTopology C)

/-- Sectionwise restriction of scalars along the identity of `R` is isomorphic to the identity
functor of sheaves of `R`-modules. -/
noncomputable def sheafComposeRestrictScalarsIdIso (R : Type u₁) [Ring R]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} (RingHom.id R))] :
    sheafCompose J (ModuleCat.restrictScalars.{v'} (RingHom.id R)) ≅
      𝟭 (Sheaf J (ModuleCat.{v'} R)) :=
  NatIso.ofComponents (fun A ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (Functor.isoWhiskerLeft A.obj (ModuleCat.restrictScalarsId R) ≪≫ A.obj.rightUnitor))
    -- Naturality holds on elements by definition: the components of
    -- `ModuleCat.restrictScalarsId` are identity maps of the underlying abelian groups.
    (fun _ ↦ by ext; rfl)

@[simp]
lemma sheafComposeRestrictScalarsIdIso_hom_app_hom_app (R : Type u₁) [Ring R]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} (RingHom.id R))]
    (A : Sheaf J (ModuleCat.{v'} R)) (X : Cᵒᵖ) :
    ((J.sheafComposeRestrictScalarsIdIso R).hom.app A).hom.app X =
      (ModuleCat.restrictScalarsId R).hom.app (A.obj.obj X) :=
  (rfl)

@[simp]
lemma sheafComposeRestrictScalarsIdIso_inv_app_hom_app (R : Type u₁) [Ring R]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} (RingHom.id R))]
    (A : Sheaf J (ModuleCat.{v'} R)) (X : Cᵒᵖ) :
    ((J.sheafComposeRestrictScalarsIdIso R).inv.app A).hom.app X =
      (ModuleCat.restrictScalarsId R).inv.app (A.obj.obj X) :=
  (rfl)

/-- Sectionwise restriction of scalars along a composite `g.comp f` is isomorphic to sectionwise
restriction along `g` followed by sectionwise restriction along `f`. -/
noncomputable def sheafComposeRestrictScalarsCompIso {R₁ : Type u₁} {R₂ : Type u₂}
    {R₃ : Type u₃} [Ring R₁] [Ring R₂] [Ring R₃] (f : R₁ →+* R₂) (g : R₂ →+* R₃)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} f)]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} g)]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} (g.comp f))] :
    sheafCompose J (ModuleCat.restrictScalars.{v'} (g.comp f)) ≅
      sheafCompose J (ModuleCat.restrictScalars.{v'} g) ⋙
        sheafCompose J (ModuleCat.restrictScalars.{v'} f) :=
  NatIso.ofComponents (fun A ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (Functor.isoWhiskerLeft A.obj (ModuleCat.restrictScalarsComp f g)))
    -- Naturality holds on elements by definition: the components of
    -- `ModuleCat.restrictScalarsComp` are identity maps of the underlying abelian groups.
    (fun _ ↦ by ext; rfl)

@[simp]
lemma sheafComposeRestrictScalarsCompIso_hom_app_hom_app {R₁ : Type u₁} {R₂ : Type u₂}
    {R₃ : Type u₃} [Ring R₁] [Ring R₂] [Ring R₃] (f : R₁ →+* R₂) (g : R₂ →+* R₃)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} f)]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} g)]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} (g.comp f))]
    (A : Sheaf J (ModuleCat.{v'} R₃)) (X : Cᵒᵖ) :
    ((J.sheafComposeRestrictScalarsCompIso f g).hom.app A).hom.app X =
      (ModuleCat.restrictScalarsComp f g).hom.app (A.obj.obj X) :=
  (rfl)

@[simp]
lemma sheafComposeRestrictScalarsCompIso_inv_app_hom_app {R₁ : Type u₁} {R₂ : Type u₂}
    {R₃ : Type u₃} [Ring R₁] [Ring R₂] [Ring R₃] (f : R₁ →+* R₂) (g : R₂ →+* R₃)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} f)]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} g)]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} (g.comp f))]
    (A : Sheaf J (ModuleCat.{v'} R₃)) (X : Cᵒᵖ) :
    ((J.sheafComposeRestrictScalarsCompIso f g).inv.app A).hom.app X =
      (ModuleCat.restrictScalarsComp f g).inv.app (A.obj.obj X) :=
  (rfl)

variable {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S)
  [J.HasSheafCompose (ModuleCat.restrictScalars.{v'} f)]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v'} R) AddCommGrpCat.{v'})]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v'} S) AddCommGrpCat.{v'})]

/-- Restriction of coefficients leaves the underlying additive sheaf unchanged,
with identity components. -/
noncomputable def sheafComposeRestrictScalarsCompForget₂Iso :
    sheafCompose J (ModuleCat.restrictScalars.{v'} f) ⋙
        sheafCompose J (forget₂ (ModuleCat.{v'} R) AddCommGrpCat.{v'}) ≅
      sheafCompose J (forget₂ (ModuleCat.{v'} S) AddCommGrpCat.{v'}) := Iso.refl _

/-- The forward comparison acts by the identity on the underlying additive sheaf. -/
@[simp]
lemma sheafComposeRestrictScalarsCompForget₂Iso_hom_app (X : Sheaf J (ModuleCat.{v'} S)) :
    (J.sheafComposeRestrictScalarsCompForget₂Iso f).hom.app X =
      𝟙 ((sheafCompose J (forget₂ (ModuleCat.{v'} R) AddCommGrpCat.{v'})).obj
        ((sheafCompose J (ModuleCat.restrictScalars.{v'} f)).obj X)) := (rfl)

/-- The inverse comparison acts by the identity on the underlying additive sheaf. -/
@[simp]
lemma sheafComposeRestrictScalarsCompForget₂Iso_inv_app (X : Sheaf J (ModuleCat.{v'} S)) :
    (J.sheafComposeRestrictScalarsCompForget₂Iso f).inv.app X =
      𝟙 ((sheafCompose J (forget₂ (ModuleCat.{v'} R) AddCommGrpCat.{v'})).obj
        ((sheafCompose J (ModuleCat.restrictScalars.{v'} f)).obj X)) := (rfl)

end CategoryTheory.GrothendieckTopology
