/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Condensed.Module
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import TauCeti.CategoryTheory.Sites.Preadditive

/-!
# Restriction of scalars for condensed modules

For a ring homomorphism `f : S →+* R`, a condensed `R`-module becomes a condensed `S`-module by
restricting scalars along `f` on every section. This is `CondensedMod.restrictScalars f`, the
functor `sheafCompose` of `ModuleCat.restrictScalars f`. It is the operation used to test a
condensed module over a general ring against the solidity of condensed modules over smaller
rings, such as the polynomial ring `ℤ[X]` (`CondensedMod.IsPolynomialSolid`).

## Main definitions

* `CondensedMod.restrictScalars f`: restriction of scalars along `f : S →+* R`, from condensed
  `R`-modules to condensed `S`-modules.
* `CondensedMod.restrictScalarsId`: restriction along the identity is the identity functor.
* `CondensedMod.restrictScalarsComp`: restriction along a composite is the composite of the
  restrictions.

These two isomorphisms are the instances for condensed modules of the isomorphisms
`CategoryTheory.GrothendieckTopology.sheafComposeRestrictScalarsIdIso` and
`CategoryTheory.GrothendieckTopology.sheafComposeRestrictScalarsCompIso`, which hold for sheaves of
modules on any site.
* `CondensedMod.restrictScalarsCompForget`: restriction of scalars does not change the
  underlying condensed set.

## Main results

* Restriction of scalars is additive and faithful, and preserves limits of every small shape.
* `CondensedMod.isDiscrete_restrictScalars`: restriction of scalars of a discrete condensed module
  is discrete.
-/

public section

universe u

open CategoryTheory Limits

namespace CondensedMod

variable {R S T : Type (u + 1)} [Ring R] [Ring S] [Ring T]

/-- Restriction of scalars along a ring homomorphism `f : S →+* R`, from condensed `R`-modules to
condensed `S`-modules: each section, an `R`-module, is regarded as an `S`-module through `f`. -/
@[expose]
noncomputable def restrictScalars (f : S →+* R) : CondensedMod.{u} R ⥤ CondensedMod.{u} S :=
  sheafCompose _ (ModuleCat.restrictScalars.{u + 1} f)

@[simp]
lemma restrictScalars_obj_obj_obj (f : S →+* R) (A : CondensedMod.{u} R) (X : CompHaus.{u}ᵒᵖ) :
    ((restrictScalars f).obj A).obj.obj X = (ModuleCat.restrictScalars f).obj (A.obj.obj X) :=
  rfl

@[simp]
lemma restrictScalars_obj_obj_map (f : S →+* R) (A : CondensedMod.{u} R)
    {X Y : CompHaus.{u}ᵒᵖ} (g : X ⟶ Y) :
    ((restrictScalars f).obj A).obj.map g = (ModuleCat.restrictScalars f).map (A.obj.map g) :=
  rfl

@[simp]
lemma restrictScalars_map_hom_app (f : S →+* R) {A B : CondensedMod.{u} R} (φ : A ⟶ B)
    (X : CompHaus.{u}ᵒᵖ) :
    ((restrictScalars f).map φ).hom.app X = (ModuleCat.restrictScalars f).map (φ.hom.app X) :=
  rfl

variable (R) in
/-- Restriction of scalars along the identity of `R` is isomorphic to the identity functor of
condensed `R`-modules. -/
noncomputable def restrictScalarsId : restrictScalars (RingHom.id R) ≅ 𝟭 (CondensedMod.{u} R) :=
  (coherentTopology CompHaus.{u}).sheafComposeRestrictScalarsIdIso.{_, _, _, u + 1} R

@[simp]
lemma restrictScalarsId_hom_app_hom_app (A : CondensedMod.{u} R) (X : CompHaus.{u}ᵒᵖ) :
    ((restrictScalarsId R).hom.app A).hom.app X =
      (ModuleCat.restrictScalarsId R).hom.app (A.obj.obj X) :=
  GrothendieckTopology.sheafComposeRestrictScalarsIdIso_hom_app_hom_app _ R A X

@[simp]
lemma restrictScalarsId_inv_app_hom_app (A : CondensedMod.{u} R) (X : CompHaus.{u}ᵒᵖ) :
    ((restrictScalarsId R).inv.app A).hom.app X =
      (ModuleCat.restrictScalarsId R).inv.app (A.obj.obj X) :=
  GrothendieckTopology.sheafComposeRestrictScalarsIdIso_inv_app_hom_app _ R A X

/-- Restriction of scalars along a composite `g.comp f` is isomorphic to restriction along `g`
followed by restriction along `f`. -/
noncomputable def restrictScalarsComp (f : T →+* S) (g : S →+* R) :
    restrictScalars (g.comp f) ≅ restrictScalars g ⋙ restrictScalars.{u} f :=
  (coherentTopology CompHaus.{u}).sheafComposeRestrictScalarsCompIso.{_, _, _, _, _, u + 1} f g

@[simp]
lemma restrictScalarsComp_hom_app_hom_app (f : T →+* S) (g : S →+* R) (A : CondensedMod.{u} R)
    (X : CompHaus.{u}ᵒᵖ) :
    ((restrictScalarsComp f g).hom.app A).hom.app X =
      (ModuleCat.restrictScalarsComp f g).hom.app (A.obj.obj X) :=
  GrothendieckTopology.sheafComposeRestrictScalarsCompIso_hom_app_hom_app _ f g A X

@[simp]
lemma restrictScalarsComp_inv_app_hom_app (f : T →+* S) (g : S →+* R) (A : CondensedMod.{u} R)
    (X : CompHaus.{u}ᵒᵖ) :
    ((restrictScalarsComp f g).inv.app A).hom.app X =
      (ModuleCat.restrictScalarsComp f g).inv.app (A.obj.obj X) :=
  GrothendieckTopology.sheafComposeRestrictScalarsCompIso_inv_app_hom_app _ f g A X

/-- Restriction of scalars does not change the underlying condensed set: its composite with the
forgetful functor to condensed sets is the forgetful functor. -/
noncomputable def restrictScalarsCompForget (f : S →+* R) :
    restrictScalars f ⋙ Condensed.forget S ≅ Condensed.forget.{u} R :=
  -- Both functors send `A` to the sheaf of sets `X ↦ A(X)`: restriction of scalars keeps the
  -- underlying type of every section.
  Iso.refl _

@[simp]
lemma restrictScalarsCompForget_hom_app (f : S →+* R) (A : CondensedMod.{u} R) :
    (restrictScalarsCompForget f).hom.app A = 𝟙 ((Condensed.forget R).obj A) :=
  (rfl)

@[simp]
lemma restrictScalarsCompForget_inv_app (f : S →+* R) (A : CondensedMod.{u} R) :
    (restrictScalarsCompForget f).inv.app A = 𝟙 ((Condensed.forget R).obj A) :=
  (rfl)

instance (f : S →+* R) : (restrictScalars.{u} f).Additive :=
  inferInstanceAs (sheafCompose _ (ModuleCat.restrictScalars.{u + 1} f)).Additive

instance (f : S →+* R) : (restrictScalars.{u} f).Faithful :=
  inferInstanceAs (sheafCompose _ (ModuleCat.restrictScalars.{u + 1} f)).Faithful

/-- Restriction of scalars of condensed modules preserves limits of every small shape, because
limits of condensed modules are computed sectionwise and restriction of scalars of modules
preserves them. -/
instance preservesLimitsOfShape_restrictScalars {J : Type*} [Category* J] [Small.{u + 1} J]
    (f : S →+* R) : PreservesLimitsOfShape J (restrictScalars.{u} f) := by
  have : HasLimitsOfShape J (ModuleCat.{u + 1} R) := ModuleCat.hasLimitsOfShape
  have : PreservesLimitsOfShape J (ModuleCat.restrictScalars.{u + 1} f) := ⟨inferInstance⟩
  exact inferInstanceAs
    (PreservesLimitsOfShape J (sheafCompose _ (ModuleCat.restrictScalars.{u + 1} f)))

/-- Restriction of scalars of a discrete condensed module is discrete: restriction of scalars of
modules is a left adjoint, so postcomposing a sheaf with it preserves constancy. -/
instance isDiscrete_restrictScalars (f : S →+* R) (A : CondensedMod.{u} R) [A.IsDiscrete] :
    ((restrictScalars f).obj A).IsDiscrete :=
  -- Supplied explicitly: instance search cannot solve the universe constraint of Mathlib's
  -- instance `max u₂ w = u + 1` on its own.
  have : (ModuleCat.restrictScalars.{u + 1} f).IsLeftAdjoint :=
    (ModuleCat.restrictCoextendScalarsAdj.{u + 1, u + 1, u + 1} f).isLeftAdjoint
  inferInstanceAs (((sheafCompose _ (ModuleCat.restrictScalars.{u + 1} f)).obj A).IsConstant _)

end CondensedMod
