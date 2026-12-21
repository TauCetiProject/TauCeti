/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.OfPseudofunctor.Isom

/-!
# The associated fppf stack in groupoids

For a groupoid-valued pseudofunctor on schemes, first sheafify the Hom presheaves and then
adjoin descent objects. The first step allows the original morphisms to fail descent.
Both steps preserve groupoid fibres. Small refinements of fppf covers keep the result in
the universes of `SchPseudofunctor`.

The underlying construction is `TauCeti.Stack.stackificationOfPseudofunctor`. Its unit is
locally essentially surjective and induces sheafification on Isom presheaves. Precomposition
with it gives an equivalence of groupoids of maps into any fppf stack in groupoids.

* [Stacks Project, Lemma 02ZP](https://stacks.math.columbia.edu/tag/02ZP)
-/

public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

universe u

variable (F : SchPseudofunctor.{u}) [∀ T : Scheme.{u}, IsGroupoid (F.obj (.mk (op T)))]

/-- The associated fppf stack of a groupoid-valued pseudofunctor on schemes.
Its underlying pseudofunctor is exposed for use with the site-level stackification API. -/
@[expose, stacks 02ZP]
def stackification : StackInGroupoids.{u} where
  toSchPseudofunctor := Stack.stackificationOfPseudofunctor.{u} Scheme.fppfTopology F
  isGroupoid _ := inferInstance
  isStack := Stack.isStack_stackificationOfPseudofunctor.{u} _ F fun _ _ hR ↦
    Precoverage.exists_ofArrows_le_of_mem_toGrothendieck.{u} Scheme.fppfPrecoverage hR

namespace stackification

/-- The underlying pseudofunctor is the site-level stackification for the fppf topology. -/
@[simp]
theorem toSchPseudofunctor_eq :
    (stackification F).toSchPseudofunctor =
      Stack.stackificationOfPseudofunctor.{u} Scheme.fppfTopology F := (rfl)

/-- The unit into the associated fppf stack. -/
abbrev η : F ⟶ (stackification F).toSchPseudofunctor :=
  Stack.toStackificationOfPseudofunctor.{u, u, u + 1} Scheme.fppfTopology F

/-- Every object of the associated stack is fppf-locally in the image of the unit. -/
instance isLocallyEssSurj_η : (η F).IsLocallyEssSurj Scheme.fppfTopology :=
  Stack.isLocallyEssSurj_toStackificationOfPseudofunctor.{u, u, u + 1} _ F

/-- The Isom presheaf between images of two objects is the fppf sheafification of their
original Isom presheaf on the slice over the base scheme. -/
def sheafifyIsomIso {T : Scheme.{u}} (M N : F.obj (.mk (op T))) :
    sheafify (Scheme.fppfTopology.over T) (F.isomSubfunctor M N).toFunctor ≅
      ((stackification F).toSchPseudofunctor.isomSubfunctor
        (((η F).app (.mk (op T))).toFunctor.obj M)
        (((η F).app (.mk (op T))).toFunctor.obj N)).toFunctor :=
  Stack.stackificationOfPseudofunctorIsomIso.{u, u, u + 1} _ F M N

/-- The Isom comparison extends the map on isomorphisms induced by the unit. -/
@[reassoc (attr := simp)]
lemma toSheafify_sheafifyIsomIso_hom {T : Scheme.{u}} (M N : F.obj (.mk (op T))) :
    toSheafify (Scheme.fppfTopology.over T) (F.isomSubfunctor M N).toFunctor ≫
      (sheafifyIsomIso F M N).hom = (η F).isomMap M N :=
  Stack.toSheafify_stackificationOfPseudofunctorIsomIso_hom.{u, u, u + 1} _ F M N

/-- Restricting along the unit is an equivalence on maps and modifications into any
fppf stack in groupoids. -/
def universal (X : StackInGroupoids.{u}) :
    ((stackification F).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≌ (F ⟶ X.toSchPseudofunctor) :=
  Stack.stackificationOfPseudofunctorUniversal.{u, u, u + 1} _ F X.toSchPseudofunctor

/-- The forward functor restricts along the unit. -/
@[simp]
lemma universal_functor (X : StackInGroupoids.{u}) :
    (universal F X).functor = precomp X.toSchPseudofunctor (η F) :=
  Stack.stackificationOfPseudofunctorUniversal_functor.{u, u, u + 1} Scheme.fppfTopology

variable {F} {X : StackInGroupoids.{u}}

/-- Extend a morphism into an fppf stack in groupoids along the unit. -/
abbrev lift (ψ : F ⟶ X.toSchPseudofunctor) :
    (stackification F).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
  Stack.stackificationOfPseudofunctorLift.{u, u, u + 1} Scheme.fppfTopology ψ

/-- The extension restricts to the original morphism up to an invertible modification. -/
abbrev ηCompLiftIso (ψ : F ⟶ X.toSchPseudofunctor) : η F ≫ lift ψ ≅ ψ :=
  Stack.toStackificationOfPseudofunctorCompLiftIso.{u, u, u + 1} Scheme.fppfTopology ψ

variable {ψ φ χ : F ⟶ X.toSchPseudofunctor}

/-- Extend a modification between morphisms to their canonical lifts. -/
def liftMap (α : ψ ⟶ φ) : lift ψ ⟶ lift φ :=
  Stack.stackificationOfPseudofunctorLiftMap.{u, u, u + 1} Scheme.fppfTopology α

variable (F X) in
/-- Canonical extension of morphisms and modifications into an fppf stack in groupoids. -/
-- The map formula uses the definitional action on objects.
@[expose]
def liftFunctor :
    (F ⟶ X.toSchPseudofunctor) ⥤ ((stackification F).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
  Stack.stackificationOfPseudofunctorLiftFunctor.{u, u, u + 1} Scheme.fppfTopology F _

/-- The object map extends a morphism along the unit. -/
@[simp]
lemma liftFunctor_obj (ψ : F ⟶ X.toSchPseudofunctor) :
    (liftFunctor F X).obj ψ = lift ψ := (rfl)

/-- The morphism map extends a modification along the unit. -/
@[simp]
lemma liftFunctor_map (α : ψ ⟶ φ) :
    (liftFunctor F X).map α = liftMap α := (rfl)

/-- The inverse functor is the canonical extension functor. -/
@[simp]
lemma universal_inverse :
    (universal F X).inverse = liftFunctor F X :=
  Stack.stackificationOfPseudofunctorUniversal_inverse.{u, u, u + 1} Scheme.fppfTopology

/-- The counit compares the restriction of the canonical lift with the original morphism. -/
@[simp]
lemma universal_counitIso_app (ψ : F ⟶ X.toSchPseudofunctor) :
    (universal F X).counitIso.app ψ =
      eqToIso (by simp only [Functor.comp_obj, universal_inverse, liftFunctor_obj,
        universal_functor, precomp_obj]) ≪≫ ηCompLiftIso ψ :=
  Stack.stackificationOfPseudofunctorUniversal_counitIso_app.{u, u, u + 1} Scheme.fppfTopology ψ

/-- The forward counit component restricts the canonical lift along the unit. -/
@[reassoc, simp]
lemma universal_counit_app (ψ : F ⟶ X.toSchPseudofunctor) :
    (universal F X).counit.app ψ =
      eqToHom (by simp only [Functor.comp_obj, universal_inverse, liftFunctor_obj,
        universal_functor, precomp_obj]) ≫ (ηCompLiftIso ψ).hom :=
  Stack.stackificationOfPseudofunctorUniversal_counit_app.{u, u, u + 1} Scheme.fppfTopology ψ

/-- The inverse counit component is the inverse of the restriction comparison. -/
@[reassoc, simp]
lemma universal_counitInv_app (ψ : F ⟶ X.toSchPseudofunctor) :
    (universal F X).counitInv.app ψ =
      (ηCompLiftIso ψ).inv ≫ eqToHom (by simp only [Functor.comp_obj, universal_inverse,
        liftFunctor_obj, universal_functor, precomp_obj]) :=
  Stack.stackificationOfPseudofunctorUniversal_counitInv_app.{u, u, u + 1} Scheme.fppfTopology ψ

/-- Extension preserves identity modifications. -/
@[simp]
lemma liftMap_id (ψ : F ⟶ X.toSchPseudofunctor) : liftMap (𝟙 ψ) = 𝟙 (lift ψ) :=
  Stack.stackificationOfPseudofunctorLiftMap_id.{u, u, u + 1} Scheme.fppfTopology ψ

/-- Extension preserves composition of modifications. -/
@[simp]
lemma liftMap_comp (α : ψ ⟶ φ) (β : φ ⟶ χ) : liftMap (α ≫ β) = liftMap α ≫ liftMap β :=
  Stack.stackificationOfPseudofunctorLiftMap_comp.{u, u, u + 1} Scheme.fppfTopology α β

/-- Restricting a lifted modification recovers the original under the comparison isomorphisms. -/
@[reassoc (attr := simp)]
lemma ηCompLiftIso_hom_naturality (α : ψ ⟶ φ) :
    (η F ◁ liftMap α) ≫ (ηCompLiftIso φ).hom =
      (ηCompLiftIso ψ).hom ≫ α :=
  Stack.toStackificationOfPseudofunctorCompLiftIso_hom_naturality.{u, u, u + 1}
    Scheme.fppfTopology α

end stackification

end TauCeti.AlgebraicGeometry.StackInGroupoids
