/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.Ring.Limits

import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization

/-!
# Basic definitions for sheaves of modules

This file collects the coefficient sheaf obtained by forgetting commutativity, the original
commutative-ring actions on its section modules, the counit
identifying the sheafification of the underlying presheaf of a sheaf of modules with that sheaf,
the vanishing of every sheaf of modules over a sheaf of rings whose sections are trivial, and the
fact that sheafification inverts the locally bijective morphisms of presheaves of modules.

## Main declarations

* `SheafOfModules.ringCatSheaf` forgets commutativity in a sheaf of commutative rings;
* `SheafOfModules.val_app_smul`: morphisms are linear for the commutative-ring actions on sections;
* `SheafOfModules.isZero_of_forall_subsingleton`: sheaves of modules over a sheaf of rings all of
  whose rings of sections are trivial are zero objects;
* `SheafOfModules.sheafificationIso` identifies a sheaf of modules with the sheafification of its
  underlying presheaf, naturally (`SheafOfModules.sheafificationIso_inv_naturality`);
* `SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom`: the
  sheafification of a morphism to a sheaf restricts to that morphism along the sheafification map;
* `PresheafOfModules.isIso_sheafification_map_of_isLocallyBijective`: the sheafification of a
  locally injective and locally surjective morphism of presheaves of modules is an isomorphism.
-/

public section

open CategoryTheory Category Limits

namespace TauCeti

universe u v v₁ u₁

noncomputable section

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}

/-- Every sheaf of modules over a sheaf of rings all of whose rings of sections are trivial is a
zero object. -/
theorem isZero_of_forall_subsingleton {S : Sheaf J RingCat.{u}}
    (hS : ∀ W, Subsingleton (S.obj.obj W)) (N : SheafOfModules.{v} S) : IsZero N := by
  rw [IsZero.iff_id_eq_zero]
  apply SheafOfModules.hom_ext
  ext W x
  have := hS W
  have := Module.subsingleton (S.obj.obj W) (N.val.obj W)
  exact Subsingleton.elim _ _

/-- The sheaf of rings underlying a sheaf of commutative rings on a site; the site-level
analogue of `AlgebraicGeometry.Scheme.ringCatSheaf`. -/
abbrev ringCatSheaf (R : Sheaf J CommRingCat.{u})
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})] : Sheaf J RingCat.{u} :=
  (sheafCompose J (forget₂ CommRingCat RingCat.{u})).obj R

/-- Forgetting commutativity preserves local injectivity of the sheafification unit. -/
instance {P : Cᵒᵖ ⥤ CommRingCat.{u}} [HasWeakSheafify J CommRingCat.{u}]
    [Presheaf.IsLocallyInjective J (toSheafify J P)] :
    Presheaf.IsLocallyInjective J (Functor.whiskerRight (toSheafify J P)
      (forget₂ CommRingCat RingCat)) where
  equalizerSieve_mem x y h := Presheaf.equalizerSieve_mem J (toSheafify J P) x y h

/-- Forgetting commutativity preserves local surjectivity of the sheafification unit. -/
instance {P : Cᵒᵖ ⥤ CommRingCat.{u}} [HasWeakSheafify J CommRingCat.{u}]
    [Presheaf.IsLocallySurjective J (toSheafify J P)] :
    Presheaf.IsLocallySurjective J (Functor.whiskerRight (toSheafify J P)
      (forget₂ CommRingCat RingCat)) where
  imageSieve_mem s := Presheaf.imageSieve_mem J (toSheafify J P) s

/-- Sections of a sheaf of modules over the underlying ring sheaf retain the module action
of the original commutative ring of sections. -/
instance _root_.SheafOfModules.sectionModule
    {R : Sheaf J CommRingCat.{u}} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    (P : _root_.SheafOfModules.{v} (ringCatSheaf R)) (U : Cᵒᵖ) :
    Module (R.obj.obj U) (P.val.obj U) :=
  inferInstanceAs (Module ((ringCatSheaf R).obj.obj U) (P.val.obj U))

/-- A morphism of sheaves of modules over a sheaf of commutative rings is linear on sections for
the actions of the commutative rings of sections. -/
lemma _root_.SheafOfModules.val_app_smul
    {R : Sheaf J CommRingCat.{u}} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    {M N : _root_.SheafOfModules.{v} (ringCatSheaf R)} (φ : M ⟶ N) {U : Cᵒᵖ} (s : R.obj.obj U)
    (m : M.val.obj U) : φ.val.app U (s • m) = s • φ.val.app U m :=
  (φ.val.app U).hom.map_smul s m

variable [HasWeakSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- **Sheafification inverts locally bijective morphisms**: the sheafification of a locally
injective and locally surjective morphism of presheaves of modules is an isomorphism. -/
theorem _root_.PresheafOfModules.isIso_sheafification_map_of_isLocallyBijective
    {R₀ : Cᵒᵖ ⥤ RingCat.{u}} {R : Sheaf J RingCat.{u}} (α : R₀ ⟶ R.obj)
    [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
    {M N : PresheafOfModules.{v} R₀} (f : M ⟶ N)
    [Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map f)]
    [Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map f)] :
    IsIso ((PresheafOfModules.sheafification α).map f) := by
  have h := (MorphismProperty.inverseImage_iff J.W (PresheafOfModules.toPresheaf R₀) f).mpr
    (J.W_of_isLocallyBijective _)
  rwa [PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms α,
    MorphismProperty.inverseImage_iff, MorphismProperty.isomorphisms.iff] at h

/-- Sheafifying the underlying presheaf of modules of a sheaf of `R`-modules `M`, for a sheaf of
rings `R`, recovers `M`; this is the counit of the sheafification adjunction. -/
def sheafificationIso (R : Sheaf J RingCat.{u}) (M : SheafOfModules.{v} R) :
    (PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).obj M.val ≅ M :=
  (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit).app M

/-- The forward map of `sheafificationIso` is the counit of the sheafification adjunction. -/
@[simp]
theorem sheafificationIso_hom (R : Sheaf J RingCat.{u}) (M : SheafOfModules.{v} R) :
    (sheafificationIso R M).hom =
      (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app M := by
  rw [sheafificationIso, Iso.app_hom, asIso_hom]

/-- `sheafificationIso` is natural: its inverse intertwines a morphism of sheaves of modules with
the sheafification of the underlying morphism of presheaves of modules. -/
@[reassoc]
theorem sheafificationIso_inv_naturality {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{v} R}
    (f : M ⟶ N) :
    f ≫ (sheafificationIso R N).inv =
      (sheafificationIso R M).inv ≫ (PresheafOfModules.sheafification (𝟙 R.obj)).map f.val := by
  rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp, sheafificationIso_hom, sheafificationIso_hom]
  exact ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.naturality f).symm

/-- The inverse direction of `sheafificationIso_inv_naturality`. -/
@[reassoc]
theorem sheafificationIso_hom_naturality {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{v} R}
    (f : M ⟶ N) :
    (PresheafOfModules.sheafification (𝟙 R.obj)).map f.val ≫ (sheafificationIso R N).hom =
      (sheafificationIso R M).hom ≫ f := by
  rw [sheafificationIso_hom, sheafificationIso_hom]
  exact (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.naturality f

/-- On the sheafification map of a presheaf of modules `P`, the sheafification of a morphism
`g : P ⟶ M` to a sheaf, followed by `sheafificationIso`, is `g`. -/
theorem unit_comp_val_sheafification_map_comp_sheafificationIso_hom {R : Sheaf J RingCat.{u}}
    {P : PresheafOfModules.{v} R.obj} {M : SheafOfModules.{v} R} (g : P ⟶ M.val) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P ≫
      ((PresheafOfModules.sheafification (𝟙 R.obj)).map g ≫ (sheafificationIso R M).hom).val =
    g := by
  rw [sheafificationIso_hom]
  -- Move `g` past the sheafification map, then use a triangle identity.
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  exact (adj.unit.naturality_assoc _ _).symm.trans
    ((congrArg (g ≫ ·) (adj.right_triangle_components M)).trans (Category.comp_id _))

end SheafOfModules

end


end TauCeti
