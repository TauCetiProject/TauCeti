/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.LocallyInduced.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Globular.Pasting

/-!
# The bicategory of represented generators

A horizontal representation of a path double category induces a bicategory on its generating
arrows. Its hom-categories are the singleton globular hom-categories, composition is the chosen
binary composite, and the identity is the chosen nullary composite. Whiskering and coherence
are obtained by pasting in the strict path bicategory and conjugating by the chosen comparison
isomorphisms. In particular the triangle and pentagon laws are consequences of the strict
double-category laws, rather than additional assumptions on a representation.

The singleton inclusion is a pseudofunctor, locally the previously constructed equivalence of
hom-categories. The same construction applied to the transpose gives the vertical bicategory.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3 and Remark 3.5.
-/

public section

universe s u h v

namespace TauCeti.StrictDoubleCategory

open CategoryTheory
open scoped Bicategory

variable {O : Type u} {H : Quiver.{h} O} {V : Category.{v} O}
  {D : StrictDoubleCategory.{s} O (pathCategory O H) V}

namespace HorizontalRepresentation

variable (R : D.HorizontalRepresentation)

/-- The chosen composites of horizontal generators, with their comparisons in the strict
path bicategory. The body is exposed so that the induced 1-cell and 2-cell types compute as
generators and singleton globular cells. -/
@[expose, simps obj map unit mul mapUnit mapMul]
def inductionData : BicategoryInductionData D.HorizontalBicategory O H where
  obj a := ⟨a⟩
  map f := ⟨@Quiver.Hom.toPath O H _ _ f⟩
  unit := R.unit
  mul := R.mul
  mapUnit a := (R.unitIso a).symm
  mapMul f g := (R.mulIso f g).symm

/-- The horizontal bicategory on generators of a represented path double category.
Its 2-cells are horizontal globular cells between singleton paths. -/
abbrev GeneratorBicategory := R.inductionData.Obj

/-- Singleton inclusion from represented generators into the strict path bicategory.
It preserves composition and identities through the chosen representation isomorphisms. -/
abbrev singletonPseudofunctor : R.GeneratorBicategory ⥤ᵖ D.HorizontalBicategory :=
  R.inductionData.inclusion

/-- On each hom-category singleton inclusion is the original fully faithful singleton functor.
The equivalence `R.homEquivalence` therefore supplies its explicit inverse. -/
theorem singletonPseudofunctor_mapFunctor (a b : R.GeneratorBicategory) :
    R.singletonPseudofunctor.mapFunctor a b = D.singletonFunctor a.obj b.obj :=
  (rfl)

variable {R} {a b c : R.GeneratorBicategory}

/-- Left whiskering agrees with the existing represented composition bifunctor. -/
theorem generatorBicategory_whiskerLeft (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    f ◁ η = (R.compFunctor a.obj b.obj c.obj).map (Prod.mkHom (𝟙 f) η) := by
  apply InducedCategory.hom_ext
  -- The induced hom-category and the original generator category have identical morphisms.
  erw [compFunctor_map_hom]
  rfl

/-- Right whiskering agrees with the existing represented composition bifunctor. -/
theorem generatorBicategory_whiskerRight {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    η ▷ g = (R.compFunctor a.obj b.obj c.obj).map (Prod.mkHom η (𝟙 g)) := by
  apply InducedCategory.hom_ext
  -- The induced hom-category and the original generator category have identical morphisms.
  erw [compFunctor_map_hom]
  rfl

/-- The singleton image of the induced associator compares the inverse recursive left
reduction with the right-associated reduction of the three-generator path. -/
theorem singletonFunctor_mapIso_associator {a b c d : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d) :
    (D.singletonFunctor a d).mapIso
        (@CategoryTheory.Bicategory.associator R.GeneratorBicategory _
          ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h) =
      (R.repIso (((@Quiver.Hom.toPath O H _ _ f).cons g).cons h)).symm ≪≫
        R.rightReductionIso f g h := by
  apply Iso.ext
  rw [repIso_triple]
  -- Reduce the singleton functor wrapper to the underlying hom-category morphism.
  erw [Functor.mapIso_hom, inducedFunctor_map,
    BicategoryInductionData.associator_hom_hom (I := R.inductionData)]
  dsimp only [inductionData_map, inductionData_mul, inductionData_mapMul]
  rw [Bicategory.Strict.associator_eqToIso, eqToIso.hom]
  -- Unfold path composition so the associator equality becomes reflexive.
  erw [eqToHom_refl, Category.id_comp]
  -- The preceding associator_hom_hom is the general induced-associator formula.
  -- Its whiskerings live in HorizontalBicategory, whereas hWhiskerLeft/Right map
  -- globular homs directly. Their dependent hom-category instances prevent rewriting
  -- just the 1-cell endpoints; compute both whiskerings in the same hom-category.
  change (R.mulIso (R.mul f g) h).inv ≫
      (D.hWhiskerRight (@Quiver.Hom.toPath O H _ _ h)).map (R.mulIso f g).inv ≫
        (D.hWhiskerLeft (@Quiver.Hom.toPath O H _ _ f)).map (R.mulIso g h).hom ≫
          (R.mulIso f (R.mul g h)).hom = _
  erw [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Functor.mapIso_inv, rightReductionIso_hom,
    Category.assoc]
  -- hWhiskerLeft/Right are the fixed-argument hCompFunctor maps, the same maps
  -- used by HorizontalBicategory whiskering. After associativity, both sides are
  -- literally this composite; no coherence or equality of distinct paths is used.
  rfl

variable (R) in
/-- Unfold `ξ ≫ (η ▷ h) ≫ (α_ f g h).hom` in `R.GeneratorBicategory` into `mulIso`-conjugated
data in `D.HorizontalBicategory`, cancelling the intermediate `mulIso (R.mul f g) h`. -/
theorem generatorBicategory_comp_whiskerRight_associator_hom_hom {a b c d : O}
    {x : @Quiver.Hom O H a d} {f' : @Quiver.Hom O H a c}
    {f : @Quiver.Hom O H a b} {g : @Quiver.Hom O H b c} {h : @Quiver.Hom O H c d}
    (ξ : @Quiver.Hom (D.HorizontalGenerator a d) _ x (R.mul f' h))
    (η : @Quiver.Hom (D.HorizontalGenerator a c) _ f' (R.mul f g)) :
    (ξ ≫ (@CategoryTheory.Bicategory.whiskerRight R.GeneratorBicategory _ ⟨a⟩ ⟨c⟩ ⟨d⟩
          f' (R.mul f g) η h) ≫
        (@CategoryTheory.Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
          f g h).hom).hom =
      ξ.hom ≫ (R.mulIso f' h).inv ≫
        (@CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨a⟩ ⟨c⟩ ⟨d⟩
          (HorizontalGlobular.mk (@Quiver.Hom.toPath O H _ _ f'))
          (HorizontalGlobular.mk (@Quiver.Hom.toPath O H _ _ (R.mul f g)))
          η.hom (HorizontalGlobular.mk (@Quiver.Hom.toPath O H _ _ h))) ≫
        (@CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨a⟩ ⟨c⟩ ⟨d⟩
          (HorizontalGlobular.mk (@Quiver.Hom.toPath O H _ _ (R.mul f g)))
          (HorizontalGlobular.mk (@Quiver.Hom.toPath O H _ _ f) ≫
            HorizontalGlobular.mk (@Quiver.Hom.toPath O H _ _ g))
          (R.mulIso f g).inv (HorizontalGlobular.mk (@Quiver.Hom.toPath O H _ _ h))) ≫
        (@CategoryTheory.Bicategory.associator D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
          (HorizontalGlobular.mk (@Quiver.Hom.toPath O H _ _ f))
          (HorizontalGlobular.mk (@Quiver.Hom.toPath O H _ _ g))
          (HorizontalGlobular.mk (@Quiver.Hom.toPath O H _ _ h))).hom ≫
        (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
          (HorizontalGlobular.mk (@Quiver.Hom.toPath O H _ _ f))
          (HorizontalGlobular.mk (@Quiver.Hom.toPath O H _ _ g) ≫
            HorizontalGlobular.mk (@Quiver.Hom.toPath O H _ _ h))
          (HorizontalGlobular.mk (@Quiver.Hom.toPath O H _ _ (R.mul g h)))
          (R.mulIso g h).hom) ≫
        (R.mulIso f (R.mul g h)).hom := by
  erw [InducedCategory.comp_hom, InducedCategory.comp_hom,
    BicategoryInductionData.whiskerRight_hom (I := R.inductionData),
    BicategoryInductionData.associator_hom_hom (I := R.inductionData)]
  dsimp only [inductionData_obj, inductionData_map, inductionData_mul, inductionData_mapMul,
    BicategoryInductionData.comp_eq, Iso.symm_hom, Iso.symm_inv]
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  -- Both sides are identical once `HorizontalBicategory.homCategory` unfolds.
  rfl

variable (R) in
/-- Without strictness, reassociating binary generator composition conjugates the
binary comparison isomorphisms by the singleton image of the induced associator. -/
theorem hCompIso_mulIso_assoc {a b c d : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) (k : @Quiver.Hom O H c d) :
    D.hCompIso (R.mulIso f g) (Iso.refl _) ≪≫ R.mulIso (R.mul f g) k ≪≫
        (D.singletonFunctor a d).mapIso
          (@CategoryTheory.Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g k) =
      eqToIso (congrArg HorizontalGlobular.mk (Category.assoc (self := pathCategory O H) _ _ _)) ≪≫
        D.hCompIso (Iso.refl _) (R.mulIso g k) ≪≫ R.mulIso f (R.mul g k) := by
  erw [R.singletonFunctor_mapIso_associator f g k, R.repIso_triple f g k,
    D.hCompIso_refl_right, D.hCompIso_refl_left]
  apply Iso.ext
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, rightReductionIso_hom, eqToIso.hom, eqToHom_refl,
    Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc,
    Iso.hom_inv_id, (D.hWhiskerRight k.toPath).map_id, Category.id_comp]
  -- `Functor.mapIso_hom` and `Iso.trans_hom` match the remaining `hWhiskerLeft` composite.
  rfl

end HorizontalRepresentation

end TauCeti.StrictDoubleCategory
