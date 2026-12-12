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

/-- The represented composition bifunctor acts by horizontal composition of 2-cells
in the generator bicategory. -/
theorem generatorBicategory_compFunctor_map {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (R.compFunctor a.obj b.obj c.obj).map (Prod.mkHom η θ) = η ▷ g ≫ f' ◁ θ := by
  rw [generatorBicategory_whiskerRight, generatorBicategory_whiskerLeft]
  -- `GeneratorBicategory` hom-categories share the `Category` instance of `D.HorizontalGenerator`.
  erw [← Functor.map_comp]
  congr 1
  exact Prod.fac' (C := D.HorizontalGenerator a.obj b.obj)
    (D := D.HorizontalGenerator b.obj c.obj) (Prod.mkHom η θ)

/-- Uncurried bicategorical composition on the generator bicategory equals the
represented composition bifunctor. -/
theorem generatorBicategory_uncurry_precomposing (a b c : R.GeneratorBicategory) :
    Functor.uncurry.obj (Bicategory.precomposing a b c) =
      R.compFunctor a.obj b.obj c.obj := by
  refine CategoryTheory.Functor.ext (fun ⟨f, g⟩ ↦ ?_) (fun fg fg' α ↦ ?_)
  · simp only [Functor.uncurry_obj_obj, Bicategory.precomposing_obj, Bicategory.precomp_obj,
      BicategoryInductionData.comp_eq, inductionData_mul]
    exact (R.compFunctor_obj f g).symm
  dsimp only [Functor.uncurry_obj_map, Bicategory.precomposing_obj,
    Bicategory.precomposing_map_app, Bicategory.precomp_map]
  -- `GeneratorBicategory` hom-categories share the `Category` instance of `D.HorizontalGenerator`.
  erw [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact (generatorBicategory_compFunctor_map α.1 α.2).symm

/-- Mapping a left-whiskered isomorphism of generators into horizontal globular paths conjugates
left-whiskered path pasting by the chosen binary comparisons. -/
theorem singletonFunctor_mapIso_whiskerLeftIso {a b c : O} (f : @Quiver.Hom O H a b)
    {g g' : @Quiver.Hom O H b c}
    (e : @Iso ((⟨b⟩ : R.GeneratorBicategory) ⟶ ⟨c⟩) inferInstance g g') :
    (D.singletonFunctor a c).mapIso
        (@Bicategory.whiskerLeftIso R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ f g g' e) =
      (R.mulIso f g).symm ≪≫
        D.hCompIso (Iso.refl (⟨@Quiver.Hom.toPath O H a b f⟩ : D.HorizontalGlobular a b))
          ((D.singletonFunctor b c).mapIso e) ≪≫
        R.mulIso f g' := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  -- `GeneratorBicategory`'s hom-category is definitionally `D.HorizontalGenerator`.
  erw [Functor.mapIso_hom, inducedFunctor_map]
  rw [Bicategory.whiskerLeftIso_hom, BicategoryInductionData.whiskerLeft_hom]
  dsimp only [inductionData, CategoryStruct.comp]
  simp only [Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, HorizontalGlobular.comp_cell,
    hCompIso_hom_cell, Iso.refl_hom, HorizontalGlobular.id_cell]
  -- `e.hom.hom` uses the `HorizontalGlobular` edge endpoints rather than `HorizontalBicategory`.
  erw [Functor.mapIso_hom, inducedFunctor_map, HorizontalBicategory.whiskerLeft_cell]

/-- Mapping a right-whiskered isomorphism of generators into horizontal globular paths conjugates
right-whiskered path pasting by the chosen binary comparisons. -/
theorem singletonFunctor_mapIso_whiskerRightIso {a b c : O} {f f' : @Quiver.Hom O H a b}
    (e : @Iso ((⟨a⟩ : R.GeneratorBicategory) ⟶ ⟨b⟩) inferInstance f f')
    (g : @Quiver.Hom O H b c) :
    (D.singletonFunctor a c).mapIso
        (@Bicategory.whiskerRightIso R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ f f' e g) =
      (R.mulIso f g).symm ≪≫
        D.hCompIso ((D.singletonFunctor a b).mapIso e)
          (Iso.refl (⟨@Quiver.Hom.toPath O H b c g⟩ : D.HorizontalGlobular b c)) ≪≫
        R.mulIso f' g := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  -- `GeneratorBicategory`'s hom-category is definitionally `D.HorizontalGenerator`.
  erw [Functor.mapIso_hom, inducedFunctor_map]
  rw [Bicategory.whiskerRightIso_hom, BicategoryInductionData.whiskerRight_hom]
  dsimp only [inductionData, CategoryStruct.comp]
  simp only [Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, HorizontalGlobular.comp_cell,
    hCompIso_hom_cell, Iso.refl_hom, HorizontalGlobular.id_cell]
  -- `e.hom.hom` uses the `HorizontalGlobular` edge endpoints rather than `HorizontalBicategory`.
  erw [Functor.mapIso_hom, inducedFunctor_map, HorizontalBicategory.whiskerRight_cell]

/-- The singleton image of the induced left unitor expands through the binary and nullary
comparisons and the left path-identity transport. -/
theorem singletonFunctor_mapIso_leftUnitor {a b : O} (f : @Quiver.Hom O H a b) :
    (D.singletonFunctor a b).mapIso
        (@CategoryTheory.Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f) =
      (R.mulIso (R.unit a) f).symm ≪≫
        D.hCompIso (R.unitIso a).symm
          (Iso.refl (⟨@Quiver.Hom.toPath O H a b f⟩ : D.HorizontalGlobular a b)) ≪≫
        eqToIso (congrArg HorizontalGlobular.mk
          (Category.id_comp (self := pathCategory O H) (@Quiver.Hom.toPath O H a b f))) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  -- `GeneratorBicategory`'s hom-category is definitionally `D.HorizontalGenerator`.
  erw [Functor.mapIso_hom, inducedFunctor_map]
  rw [BicategoryInductionData.leftUnitor_hom_hom]
  dsimp only [inductionData, CategoryStruct.id, CategoryStruct.comp]
  simp only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, Iso.symm_hom, Iso.trans_hom,
    HorizontalGlobular.comp_cell, HorizontalBicategory.whiskerRight_cell, hCompIso_hom_cell,
    Iso.refl_hom, HorizontalGlobular.id_cell, HorizontalGlobular.eqToHom_cell]
  -- `HorizontalBicategory.homCategory` is definitionally `D.instCategoryHorizontalGlobular`.
  erw [HorizontalGlobular.eqToHom_cell]

/-- The singleton image of the induced right unitor expands through the binary and nullary
comparisons and the right path-identity transport. -/
theorem singletonFunctor_mapIso_rightUnitor {a b : O} (f : @Quiver.Hom O H a b) :
    (D.singletonFunctor a b).mapIso
        (@CategoryTheory.Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f) =
      (R.mulIso f (R.unit b)).symm ≪≫
        D.hCompIso (Iso.refl (⟨@Quiver.Hom.toPath O H a b f⟩ : D.HorizontalGlobular a b))
          (R.unitIso b).symm ≪≫
        eqToIso (congrArg HorizontalGlobular.mk
          (Category.comp_id (self := pathCategory O H) (@Quiver.Hom.toPath O H a b f))) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  -- `GeneratorBicategory`'s hom-category is definitionally `D.HorizontalGenerator`.
  erw [Functor.mapIso_hom, inducedFunctor_map]
  rw [BicategoryInductionData.rightUnitor_hom_hom]
  dsimp only [inductionData, CategoryStruct.id, CategoryStruct.comp]
  simp only [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, Iso.symm_hom, Iso.trans_hom,
    HorizontalGlobular.comp_cell, HorizontalBicategory.whiskerLeft_cell, hCompIso_hom_cell,
    Iso.refl_hom, HorizontalGlobular.id_cell, HorizontalGlobular.eqToHom_cell]
  -- `HorizontalBicategory.homCategory` is definitionally `D.instCategoryHorizontalGlobular`.
  erw [HorizontalGlobular.eqToHom_cell]

/-- The singleton image of the induced associator expands through the four binary comparisons and
the path-associativity transport. -/
theorem singletonFunctor_mapIso_associator {a b c d : O}
    (f : @Quiver.Hom O H a b) (g : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d) :
    (D.singletonFunctor a d).mapIso
        (@CategoryTheory.Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h) =
      (R.mulIso (R.mul f g) h).symm ≪≫
        D.hCompIso (R.mulIso f g).symm
          (Iso.refl (⟨@Quiver.Hom.toPath O H c d h⟩ : D.HorizontalGlobular c d)) ≪≫
        eqToIso (congrArg HorizontalGlobular.mk
          (Category.assoc (self := pathCategory O H)
            (@Quiver.Hom.toPath O H a b f) (@Quiver.Hom.toPath O H b c g)
            (@Quiver.Hom.toPath O H c d h))) ≪≫
        D.hCompIso (Iso.refl (⟨@Quiver.Hom.toPath O H a b f⟩ : D.HorizontalGlobular a b))
          (R.mulIso g h) ≪≫
        R.mulIso f (R.mul g h) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  -- `GeneratorBicategory`'s hom-category is definitionally `D.HorizontalGenerator`.
  erw [Functor.mapIso_hom, inducedFunctor_map]
  rw [BicategoryInductionData.associator_hom_hom]
  dsimp only [inductionData, CategoryStruct.comp]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, Iso.symm_hom, Iso.symm_inv,
    Iso.trans_hom, HorizontalGlobular.comp_cell, HorizontalBicategory.whiskerLeft_cell,
    HorizontalBicategory.whiskerRight_cell, hCompIso_hom_cell, Iso.refl_hom,
    HorizontalGlobular.id_cell, HorizontalGlobular.eqToHom_cell]
  -- `HorizontalBicategory.homCategory` is definitionally `D.instCategoryHorizontalGlobular`.
  erw [HorizontalGlobular.eqToHom_cell]

end HorizontalRepresentation

end TauCeti.StrictDoubleCategory
