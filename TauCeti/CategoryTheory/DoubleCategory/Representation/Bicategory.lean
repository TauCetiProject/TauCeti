/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.LocallyInduced.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Bicategory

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

/-- For a length-three path, the recursive representation comparison whiskered by the
first two generators' binary comparison on the right, followed by the outer binary
comparison. -/
theorem repIso_triple {a b c d : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d) :
    R.repIso (((@Quiver.Hom.toPath O H _ _ f).cons g).cons h) =
      (D.hWhiskerRight (@Quiver.Hom.toPath O H _ _ h)).mapIso (R.mulIso f g) ≪≫
        R.mulIso (R.mul f g) h := by
  dsimp only [Quiver.Hom.toPath]
  rw [repIso_cons_cons, repIso_cons_cons_nil]
  rfl

/-- Right-associated reduction of a length-three path to its chosen right-associated
composite generator, using the binary comparison of the last two generators first. -/
def rightReductionIso {a b c d : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d) :
    D.HorizontalIso (((@Quiver.Hom.toPath O H _ _ f).cons g).cons h)
      (@Quiver.Hom.toPath O H _ _ (R.mul f (R.mul g h))) :=
  (D.hWhiskerLeft (@Quiver.Hom.toPath O H _ _ f)).mapIso (R.mulIso g h) ≪≫
    R.mulIso f (R.mul g h)

@[simp]
theorem rightReductionIso_hom {a b c d : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d) :
    (R.rightReductionIso f g h).hom =
      (D.hWhiskerLeft (@Quiver.Hom.toPath O H _ _ f)).map (R.mulIso g h).hom ≫
        (R.mulIso f (R.mul g h)).hom :=
  (rfl)

@[simp]
theorem rightReductionIso_inv {a b c d : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d) :
    (R.rightReductionIso f g h).inv =
      (R.mulIso f (R.mul g h)).inv ≫
        (D.hWhiskerLeft (@Quiver.Hom.toPath O H _ _ f)).map (R.mulIso g h).inv :=
  (rfl)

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
  apply HorizontalGlobular.hom_ext
  dsimp only [Iso.symm, Iso.trans, Functor.mapIso, rightReductionIso,
    inductionData_map, inductionData_mul, inductionData_mapMul,
    HorizontalGlobular.comp_cell, HorizontalBicategory.whiskerRight_cell,
    HorizontalBicategory.whiskerLeft_cell, hWhiskerRight_map_cell, hWhiskerLeft_map_cell]
  -- Unfold the HorizontalGlobular composition wrappers across the associativity chain.
  erw [HorizontalGlobular.comp_cell, HorizontalGlobular.comp_cell,
    HorizontalGlobular.comp_cell, HorizontalGlobular.comp_cell,
    HorizontalGlobular.comp_cell, HorizontalGlobular.comp_cell]
  dsimp only [BicategoryInductionData.comp_eq]
  simp only [DoubleCategoryStruct.vComp_cast_bottom, DoubleCategoryStruct.Cell.cast_cast]
  erw [DoubleCategoryStruct.vComp_cast_cast]
  simp only [DoubleCategoryStruct.Cell.cast_cast]
  apply eq_of_heq
  have ha := D.vComp_assoc
    (R.inductionData.mapMul (R.inductionData.mul f g) h).hom.cell
    ((R.inductionData.mapMul f g).hom ▷ R.inductionData.map h).cell
    (D.vComp (R.inductionData.map f ◁ (R.inductionData.mapMul g h).inv).cell
      (R.inductionData.mapMul f (R.inductionData.mul g h)).inv.cell)
  refine (DoubleCategoryStruct.Cell.cast_heq ..).trans ?_
  refine HEq.trans ?_ (DoubleCategoryStruct.Cell.cast_heq ..).symm
  exact (DoubleCategoryStruct.Cell.cast_heq ..).symm.trans ha.symm.heq

/-- Composing the recursive left reduction of a length-three path with the singleton
image of the induced associator gives the right-associated reduction. -/
theorem repIso_triple_trans_singletonFunctor_mapIso_associator {a b c d : O}
    (f : @Quiver.Hom O H a b) (g : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d) :
    R.repIso (((@Quiver.Hom.toPath O H _ _ f).cons g).cons h) ≪≫
        (D.singletonFunctor a d).mapIso
          (@CategoryTheory.Bicategory.associator R.GeneratorBicategory _
            ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h) =
      R.rightReductionIso f g h := by
  erw [singletonFunctor_mapIso_associator]
  apply Iso.ext
  erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

end HorizontalRepresentation

end TauCeti.StrictDoubleCategory
