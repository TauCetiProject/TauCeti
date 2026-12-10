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

/-- The singleton image of left whiskering an isomorphism in `GeneratorBicategory` conjugates
globular pasting by the chosen binary comparisons. -/
theorem singletonFunctor_mapIso_whiskerLeftIso {a b c : O} (f : @Quiver.Hom O H a b)
    {g g' : D.HorizontalGenerator b c} (e : g ≅ g') :
    (D.singletonFunctor a c).mapIso
        (@Bicategory.whiskerLeftIso R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ f g g' e) =
      (R.mulIso f g).symm ≪≫
        D.hCompIso (Iso.refl (⟨@Quiver.Hom.toPath O H a b f⟩ : D.HorizontalGlobular a b))
          ((D.singletonFunctor b c).mapIso e) ≪≫
        R.mulIso f g' := by
  apply Iso.ext
  dsimp only [Functor.mapIso, Bicategory.whiskerLeftIso, singletonFunctor, inducedFunctor_map]
  rw [generatorBicategory_whiskerLeft (R := R) (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) f e.hom]
  change ((R.compFunctor a b c).map
    (Prod.mkHom (@CategoryStruct.id (D.HorizontalGenerator a b) _ f) e.hom)).hom = _
  rw [compFunctor_map_hom]
  simp only [Iso.trans_hom, Iso.symm_hom, hCompIso_hom, hCompHom_def, Iso.refl_hom]
  rfl

/-- The singleton image of right whiskering an isomorphism in `GeneratorBicategory` conjugates
globular pasting by the chosen binary comparisons. -/
theorem singletonFunctor_mapIso_whiskerRightIso {a b c : O} {f f' : D.HorizontalGenerator a b}
    (e : f ≅ f') (g : @Quiver.Hom O H b c) :
    (D.singletonFunctor a c).mapIso
        (@Bicategory.whiskerRightIso R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ f f' e g) =
      (R.mulIso f g).symm ≪≫
        D.hCompIso ((D.singletonFunctor a b).mapIso e)
          (Iso.refl (⟨@Quiver.Hom.toPath O H b c g⟩ : D.HorizontalGlobular b c)) ≪≫
        R.mulIso f' g := by
  apply Iso.ext
  dsimp only [Functor.mapIso, Bicategory.whiskerRightIso, singletonFunctor, inducedFunctor_map]
  rw [generatorBicategory_whiskerRight (R := R) (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) e.hom g]
  change ((R.compFunctor a b c).map
    (Prod.mkHom e.hom (@CategoryStruct.id (D.HorizontalGenerator b c) _ g))).hom = _
  rw [compFunctor_map_hom]
  simp only [Iso.trans_hom, Iso.symm_hom, hCompIso_hom, hCompHom_def, Iso.refl_hom]
  rfl

private theorem horizontalBicategory_whisker_eq_hCompHom {a b c : D.HorizontalBicategory}
    {p p' : a ⟶ b} {q q' : b ⟶ c} (α : p ⟶ p') (β : q ⟶ q') :
    α ▷ q ≫ p' ◁ β =
      D.hCompHom (p := p.edge) (p' := p'.edge) (q := q.edge) (q' := q'.edge) α β := by
  apply HorizontalGlobular.hom_ext
  rw [D.hCompHom_cell]
  exact HorizontalBicategory.hComp_cell α β

/-- The singleton image of the induced left unitor compares the binary and nullary
comparisons with the path left unitor. -/
theorem singletonFunctor_mapIso_leftUnitor {a b : O} (f : @Quiver.Hom O H a b) :
    (D.singletonFunctor a b).mapIso
        (@CategoryTheory.Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f) =
      (R.mulIso (R.unit a) f).symm ≪≫
        D.hCompIso (R.unitIso a).symm
          (Iso.refl (⟨@Quiver.Hom.toPath O H a b f⟩ : D.HorizontalGlobular a b)) ≪≫
        eqToIso (HorizontalGlobular.ext
          (Category.id_comp (self := pathCategory O H) f.toPath)) := by
  apply Iso.ext
  dsimp only [Functor.mapIso, singletonFunctor, inducedFunctor_map]
  rw [BicategoryInductionData.leftUnitor_hom_hom (I := R.inductionData)]
  dsimp only [inductionData, CategoryStruct.id, Iso.symm_hom]
  rw [Bicategory.Strict.leftUnitor_eqToIso]
  have hw := horizontalBicategory_whisker_eq_hCompHom (a := ⟨a⟩) (b := ⟨a⟩) (c := ⟨b⟩)
    (p := ⟨(R.unit a).toPath⟩) (p' := ⟨edgeId (pathCategory O H) a⟩)
    (q := ⟨f.toPath⟩) (q' := ⟨f.toPath⟩)
    (R.unitIso a).inv (𝟙 (⟨f.toPath⟩ : D.HorizontalGlobular a b))
  rw [Bicategory.whiskerLeft_id, Category.comp_id] at hw
  rw [hw]
  simp only [Iso.trans_hom, Iso.symm_hom, hCompIso_hom, Iso.refl_hom, eqToIso.hom]
  -- `HorizontalBicategory.homCategory` is definitionally `D.instCategoryHorizontalGlobular`.
  rfl

/-- The singleton image of the induced right unitor compares the binary and nullary
comparisons with the path right unitor. -/
theorem singletonFunctor_mapIso_rightUnitor {a b : O} (f : @Quiver.Hom O H a b) :
    (D.singletonFunctor a b).mapIso
        (@CategoryTheory.Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f) =
      (R.mulIso f (R.unit b)).symm ≪≫
        D.hCompIso (Iso.refl (⟨@Quiver.Hom.toPath O H a b f⟩ : D.HorizontalGlobular a b))
          (R.unitIso b).symm ≪≫
        eqToIso (HorizontalGlobular.ext
          (Category.comp_id (self := pathCategory O H) f.toPath)) := by
  apply Iso.ext
  dsimp only [Functor.mapIso, singletonFunctor, inducedFunctor_map]
  rw [BicategoryInductionData.rightUnitor_hom_hom (I := R.inductionData)]
  dsimp only [inductionData, CategoryStruct.id, Iso.symm_hom]
  rw [Bicategory.Strict.rightUnitor_eqToIso]
  have hw := horizontalBicategory_whisker_eq_hCompHom (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨b⟩)
    (p := ⟨f.toPath⟩) (p' := ⟨f.toPath⟩)
    (q := ⟨(R.unit b).toPath⟩) (q' := ⟨edgeId (pathCategory O H) b⟩)
    (𝟙 (⟨f.toPath⟩ : D.HorizontalGlobular a b)) (R.unitIso b).inv
  rw [Bicategory.id_whiskerRight, Category.id_comp] at hw
  rw [hw]
  simp only [Iso.trans_hom, Iso.symm_hom, hCompIso_hom, Iso.refl_hom, eqToIso.hom]
  -- `HorizontalBicategory.homCategory` is definitionally `D.instCategoryHorizontalGlobular`.
  rfl

end HorizontalRepresentation

end TauCeti.StrictDoubleCategory
