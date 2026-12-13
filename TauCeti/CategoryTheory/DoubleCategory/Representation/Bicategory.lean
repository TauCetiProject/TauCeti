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
hom-categories. Its image of the induced associator identifies the two binary reductions (`repIso`
and `rightReductionIso`) of a length-three path, with the corresponding top and bottom
boundary-change formulas, while the left- and right-unit reductions of a singleton path are
identified with the inverse induced unitors. The same construction applied to the transpose gives
the vertical bicategory.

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

variable (R)

/-- Shared isomorphism-level normalization for the left- and right-unit reductions: cancels the
trivial path-identity transport and moves `Iso.symm` inside `(D.singletonFunctor a b).mapIso`. -/
private theorem unitor_reduction_of_mapIso {a b : O} {f g : @Quiver.Hom O H a b}
    {u : @Iso ((⟨a⟩ : R.GeneratorBicategory) ⟶ ⟨b⟩) inferInstance g f}
    {p : D.HorizontalGlobular a b}
    {e₁ : (⟨@Quiver.Hom.toPath O H a b f⟩ : D.HorizontalGlobular a b) ≅ p}
    {e₂ : p ≅ ⟨@Quiver.Hom.toPath O H a b g⟩}
    {hp : (⟨@Quiver.Hom.toPath O H a b f⟩ : D.HorizontalGlobular a b) =
      ⟨@Quiver.Hom.toPath O H a b f⟩}
    (h : (D.singletonFunctor a b).mapIso u = e₂.symm ≪≫ e₁.symm ≪≫ eqToIso hp) :
    e₁ ≪≫ e₂ = (D.singletonFunctor a b).mapIso u.symm := by
  have hsymm : (D.singletonFunctor a b).mapIso u.symm =
      ((D.singletonFunctor a b).mapIso u).symm :=
    (D.singletonFunctor a b).mapIso_symm u
  rw [hsymm, h, eqToIso_refl, Iso.trans_refl, Iso.trans_symm, Iso.symm_symm_eq, Iso.symm_symm_eq]

/-- Isomorphism-level normalization for the length-three associator reduction: cancels the trivial
path-associativity transport and reassociates the left- and right-associated binary reductions. -/
private theorem associator_reduction_of_mapIso {a d : O} {f₁ f₂ : @Quiver.Hom O H a d}
    {u : @Iso ((⟨a⟩ : R.GeneratorBicategory) ⟶ ⟨d⟩) inferInstance f₁ f₂}
    {W X Z : D.HorizontalGlobular a d}
    {e₁ : W ≅ X} {e₂ : X ≅ ⟨@Quiver.Hom.toPath O H a d f₁⟩}
    {e₃ : W ≅ Z} {e₄ : Z ≅ ⟨@Quiver.Hom.toPath O H a d f₂⟩}
    {hp : W = W}
    (h : (D.singletonFunctor a d).mapIso u = e₂.symm ≪≫ e₁.symm ≪≫ eqToIso hp ≪≫ e₃ ≪≫ e₄) :
    (e₁ ≪≫ e₂).symm ≪≫ (e₃ ≪≫ e₄) = (D.singletonFunctor a d).mapIso u := by
  rw [h, eqToIso_refl, Iso.refl_trans, Iso.trans_symm, Iso.trans_assoc]

/-- Reducing the left-identity path `[] ++ [f]` through the nullary and binary comparisons
equals the inverse of the induced left unitor on generators. -/
theorem hWhiskerRight_unitIso_trans_mulIso {a b : O} (f : @Quiver.Hom O H a b) :
    (D.hWhiskerRight (@Quiver.Hom.toPath O H a b f)).mapIso (R.unitIso a) ≪≫
        R.mulIso (R.unit a) f =
      (D.singletonFunctor a b).mapIso
        (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm := by
  have h := R.singletonFunctor_mapIso_leftUnitor f
  rw [D.hCompIso_refl_right, Functor.mapIso_symm] at h
  exact R.unitor_reduction_of_mapIso h

/-- Reducing the right-identity path `[f] ++ []` through the nullary and binary comparisons
equals the inverse of the induced right unitor on generators. -/
theorem hWhiskerLeft_unitIso_trans_mulIso {a b : O} (f : @Quiver.Hom O H a b) :
    (D.hWhiskerLeft (@Quiver.Hom.toPath O H a b f)).mapIso (R.unitIso b) ≪≫
        R.mulIso f (R.unit b) =
      (D.singletonFunctor a b).mapIso
        (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm := by
  have h := R.singletonFunctor_mapIso_rightUnitor f
  rw [D.hCompIso_refl_left, Functor.mapIso_symm] at h
  exact R.unitor_reduction_of_mapIso h

/-- Comparing the left-associated and right-associated binary reductions of `[f, g, h]`
recovers the induced associator of `R.GeneratorBicategory`. -/
theorem repIso_triple_symm_trans_rightReductionIso {a b c d : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d) :
    (R.repIso (((@Quiver.Hom.toPath O H a b f).cons g).cons h)).symm ≪≫
        R.rightReductionIso f g h =
      (D.singletonFunctor a d).mapIso
        (@Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h) := by
  rw [R.repIso_triple, R.rightReductionIso_def]
  have hassoc := R.singletonFunctor_mapIso_associator f g h
  rw [D.hCompIso_refl_right, D.hCompIso_refl_left, Functor.mapIso_symm] at hassoc
  exact R.associator_reduction_of_mapIso hassoc

/-- Changing a length-three top path via `repIso` and then the induced associator agrees with
changing it via `rightReductionIso`. -/
theorem changeTop_associator_changeTop_repIso_triple {a b c d e i : O}
    (f : @Quiver.Hom O H a b) (g : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d)
    {q : @Quiver.Path O H e i} {l : Edge V a e} {r : Edge V d i}
    (α : D.Cell (((@Quiver.Hom.toPath O H a b f).cons g).cons h) q l r) :
    D.changeTop ((D.singletonFunctor a d).mapIso
        (@Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h))
        (D.changeTop (R.repIso (((@Quiver.Hom.toPath O H a b f).cons g).cons h)) α) =
      D.changeTop (R.rightReductionIso f g h) α := by
  have htrans := D.changeTop_trans
    (R.repIso (((@Quiver.Hom.toPath O H a b f).cons g).cons h))
    ((R.repIso (((@Quiver.Hom.toPath O H a b f).cons g).cons h)).symm ≪≫
      R.rightReductionIso f g h) α
  rw [Iso.self_symm_id_assoc, R.repIso_triple_symm_trans_rightReductionIso f g h] at htrans
  exact htrans.symm

/-- Changing a length-three bottom path via `repIso` and then the induced associator agrees with
changing it via `rightReductionIso`. -/
theorem changeBottom_associator_changeBottom_repIso_triple {a b c d e i : O}
    {p : @Quiver.Path O H a b}
    (f : @Quiver.Hom O H c d) (g : @Quiver.Hom O H d e) (h : @Quiver.Hom O H e i)
    {l : Edge V a c} {r : Edge V b i}
    (α : D.Cell p (((@Quiver.Hom.toPath O H c d f).cons g).cons h) l r) :
    D.changeBottom ((D.singletonFunctor c i).mapIso
        (@Bicategory.associator R.GeneratorBicategory _ ⟨c⟩ ⟨d⟩ ⟨e⟩ ⟨i⟩ f g h))
        (D.changeBottom (R.repIso (((@Quiver.Hom.toPath O H c d f).cons g).cons h)) α) =
      D.changeBottom (R.rightReductionIso f g h) α := by
  have htrans := D.changeBottom_trans
    (R.repIso (((@Quiver.Hom.toPath O H c d f).cons g).cons h))
    ((R.repIso (((@Quiver.Hom.toPath O H c d f).cons g).cons h)).symm ≪≫
      R.rightReductionIso f g h) α
  rw [Iso.self_symm_id_assoc, R.repIso_triple_symm_trans_rightReductionIso f g h] at htrans
  exact htrans.symm

end HorizontalRepresentation

end TauCeti.StrictDoubleCategory
