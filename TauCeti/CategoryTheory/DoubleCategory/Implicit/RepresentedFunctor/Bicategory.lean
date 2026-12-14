/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Basic
import TauCeti.CategoryTheory.Iso.HEq
import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.GeneratorFunctor
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Bicategory
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Represented double functors on generator bicategories

A double functor preserving the chosen horizontal representation induces a strict
pseudofunctor on the bicategories of horizontal generators. Its action on globular
cells is the original square map, with the singleton boundaries identified. Preservation
of whiskering and coherence follows from preservation of the binary and nullary
comparison cells. Singleton inclusion pseudofunctors are natural with respect to the
induced generator and horizontal path strict pseudofunctors, including their nullary and
binary comparisons. Transposition gives the corresponding vertical construction.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3 and Remark 3.5.
-/

public section

universe s₁ s₂ s₃ u₁ u₂ u₃ h₁ h₂ h₃ v₁ v₂ v₃

namespace TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct
open scoped Bicategory

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

private def generatorPrelax : PrelaxFunctor R₁.GeneratorBicategory R₂.GeneratorBicategory where
  obj a := ⟨F.obj a.obj⟩
  map f := F.hGenerator f
  map₂ {a b _ _} α := (F.horizontalGeneratorFunctor a.obj b.obj).map α
  map₂_id f := (F.horizontalGeneratorFunctor _ _).map_id f
  map₂_comp α β := (F.horizontalGeneratorFunctor _ _).map_comp α β

include hF in
/-- The inverse nullary comparison is preserved after identifying its boundaries. -/
theorem map_unitIso_inv_heq (a : O₁) :
    F.map (R₁.unitIso a).inv.cell ≍ (R₂.unitIso (F.obj a)).inv.cell :=
  F.toStrictDoubleFunctor.map_horizontalIso_inv_heq (R₁.unitIso a) (R₂.unitIso (F.obj a))
    (F.hMap_id a) (by simp [hF.map_unit])
    ((heq_of_eq (hF.map_unitIso_hom a)).trans (Cell.cast_heq ..))

include hF in
/-- The inverse binary comparison is preserved after identifying its boundaries. -/
theorem map_mulIso_inv_heq {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b)
    (g : @Quiver.Hom O₁ H₁ b c) :
    F.map (R₁.mulIso f g).inv.cell ≍ (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv.cell :=
  F.toStrictDoubleFunctor.map_horizontalIso_inv_heq
    (R₁.mulIso f g) (R₂.mulIso (F.hGenerator f) (F.hGenerator g))
    (by simp) (by simp [hF.map_mul])
    ((heq_of_eq (hF.map_mulIso_hom f g)).trans (Cell.cast_heq ..))

private abbrev pathComposite :
    R₁.GeneratorBicategory ⥤ᵖ D₂.HorizontalBicategory :=
  R₁.singletonPseudofunctor.comp
    F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor

include hF in
private theorem generatorPrelax_map_unit (a : R₁.GeneratorBicategory) :
    (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map (𝟙 a) =
      𝟙 ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj a) :=
  hF.map_unit a.obj

include hF in
private theorem generatorPrelax_map_mul {a b c : R₁.GeneratorBicategory}
    (f : a ⟶ b) (g : b ⟶ c) :
    (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map (f ≫ g) =
      (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f ≫
        (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g :=
  hF.map_mul f g

private theorem pathComposite_map_eq {a b : R₁.GeneratorBicategory} (f : a ⟶ b) :
    (pathComposite (F := F) (R₁ := R₁)).map f =
      R₂.singletonPseudofunctor.map
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f) :=
  HorizontalGlobular.ext (F.hMap_toPath f)

include hF in
private theorem pathComposite_map_id_eq (a : R₁.GeneratorBicategory) :
    (pathComposite (F := F) (R₁ := R₁)).map (𝟙 a) =
      R₂.singletonPseudofunctor.map
        (𝟙 ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj a)) :=
  (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) (𝟙 a)).trans
    (congrArg R₂.singletonPseudofunctor.map (generatorPrelax_map_unit (hF := hF) a))

include hF in
private theorem pathComposite_map_comp_eq {a b c : R₁.GeneratorBicategory}
    (f : a ⟶ b) (g : b ⟶ c) :
    (pathComposite (F := F) (R₁ := R₁)).map (f ≫ g) =
      R₂.singletonPseudofunctor.map
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f ≫
          (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g) :=
  (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) (f ≫ g)).trans
    (congrArg R₂.singletonPseudofunctor.map (generatorPrelax_map_mul (hF := hF) f g))

private theorem pathComposite_map₂_heq {a b : R₁.GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (pathComposite (F := F) (R₁ := R₁)).map₂ α ≍
      R₂.singletonPseudofunctor.map₂
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map₂ α) :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f)
    (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) g)).2 (Cell.cast_heq ..).symm

include hF in
private theorem pathComposite_mapId_heq (a : R₁.GeneratorBicategory) :
    (pathComposite (F := F) (R₁ := R₁)).mapId a ≍
      R₂.singletonPseudofunctor.mapId
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj a) := by
  rw [Pseudofunctor.comp_mapId, StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso]
  have hp := pathComposite_map_id_eq (hF := hF) a
  refine (Iso.trans_eqToIso_heq _ _).trans (Iso.hext _ _ hp
    (F.toStrictDoubleFunctor.mapHorizontalBicategory.map_id ⟨a.obj⟩) ?_)
  exact (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff hp
      (F.toStrictDoubleFunctor.mapHorizontalBicategory.map_id ⟨a.obj⟩)).2
    (hF.map_unitIso_inv_heq a.obj)

include hF in
private theorem pathComposite_mapId_hom_heq (a : R₁.GeneratorBicategory) :
    ((pathComposite (F := F) (R₁ := R₁)).mapId a).hom ≍
      (R₂.singletonPseudofunctor.mapId
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj a)).hom :=
  Iso.hom_heq_of_heq (pathComposite_map_id_eq (hF := hF) a) rfl
    (pathComposite_mapId_heq (hF := hF) a)

include hF in
private theorem pathComposite_mapComp_heq {a b c : R₁.GeneratorBicategory}
    (f : a ⟶ b) (g : b ⟶ c) :
    (pathComposite (F := F) (R₁ := R₁)).mapComp f g ≍
      R₂.singletonPseudofunctor.mapComp
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f)
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g) := by
  rw [Pseudofunctor.comp_mapComp, StrictPseudofunctor.mapComp_eq_eqToIso]
  have hp := pathComposite_map_comp_eq (hF := hF) f g
  have hq : F.toStrictDoubleFunctor.mapHorizontalBicategory.map
      (R₁.singletonPseudofunctor.map f ≫ R₁.singletonPseudofunctor.map g) =
      R₂.singletonPseudofunctor.map ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f) ≫
        R₂.singletonPseudofunctor.map ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g) :=
    (F.toStrictDoubleFunctor.mapHorizontalBicategory.map_comp _ _).trans
      (congrArg₂ (· ≫ ·)
        (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f)
        (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) g))
  refine (Iso.trans_eqToIso_heq _ _).trans (Iso.hext _ _ hp hq ?_)
  exact (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff hp hq).2
    (hF.map_mulIso_inv_heq f g)

include hF in
private theorem pathComposite_mapComp_hom_heq {a b c : R₁.GeneratorBicategory}
    (f : a ⟶ b) (g : b ⟶ c) :
    ((pathComposite (F := F) (R₁ := R₁)).mapComp f g).hom ≍
      (R₂.singletonPseudofunctor.mapComp
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f)
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g)).hom :=
  Iso.hom_heq_of_heq (pathComposite_map_comp_eq (hF := hF) f g)
    (congrArg₂ (· ≫ ·)
      (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f)
      (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) g))
    (pathComposite_mapComp_heq (hF := hF) f g)

include hF in
private theorem pathComposite_mapComp_inv_heq {a b c : R₁.GeneratorBicategory}
    (f : a ⟶ b) (g : b ⟶ c) :
    ((pathComposite (F := F) (R₁ := R₁)).mapComp f g).inv ≍
      (R₂.singletonPseudofunctor.mapComp
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f)
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g)).inv :=
  Iso.inv_heq_of_hom_heq _ _ rfl
    (heq_of_eq (pathComposite_map_comp_eq (hF := hF) f g))
    (heq_of_eq (congrArg₂ (· ≫ ·)
      (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f)
      (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) g)))
    (pathComposite_mapComp_hom_heq (hF := hF) f g)

private theorem generatorPrelax_map₂_eq_of_heq {a b : R₁.GeneratorBicategory}
    {f g : a ⟶ b}
    {f' g' : (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj a ⟶
      (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj b}
    (hf : (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f = f')
    (hg : (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g = g')
    {α : f ⟶ g} {β : f' ⟶ g'}
    (h : (pathComposite (F := F) (R₁ := R₁)).map₂ α ≍ R₂.singletonPseudofunctor.map₂ β) :
    (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map₂ α =
      eqToHom hf ≫ β ≫ eqToHom hg.symm := by
  subst hf hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply InducedCategory.hom_ext
  exact eq_of_heq ((pathComposite_map₂_heq (F := F) (R₁ := R₁) (R₂ := R₂) α).symm.trans h)

include hF in
private theorem pathComposite_conj_mapComp_heq {a b c : R₁.GeneratorBicategory}
    {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η₁ : (pathComposite (F := F) (R₁ := R₁)).map f ≫
        (pathComposite (F := F) (R₁ := R₁)).map g ⟶
      (pathComposite (F := F) (R₁ := R₁)).map f' ≫
        (pathComposite (F := F) (R₁ := R₁)).map g')
    (η₂ : R₂.singletonPseudofunctor.map
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f) ≫
      R₂.singletonPseudofunctor.map
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g) ⟶
      R₂.singletonPseudofunctor.map
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f') ≫
      R₂.singletonPseudofunctor.map
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g'))
    (hη : η₁ ≍ η₂) :
    ((pathComposite (F := F) (R₁ := R₁)).mapComp f g).hom ≫ η₁ ≫
        ((pathComposite (F := F) (R₁ := R₁)).mapComp f' g').inv ≍
      (R₂.singletonPseudofunctor.mapComp
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f)
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g)).hom ≫ η₂ ≫
        (R₂.singletonPseudofunctor.mapComp
          ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f')
          ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g')).inv := by
  have hsrc := congrArg₂ (· ≫ ·)
    (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f)
    (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) g)
  have htgt := congrArg₂ (· ≫ ·)
    (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f')
    (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) g')
  refine heq_comp (pathComposite_map_comp_eq (hF := hF) f g) hsrc
    (pathComposite_map_comp_eq (hF := hF) f' g')
    (pathComposite_mapComp_hom_heq (hF := hF) f g) ?_
  exact heq_comp hsrc htgt (pathComposite_map_comp_eq (hF := hF) f' g') hη
    (pathComposite_mapComp_inv_heq (hF := hF) f' g')

include hF in
private theorem generatorPrelax_whiskerLeft {a b c : R₁.GeneratorBicategory}
    (f : a ⟶ b) {g g' : b ⟶ c} (α : g ⟶ g') :
    (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map₂ (f ◁ α) =
      eqToHom (generatorPrelax_map_mul (hF := hF) f g) ≫
        (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f ◁
        (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map₂ α ≫
        eqToHom (generatorPrelax_map_mul (hF := hF) f g').symm := by
  apply generatorPrelax_map₂_eq_of_heq (F := F) (R₁ := R₁) (R₂ := R₂)
    (generatorPrelax_map_mul (hF := hF) f g) (generatorPrelax_map_mul (hF := hF) f g')
  rw [Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_left]
  exact pathComposite_conj_mapComp_heq (hF := hF) _ _
    (Bicategory.whiskerLeft_heq rfl rfl rfl
      (heq_of_eq (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f))
      (heq_of_eq (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) g))
      (heq_of_eq (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) g'))
      (pathComposite_map₂_heq (F := F) (R₁ := R₁) (R₂ := R₂) α))

include hF in
private theorem generatorPrelax_whiskerRight {a b c : R₁.GeneratorBicategory}
    {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ c) :
    (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map₂ (α ▷ g) =
      eqToHom (generatorPrelax_map_mul (hF := hF) f g) ≫
        (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map₂ α ▷
        (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g ≫
        eqToHom (generatorPrelax_map_mul (hF := hF) f' g).symm := by
  apply generatorPrelax_map₂_eq_of_heq (F := F) (R₁ := R₁) (R₂ := R₂)
    (generatorPrelax_map_mul (hF := hF) f g) (generatorPrelax_map_mul (hF := hF) f' g)
  rw [Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_right]
  exact pathComposite_conj_mapComp_heq (hF := hF) _ _
    (Bicategory.whiskerRight_heq rfl rfl rfl
      (heq_of_eq (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f))
      (heq_of_eq (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f'))
      (heq_of_eq (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) g))
      (pathComposite_map₂_heq (F := F) (R₁ := R₁) (R₂ := R₂) α))

include hF in
private theorem generatorPrelax_leftUnitor {a b : R₁.GeneratorBicategory} (f : a ⟶ b) :
    (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map₂ (λ_ f).hom =
      eqToHom ((generatorPrelax_map_mul (hF := hF) (𝟙 a) f).trans
          (congrArg (· ≫ (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f)
            (generatorPrelax_map_unit (hF := hF) a))) ≫
        (λ_ ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f)).hom := by
  simpa only [eqToHom_refl, Category.comp_id] using
    generatorPrelax_map₂_eq_of_heq (F := F) (R₁ := R₁) (R₂ := R₂)
      ((generatorPrelax_map_mul (hF := hF) (𝟙 a) f).trans
        (congrArg (· ≫ (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f)
          (generatorPrelax_map_unit (hF := hF) a))) rfl (by
        rw [Pseudofunctor.map₂_left_unitor, Pseudofunctor.map₂_left_unitor]
        have hcomp : (pathComposite (F := F) (R₁ := R₁)).map (𝟙 a ≫ f) =
            R₂.singletonPseudofunctor.map
              (𝟙 ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj a) ≫
                (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f) := by
          rw [← generatorPrelax_map_unit (hF := hF) a]
          exact pathComposite_map_comp_eq (hF := hF) (𝟙 a) f
        have hid := pathComposite_map_id_eq (hF := hF) a
        have hmul_comp : ((pathComposite (F := F) (R₁ := R₁)).mapComp (𝟙 a) f).hom ≍
            (R₂.singletonPseudofunctor.mapComp
              (𝟙 ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj a))
              ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f)).hom := by
          rw [← generatorPrelax_map_unit (hF := hF) a]
          exact pathComposite_mapComp_hom_heq (hF := hF) (𝟙 a) f
        refine heq_comp hcomp
          (congrArg₂ (· ≫ ·) hid (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f))
          (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f) hmul_comp ?_
        refine heq_comp
          (congrArg₂ (· ≫ ·) hid (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f))
          (congrArg₂ (· ≫ ·) rfl (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f))
          (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f) ?_
          (Bicategory.leftUnitor_hom_heq rfl rfl
            (heq_of_eq (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f)))
        exact Bicategory.whiskerRight_heq rfl rfl rfl (heq_of_eq hid) HEq.rfl
          (heq_of_eq (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f))
          (pathComposite_mapId_hom_heq (hF := hF) a))

include hF in
private theorem generatorPrelax_rightUnitor {a b : R₁.GeneratorBicategory} (f : a ⟶ b) :
    (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map₂ (ρ_ f).hom =
      eqToHom ((generatorPrelax_map_mul (hF := hF) f (𝟙 b)).trans
          (congrArg ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f ≫ ·)
            (generatorPrelax_map_unit (hF := hF) b))) ≫
        (ρ_ ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f)).hom := by
  simpa only [eqToHom_refl, Category.comp_id] using
    generatorPrelax_map₂_eq_of_heq (F := F) (R₁ := R₁) (R₂ := R₂)
      ((generatorPrelax_map_mul (hF := hF) f (𝟙 b)).trans
        (congrArg ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f ≫ ·)
          (generatorPrelax_map_unit (hF := hF) b))) rfl (by
        rw [Pseudofunctor.map₂_right_unitor, Pseudofunctor.map₂_right_unitor]
        have hcomp : (pathComposite (F := F) (R₁ := R₁)).map (f ≫ 𝟙 b) =
            R₂.singletonPseudofunctor.map
              ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f ≫
                𝟙 ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj b)) := by
          rw [← generatorPrelax_map_unit (hF := hF) b]
          exact pathComposite_map_comp_eq (hF := hF) f (𝟙 b)
        have hid := pathComposite_map_id_eq (hF := hF) b
        have hmul_comp : ((pathComposite (F := F) (R₁ := R₁)).mapComp f (𝟙 b)).hom ≍
            (R₂.singletonPseudofunctor.mapComp
              ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f)
              (𝟙 ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj b))).hom := by
          rw [← generatorPrelax_map_unit (hF := hF) b]
          exact pathComposite_mapComp_hom_heq (hF := hF) f (𝟙 b)
        refine heq_comp hcomp
          (congrArg₂ (· ≫ ·) (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f) hid)
          (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f) hmul_comp ?_
        refine heq_comp
          (congrArg₂ (· ≫ ·) (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f) hid)
          (congrArg₂ (· ≫ ·) (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f) rfl)
          (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f) ?_
          (Bicategory.rightUnitor_hom_heq rfl rfl
            (heq_of_eq (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f)))
        exact Bicategory.whiskerLeft_heq rfl rfl rfl
          (heq_of_eq (pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f))
          (heq_of_eq hid) HEq.rfl (pathComposite_mapId_hom_heq (hF := hF) b))

include hF in
private theorem generatorPrelax_associator_heq {a b c d : R₁.GeneratorBicategory}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (pathComposite (F := F) (R₁ := R₁)).map₂ (α_ f g h).hom ≍
      R₂.singletonPseudofunctor.map₂
        (α_ ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f)
          ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g)
          ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map h)).hom := by
  rw [Pseudofunctor.map₂_associator, Pseudofunctor.map₂_associator]
  have hf := pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f
  have hg := pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) g
  have hh := pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) h
  have hfg := pathComposite_map_comp_eq (hF := hF) f g
  have hgh := pathComposite_map_comp_eq (hF := hF) g h
  have hlhs : (pathComposite (F := F) (R₁ := R₁)).map ((f ≫ g) ≫ h) =
      R₂.singletonPseudofunctor.map
        (((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f ≫
          (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g) ≫
          (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map h) :=
    (pathComposite_map_comp_eq (hF := hF) (f ≫ g) h).trans (congrArg R₂.singletonPseudofunctor.map
      (congrArg (· ≫ (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map h)
        (generatorPrelax_map_mul (hF := hF) f g)))
  have hrhs : (pathComposite (F := F) (R₁ := R₁)).map (f ≫ (g ≫ h)) =
      R₂.singletonPseudofunctor.map
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f ≫
          ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g ≫
            (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map h)) :=
    (pathComposite_map_comp_eq (hF := hF) f (g ≫ h)).trans (congrArg R₂.singletonPseudofunctor.map
      (congrArg ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f ≫ ·)
        (generatorPrelax_map_mul (hF := hF) g h)))
  refine heq_comp hlhs (congrArg₂ (· ≫ ·) hfg hh) hrhs ?_ ?_
  · rw [← generatorPrelax_map_mul (hF := hF) f g]
    exact pathComposite_mapComp_hom_heq (hF := hF) (f ≫ g) h
  refine heq_comp (congrArg₂ (· ≫ ·) hfg hh)
    (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) hf hg) hh) hrhs ?_ ?_
  · exact Bicategory.whiskerRight_heq rfl rfl rfl (heq_of_eq hfg)
      (heq_of_eq (congrArg₂ (· ≫ ·) hf hg)) (heq_of_eq hh)
      (pathComposite_mapComp_hom_heq (hF := hF) f g)
  refine heq_comp (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) hf hg) hh)
    (congrArg₂ (· ≫ ·) hf (congrArg₂ (· ≫ ·) hg hh)) hrhs
    (Bicategory.associator_hom_heq rfl rfl rfl rfl (heq_of_eq hf) (heq_of_eq hg) (heq_of_eq hh)) ?_
  refine heq_comp (congrArg₂ (· ≫ ·) hf (congrArg₂ (· ≫ ·) hg hh))
    (congrArg₂ (· ≫ ·) hf hgh) hrhs ?_ ?_
  · exact Bicategory.whiskerLeft_heq rfl rfl rfl (heq_of_eq hf)
      (heq_of_eq (congrArg₂ (· ≫ ·) hg hh)) (heq_of_eq hgh)
      (pathComposite_mapComp_inv_heq (hF := hF) g h)
  · rw [← generatorPrelax_map_mul (hF := hF) g h]
    exact pathComposite_mapComp_inv_heq (hF := hF) f (g ≫ h)

include hF in
private theorem generatorPrelax_associator {a b c d : R₁.GeneratorBicategory}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map₂ (α_ f g h).hom =
      eqToHom ((generatorPrelax_map_mul (hF := hF) (f ≫ g) h).trans
          (congrArg (· ≫ (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map h)
            (generatorPrelax_map_mul (hF := hF) f g))) ≫
        (α_ ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f)
          ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g)
          ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map h)).hom ≫
        eqToHom ((generatorPrelax_map_mul (hF := hF) f (g ≫ h)).trans
          (congrArg ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f ≫ ·)
            (generatorPrelax_map_mul (hF := hF) g h))).symm :=
  generatorPrelax_map₂_eq_of_heq (F := F) (R₁ := R₁) (R₂ := R₂)
    ((generatorPrelax_map_mul (hF := hF) (f ≫ g) h).trans
      (congrArg (· ≫ (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map h)
        (generatorPrelax_map_mul (hF := hF) f g)))
    ((generatorPrelax_map_mul (hF := hF) f (g ≫ h)).trans
      (congrArg ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f ≫ ·)
        (generatorPrelax_map_mul (hF := hF) g h)))
    (generatorPrelax_associator_heq (hF := hF) f g h)

include hF in
/-- A representation-preserving double functor preserves the right-associated reduction,
with the mapped boundaries identified by heterogeneous equality. -/
theorem map_rightReduction_heq {a b c d : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) (h : @Quiver.Hom O₁ H₁ c d) :
    F.map ((D₁.hWhiskerLeft (@Quiver.Hom.toPath O₁ H₁ _ _ f)).map (R₁.mulIso g h).hom ≫
      (R₁.mulIso f (R₁.mul g h)).hom).cell ≍
      ((D₂.hWhiskerLeft (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f))).map
        (R₂.mulIso (F.hGenerator g) (F.hGenerator h)).hom ≫
          (R₂.mulIso (F.hGenerator f) (R₂.mul (F.hGenerator g) (F.hGenerator h))).hom).cell := by
  have hw := F.toStrictDoubleFunctor.map_hWhiskerLeft_cell_heq
    (@Quiver.Hom.toPath O₁ H₁ _ _ f) (R₁.mulIso g h).hom
    (R₂.mulIso (F.hGenerator g) (F.hGenerator h)).hom
    (F.hMap_toPath f) (by simp) (by simp [hF.map_mul])
    ((heq_of_eq (hF.map_mulIso_hom g h)).trans (Cell.cast_heq ..))
  exact F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq _ _ _ _
    (by simp [Quiver.Hom.toPath]) (by simp [hF.map_mul]) (by simp [hF.map_mul]) hw
    (((heq_of_eq (hF.map_mulIso_hom f (R₁.mul g h))).trans (Cell.cast_heq ..)).trans
      (congr_arg_heq (fun k ↦ (R₂.mulIso (F.hGenerator f) k).hom.cell) (hF.map_mul g h)))

include hF in
/-- Preservation of the right-associated triple reduction `rightReductionIso` as an isomorphism in
the horizontal globular category, flanked by endpoint transports. -/
theorem map_rightReductionIso {a b c d : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) (h : @Quiver.Hom O₁ H₁ c d) :
    (F.toStrictDoubleFunctor.horizontalGlobularFunctor a d).mapIso
        (R₁.rightReductionIso f g h) =
      eqToIso (congrArg HorizontalGlobular.mk (by simp [Quiver.Hom.toPath])) ≪≫
        R₂.rightReductionIso (F.hGenerator f) (F.hGenerator g) (F.hGenerator h) ≪≫
        eqToIso (congrArg HorizontalGlobular.mk
          ((F.hMap_toPath (R₁.mul f (R₁.mul g h))).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
              ((hF.map_mul f (R₁.mul g h)).trans
                (congrArg (R₂.mul (F.hGenerator f)) (hF.map_mul g h))))).symm) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  dsimp only [Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom]
  rw [StrictDoubleFunctor.horizontalGlobularFunctor_map_cell,
    HorizontalGlobular.eqToHom_comp_eqToHom_cell,
    HorizontalRepresentation.rightReductionIso_hom,
    HorizontalRepresentation.rightReductionIso_hom]
  exact eq_of_heq ((Cell.cast_heq ..).trans
    ((hF.map_rightReduction_heq f g h).trans (Cell.cast_heq ..).symm))

include hF in
/-- An implicit double functor preserving a horizontal representation preserves the inverse
right-associated triple reduction cell up to heterogeneous equality. -/
theorem map_rightReductionIso_inv_heq {a b c d : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) (h : @Quiver.Hom O₁ H₁ c d) :
    F.map (R₁.rightReductionIso f g h).inv.cell ≍
      (R₂.rightReductionIso (F.hGenerator f) (F.hGenerator g) (F.hGenerator h)).inv.cell := by
  have hinv := congrArg (fun e ↦ e.inv.cell) (hF.map_rightReductionIso f g h)
  simp only [Functor.mapIso_inv, Iso.trans_inv, eqToIso.inv, Category.assoc,
    HorizontalGlobular.eqToHom_comp_eqToHom_cell,
    StrictDoubleFunctor.horizontalGlobularFunctor_map_cell] at hinv
  exact (Cell.cast_heq ..).symm.trans ((heq_of_eq hinv).trans (Cell.cast_heq ..))

/-- A horizontal representation-preserving double functor induces a strict pseudofunctor
on generators. Preservation of the chosen comparisons implies preservation of both
whiskerings, unitors and associators. The object and arrow maps compute in mapped-cell types. -/
@[expose]
def generatorPseudofunctor : StrictPseudofunctor R₁.GeneratorBicategory R₂.GeneratorBicategory :=
  StrictPseudofunctor.mk' {
    obj a := ⟨F.obj a.obj⟩
    map f := F.hGenerator f
    map₂ {a b} {_ _} α := (F.horizontalGeneratorFunctor a.obj b.obj).map α
    map₂_id f := (F.horizontalGeneratorFunctor _ _).map_id f
    map₂_comp α β := (F.horizontalGeneratorFunctor _ _).map_comp α β
    map_id a := hF.map_unit a.obj
    map_comp f g := hF.map_mul f g
    map₂_whisker_left {_ _ _} f {_ _} α := by exact generatorPrelax_whiskerLeft (hF := hF) f α
    map₂_whisker_right {_ _ _} {_ _} α g := by exact generatorPrelax_whiskerRight (hF := hF) α g
    map₂_left_unitor {a b} f := by exact generatorPrelax_leftUnitor (hF := hF) (a := a) (b := b) f
    map₂_right_unitor {a b} f := by
      exact generatorPrelax_rightUnitor (hF := hF) (a := a) (b := b) f
    map₂_associator {a b c d} f g h := by
      exact generatorPrelax_associator (hF := hF) (a := a) (b := b) (c := c) (d := d) f g h }

@[simp]
theorem generatorPseudofunctor_obj (a : R₁.GeneratorBicategory) :
    (hF.generatorPseudofunctor.obj a).obj = F.obj a.obj := (rfl)

@[simp]
theorem generatorPseudofunctor_map {a b : R₁.GeneratorBicategory} (f : a ⟶ b) :
    hF.generatorPseudofunctor.map f = F.hGenerator f := (rfl)

private theorem map_cell_heq_of_generatorPseudofunctor_map₂_heq {a b : R₁.GeneratorBicategory}
    {f g : a ⟶ b}
    {f' g' : hF.generatorPseudofunctor.obj a ⟶ hF.generatorPseudofunctor.obj b}
    {α : f ⟶ g} {β : f' ⟶ g'}
    (hf : hF.generatorPseudofunctor.map f = f') (hg : hF.generatorPseudofunctor.map g = g')
    (h : hF.generatorPseudofunctor.map₂ α ≍ β) :
    F.map α.hom.cell ≍ β.hom.cell := by
  subst hf hg
  obtain rfl := eq_of_heq h
  exact (Cell.cast_heq ..).symm

include hF in
/-- A representation-preserving double functor preserves the generator left unitor square,
with the mapped boundaries identified by heterogeneous equality. -/
theorem map_generator_leftUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    F.map (@CategoryTheory.Bicategory.leftUnitor R₁.GeneratorBicategory
      (inferInstance) ⟨a⟩ ⟨b⟩ f).hom.hom.cell ≍
      (@CategoryTheory.Bicategory.leftUnitor R₂.GeneratorBicategory
        (inferInstance) ⟨F.obj a⟩ ⟨F.obj b⟩ (F.hGenerator f)).hom.hom.cell :=
  map_cell_heq_of_generatorPseudofunctor_map₂_heq (hF := hF)
    ((hF.generatorPseudofunctor.map_comp (𝟙 (⟨a⟩ : R₁.GeneratorBicategory)) f).trans
      (congrArg (· ≫ F.hGenerator f) (hF.generatorPseudofunctor.map_id ⟨a⟩)))
    rfl
    (hF.generatorPseudofunctor.map₂_leftUnitor_hom_heq (a := ⟨a⟩) (b := ⟨b⟩) f)

include hF in
/-- A representation-preserving double functor preserves the generator right unitor square,
with the mapped boundaries identified by heterogeneous equality. -/
theorem map_generator_rightUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    F.map (@CategoryTheory.Bicategory.rightUnitor R₁.GeneratorBicategory
      (inferInstance) ⟨a⟩ ⟨b⟩ f).hom.hom.cell ≍
      (@CategoryTheory.Bicategory.rightUnitor R₂.GeneratorBicategory
        (inferInstance) ⟨F.obj a⟩ ⟨F.obj b⟩ (F.hGenerator f)).hom.hom.cell :=
  map_cell_heq_of_generatorPseudofunctor_map₂_heq (hF := hF)
    ((hF.generatorPseudofunctor.map_comp f (𝟙 (⟨b⟩ : R₁.GeneratorBicategory))).trans
      (congrArg (F.hGenerator f ≫ ·) (hF.generatorPseudofunctor.map_id ⟨b⟩)))
    rfl
    (hF.generatorPseudofunctor.map₂_rightUnitor_hom_heq (a := ⟨a⟩) (b := ⟨b⟩) f)

include hF in
/-- A representation-preserving double functor preserves the generator associator square,
with the mapped boundaries identified by heterogeneous equality. -/
theorem map_generator_associator_heq {a b c d : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) (h : @Quiver.Hom O₁ H₁ c d) :
    F.map (@CategoryTheory.Bicategory.associator R₁.GeneratorBicategory
      (inferInstance) ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom.hom.cell ≍
      (@CategoryTheory.Bicategory.associator R₂.GeneratorBicategory
        (inferInstance) ⟨F.obj a⟩ ⟨F.obj b⟩ ⟨F.obj c⟩ ⟨F.obj d⟩
        (F.hGenerator f) (F.hGenerator g) (F.hGenerator h)).hom.hom.cell :=
  map_cell_heq_of_generatorPseudofunctor_map₂_heq (hF := hF)
    ((hF.generatorPseudofunctor.map_comp
        (f ≫ g : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨c⟩) h).trans
      (congrArg (· ≫ F.hGenerator h) (hF.generatorPseudofunctor.map_comp f g)))
    ((hF.generatorPseudofunctor.map_comp f
        (g ≫ h : (⟨b⟩ : R₁.GeneratorBicategory) ⟶ ⟨d⟩)).trans
      (congrArg (F.hGenerator f ≫ ·) (hF.generatorPseudofunctor.map_comp g h)))
    (hF.generatorPseudofunctor.map₂_associator_hom_heq
      (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (d := ⟨d⟩) f g h)

/-- The induced cell map is the existing functor on singleton globular hom-categories. -/
@[simp]
theorem generatorPseudofunctor_map₂ {a b : R₁.GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    hF.generatorPseudofunctor.map₂ α = (F.horizontalGeneratorFunctor a.obj b.obj).map α := (rfl)

/-- The underlying square is mapped by the original double functor, with its singleton
and empty boundaries identified. -/
theorem generatorPseudofunctor_map₂_cell {a b : R₁.GeneratorBicategory}
    {f g : a ⟶ b} (α : f ⟶ g) :
    (hF.generatorPseudofunctor.map₂ α).hom.cell =
      (F.map α.hom.cell).cast (F.hMap_toPath f) (F.hMap_toPath g)
        (F.vMap_id a.obj) (F.vMap_id b.obj) := (rfl)

/-- Its hom-functor is precisely the pre-existing generator hom-functor. -/
@[simp]
theorem generatorPseudofunctor_mapFunctor (a b : R₁.GeneratorBicategory) :
    hF.generatorPseudofunctor.mapFunctor a b = F.horizontalGeneratorFunctor a.obj b.obj := (rfl)

/-- The identity double functor induces the identity strict pseudofunctor, including its
specified coherence comparisons. -/
@[simp]
theorem id_generatorPseudofunctor (R : D₁.HorizontalRepresentation) :
    (PreservesHorizontalRepresentation.id R).generatorPseudofunctor =
      StrictPseudofunctor.id R.GeneratorBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α; rfl

/-- The generator construction respects composition as an equality of strict pseudofunctors. -/
theorem comp_generatorPseudofunctor
    {O₃ : Type u₃} {H₃ : Quiver.{h₃} O₃} {V₃ : Quiver.{v₃} O₃}
    {D₃ : ImplicitDoubleCategory.{s₃} O₃ H₃ V₃} {G : ImplicitDoubleFunctor D₂ D₃}
    {R₃ : D₃.HorizontalRepresentation} (hG : G.PreservesHorizontalRepresentation R₂ R₃) :
    (hF.comp hG).generatorPseudofunctor =
      hF.generatorPseudofunctor.comp hG.generatorPseudofunctor := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    exact congr_arg_heq (fun K ↦ K.map α) (F.comp_horizontalGeneratorFunctor G a.obj b.obj)

/-- Mapping a singleton generator commutes with a representation-preserving double functor. -/
theorem map_singletonPseudofunctor_map {a b : R₁.GeneratorBicategory} (f : a ⟶ b) :
    F.toStrictDoubleFunctor.mapHorizontalBicategory.map (R₁.singletonPseudofunctor.map f) =
      R₂.singletonPseudofunctor.map (hF.generatorPseudofunctor.map f) :=
  pathComposite_map_eq (F := F) (R₁ := R₁) (R₂ := R₂) f

/-- Singleton inclusion commutes with a representation-preserving double functor,
including the nullary and binary comparison isomorphisms. -/
theorem singletonPseudofunctor_naturality :
    R₁.singletonPseudofunctor.comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor =
      hF.generatorPseudofunctor.toPseudofunctor.comp R₂.singletonPseudofunctor := by
  refine Pseudofunctor.hext ?_ ?_ ?_
  · rw [Pseudofunctor.comp_toPrelaxFunctor, Pseudofunctor.comp_toPrelaxFunctor]
    exact PrelaxFunctor.hext (fun _ ↦ rfl)
      (fun f ↦ heq_of_eq (hF.map_singletonPseudofunctor_map f))
      (fun α ↦ pathComposite_map₂_heq (F := F) (R₁ := R₁) (R₂ := R₂) α)
  · intro a
    rw [Pseudofunctor.comp_mapId (F := hF.generatorPseudofunctor.toPseudofunctor),
      StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, PrelaxFunctor.map₂Iso_eqToIso]
    refine (pathComposite_mapId_heq (hF := hF) a).trans (HEq.symm ?_)
    refine Iso.hext _ _
      (congrArg R₂.singletonPseudofunctor.map (hF.generatorPseudofunctor.map_id a)) rfl ?_
    exact eqToHom_comp_heq _
      (congrArg R₂.singletonPseudofunctor.map (hF.generatorPseudofunctor.map_id a))
  · intro a b c f g
    rw [Pseudofunctor.comp_mapComp (F := hF.generatorPseudofunctor.toPseudofunctor),
      StrictPseudofunctor.mapComp_eq_eqToIso, PrelaxFunctor.map₂Iso_eqToIso]
    refine (pathComposite_mapComp_heq (hF := hF) f g).trans (HEq.symm ?_)
    refine Iso.hext _ _
      (congrArg R₂.singletonPseudofunctor.map (hF.generatorPseudofunctor.map_comp f g)) rfl ?_
    exact eqToHom_comp_heq _
      (congrArg R₂.singletonPseudofunctor.map (hF.generatorPseudofunctor.map_comp f g))

end TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation

namespace TauCeti.RepresentedImplicitDoubleFunctor

open CategoryTheory StrictDoubleCategory
open scoped Bicategory

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {O₃ : Type u₃} {H₃ : Quiver.{h₃} O₃} {V₃ : Quiver.{v₃} O₃}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {D₃ : ImplicitDoubleCategory.{s₃} O₃ H₃ V₃}
  {R₁ : D₁.Representation} {R₂ : D₂.Representation} {R₃ : D₃.Representation}

/-- The strict pseudofunctor induced on horizontal generators and globular cells. -/
abbrev horizontalGeneratorPseudofunctor (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    StrictPseudofunctor R₁.horizontal.GeneratorBicategory R₂.horizontal.GeneratorBicategory :=
  F.horizontal.generatorPseudofunctor

/-- The strict pseudofunctor induced on vertical generators, with globular cells read
from left to right. -/
abbrev verticalGeneratorPseudofunctor (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    StrictPseudofunctor R₁.vertical.GeneratorBicategory R₂.vertical.GeneratorBicategory :=
  F.vertical.generatorPseudofunctor

@[simp]
theorem id_horizontalGeneratorPseudofunctor :
    (id R₁).horizontalGeneratorPseudofunctor =
      StrictPseudofunctor.id R₁.horizontal.GeneratorBicategory :=
  ImplicitDoubleFunctor.PreservesHorizontalRepresentation.id_generatorPseudofunctor _

@[simp]
theorem id_verticalGeneratorPseudofunctor :
    (id R₁).verticalGeneratorPseudofunctor =
      StrictPseudofunctor.id R₁.vertical.GeneratorBicategory :=
  ImplicitDoubleFunctor.PreservesHorizontalRepresentation.id_generatorPseudofunctor _

@[simp]
theorem comp_horizontalGeneratorPseudofunctor (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    (G : RepresentedImplicitDoubleFunctor R₂ R₃) :
    (F.comp G).horizontalGeneratorPseudofunctor =
      F.horizontalGeneratorPseudofunctor.comp G.horizontalGeneratorPseudofunctor :=
  F.horizontal.comp_generatorPseudofunctor G.horizontal

@[simp]
theorem comp_verticalGeneratorPseudofunctor (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    (G : RepresentedImplicitDoubleFunctor R₂ R₃) :
    (F.comp G).verticalGeneratorPseudofunctor =
      F.verticalGeneratorPseudofunctor.comp G.verticalGeneratorPseudofunctor := by
  have h := F.vertical.comp_generatorPseudofunctor G.vertical
  -- Transposition commutes with composition; representation preservation is a proposition.
  convert h using 1
  rfl

end TauCeti.RepresentedImplicitDoubleFunctor

namespace TauCeti.RepresentedImplicitDoubleIso

open CategoryTheory StrictDoubleCategory RepresentedImplicitDoubleFunctor

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {R₁ : D₁.Representation} {R₂ : D₂.Representation}

/-- A represented double isomorphism induces strictly inverse horizontal pseudofunctors. -/
@[simp]
theorem horizontalGeneratorPseudofunctor_hom_inv_id (e : RepresentedImplicitDoubleIso R₁ R₂) :
    e.hom.horizontalGeneratorPseudofunctor.comp e.inv.horizontalGeneratorPseudofunctor =
      StrictPseudofunctor.id R₁.horizontal.GeneratorBicategory := by
  rw [← comp_horizontalGeneratorPseudofunctor, e.hom_inv_id, id_horizontalGeneratorPseudofunctor]

/-- The other horizontal inverse law, including the full strict pseudofunctor data. -/
@[simp]
theorem horizontalGeneratorPseudofunctor_inv_hom_id (e : RepresentedImplicitDoubleIso R₁ R₂) :
    e.inv.horizontalGeneratorPseudofunctor.comp e.hom.horizontalGeneratorPseudofunctor =
      StrictPseudofunctor.id R₂.horizontal.GeneratorBicategory := by
  rw [← comp_horizontalGeneratorPseudofunctor, e.inv_hom_id, id_horizontalGeneratorPseudofunctor]

/-- A represented double isomorphism induces strictly inverse vertical pseudofunctors. -/
@[simp]
theorem verticalGeneratorPseudofunctor_hom_inv_id (e : RepresentedImplicitDoubleIso R₁ R₂) :
    e.hom.verticalGeneratorPseudofunctor.comp e.inv.verticalGeneratorPseudofunctor =
      StrictPseudofunctor.id R₁.vertical.GeneratorBicategory := by
  rw [← comp_verticalGeneratorPseudofunctor, e.hom_inv_id, id_verticalGeneratorPseudofunctor]

/-- The other vertical inverse law, retaining the left-to-right globular convention. -/
@[simp]
theorem verticalGeneratorPseudofunctor_inv_hom_id (e : RepresentedImplicitDoubleIso R₁ R₂) :
    e.inv.verticalGeneratorPseudofunctor.comp e.hom.verticalGeneratorPseudofunctor =
      StrictPseudofunctor.id R₂.vertical.GeneratorBicategory := by
  rw [← comp_verticalGeneratorPseudofunctor, e.inv_hom_id, id_verticalGeneratorPseudofunctor]

end TauCeti.RepresentedImplicitDoubleIso

namespace TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct
open scoped Bicategory

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

include hF in
/-- The induced path functor preserves the singleton representative of a path. -/
theorem map_rep_toPath_eq {a b : D₁.HorizontalBicategory} (p : a ⟶ b) :
    (F.toStrictDoubleFunctor.mapHorizontalBicategory.map
        (⟨@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.rep p.edge)⟩ : D₁.HorizontalGlobular a.obj b.obj) :
          F.toStrictDoubleFunctor.mapHorizontalBicategory.obj a ⟶
            F.toStrictDoubleFunctor.mapHorizontalBicategory.obj b) =
      (⟨@Quiver.Hom.toPath O₂ H₂ _ _ (R₂.rep (F.hMap p.edge))⟩ :
        D₂.HorizontalGlobular (F.obj a.obj) (F.obj b.obj)) := by
  apply HorizontalGlobular.ext
  rw [StrictDoubleFunctor.mapHorizontalBicategory_map_edge]
  exact (F.hMap_toPath (R₁.rep p.edge)).trans
    (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p.edge))

include hF in
/-- The induced path functor preserves the recursive comparison isomorphism heterogeneously. -/
theorem map₂Iso_repIso_heq {a b : D₁.HorizontalBicategory} (p : a ⟶ b) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map₂Iso
          (R₁.repIso p.edge))
      (R₂.repIso (F.hMap p.edge)) := by
  have hmap :
      F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map₂Iso (R₁.repIso p.edge) =
        (F.toStrictDoubleFunctor.horizontalGlobularFunctor a.obj b.obj).mapIso
          (R₁.repIso p.edge) := rfl
  rw [hmap, hF.map_repIso p.edge]
  exact Iso.trans_eqToIso_heq _ (R₂.repIso (F.hMap p.edge))

include hF in
/-- The induced path functor preserves the inverse recursive comparison isomorphism. -/
theorem map₂Iso_repIso_symm_heq {a b : D₁.HorizontalBicategory} (p : a ⟶ b) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map₂Iso
          (R₁.repIso p.edge).symm)
      (R₂.repIso (F.hMap p.edge)).symm := by
  refine Iso.hext _ _ (hF.map_rep_toPath_eq p) rfl ?_
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.symm_hom]
  rw [StrictDoubleFunctor.mapHorizontalBicategory_map₂, hF.map_repIso_inv]
  exact eqToHom_comp_heq _ _

end TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation
