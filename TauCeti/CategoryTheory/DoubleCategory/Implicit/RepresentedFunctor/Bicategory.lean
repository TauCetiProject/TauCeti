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
comparison cells. Transposition gives the corresponding vertical construction.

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

private abbrev generatorPrelax : PrelaxFunctor R₁.GeneratorBicategory R₂.GeneratorBicategory where
  obj a := ⟨F.obj a.obj⟩
  map f := F.hGenerator f
  map₂ {a b _ _} α := (F.horizontalGeneratorFunctor a.obj b.obj).map α
  map₂_id f := (F.horizontalGeneratorFunctor _ _).map_id f
  map₂_comp α β := (F.horizontalGeneratorFunctor _ _).map_comp α β

private theorem map_iso_inv_cell_heq {a b : O₁}
    {p₁ q₁ : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩}
    {p₂ q₂ : (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩}
    (e₁ : p₁ ≅ q₁) (e₂ : p₂ ≅ q₂)
    (hp : F.toStrictDoubleFunctor.mapHorizontalBicategory.map p₁ = p₂)
    (hq : F.toStrictDoubleFunctor.mapHorizontalBicategory.map q₁ = q₂)
    (h : F.map e₁.hom.cell ≍ e₂.hom.cell) :
    F.map e₁.inv.cell ≍ e₂.inv.cell := by
  subst hp hq
  have hhom : F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ e₁.hom = e₂.hom :=
    eq_of_heq ((F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff rfl rfl).2 h)
  have hinv : F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ e₁.inv = e₂.inv :=
    congrArg Iso.inv (Iso.ext hhom :
      F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map₂Iso e₁ = e₂)
  exact (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff rfl rfl).1 (heq_of_eq hinv)

include hF in
/-- The inverse nullary comparison is preserved after identifying its boundaries. -/
theorem map_unitIso_inv_heq (a : O₁) :
    F.map (R₁.unitIso a).inv.cell ≍ (R₂.unitIso (F.obj a)).inv.cell :=
  map_iso_inv_cell_heq (R₁.unitIso a) (R₂.unitIso (F.obj a))
    (HorizontalGlobular.ext (F.hMap_id a))
    (HorizontalGlobular.ext ((F.hMap_toPath _).trans (congrArg _ (hF.map_unit a))))
    ((heq_of_eq (hF.map_unitIso_hom a)).trans (Cell.cast_heq ..))

include hF in
/-- The inverse binary comparison is preserved after identifying its boundaries. -/
theorem map_mulIso_inv_heq {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b)
    (g : @Quiver.Hom O₁ H₁ b c) :
    F.map (R₁.mulIso f g).inv.cell ≍ (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv.cell :=
  map_iso_inv_cell_heq (R₁.mulIso f g) (R₂.mulIso (F.hGenerator f) (F.hGenerator g))
    (HorizontalGlobular.ext ((F.toStrictDoubleFunctor.mapHorizontalBicategory_map_edge _).trans
      ((F.hMap_comp _ _).trans (congrArg₂ (edgeComp (pathCategory O₂ H₂))
        (F.hMap_toPath f) (F.hMap_toPath g)))))
    (HorizontalGlobular.ext ((F.hMap_toPath _).trans (congrArg _ (hF.map_mul f g))))
    ((heq_of_eq (hF.map_mulIso_hom f g)).trans (Cell.cast_heq ..))

private theorem map_singleton_eq {a b : R₁.GeneratorBicategory} (f : a ⟶ b) :
    (R₁.singletonPseudofunctor.comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor).map f =
      R₂.singletonPseudofunctor.map
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f) :=
  HorizontalGlobular.ext (F.hMap_toPath f)

private theorem map_singleton_eq_of_eq {a b : R₁.GeneratorBicategory} {f : a ⟶ b}
    {f' : (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj a ⟶
      (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj b}
    (hf : (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f = f') :
    (R₁.singletonPseudofunctor.comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor).map f =
      R₂.singletonPseudofunctor.map f' :=
  (map_singleton_eq f).trans (congrArg R₂.singletonPseudofunctor.map hf)

private theorem map₂_singleton_heq {a b : R₁.GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (R₁.singletonPseudofunctor.comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor).map₂ α ≍
      R₂.singletonPseudofunctor.map₂
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map₂ α) := by
  rw [Pseudofunctor.comp_map₂]
  exact (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (map_singleton_eq f) (map_singleton_eq g)).2 (Cell.cast_heq ..).symm

include hF in
private theorem mapId_hom_heq (a : R₁.GeneratorBicategory) :
    ((R₁.singletonPseudofunctor.comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor).mapId a).hom ≍
      (R₂.singletonPseudofunctor.mapId
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj a)).hom := by
  rw [Pseudofunctor.comp_mapId_hom, StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, eqToIso.hom]
  refine (comp_eqToHom_heq _ _).trans ?_
  exact (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (map_singleton_eq_of_eq (hF.map_unit a.obj))
    (F.toStrictDoubleFunctor.mapHorizontalBicategory.map_id _)).2
    (hF.map_unitIso_inv_heq a.obj)

include hF in
private theorem mapComp_hom_heq {a b c : R₁.GeneratorBicategory} (f : a ⟶ b) (g : b ⟶ c) :
    ((R₁.singletonPseudofunctor.comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor).mapComp f g).hom ≍
      (R₂.singletonPseudofunctor.mapComp
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f)
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g)).hom := by
  rw [Pseudofunctor.comp_mapComp_hom, StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom]
  refine (comp_eqToHom_heq _ _).trans ?_
  exact (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (map_singleton_eq_of_eq (hF.map_mul f g))
    ((F.toStrictDoubleFunctor.mapHorizontalBicategory.map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (map_singleton_eq f) (map_singleton_eq g)))).2
    (hF.map_mulIso_inv_heq f g)

include hF in
private theorem mapComp_inv_heq {a b c : R₁.GeneratorBicategory} (f : a ⟶ b) (g : b ⟶ c) :
    ((R₁.singletonPseudofunctor.comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor).mapComp f g).inv ≍
      (R₂.singletonPseudofunctor.mapComp
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f)
        ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g)).inv := by
  rw [Pseudofunctor.comp_mapComp_inv, StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.inv]
  refine (eqToHom_comp_heq _ _).trans ?_
  exact (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    ((F.toStrictDoubleFunctor.mapHorizontalBicategory.map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (map_singleton_eq f) (map_singleton_eq g)))
    (map_singleton_eq_of_eq (hF.map_mul f g))).2
    ((heq_of_eq (hF.map_mulIso_hom f g)).trans (Cell.cast_heq ..))

include hF in
private theorem mapComp_hom_heq_of_eq {a b c : R₁.GeneratorBicategory}
    {f : a ⟶ b} {g : b ⟶ c}
    {f' : (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj a ⟶
      (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj b}
    {g' : (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj b ⟶
      (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj c}
    (hf : (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f = f')
    (hg : (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g = g') :
    ((R₁.singletonPseudofunctor.comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor).mapComp f g).hom ≍
      (R₂.singletonPseudofunctor.mapComp f' g').hom := by
  subst hf hg
  exact mapComp_hom_heq hF f g

include hF in
private theorem mapComp_inv_heq_of_eq {a b c : R₁.GeneratorBicategory}
    {f : a ⟶ b} {g : b ⟶ c}
    {f' : (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj a ⟶
      (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj b}
    {g' : (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj b ⟶
      (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).obj c}
    (hf : (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f = f')
    (hg : (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g = g') :
    ((R₁.singletonPseudofunctor.comp
        F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor).mapComp f g).inv ≍
      (R₂.singletonPseudofunctor.mapComp f' g').inv := by
  subst hf hg
  exact mapComp_inv_heq hF f g

private theorem generator_eq_conj_eqToHom {a b : R₂.GeneratorBicategory}
    {f f' g g' : a ⟶ b} (hf : f = f') (hg : g = g')
    {α : f ⟶ g} {β : f' ⟶ g'}
    (h : R₂.singletonPseudofunctor.map₂ α ≍ R₂.singletonPseudofunctor.map₂ β) :
    α = eqToHom hf ≫ β ≫ eqToHom hg.symm := by
  subst hf hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact InducedCategory.hom_ext (eq_of_heq h)

private theorem generator_eq_eqToHom_comp {a b : R₂.GeneratorBicategory}
    {f f' g : a ⟶ b} (hf : f = f')
    {α : f ⟶ g} {β : f' ⟶ g}
    (h : R₂.singletonPseudofunctor.map₂ α ≍ R₂.singletonPseudofunctor.map₂ β) :
    α = eqToHom hf ≫ β := by
  subst hf
  simp only [eqToHom_refl, Category.id_comp]
  exact InducedCategory.hom_ext (eq_of_heq h)

include hF in
private theorem generatorPrelax_whiskerLeft {a b c : O₁}
    (f : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩)
    {g g' : (⟨b⟩ : R₁.GeneratorBicategory) ⟶ ⟨c⟩} (α : g ⟶ g') :
    (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map₂ (f ◁ α) =
      eqToHom (C := ((⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj c⟩))
        (hF.map_mul f g) ≫
        (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f ◁
        (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map₂ α ≫
          eqToHom (C := ((⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj c⟩))
            (hF.map_mul f g').symm := by
  let P := generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)
  have h₂ : R₂.singletonPseudofunctor.map₂ (P.map₂ (f ◁ α)) ≍
      R₂.singletonPseudofunctor.map₂ (P.map f ◁ P.map₂ α) := by
    refine (map₂_singleton_heq (f ◁ α)).symm.trans ?_
    rw [Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_left]
    exact heq_comp (map_singleton_eq_of_eq (hF.map_mul f g))
      (congrArg₂ (· ≫ ·) (map_singleton_eq f) (map_singleton_eq g))
      (map_singleton_eq_of_eq (hF.map_mul f g'))
      (mapComp_hom_heq hF f g)
      (heq_comp (congrArg₂ (· ≫ ·) (map_singleton_eq f) (map_singleton_eq g))
        (congrArg₂ (· ≫ ·) (map_singleton_eq f) (map_singleton_eq g'))
        (map_singleton_eq_of_eq (hF.map_mul f g'))
        (Bicategory.whiskerLeft_heq rfl rfl rfl
          (heq_of_eq (map_singleton_eq f)) (heq_of_eq (map_singleton_eq g))
          (heq_of_eq (map_singleton_eq g')) (map₂_singleton_heq α))
        (mapComp_inv_heq hF f g'))
  exact generator_eq_conj_eqToHom (hF.map_mul f g) (hF.map_mul f g') h₂

include hF in
private theorem generatorPrelax_whiskerRight {a b c : O₁}
    {f f' : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩}
    (α : f ⟶ f') (g : (⟨b⟩ : R₁.GeneratorBicategory) ⟶ ⟨c⟩) :
    (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map₂ (α ▷ g) =
      eqToHom (C := ((⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj c⟩))
        (hF.map_mul f g) ≫
        (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map₂ α ▷
        (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g ≫
          eqToHom (C := ((⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj c⟩))
            (hF.map_mul f' g).symm := by
  let P := generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)
  have h₂ : R₂.singletonPseudofunctor.map₂ (P.map₂ (α ▷ g)) ≍
      R₂.singletonPseudofunctor.map₂ (P.map₂ α ▷ P.map g) := by
    refine (map₂_singleton_heq (α ▷ g)).symm.trans ?_
    rw [Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_right]
    exact heq_comp (map_singleton_eq_of_eq (hF.map_mul f g))
      (congrArg₂ (· ≫ ·) (map_singleton_eq f) (map_singleton_eq g))
      (map_singleton_eq_of_eq (hF.map_mul f' g))
      (mapComp_hom_heq hF f g)
      (heq_comp (congrArg₂ (· ≫ ·) (map_singleton_eq f) (map_singleton_eq g))
        (congrArg₂ (· ≫ ·) (map_singleton_eq f') (map_singleton_eq g))
        (map_singleton_eq_of_eq (hF.map_mul f' g))
        (Bicategory.whiskerRight_heq rfl rfl rfl
          (heq_of_eq (map_singleton_eq f)) (heq_of_eq (map_singleton_eq f'))
          (heq_of_eq (map_singleton_eq g)) (map₂_singleton_heq α))
        (mapComp_inv_heq hF f' g))
  exact generator_eq_conj_eqToHom (hF.map_mul f g) (hF.map_mul f' g) h₂

include hF in
private theorem generatorPrelax_leftUnitor {a b : O₁}
    (f : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩) :
    (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map₂ (λ_ f).hom =
      eqToHom (by simp [hF.map_unit, hF.map_mul]) ≫
        (λ_ ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f)).hom := by
  let P := generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)
  have h₁ : P.map (𝟙 (⟨a⟩ : R₁.GeneratorBicategory) ≫ f) = 𝟙 (P.obj ⟨a⟩) ≫ P.map f := by
    simp [P, hF.map_unit, hF.map_mul]
  have h₂ : R₂.singletonPseudofunctor.map₂ (P.map₂ (λ_ f).hom) ≍
      R₂.singletonPseudofunctor.map₂ (λ_ (P.map f)).hom := by
    refine (map₂_singleton_heq (λ_ f).hom).symm.trans ?_
    rw [Pseudofunctor.map₂_left_unitor, Pseudofunctor.map₂_left_unitor]
    exact heq_comp (map_singleton_eq_of_eq h₁)
      (congrArg₂ (· ≫ ·) (map_singleton_eq_of_eq (hF.map_unit a)) (map_singleton_eq f))
      (map_singleton_eq f)
      (mapComp_hom_heq_of_eq hF (hF.map_unit a) rfl)
      (heq_comp (congrArg₂ (· ≫ ·) (map_singleton_eq_of_eq (hF.map_unit a)) (map_singleton_eq f))
        (congrArg₂ (· ≫ ·) rfl (map_singleton_eq f)) (map_singleton_eq f)
        (Bicategory.whiskerRight_heq rfl rfl rfl
          (heq_of_eq (map_singleton_eq_of_eq (hF.map_unit a))) HEq.rfl
          (heq_of_eq (map_singleton_eq f)) (mapId_hom_heq hF ⟨a⟩))
        (Bicategory.leftUnitor_hom_heq rfl rfl (heq_of_eq (map_singleton_eq f))))
  exact generator_eq_eqToHom_comp h₁ h₂

include hF in
private theorem generatorPrelax_rightUnitor {a b : O₁}
    (f : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩) :
    (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map₂ (ρ_ f).hom =
      eqToHom (by simp [hF.map_unit, hF.map_mul]) ≫
        (ρ_ ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f)).hom := by
  let P := generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)
  have h₁ : P.map (f ≫ 𝟙 (⟨b⟩ : R₁.GeneratorBicategory)) = P.map f ≫ 𝟙 (P.obj ⟨b⟩) := by
    simp [P, hF.map_unit, hF.map_mul]
  have h₂ : R₂.singletonPseudofunctor.map₂ (P.map₂ (ρ_ f).hom) ≍
      R₂.singletonPseudofunctor.map₂ (ρ_ (P.map f)).hom := by
    refine (map₂_singleton_heq (ρ_ f).hom).symm.trans ?_
    rw [Pseudofunctor.map₂_right_unitor, Pseudofunctor.map₂_right_unitor]
    exact heq_comp (map_singleton_eq_of_eq h₁)
      (congrArg₂ (· ≫ ·) (map_singleton_eq f) (map_singleton_eq_of_eq (hF.map_unit b)))
      (map_singleton_eq f)
      (mapComp_hom_heq_of_eq hF rfl (hF.map_unit b))
      (heq_comp (congrArg₂ (· ≫ ·) (map_singleton_eq f) (map_singleton_eq_of_eq (hF.map_unit b)))
        (congrArg₂ (· ≫ ·) (map_singleton_eq f) rfl) (map_singleton_eq f)
        (Bicategory.whiskerLeft_heq rfl rfl rfl
          (heq_of_eq (map_singleton_eq f))
          (heq_of_eq (map_singleton_eq_of_eq (hF.map_unit b))) HEq.rfl
          (mapId_hom_heq hF ⟨b⟩))
        (Bicategory.rightUnitor_hom_heq rfl rfl (heq_of_eq (map_singleton_eq f))))
  exact generator_eq_eqToHom_comp h₁ h₂

include hF in
private theorem generatorPrelax_associator {a b c d : O₁}
    (f : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩)
    (g : (⟨b⟩ : R₁.GeneratorBicategory) ⟶ ⟨c⟩)
    (h : (⟨c⟩ : R₁.GeneratorBicategory) ⟶ ⟨d⟩) :
    (generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map₂ (α_ f g h).hom =
      eqToHom (by simp [hF.map_mul]) ≫
        (α_ ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map f)
          ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map g)
          ((generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)).map h)).hom ≫
        eqToHom (by simp [hF.map_mul]) := by
  let P := generatorPrelax (F := F) (R₁ := R₁) (R₂ := R₂)
  have hl : P.map ((f ≫ g) ≫ h) = (P.map f ≫ P.map g) ≫ P.map h := by simp [P, hF.map_mul]
  have hr : P.map (f ≫ g ≫ h) = P.map f ≫ P.map g ≫ P.map h := by simp [P, hF.map_mul]
  have mf := map_singleton_eq (F := F) (R₂ := R₂) f
  have mg := map_singleton_eq (F := F) (R₂ := R₂) g
  have mh := map_singleton_eq (F := F) (R₂ := R₂) h
  have mfg := map_singleton_eq_of_eq (F := F) (R₂ := R₂) (hF.map_mul f g)
  have mgh := map_singleton_eq_of_eq (F := F) (R₂ := R₂) (hF.map_mul g h)
  have h₂ : R₂.singletonPseudofunctor.map₂ (P.map₂ (α_ f g h).hom) ≍
      R₂.singletonPseudofunctor.map₂ (α_ (P.map f) (P.map g) (P.map h)).hom := by
    refine (map₂_singleton_heq (F := F) (R₂ := R₂) (α_ f g h).hom).symm.trans ?_
    rw [Pseudofunctor.map₂_associator, Pseudofunctor.map₂_associator]
    refine heq_comp (map_singleton_eq_of_eq (F := F) (R₂ := R₂) hl) (congrArg₂ (· ≫ ·) mfg mh)
      (map_singleton_eq_of_eq (F := F) (R₂ := R₂) hr)
      (mapComp_hom_heq_of_eq hF (hF.map_mul f g) rfl) ?_
    refine heq_comp (congrArg₂ (· ≫ ·) mfg mh) (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) mf mg) mh)
      (map_singleton_eq_of_eq (F := F) (R₂ := R₂) hr) (Bicategory.whiskerRight_heq rfl rfl rfl
        (heq_of_eq mfg) (heq_of_eq (congrArg₂ (· ≫ ·) mf mg)) (heq_of_eq mh)
        (mapComp_hom_heq hF f g)) ?_
    refine heq_comp (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) mf mg) mh)
      (congrArg₂ (· ≫ ·) mf (congrArg₂ (· ≫ ·) mg mh))
      (map_singleton_eq_of_eq (F := F) (R₂ := R₂) hr)
      (Bicategory.associator_hom_heq rfl rfl rfl rfl
        (heq_of_eq mf) (heq_of_eq mg) (heq_of_eq mh)) ?_
    exact heq_comp (congrArg₂ (· ≫ ·) mf (congrArg₂ (· ≫ ·) mg mh)) (congrArg₂ (· ≫ ·) mf mgh)
      (map_singleton_eq_of_eq (F := F) (R₂ := R₂) hr)
      (Bicategory.whiskerLeft_heq rfl rfl rfl (heq_of_eq mf)
        (heq_of_eq (congrArg₂ (· ≫ ·) mg mh)) (heq_of_eq mgh) (mapComp_inv_heq hF g h))
      (mapComp_inv_heq_of_eq hF rfl (hF.map_mul g h))
  exact generator_eq_conj_eqToHom hl hr h₂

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
  rw [Functor.mapIso_hom, StrictDoubleFunctor.horizontalGlobularFunctor_map_cell,
    Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom,
    HorizontalGlobular.eqToHom_comp_eqToHom_cell,
    HorizontalRepresentation.rightReductionIso_hom, HorizontalRepresentation.rightReductionIso_hom]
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
    map₂_left_unitor {a b} f := by exact generatorPrelax_leftUnitor (hF := hF) f
    map₂_right_unitor {a b} f := by exact generatorPrelax_rightUnitor (hF := hF) f
    map₂_associator {a b c d} f g h := by exact generatorPrelax_associator (hF := hF) f g h }

private theorem map_cell_heq_of_map₂_heq {a b : O₁}
    {f₁ g₁ : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩}
    {f₂ g₂ : (⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩}
    {α₁ : f₁ ⟶ g₁} {α₂ : f₂ ⟶ g₂}
    (hf : F.hGenerator f₁ = f₂) (hg : F.hGenerator g₁ = g₂)
    (h : HEq (hF.generatorPseudofunctor.map₂ α₁) α₂) :
    HEq (F.map α₁.hom.cell) α₂.hom.cell := by
  subst hf hg
  have he : hF.generatorPseudofunctor.map₂ α₁ = α₂ := eq_of_heq h
  rw [← he]
  exact (Cell.cast_heq ..).symm

include hF in
/-- A representation-preserving double functor preserves the generator left unitor square,
with the mapped boundaries identified by heterogeneous equality. -/
theorem map_generator_leftUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    F.map (@CategoryTheory.Bicategory.leftUnitor R₁.GeneratorBicategory
      (inferInstance) ⟨a⟩ ⟨b⟩ f).hom.hom.cell ≍
      (@CategoryTheory.Bicategory.leftUnitor R₂.GeneratorBicategory
        (inferInstance) ⟨F.obj a⟩ ⟨F.obj b⟩ (F.hGenerator f)).hom.hom.cell :=
  map_cell_heq_of_map₂_heq (hF := hF)
    ((hF.map_mul (R₁.unit a) f).trans (congrArg (R₂.mul · (F.hGenerator f)) (hF.map_unit a)))
    rfl (hF.generatorPseudofunctor.map₂_leftUnitor_hom_heq f)

include hF in
/-- A representation-preserving double functor preserves the generator right unitor square,
with the mapped boundaries identified by heterogeneous equality. -/
theorem map_generator_rightUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    F.map (@CategoryTheory.Bicategory.rightUnitor R₁.GeneratorBicategory
      (inferInstance) ⟨a⟩ ⟨b⟩ f).hom.hom.cell ≍
      (@CategoryTheory.Bicategory.rightUnitor R₂.GeneratorBicategory
        (inferInstance) ⟨F.obj a⟩ ⟨F.obj b⟩ (F.hGenerator f)).hom.hom.cell :=
  map_cell_heq_of_map₂_heq (hF := hF)
    ((hF.map_mul f (R₁.unit b)).trans (congrArg (R₂.mul (F.hGenerator f)) (hF.map_unit b)))
    rfl (hF.generatorPseudofunctor.map₂_rightUnitor_hom_heq f)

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
  map_cell_heq_of_map₂_heq (hF := hF)
    ((hF.map_mul (R₁.mul f g) h).trans (congrArg (R₂.mul · (F.hGenerator h)) (hF.map_mul f g)))
    ((hF.map_mul f (R₁.mul g h)).trans (congrArg (R₂.mul (F.hGenerator f)) (hF.map_mul g h)))
    (hF.generatorPseudofunctor.map₂_associator_hom_heq f g h)

@[simp]
theorem generatorPseudofunctor_obj (a : R₁.GeneratorBicategory) :
    (hF.generatorPseudofunctor.obj a).obj = F.obj a.obj := (rfl)

@[simp]
theorem generatorPseudofunctor_map {a b : R₁.GeneratorBicategory} (f : a ⟶ b) :
    hF.generatorPseudofunctor.map f = F.hGenerator f := (rfl)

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
