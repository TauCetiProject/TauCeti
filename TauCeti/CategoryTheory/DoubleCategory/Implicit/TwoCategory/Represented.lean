/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.TwoCategory
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Adjunction

/-!
# Represented implicit 2-functors and isomorphisms

An implicit 2-category has empty vertical generating quiver, so a one-directional
representation consists purely of a horizontal representation: chosen identity and binary
composite generators together with invertible horizontal globular comparison cells. No
vertical representation or vertical identity generator is assumed.

An `ImplicitTwoFunctor` preserves chosen representations when it preserves the chosen
identity and binary composite generators together with their nullary and binary comparison
isomorphisms in the horizontal path 2-categories. This condition is equivalent to the
underlying empty-vertical double functor satisfying `PreservesHorizontalRepresentation`.
Consequently, a represented implicit 2-functor preserves recursive path representations,
induces a strict 2-functor on the represented generator bicategories, and intertwines
the singleton-to-generator adjunction transfer.

`RepresentedImplicitTwoIso` packages two-sided strict inverses of represented implicit
2-functors; strictness of the generator bicategories transfers across it.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 2.1, 2.3, 3.1–3.3 and Proposition 2.7.
-/

public section

universe s₁ s₂ s₃ s₄ u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct
open scoped Bicategory

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂}
  {O₃ : Type u₃} {H₃ : Quiver.{h₃} O₃}
  {D₁ : ImplicitTwoCategory.{s₁} O₁ H₁}
  {D₂ : ImplicitTwoCategory.{s₂} O₂ H₂}
  {D₃ : ImplicitTwoCategory.{s₃} O₃ H₃}

namespace ImplicitTwoFunctor

/-- Preservation of one-directional horizontal representations by an implicit 2-functor,
expressed directly in the horizontal path 2-categories without assuming vertical
representations. -/
structure PreservesRepresentation (F : ImplicitTwoFunctor D₁ D₂)
    (R₁ : D₁.HorizontalRepresentation) (R₂ : D₂.HorizontalRepresentation) : Prop where
  /-- Preserve the chosen identity generator. -/
  map_unit (a : O₁) : F.generator (R₁.unit a) = R₂.unit (F.obj ⟨a⟩).obj
  /-- Preserve the chosen binary composite of generators. -/
  map_mul {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) :
    F.generator (R₁.mul f g) = R₂.mul (F.generator f) (F.generator g)
  /-- Preserve the nullary comparison isomorphism. -/
  map_unitIso_hom (a : O₁) :
    F.map₂ (R₁.unitIso a).hom =
      eqToHom (F.map_id ⟨a⟩) ≫
        (R₂.unitIso (F.obj ⟨a⟩).obj).hom ≫
          eqToHom (HorizontalGlobular.ext
            ((F.map_singleton (R₁.unit a)).trans
              (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (map_unit a))).symm)
  /-- Preserve the binary comparison isomorphism. -/
  map_mulIso_hom {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) :
    F.map₂ (R₁.mulIso f g).hom =
      eqToHom ((F.map_comp
          (⟨@Quiver.Hom.toPath O₁ H₁ a b f⟩ : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩)
          (⟨@Quiver.Hom.toPath O₁ H₁ b c g⟩ : (⟨b⟩ : D₁.HorizontalBicategory) ⟶ ⟨c⟩)).trans
        (congrArg₂ (· ≫ ·) (HorizontalGlobular.ext (F.map_singleton f))
          (HorizontalGlobular.ext (F.map_singleton g)))) ≫
        (R₂.mulIso (F.generator f) (F.generator g)).hom ≫
          eqToHom (HorizontalGlobular.ext
            ((F.map_singleton (R₁.mul f g)).trans
              (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (map_mul f g))).symm)

namespace PreservesRepresentation

variable {F : ImplicitTwoFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}

/-- Bridge one-directional 2-functor representation preservation to horizontal
representation preservation of the associated empty-vertical double functor. -/
theorem toDoubleFunctor (hF : F.PreservesRepresentation R₁ R₂) :
    F.toDoubleFunctor.PreservesHorizontalRepresentation R₁ R₂ where
  map_unit := hF.map_unit
  map_mul := hF.map_mul
  map_unitIso_hom a := by
    have h := congrArg HorizontalGlobular.Hom.cell (hF.map_unitIso_hom a)
    erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell] at h
    rw [eq_comm, Cell.cast_eq_iff_heq] at h ⊢
    exact h.trans (heq_of_eq (toDoubleFunctor_map F _).symm)
  map_mulIso_hom f g := by
    have h := congrArg HorizontalGlobular.Hom.cell (hF.map_mulIso_hom f g)
    erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell] at h
    rw [eq_comm, Cell.cast_eq_iff_heq] at h ⊢
    exact h.trans (heq_of_eq (toDoubleFunctor_map F _).symm)

/-- Recover one-directional 2-functor representation preservation from horizontal
representation preservation of the associated empty-vertical double functor. -/
theorem ofDoubleFunctor (hF : F.toDoubleFunctor.PreservesHorizontalRepresentation R₁ R₂) :
    F.PreservesRepresentation R₁ R₂ where
  map_unit := hF.map_unit
  map_mul := hF.map_mul
  map_unitIso_hom a := by
    apply HorizontalGlobular.hom_ext
    erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell]
    rw [eq_comm, Cell.cast_eq_iff_heq]
    have h := hF.map_unitIso_hom a
    rw [eq_comm, Cell.cast_eq_iff_heq] at h
    exact h.trans (heq_of_eq (toDoubleFunctor_map F _))
  map_mulIso_hom f g := by
    apply HorizontalGlobular.hom_ext
    erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell]
    rw [eq_comm, Cell.cast_eq_iff_heq]
    have h := hF.map_mulIso_hom f g
    rw [eq_comm, Cell.cast_eq_iff_heq] at h
    exact h.trans (heq_of_eq (toDoubleFunctor_map F _))

/-- Preservation of one-directional representations is equivalent to horizontal
representation preservation of the associated double functor. -/
theorem _root_.TauCeti.ImplicitTwoFunctor.preservesRepresentation_iff_toDoubleFunctor
    (F : ImplicitTwoFunctor D₁ D₂)
    (R₁ : D₁.HorizontalRepresentation) (R₂ : D₂.HorizontalRepresentation) :
    F.PreservesRepresentation R₁ R₂ ↔
      F.toDoubleFunctor.PreservesHorizontalRepresentation R₁ R₂ :=
  ⟨toDoubleFunctor, ofDoubleFunctor⟩

/-- For an implicit double functor between empty-vertical presentations, forgetting the
double structure preserves representations iff the original double functor does. -/
theorem _root_.TauCeti.ImplicitTwoFunctor.ofDoubleFunctor_preservesRepresentation_iff
    (F : ImplicitDoubleFunctor D₁ D₂)
    (R₁ : D₁.HorizontalRepresentation) (R₂ : D₂.HorizontalRepresentation) :
    (ImplicitTwoFunctor.ofDoubleFunctor F).PreservesRepresentation R₁ R₂ ↔
      F.PreservesHorizontalRepresentation R₁ R₂ := by
  rw [preservesRepresentation_iff_toDoubleFunctor,
    ImplicitTwoFunctor.ofDoubleFunctor_toDoubleFunctor]

variable (hF : F.PreservesRepresentation R₁ R₂)

include hF in
/-- The generator representing a mapped path is the image of its representing generator. -/
theorem map_rep {a b : O₁} (p : @Quiver.Path O₁ H₁ a b) :
    F.generator (R₁.rep p) = R₂.rep (F.map ⟨p⟩).edge :=
  hF.toDoubleFunctor.map_rep p

include hF in
/-- Preservation of the forward comparison cell of an arbitrary path. -/
theorem map_repIso_hom {a b : O₁} (p : @Quiver.Path O₁ H₁ a b) :
    F.map₂ (R₁.repIso p).hom =
      (R₂.repIso (F.map ⟨p⟩).edge).hom ≫
        eqToHom (HorizontalGlobular.ext
          ((F.map_singleton (R₁.rep p)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p))).symm) := by
  apply HorizontalGlobular.hom_ext
  apply eq_of_heq
  have h := hF.toDoubleFunctor.map_repIso_hom p
  rw [eq_comm, Cell.cast_eq_iff_heq] at h
  have hc : ((R₂.repIso (F.map ⟨p⟩).edge).hom ≫ eqToHom (HorizontalGlobular.ext
      ((F.map_singleton (R₁.rep p)).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p))).symm)).cell ≍
      (R₂.repIso (F.map ⟨p⟩).edge).hom.cell := by
    have h0 := HorizontalGlobular.eqToHom_comp_eqToHom_cell (D := D₂) rfl
      (R₂.repIso (F.map ⟨p⟩).edge).hom (HorizontalGlobular.ext
        ((F.map_singleton (R₁.rep p)).trans
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p))).symm)
    rw [eqToHom_refl, Category.id_comp] at h0
    rw [h0]
    exact Cell.cast_heq ..
  exact (heq_of_eq (toDoubleFunctor_map F _).symm).trans (h.symm.trans hc.symm)

include hF in
/-- Preserving chosen comparisons implies preserving the recursively constructed comparison
of every path. -/
theorem map_repIso {a b : O₁} (p : @Quiver.Path O₁ H₁ a b) :
    (F.mapFunctor ⟨a⟩ ⟨b⟩).mapIso (R₁.repIso p) =
      R₂.repIso (F.map ⟨p⟩).edge ≪≫
        eqToIso (HorizontalGlobular.ext
          ((F.map_singleton (R₁.rep p)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p))).symm) :=
  Iso.ext (hF.map_repIso_hom p)

include hF in
/-- Preservation of the inverse comparison cell of an arbitrary path. -/
theorem map_repIso_inv {a b : O₁} (p : @Quiver.Path O₁ H₁ a b) :
    F.map₂ (R₁.repIso p).inv =
      eqToHom (HorizontalGlobular.ext
          ((F.map_singleton (R₁.rep p)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p)))) ≫
        (R₂.repIso (F.map ⟨p⟩).edge).inv :=
  congrArg Iso.inv (hF.map_repIso p)

private theorem map_iso_inv_of_hom {B C : Type*} [Bicategory B] [Bicategory C]
    (F : StrictPseudofunctor B C) {a b : B} {p q : a ⟶ b} (i : p ≅ q)
    {p' q' : F.obj a ⟶ F.obj b} (hp : F.map p = p') (hq : F.map q = q') (j : p' ≅ q')
    (h : F.map₂ i.hom = eqToHom hp ≫ j.hom ≫ eqToHom hq.symm) :
    F.map₂ i.inv = eqToHom hq ≫ j.inv ≫ eqToHom hp.symm := by
  calc F.map₂ i.inv
      = (eqToHom hq ≫ j.inv ≫ eqToHom hp.symm) ≫
          (eqToHom hp ≫ j.hom ≫ eqToHom hq.symm) ≫ F.map₂ i.inv := by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          Iso.inv_hom_id_assoc]
    _ = (eqToHom hq ≫ j.inv ≫ eqToHom hp.symm) ≫ (F.map₂ i.hom ≫ F.map₂ i.inv) := by
        rw [h, Category.assoc]
    _ = eqToHom hq ≫ j.inv ≫ eqToHom hp.symm := by
        rw [← F.map₂_comp, Iso.hom_inv_id, F.map₂_id, Category.comp_id]

include hF in
/-- Preservation of the inverse nullary comparison isomorphism. -/
theorem map_unitIso_inv (a : O₁) :
    F.map₂ (R₁.unitIso a).inv =
      eqToHom (HorizontalGlobular.ext
          ((F.map_singleton (R₁.unit a)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_unit a)))) ≫
        (R₂.unitIso (F.obj ⟨a⟩).obj).inv ≫ eqToHom (F.map_id ⟨a⟩).symm :=
  map_iso_inv_of_hom F.toStrictPseudofunctor (R₁.unitIso a) _ _
    (R₂.unitIso (F.obj ⟨a⟩).obj) (hF.map_unitIso_hom a)

include hF in
/-- Preservation of the inverse binary comparison isomorphism. -/
theorem map_mulIso_inv {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) :
    F.map₂ (R₁.mulIso f g).inv =
      eqToHom (HorizontalGlobular.ext
          ((F.map_singleton (R₁.mul f g)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul f g)))) ≫
        (R₂.mulIso (F.generator f) (F.generator g)).inv ≫
          eqToHom ((F.map_comp
              (⟨@Quiver.Hom.toPath O₁ H₁ a b f⟩ : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩)
              (⟨@Quiver.Hom.toPath O₁ H₁ b c g⟩ : (⟨b⟩ : D₁.HorizontalBicategory) ⟶ ⟨c⟩)).trans
            (congrArg₂ (· ≫ ·) (HorizontalGlobular.ext (F.map_singleton f))
              (HorizontalGlobular.ext (F.map_singleton g)))).symm :=
  map_iso_inv_of_hom F.toStrictPseudofunctor (R₁.mulIso f g) _ _
    (R₂.mulIso (F.generator f) (F.generator g)) (hF.map_mulIso_hom f g)

/-- The identity implicit 2-functor preserves every representation. -/
protected theorem id (R : D₁.HorizontalRepresentation) :
    (ImplicitTwoFunctor.id D₁).PreservesRepresentation R R :=
  ofDoubleFunctor (by
    rw [ImplicitTwoFunctor.id_toDoubleFunctor]
    exact ImplicitDoubleFunctor.PreservesHorizontalRepresentation.id R)

include hF in
/-- Preservation of representations is closed under composition of implicit 2-functors. -/
protected theorem comp {G : ImplicitTwoFunctor D₂ D₃} {R₃ : D₃.HorizontalRepresentation}
    (hG : G.PreservesRepresentation R₂ R₃) :
    (F.comp G).PreservesRepresentation R₁ R₃ :=
  ofDoubleFunctor (by
    rw [ImplicitTwoFunctor.comp_toDoubleFunctor]
    exact hF.toDoubleFunctor.comp hG.toDoubleFunctor)

/-- A representation-preserving implicit 2-functor induces a strict 2-functor on the
bicategories of generating arrows. -/
abbrev generatorPseudofunctor :
    StrictPseudofunctor R₁.GeneratorBicategory R₂.GeneratorBicategory :=
  hF.toDoubleFunctor.generatorPseudofunctor

theorem generatorPseudofunctor_obj (a : R₁.GeneratorBicategory) :
    (hF.generatorPseudofunctor.obj a).obj = (F.obj ⟨a.obj⟩).obj := (rfl)

theorem generatorPseudofunctor_map {a b : R₁.GeneratorBicategory} (f : a ⟶ b) :
    hF.generatorPseudofunctor.map f = F.generator f := (rfl)

theorem generatorPseudofunctor_map₂ {a b : R₁.GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (hF.generatorPseudofunctor.map₂ α).hom =
      eqToHom (HorizontalGlobular.ext (F.map_singleton f)).symm ≫
        F.map₂ α.hom ≫
          eqToHom (HorizontalGlobular.ext (F.map_singleton g)) := by
  apply HorizontalGlobular.hom_ext
  erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell]
  exact ImplicitDoubleFunctor.PreservesHorizontalRepresentation.generatorPseudofunctor_map₂_cell
    hF.toDoubleFunctor α

@[simp]
theorem id_generatorPseudofunctor (R : D₁.HorizontalRepresentation) :
    (PreservesRepresentation.id R).generatorPseudofunctor =
      StrictPseudofunctor.id R.GeneratorBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α; rfl

theorem comp_generatorPseudofunctor {G : ImplicitTwoFunctor D₂ D₃}
    {R₃ : D₃.HorizontalRepresentation} (hG : G.PreservesRepresentation R₂ R₃) :
    (hF.comp hG).generatorPseudofunctor =
      hF.generatorPseudofunctor.comp hG.generatorPseudofunctor := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    dsimp only [generatorPseudofunctor]
    have hcomp := (hF.toDoubleFunctor.comp_generatorPseudofunctor hG.toDoubleFunctor)
    have h₂ := congr_arg_heq (fun K : StrictPseudofunctor R₁.GeneratorBicategory
        R₃.GeneratorBicategory ↦ K.map₂ α) hcomp
    refine HEq.trans ?_ h₂
    -- Both sides apply `(F.comp G).toDoubleFunctor`, which differs from `F.toDoubleFunctor.comp`
    -- only by `ImplicitTwoFunctor.comp_toDoubleFunctor`.
    exact congr_arg_heq
      (fun H : ImplicitDoubleFunctor D₁ D₃ ↦
        (H.horizontalGeneratorFunctor a.obj b.obj).map α)
      (ImplicitTwoFunctor.comp_toDoubleFunctor F G)

private theorem adjunction_heq_of_eq {B : Type*} [Bicategory B] {a b : B}
    {f₁ f₂ : a ⟶ b} {g₁ g₂ : b ⟶ a} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (A₁ : f₁ ⊣ g₁) (A₂ : f₂ ⊣ g₂)
    (hunit : A₁.unit ≫ eqToHom (congrArg₂ (· ≫ ·) hf hg) = A₂.unit)
    (hcounit : eqToHom (congrArg₂ (· ≫ ·) hg.symm hf.symm) ≫ A₁.counit = A₂.counit) :
    HEq A₁ A₂ := by
  subst hf hg
  apply heq_of_eq
  ext
  · simpa only [eqToHom_refl, Category.comp_id] using hunit
  · simpa only [eqToHom_refl, Category.id_comp] using hcounit

private theorem horizontalGlobular_comp_heq {O : Type*} {H V : Category O}
    {D : StrictDoubleCategory O H V} {a b : O}
    {p₁ p₂ q₁ q₂ r₁ r₂ : D.HorizontalGlobular a b}
    {α₁ : p₁ ⟶ q₁} {β₁ : q₁ ⟶ r₁} {α₂ : p₂ ⟶ q₂} {β₂ : q₂ ⟶ r₂}
    (hp : p₁.edge = p₂.edge) (hq : q₁.edge = q₂.edge) (hr : r₁.edge = r₂.edge)
    (hα : α₁.cell ≍ α₂.cell) (hβ : β₁.cell ≍ β₂.cell) :
    (α₁ ≫ β₁).cell ≍ (α₂ ≫ β₂).cell := by
  rw [HorizontalGlobular.comp_cell, HorizontalGlobular.comp_cell]
  exact (Cell.cast_heq ..).trans
    ((D.vComp_heq hp hq hr rfl rfl rfl rfl hα hβ).trans (Cell.cast_heq ..).symm)

private theorem eqToHom_comp_heq {O : Type*} {H V : Category O}
    {D : StrictDoubleCategory O H V} {a b : O} {p p' q : D.HorizontalGlobular a b}
    (h : p = p') (α : p' ⟶ q) : (eqToHom h ≫ α).cell ≍ α.cell := by
  cases h; simp

private theorem comp_eqToHom_heq {O : Type*} {H V : Category O}
    {D : StrictDoubleCategory O H V} {a b : O} {p q q' : D.HorizontalGlobular a b}
    (α : p ⟶ q) (h : q = q') : (α ≫ eqToHom h).cell ≍ α.cell := by
  cases h; simp

private theorem eqToHom_comp_comp_eqToHom_heq {O : Type*} {H V : Category O}
    {D : StrictDoubleCategory O H V} {a b : O}
    {p₁ p₁' q₁ q₁' : D.HorizontalGlobular a b}
    (h₁ : p₁ = p₁') (α : p₁' ⟶ q₁) (h₂ : q₁ = q₁') :
    (eqToHom h₁ ≫ α ≫ eqToHom h₂).cell ≍ α.cell :=
  (eqToHom_comp_heq h₁ _).trans (comp_eqToHom_heq α h₂)

include hF in
private theorem mapAdjunction_unit_eq
    {a b : R₁.GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)
    (hf : F.map (R₁.singletonPseudofunctor.map f) =
      R₂.singletonPseudofunctor.map (hF.generatorPseudofunctor.map f))
    (hg : F.map (R₁.singletonPseudofunctor.map g) =
      R₂.singletonPseudofunctor.map (hF.generatorPseudofunctor.map g)) :
    (F.toStrictPseudofunctor.mapAdjunction (R₁.singletonAdjunctionEquiv.symm adj)).unit ≫
      eqToHom (congrArg₂ (· ≫ ·) hf hg) =
      (R₂.singletonAdjunctionEquiv.symm (hF.generatorPseudofunctor.mapAdjunction adj)).unit := by
  rw [StrictPseudofunctor.mapAdjunction_unit', R₁.singletonAdjunctionEquiv_symm_unit adj,
    R₂.singletonAdjunctionEquiv_symm_unit (hF.generatorPseudofunctor.mapAdjunction adj)]
  apply HorizontalGlobular.hom_ext
  apply eq_of_heq
  refine (comp_eqToHom_heq ..).trans ((eqToHom_comp_comp_eqToHom_heq ..).trans ?_)
  erw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
  rw [StrictPseudofunctor.mapAdjunction_unit', InducedCategory.comp_hom, InducedCategory.comp_hom,
    ← BicategoryInductionData.inclusion_map₂ R₂.inductionData (eqToHom _),
    PrelaxFunctor.map₂_eqToHom,
    ← BicategoryInductionData.inclusion_map₂ R₂.inductionData (eqToHom _),
    PrelaxFunctor.map₂_eqToHom]
  have h1 : (F.map₂ (a := ⟨a.obj⟩) (b := ⟨a.obj⟩) (R₁.unitIso a.obj).hom).cell ≍
      (R₂.unitIso (hF.generatorPseudofunctor.obj a).obj).hom.cell := by
    rw [hF.map_unitIso_hom]
    exact eqToHom_comp_comp_eqToHom_heq ..
  have h2 : (F.map₂ (a := ⟨a.obj⟩) (b := ⟨a.obj⟩) adj.unit.hom).cell ≍
      (hF.generatorPseudofunctor.map₂ adj.unit).hom.cell := by
    rw [generatorPseudofunctor_map₂]
    exact (eqToHom_comp_comp_eqToHom_heq ..).symm
  have h3 : (F.map₂ (a := ⟨a.obj⟩) (b := ⟨a.obj⟩) (R₁.mulIso f g).inv).cell ≍
      (R₂.mulIso (hF.generatorPseudofunctor.map f)
        (hF.generatorPseudofunctor.map g)).inv.cell := by
    rw [hF.map_mulIso_inv]
    exact eqToHom_comp_comp_eqToHom_heq ..
  let hunit := (F.map_singleton (R₁.unit a.obj)).trans
    (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_unit a.obj))
  let hcomp := congrArg HorizontalGlobular.edge
    ((F.map_comp (R₁.singletonPseudofunctor.map f) (R₁.singletonPseudofunctor.map g)).trans
      (congrArg₂ (· ≫ ·) (HorizontalGlobular.ext (F.map_singleton f))
        (HorizontalGlobular.ext (F.map_singleton g))))
  refine horizontalGlobular_comp_heq (congrArg HorizontalGlobular.edge (F.map_id ⟨a.obj⟩))
    hunit hcomp h1
    (horizontalGlobular_comp_heq hunit
      ((F.map_singleton (R₁.mul f g)).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul f g)))
      hcomp (h2.trans (eqToHom_comp_comp_eqToHom_heq ..).symm) h3)

include hF in
private theorem mapAdjunction_counit_eq
    {a b : R₁.GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)
    (hf : F.map (R₁.singletonPseudofunctor.map f) =
      R₂.singletonPseudofunctor.map (hF.generatorPseudofunctor.map f))
    (hg : F.map (R₁.singletonPseudofunctor.map g) =
      R₂.singletonPseudofunctor.map (hF.generatorPseudofunctor.map g)) :
    eqToHom (congrArg₂ (· ≫ ·) hg.symm hf.symm) ≫
      (F.toStrictPseudofunctor.mapAdjunction (R₁.singletonAdjunctionEquiv.symm adj)).counit =
      (R₂.singletonAdjunctionEquiv.symm (hF.generatorPseudofunctor.mapAdjunction adj)).counit := by
  rw [StrictPseudofunctor.mapAdjunction_counit', R₁.singletonAdjunctionEquiv_symm_counit adj,
    R₂.singletonAdjunctionEquiv_symm_counit (hF.generatorPseudofunctor.mapAdjunction adj)]
  apply HorizontalGlobular.hom_ext
  apply eq_of_heq
  refine (eqToHom_comp_heq ..).trans ((eqToHom_comp_comp_eqToHom_heq ..).trans ?_)
  erw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
  rw [StrictPseudofunctor.mapAdjunction_counit', InducedCategory.comp_hom, InducedCategory.comp_hom,
    ← BicategoryInductionData.inclusion_map₂ R₂.inductionData (eqToHom _),
    PrelaxFunctor.map₂_eqToHom,
    ← BicategoryInductionData.inclusion_map₂ R₂.inductionData (eqToHom _),
    PrelaxFunctor.map₂_eqToHom]
  have h1 : (F.map₂ (a := ⟨b.obj⟩) (b := ⟨b.obj⟩) (R₁.mulIso g f).hom).cell ≍
      (R₂.mulIso (hF.generatorPseudofunctor.map g)
        (hF.generatorPseudofunctor.map f)).hom.cell := by
    rw [hF.map_mulIso_hom]
    exact eqToHom_comp_comp_eqToHom_heq ..
  have h2 : (F.map₂ (a := ⟨b.obj⟩) (b := ⟨b.obj⟩) adj.counit.hom).cell ≍
      (hF.generatorPseudofunctor.map₂ adj.counit).hom.cell := by
    rw [generatorPseudofunctor_map₂]
    exact (eqToHom_comp_comp_eqToHom_heq ..).symm
  have h3 : (F.map₂ (a := ⟨b.obj⟩) (b := ⟨b.obj⟩) (R₁.unitIso b.obj).inv).cell ≍
      (R₂.unitIso (hF.generatorPseudofunctor.obj b).obj).inv.cell := by
    rw [hF.map_unitIso_inv]
    exact eqToHom_comp_comp_eqToHom_heq ..
  let hmul := (F.map_singleton (R₁.mul g f)).trans
    (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul g f))
  let hid := congrArg HorizontalGlobular.edge (F.map_id ⟨b.obj⟩)
  refine horizontalGlobular_comp_heq
    (congrArg HorizontalGlobular.edge
      ((F.map_comp (R₁.singletonPseudofunctor.map g) (R₁.singletonPseudofunctor.map f)).trans
        (congrArg₂ (· ≫ ·) (HorizontalGlobular.ext (F.map_singleton g))
          (HorizontalGlobular.ext (F.map_singleton f)))))
    hmul hid h1
    (horizontalGlobular_comp_heq hmul
      ((F.map_singleton (R₁.unit b.obj)).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_unit b.obj)))
      hid (h2.trans (eqToHom_comp_comp_eqToHom_heq ..).symm) h3)

include hF in
/-- Mapping a transferred singleton-path adjunction along a representation-preserving
implicit 2-functor agrees with transferring the mapped generator adjunction, including
its unit and counit. -/
theorem mapAdjunction_singletonAdjunctionEquiv_symm_heq
    {a b : R₁.GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    HEq (F.toStrictPseudofunctor.mapAdjunction (R₁.singletonAdjunctionEquiv.symm adj))
      (R₂.singletonAdjunctionEquiv.symm (hF.generatorPseudofunctor.mapAdjunction adj)) :=
  adjunction_heq_of_eq (HorizontalGlobular.ext (F.map_singleton f))
    (HorizontalGlobular.ext (F.map_singleton g)) _ _
    (hF.mapAdjunction_unit_eq adj (HorizontalGlobular.ext (F.map_singleton f))
      (HorizontalGlobular.ext (F.map_singleton g)))
    (hF.mapAdjunction_counit_eq adj (HorizontalGlobular.ext (F.map_singleton f))
      (HorizontalGlobular.ext (F.map_singleton g)))

end PreservesRepresentation

end ImplicitTwoFunctor

/-- A generator-preserving strict 2-functor between implicit 2-categories that preserves
chosen one-directional horizontal representations. -/
structure RepresentedImplicitTwoFunctor
    {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂}
    {D₁ : ImplicitTwoCategory.{s₁} O₁ H₁} {D₂ : ImplicitTwoCategory.{s₂} O₂ H₂}
    (R₁ : D₁.HorizontalRepresentation) (R₂ : D₂.HorizontalRepresentation) extends
    ImplicitTwoFunctor D₁ D₂ where
  /-- Preservation of the chosen horizontal representations. -/
  preserves : toImplicitTwoFunctor.PreservesRepresentation R₁ R₂

namespace RepresentedImplicitTwoFunctor

variable {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  {R₃ : D₃.HorizontalRepresentation}

/-- Equality of the underlying implicit 2-functors determines equality of represented
implicit 2-functors; representation preservation is a property. -/
@[ext]
theorem ext {F G : RepresentedImplicitTwoFunctor R₁ R₂}
    (h : F.toImplicitTwoFunctor = G.toImplicitTwoFunctor) : F = G := by
  rcases F with ⟨F, hF⟩
  rcases G with ⟨G, hG⟩
  cases h
  rfl

variable (R₁) in
/-- The identity represented implicit 2-functor. Its body is exposed so object and path
images compute in dependent cell types. -/
@[expose]
def id : RepresentedImplicitTwoFunctor R₁ R₁ where
  toImplicitTwoFunctor := ImplicitTwoFunctor.id D₁
  preserves := ImplicitTwoFunctor.PreservesRepresentation.id R₁

@[simp]
theorem id_toImplicitTwoFunctor :
    (id R₁).toImplicitTwoFunctor = ImplicitTwoFunctor.id D₁ := (rfl)

/-- Compose represented implicit 2-functors in diagrammatic order. The body is exposed so
object and path images compute in dependent cell types. -/
@[expose]
def comp (F : RepresentedImplicitTwoFunctor R₁ R₂)
    (G : RepresentedImplicitTwoFunctor R₂ R₃) : RepresentedImplicitTwoFunctor R₁ R₃ where
  toImplicitTwoFunctor := F.toImplicitTwoFunctor.comp G.toImplicitTwoFunctor
  preserves := F.preserves.comp G.preserves

@[simp]
theorem comp_toImplicitTwoFunctor (F : RepresentedImplicitTwoFunctor R₁ R₂)
    (G : RepresentedImplicitTwoFunctor R₂ R₃) :
    (F.comp G).toImplicitTwoFunctor = F.toImplicitTwoFunctor.comp G.toImplicitTwoFunctor :=
  (rfl)

@[simp]
theorem id_comp (F : RepresentedImplicitTwoFunctor R₁ R₂) : (id R₁).comp F = F :=
  ext (ImplicitTwoFunctor.id_comp _)

@[simp]
theorem comp_id (F : RepresentedImplicitTwoFunctor R₁ R₂) : F.comp (id R₂) = F :=
  ext (ImplicitTwoFunctor.comp_id _)

/-- Composition of represented implicit 2-functors is associative. -/
theorem comp_assoc {O₄ : Type u₄} {H₄ : Quiver.{h₄} O₄}
    {D₄ : ImplicitTwoCategory.{s₄} O₄ H₄} {R₄ : D₄.HorizontalRepresentation}
    (F : RepresentedImplicitTwoFunctor R₁ R₂) (G : RepresentedImplicitTwoFunctor R₂ R₃)
    (K : RepresentedImplicitTwoFunctor R₃ R₄) :
    (F.comp G).comp K = F.comp (G.comp K) :=
  ext (ImplicitTwoFunctor.comp_assoc _ _ _)

/-- The chosen identity generator is preserved. -/
@[simp]
theorem map_unit (F : RepresentedImplicitTwoFunctor R₁ R₂) (a : O₁) :
    F.generator (R₁.unit a) = R₂.unit (F.obj ⟨a⟩).obj :=
  F.preserves.map_unit a

/-- The chosen binary composite of generators is preserved. -/
@[simp]
theorem map_mul (F : RepresentedImplicitTwoFunctor R₁ R₂)
    {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) :
    F.generator (R₁.mul f g) = R₂.mul (F.generator f) (F.generator g) :=
  F.preserves.map_mul f g

/-- The generator representing an arbitrary path is preserved. -/
@[simp]
theorem map_rep (F : RepresentedImplicitTwoFunctor R₁ R₂) {a b : O₁}
    (p : @Quiver.Path O₁ H₁ a b) :
    F.generator (R₁.rep p) = R₂.rep (F.map ⟨p⟩).edge :=
  F.preserves.map_rep p

/-- The recursive comparison isomorphism of an arbitrary path is preserved. -/
theorem map_repIso (F : RepresentedImplicitTwoFunctor R₁ R₂) {a b : O₁}
    (p : @Quiver.Path O₁ H₁ a b) :
    (F.mapFunctor ⟨a⟩ ⟨b⟩).mapIso (R₁.repIso p) =
      R₂.repIso (F.map ⟨p⟩).edge ≪≫
        eqToIso (HorizontalGlobular.ext
          ((F.map_singleton (R₁.rep p)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (F.map_rep p))).symm) :=
  F.preserves.map_repIso p

/-- The forward comparison cell of an arbitrary path is preserved. -/
theorem map_repIso_hom (F : RepresentedImplicitTwoFunctor R₁ R₂) {a b : O₁}
    (p : @Quiver.Path O₁ H₁ a b) :
    F.map₂ (R₁.repIso p).hom =
      (R₂.repIso (F.map ⟨p⟩).edge).hom ≫
        eqToHom (HorizontalGlobular.ext
          ((F.map_singleton (R₁.rep p)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (F.map_rep p))).symm) :=
  F.preserves.map_repIso_hom p

/-- The inverse comparison cell of an arbitrary path is preserved. -/
theorem map_repIso_inv (F : RepresentedImplicitTwoFunctor R₁ R₂) {a b : O₁}
    (p : @Quiver.Path O₁ H₁ a b) :
    F.map₂ (R₁.repIso p).inv =
      eqToHom (HorizontalGlobular.ext
          ((F.map_singleton (R₁.rep p)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (F.map_rep p)))) ≫
        (R₂.repIso (F.map ⟨p⟩).edge).inv :=
  F.preserves.map_repIso_inv p

/-- The strict 2-functor induced on the bicategories of horizontal generators. -/
abbrev generatorPseudofunctor (F : RepresentedImplicitTwoFunctor R₁ R₂) :
    StrictPseudofunctor R₁.GeneratorBicategory R₂.GeneratorBicategory :=
  F.preserves.generatorPseudofunctor

@[simp]
theorem id_generatorPseudofunctor :
    (id R₁).generatorPseudofunctor = StrictPseudofunctor.id R₁.GeneratorBicategory :=
  ImplicitTwoFunctor.PreservesRepresentation.id_generatorPseudofunctor R₁

@[simp]
theorem comp_generatorPseudofunctor (F : RepresentedImplicitTwoFunctor R₁ R₂)
    (G : RepresentedImplicitTwoFunctor R₂ R₃) :
    (F.comp G).generatorPseudofunctor =
      F.generatorPseudofunctor.comp G.generatorPseudofunctor :=
  F.preserves.comp_generatorPseudofunctor G.preserves

/-- Transferring an adjunction from generators to singleton paths commutes with applying a
represented implicit 2-functor. -/
theorem mapAdjunction_singletonAdjunctionEquiv_symm_heq
    (F : RepresentedImplicitTwoFunctor R₁ R₂)
    {a b : R₁.GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    HEq (F.toStrictPseudofunctor.mapAdjunction (R₁.singletonAdjunctionEquiv.symm adj))
      (R₂.singletonAdjunctionEquiv.symm (F.generatorPseudofunctor.mapAdjunction adj)) :=
  F.preserves.mapAdjunction_singletonAdjunctionEquiv_symm_heq adj

end RepresentedImplicitTwoFunctor

/-- An isomorphism of one-directionally represented implicit 2-categories, with strict
two-sided inverse laws on the represented implicit 2-functors. -/
structure RepresentedImplicitTwoIso
    {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂}
    {D₁ : ImplicitTwoCategory.{s₁} O₁ H₁} {D₂ : ImplicitTwoCategory.{s₂} O₂ H₂}
    (R₁ : D₁.HorizontalRepresentation) (R₂ : D₂.HorizontalRepresentation) where
  /-- The forward represented implicit 2-functor. -/
  hom : RepresentedImplicitTwoFunctor R₁ R₂
  /-- The inverse represented implicit 2-functor. -/
  inv : RepresentedImplicitTwoFunctor R₂ R₁
  /-- The forward functor followed by its inverse is the identity. -/
  hom_inv_id : hom.comp inv = RepresentedImplicitTwoFunctor.id R₁
  /-- The inverse followed by the forward functor is the identity. -/
  inv_hom_id : inv.comp hom = RepresentedImplicitTwoFunctor.id R₂

namespace RepresentedImplicitTwoIso

attribute [simp] hom_inv_id inv_hom_id

variable {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  {R₃ : D₃.HorizontalRepresentation}

/-- Forget the representation and generator conditions, retaining a strict double isomorphism
of the empty-vertical presentations. -/
abbrev toStrictDoubleIso (e : RepresentedImplicitTwoIso R₁ R₂) : StrictDoubleIso D₁ D₂ where
  hom := e.hom.toDoubleFunctor.toStrictDoubleFunctor
  inv := e.inv.toDoubleFunctor.toStrictDoubleFunctor
  hom_inv_id := by
    rw [← ImplicitDoubleFunctor.comp_toStrictDoubleFunctor,
      ← ImplicitTwoFunctor.comp_toDoubleFunctor]
    have h := congrArg
      (fun F : RepresentedImplicitTwoFunctor R₁ R₁ ↦ F.toDoubleFunctor.toStrictDoubleFunctor)
      e.hom_inv_id
    rw [RepresentedImplicitTwoFunctor.comp_toImplicitTwoFunctor,
      RepresentedImplicitTwoFunctor.id_toImplicitTwoFunctor,
      ImplicitTwoFunctor.id_toDoubleFunctor] at h
    exact h
  inv_hom_id := by
    rw [← ImplicitDoubleFunctor.comp_toStrictDoubleFunctor,
      ← ImplicitTwoFunctor.comp_toDoubleFunctor]
    have h := congrArg
      (fun F : RepresentedImplicitTwoFunctor R₂ R₂ ↦ F.toDoubleFunctor.toStrictDoubleFunctor)
      e.inv_hom_id
    rw [RepresentedImplicitTwoFunctor.comp_toImplicitTwoFunctor,
      RepresentedImplicitTwoFunctor.id_toImplicitTwoFunctor,
      ImplicitTwoFunctor.id_toDoubleFunctor] at h
    exact h

@[simp]
theorem toStrictDoubleIso_hom (e : RepresentedImplicitTwoIso R₁ R₂) :
    e.toStrictDoubleIso.hom = e.hom.toDoubleFunctor.toStrictDoubleFunctor := (rfl)

@[simp]
theorem toStrictDoubleIso_inv (e : RepresentedImplicitTwoIso R₁ R₂) :
    e.toStrictDoubleIso.inv = e.inv.toDoubleFunctor.toStrictDoubleFunctor := (rfl)

/-- A represented implicit 2-isomorphism is determined by its forward functor. -/
@[ext]
theorem ext {e e' : RepresentedImplicitTwoIso R₁ R₂} (h : e.hom = e'.hom) : e = e' := by
  have hi : e.inv = e'.inv := by
    apply RepresentedImplicitTwoFunctor.ext
    apply ImplicitTwoFunctor.doubleFunctorEquiv.injective
    rw [ImplicitTwoFunctor.doubleFunctorEquiv_apply, ImplicitTwoFunctor.doubleFunctorEquiv_apply]
    apply ImplicitDoubleFunctor.ext
    have he : e.toStrictDoubleIso = e'.toStrictDoubleIso := by
      apply StrictDoubleIso.ext
      simpa only [toStrictDoubleIso_hom] using
        congrArg
          (fun F : RepresentedImplicitTwoFunctor R₁ R₂ ↦ F.toDoubleFunctor.toStrictDoubleFunctor)
          h
    exact congrArg StrictDoubleIso.inv he
  cases e
  cases e'
  cases h
  cases hi
  rfl

variable (R₁) in
/-- The identity represented implicit 2-isomorphism. -/
def refl : RepresentedImplicitTwoIso R₁ R₁ where
  hom := RepresentedImplicitTwoFunctor.id R₁
  inv := RepresentedImplicitTwoFunctor.id R₁
  hom_inv_id := RepresentedImplicitTwoFunctor.id_comp _
  inv_hom_id := RepresentedImplicitTwoFunctor.id_comp _

/-- Reverse a represented implicit 2-isomorphism. -/
def symm (e : RepresentedImplicitTwoIso R₁ R₂) : RepresentedImplicitTwoIso R₂ R₁ where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

/-- Compose represented implicit 2-isomorphisms in diagrammatic order. -/
def trans (e : RepresentedImplicitTwoIso R₁ R₂) (e' : RepresentedImplicitTwoIso R₂ R₃) :
    RepresentedImplicitTwoIso R₁ R₃ where
  hom := e.hom.comp e'.hom
  inv := e'.inv.comp e.inv
  hom_inv_id := by
    rw [RepresentedImplicitTwoFunctor.comp_assoc,
      ← RepresentedImplicitTwoFunctor.comp_assoc e'.hom, e'.hom_inv_id,
      RepresentedImplicitTwoFunctor.id_comp, e.hom_inv_id]
  inv_hom_id := by
    rw [RepresentedImplicitTwoFunctor.comp_assoc,
      ← RepresentedImplicitTwoFunctor.comp_assoc e.inv, e.inv_hom_id,
      RepresentedImplicitTwoFunctor.id_comp, e'.inv_hom_id]

@[simp]
theorem refl_hom : (refl R₁).hom = RepresentedImplicitTwoFunctor.id R₁ := (rfl)

@[simp]
theorem refl_inv : (refl R₁).inv = RepresentedImplicitTwoFunctor.id R₁ := (rfl)

@[simp]
theorem symm_hom (e : RepresentedImplicitTwoIso R₁ R₂) : e.symm.hom = e.inv := (rfl)

@[simp]
theorem symm_inv (e : RepresentedImplicitTwoIso R₁ R₂) : e.symm.inv = e.hom := (rfl)

@[simp]
theorem trans_hom (e : RepresentedImplicitTwoIso R₁ R₂)
    (e' : RepresentedImplicitTwoIso R₂ R₃) : (e.trans e').hom = e.hom.comp e'.hom := (rfl)

@[simp]
theorem trans_inv (e : RepresentedImplicitTwoIso R₁ R₂)
    (e' : RepresentedImplicitTwoIso R₂ R₃) : (e.trans e').inv = e'.inv.comp e.inv := (rfl)

@[simp]
theorem symm_symm (e : RepresentedImplicitTwoIso R₁ R₂) : e.symm.symm = e := (rfl)

@[simp]
theorem refl_trans (e : RepresentedImplicitTwoIso R₁ R₂) : (refl R₁).trans e = e :=
  ext (RepresentedImplicitTwoFunctor.id_comp _)

@[simp]
theorem trans_refl (e : RepresentedImplicitTwoIso R₁ R₂) : e.trans (refl R₂) = e :=
  ext (RepresentedImplicitTwoFunctor.comp_id _)

@[simp]
theorem self_trans_symm (e : RepresentedImplicitTwoIso R₁ R₂) : e.trans e.symm = refl R₁ :=
  ext e.hom_inv_id

@[simp]
theorem symm_trans_self (e : RepresentedImplicitTwoIso R₁ R₂) : e.symm.trans e = refl R₂ :=
  ext e.inv_hom_id

/-- Composition of represented implicit 2-isomorphisms is associative. -/
theorem trans_assoc {O₄ : Type u₄} {H₄ : Quiver.{h₄} O₄}
    {D₄ : ImplicitTwoCategory.{s₄} O₄ H₄} {R₄ : D₄.HorizontalRepresentation}
    (e : RepresentedImplicitTwoIso R₁ R₂) (e' : RepresentedImplicitTwoIso R₂ R₃)
    (e'' : RepresentedImplicitTwoIso R₃ R₄) :
    (e.trans e').trans e'' = e.trans (e'.trans e'') :=
  ext (RepresentedImplicitTwoFunctor.comp_assoc _ _ _)

/-- A represented implicit 2-isomorphism induces strictly inverse strict 2-functors on the
underlying path bicategories. -/
@[simp]
theorem toStrictPseudofunctor_hom_inv_id (e : RepresentedImplicitTwoIso R₁ R₂) :
    e.hom.toStrictPseudofunctor.comp e.inv.toStrictPseudofunctor =
      StrictPseudofunctor.id D₁.HorizontalBicategory := by
  rw [← ImplicitTwoFunctor.comp_toStrictPseudofunctor]
  have h := congrArg (fun F : RepresentedImplicitTwoFunctor R₁ R₁ ↦ F.toStrictPseudofunctor)
    e.hom_inv_id
  rw [RepresentedImplicitTwoFunctor.comp_toImplicitTwoFunctor,
    RepresentedImplicitTwoFunctor.id_toImplicitTwoFunctor,
    ImplicitTwoFunctor.id_toStrictPseudofunctor] at h
  exact h

/-- The reverse strict inverse law on the underlying path bicategories. -/
@[simp]
theorem toStrictPseudofunctor_inv_hom_id (e : RepresentedImplicitTwoIso R₁ R₂) :
    e.inv.toStrictPseudofunctor.comp e.hom.toStrictPseudofunctor =
      StrictPseudofunctor.id D₂.HorizontalBicategory := by
  rw [← ImplicitTwoFunctor.comp_toStrictPseudofunctor]
  have h := congrArg (fun F : RepresentedImplicitTwoFunctor R₂ R₂ ↦ F.toStrictPseudofunctor)
    e.inv_hom_id
  rw [RepresentedImplicitTwoFunctor.comp_toImplicitTwoFunctor,
    RepresentedImplicitTwoFunctor.id_toImplicitTwoFunctor,
    ImplicitTwoFunctor.id_toStrictPseudofunctor] at h
  exact h

/-- A represented implicit 2-isomorphism induces strictly inverse strict 2-functors on
the represented generator bicategories. -/
@[simp]
theorem generatorPseudofunctor_hom_inv_id (e : RepresentedImplicitTwoIso R₁ R₂) :
    e.hom.generatorPseudofunctor.comp e.inv.generatorPseudofunctor =
      StrictPseudofunctor.id R₁.GeneratorBicategory := by
  rw [← RepresentedImplicitTwoFunctor.comp_generatorPseudofunctor, e.hom_inv_id,
    RepresentedImplicitTwoFunctor.id_generatorPseudofunctor]

/-- The reverse strict inverse law on the represented generator bicategories. -/
@[simp]
theorem generatorPseudofunctor_inv_hom_id (e : RepresentedImplicitTwoIso R₁ R₂) :
    e.inv.generatorPseudofunctor.comp e.hom.generatorPseudofunctor =
      StrictPseudofunctor.id R₂.GeneratorBicategory := by
  rw [← RepresentedImplicitTwoFunctor.comp_generatorPseudofunctor, e.inv_hom_id,
    RepresentedImplicitTwoFunctor.id_generatorPseudofunctor]

/-- A represented implicit 2-isomorphism preserves and reflects strictness of the
represented generator bicategories. -/
theorem strict_iff (e : RepresentedImplicitTwoIso R₁ R₂) :
    Bicategory.Strict R₁.GeneratorBicategory ↔ Bicategory.Strict R₂.GeneratorBicategory := by
  constructor <;> intro h
  · exact e.inv.generatorPseudofunctor.strict_of_comp_eq_id
      e.hom.generatorPseudofunctor e.generatorPseudofunctor_inv_hom_id
  · exact e.hom.generatorPseudofunctor.strict_of_comp_eq_id
      e.inv.generatorPseudofunctor e.generatorPseudofunctor_hom_inv_id

end RepresentedImplicitTwoIso

end TauCeti
