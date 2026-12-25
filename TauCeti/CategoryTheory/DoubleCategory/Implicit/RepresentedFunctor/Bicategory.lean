/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Basic
import TauCeti.CategoryTheory.Iso.HEq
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

private theorem mapHorizontalBicategory_map₂_generator_heq {a b : R₁.GeneratorBicategory}
    {f g : a ⟶ b} (α : f ⟶ g) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ α.hom)
      ((F.horizontalGeneratorFunctor a.obj b.obj).map α).hom := by
  have hf : (F.toStrictDoubleFunctor.mapHorizontalBicategory.map
      (R₁.singletonPseudofunctor.map f)) =
      (⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f)⟩ :
        (⟨F.obj a.obj⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b.obj⟩) :=
    HorizontalGlobular.ext (F.hMap_toPath f)
  have hg : (F.toStrictDoubleFunctor.mapHorizontalBicategory.map
      (R₁.singletonPseudofunctor.map g)) =
      (⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator g)⟩ :
        (⟨F.obj a.obj⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b.obj⟩) :=
    HorizontalGlobular.ext (F.hMap_toPath g)
  refine (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (f := R₁.singletonPseudofunctor.map f) (g := R₁.singletonPseudofunctor.map g)
    (f' := (⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f)⟩ :
      (⟨F.obj a.obj⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b.obj⟩))
    (g' := (⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator g)⟩ :
      (⟨F.obj a.obj⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b.obj⟩)) hf hg).2 ?_
  have hcell : ((F.horizontalGeneratorFunctor a.obj b.obj).map α).hom.cell =
      (F.map α.hom.cell).cast (F.hMap_toPath f) (F.hMap_toPath g)
        (F.vMap_id a.obj) (F.vMap_id b.obj) :=
    F.horizontalGeneratorFunctor_map_hom_cell α
  exact hcell ▸ (Cell.cast_heq ..).symm

private theorem generator_eq_conj_eqToHom_of_map₂_heq {a b : O₁}
    {f₁ g₁ : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩} (α : f₁ ⟶ g₁)
    {f₂ g₂ : (⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩} (β : f₂ ⟶ g₂)
    (hf : F.hGenerator f₁ = f₂) (hg : F.hGenerator g₁ = g₂)
    (h : HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ α.hom) β.hom) :
    (F.horizontalGeneratorFunctor a b).map α =
      eqToHom (C := ((⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩)) hf ≫
        β ≫ eqToHom (C := ((⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩)) hg.symm := by
  subst hf hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply InducedCategory.hom_ext
  exact eq_of_heq ((mapHorizontalBicategory_map₂_generator_heq (F := F) α).symm.trans h)

include hF in
private theorem map₂_unitIso_hom_heq (a : O₁) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (R₁.unitIso a).hom)
      (R₂.unitIso (F.obj a)).hom :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (HorizontalGlobular.ext (F.hMap_id a))
    (HorizontalGlobular.ext ((F.hMap_toPath (R₁.unit a)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_unit a))))).2
    ((heq_of_eq (hF.map_unitIso_hom a)).trans (Cell.cast_heq ..))

include hF in
private theorem map₂_unitIso_inv_heq (a : O₁) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (R₁.unitIso a).inv)
      (R₂.unitIso (F.obj a)).inv :=
  Iso.inv_heq_of_hom_heq
    (I := Unit) (D := fun _ ↦ ((⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj a⟩))
    (i := ()) (j := ())
    (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map₂Iso (R₁.unitIso a))
    (R₂.unitIso (F.obj a)) rfl
    (heq_of_eq (HorizontalGlobular.ext (F.hMap_id a)))
    (heq_of_eq (HorizontalGlobular.ext ((F.hMap_toPath (R₁.unit a)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_unit a)))))
    (hF.map₂_unitIso_hom_heq a)

include hF in
private theorem map₂_mulIso_hom_heq {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b)
    (g : @Quiver.Hom O₁ H₁ b c) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (R₁.mulIso f g).hom)
      (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).hom :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (HorizontalGlobular.ext (by simp; rfl))
    (HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul f g)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul f g))))).2
    ((heq_of_eq (hF.map_mulIso_hom f g)).trans (Cell.cast_heq ..))

include hF in
private theorem map₂_mulIso_inv_heq {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b)
    (g : @Quiver.Hom O₁ H₁ b c) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (R₁.mulIso f g).inv)
      (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv :=
  Iso.inv_heq_of_hom_heq
    (I := Unit) (D := fun _ ↦ ((⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj c⟩))
    (i := ()) (j := ())
    (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map₂Iso (R₁.mulIso f g))
    (R₂.mulIso (F.hGenerator f) (F.hGenerator g)) rfl
    (heq_of_eq (HorizontalGlobular.ext (by simp; rfl)))
    (heq_of_eq (HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul f g)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul f g)))))
    (hF.map₂_mulIso_hom_heq f g)

include hF in
/-- The inverse nullary comparison is preserved after identifying its boundaries. -/
theorem map_unitIso_inv_heq (a : O₁) :
    F.map (R₁.unitIso a).inv.cell ≍ (R₂.unitIso (F.obj a)).inv.cell :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (HorizontalGlobular.ext ((F.hMap_toPath (R₁.unit a)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_unit a))))
    (HorizontalGlobular.ext (F.hMap_id a))).1 (hF.map₂_unitIso_inv_heq a)

include hF in
/-- The inverse binary comparison is preserved after identifying its boundaries. -/
theorem map_mulIso_inv_heq {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b)
    (g : @Quiver.Hom O₁ H₁ b c) :
    F.map (R₁.mulIso f g).inv.cell ≍ (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv.cell :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul f g)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul f g))))
    (HorizontalGlobular.ext (by simp; rfl))).1 (hF.map₂_mulIso_inv_heq f g)

include hF in
private theorem map₂_generator_whiskerLeft_heq {a b c : O₁}
    (f : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩)
    {g g' : (⟨b⟩ : R₁.GeneratorBicategory) ⟶ ⟨c⟩} (α : g ⟶ g') :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (f ◁ α).hom)
      (@CategoryTheory.Bicategory.whiskerLeft R₂.GeneratorBicategory _
        ⟨F.obj a⟩ ⟨F.obj b⟩ ⟨F.obj c⟩ (F.hGenerator f) (F.hGenerator g) (F.hGenerator g')
        ((F.horizontalGeneratorFunctor b c).map α)).hom := by
  let P := F.toStrictDoubleFunctor.mapHorizontalBicategory
  let p : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩ := ⟨@Quiver.Hom.toPath O₁ H₁ _ _ f⟩
  let q : (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩ :=
    ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f)⟩
  have h1 := hF.map₂_mulIso_inv_heq f g
  have h2 := (P.map₂_whisker_left_heq p α.hom).trans
    (CategoryTheory.Bicategory.whiskerLeft_heq rfl rfl rfl
      (heq_of_eq (HorizontalGlobular.ext (F.hMap_toPath f)))
      (heq_of_eq (HorizontalGlobular.ext (F.hMap_toPath g)))
      (heq_of_eq (HorizontalGlobular.ext (F.hMap_toPath g')))
      (mapHorizontalBicategory_map₂_generator_heq (F := F) (R₁ := R₁) α))
  have h3 := hF.map₂_mulIso_hom_heq f g'
  have hcomp : P.map₂ ((R₁.mulIso f g).inv ≫ p ◁ α.hom ≫ (R₁.mulIso f g').hom) ≍
      (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv ≫
        q ◁ ((F.horizontalGeneratorFunctor b c).map α).hom ≫
        (R₂.mulIso (F.hGenerator f) (F.hGenerator g')).hom := by
    have hmap := (P.map₂_comp (R₁.mulIso f g).inv (p ◁ α.hom ≫ (R₁.mulIso f g').hom)).trans
      (congrArg (P.map₂ (R₁.mulIso f g).inv ≫ ·)
        (P.map₂_comp (p ◁ α.hom) (R₁.mulIso f g').hom))
    refine (heq_of_eq hmap).trans ?_
    exact heq_comp
      (HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul f g)).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul f g))))
      (HorizontalGlobular.ext (by simp [P]; rfl))
      (HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul f g')).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul f g')))) h1
      (heq_comp
        (HorizontalGlobular.ext (by simp [P]; rfl))
        (HorizontalGlobular.ext (by simp [P]; rfl))
        (HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul f g')).trans
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul f g')))) h2 h3)
  have hL : (f ◁ α).hom = (R₁.mulIso f g).inv ≫ p ◁ α.hom ≫ (R₁.mulIso f g').hom :=
    BicategoryInductionData.whiskerLeft_hom f α
  have hR : (@CategoryTheory.Bicategory.whiskerLeft R₂.GeneratorBicategory _
      ⟨F.obj a⟩ ⟨F.obj b⟩ ⟨F.obj c⟩ (F.hGenerator f) (F.hGenerator g) (F.hGenerator g')
      ((F.horizontalGeneratorFunctor b c).map α)).hom =
      (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv ≫
        q ◁ ((F.horizontalGeneratorFunctor b c).map α).hom ≫
        (R₂.mulIso (F.hGenerator f) (F.hGenerator g')).hom :=
    BicategoryInductionData.whiskerLeft_hom (I := R₂.inductionData)
      (F.hGenerator f) ((F.horizontalGeneratorFunctor b c).map α)
  exact (heq_of_eq (congrArg P.map₂ hL)).trans (hcomp.trans (heq_of_eq hR.symm))

include hF in
private theorem map₂_generator_whiskerRight_heq {a b c : O₁}
    {f f' : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩} (α : f ⟶ f')
    (g : (⟨b⟩ : R₁.GeneratorBicategory) ⟶ ⟨c⟩) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (α ▷ g).hom)
      (@CategoryTheory.Bicategory.whiskerRight R₂.GeneratorBicategory _
        ⟨F.obj a⟩ ⟨F.obj b⟩ ⟨F.obj c⟩ (F.hGenerator f) (F.hGenerator f')
        ((F.horizontalGeneratorFunctor a b).map α) (F.hGenerator g)).hom := by
  let P := F.toStrictDoubleFunctor.mapHorizontalBicategory
  let p : (⟨b⟩ : D₁.HorizontalBicategory) ⟶ ⟨c⟩ := ⟨@Quiver.Hom.toPath O₁ H₁ _ _ g⟩
  let q : (⟨F.obj b⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj c⟩ :=
    ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator g)⟩
  have h1 := hF.map₂_mulIso_inv_heq f g
  have h2 := (P.map₂_whisker_right_heq α.hom p).trans
    (CategoryTheory.Bicategory.whiskerRight_heq rfl rfl rfl
      (heq_of_eq (HorizontalGlobular.ext (F.hMap_toPath f)))
      (heq_of_eq (HorizontalGlobular.ext (F.hMap_toPath f')))
      (heq_of_eq (HorizontalGlobular.ext (F.hMap_toPath g)))
      (mapHorizontalBicategory_map₂_generator_heq (F := F) (R₁ := R₁) α))
  have h3 := hF.map₂_mulIso_hom_heq f' g
  have hcomp : P.map₂ ((R₁.mulIso f g).inv ≫ α.hom ▷ p ≫ (R₁.mulIso f' g).hom) ≍
      (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv ≫
        ((F.horizontalGeneratorFunctor a b).map α).hom ▷ q ≫
        (R₂.mulIso (F.hGenerator f') (F.hGenerator g)).hom := by
    have hmap := (P.map₂_comp (R₁.mulIso f g).inv (α.hom ▷ p ≫ (R₁.mulIso f' g).hom)).trans
      (congrArg (P.map₂ (R₁.mulIso f g).inv ≫ ·)
        (P.map₂_comp (α.hom ▷ p) (R₁.mulIso f' g).hom))
    refine (heq_of_eq hmap).trans ?_
    exact heq_comp
      (HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul f g)).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul f g))))
      (HorizontalGlobular.ext (by simp [P]; rfl))
      (HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul f' g)).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul f' g)))) h1
      (heq_comp
        (HorizontalGlobular.ext (by simp [P]; rfl))
        (HorizontalGlobular.ext (by simp [P]; rfl))
        (HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul f' g)).trans
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul f' g)))) h2 h3)
  have hL : (α ▷ g).hom = (R₁.mulIso f g).inv ≫ α.hom ▷ p ≫ (R₁.mulIso f' g).hom :=
    BicategoryInductionData.whiskerRight_hom α g
  have hR : (@CategoryTheory.Bicategory.whiskerRight R₂.GeneratorBicategory _
      ⟨F.obj a⟩ ⟨F.obj b⟩ ⟨F.obj c⟩ (F.hGenerator f) (F.hGenerator f')
      ((F.horizontalGeneratorFunctor a b).map α) (F.hGenerator g)).hom =
      (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv ≫
        ((F.horizontalGeneratorFunctor a b).map α).hom ▷ q ≫
        (R₂.mulIso (F.hGenerator f') (F.hGenerator g)).hom :=
    BicategoryInductionData.whiskerRight_hom (I := R₂.inductionData)
      ((F.horizontalGeneratorFunctor a b).map α) (F.hGenerator g)
  exact (heq_of_eq (congrArg P.map₂ hL)).trans (hcomp.trans (heq_of_eq hR.symm))

include hF in
private theorem map₂_generator_leftUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂
        (@CategoryTheory.Bicategory.leftUnitor R₁.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).hom.hom)
      (@CategoryTheory.Bicategory.leftUnitor R₂.GeneratorBicategory _ ⟨F.obj a⟩ ⟨F.obj b⟩
        (F.hGenerator f)).hom.hom := by
  let P := F.toStrictDoubleFunctor.mapHorizontalBicategory
  let p : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩ := ⟨@Quiver.Hom.toPath O₁ H₁ _ _ f⟩
  let q : (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩ :=
    ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f)⟩
  have h1 := (hF.map₂_mulIso_inv_heq (R₁.unit a) f).trans
    (congr_arg_heq (fun k ↦ (R₂.mulIso k (F.hGenerator f)).inv) (hF.map_unit a))
  have h2 := (P.map₂_whisker_right_heq (R₁.unitIso a).inv p).trans
    (CategoryTheory.Bicategory.whiskerRight_heq rfl rfl rfl
      (heq_of_eq (HorizontalGlobular.ext ((F.hMap_toPath (R₁.unit a)).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_unit a)))))
      (heq_of_eq (HorizontalGlobular.ext (F.hMap_id a)))
      (heq_of_eq (HorizontalGlobular.ext (F.hMap_toPath f)))
      (hF.map₂_unitIso_inv_heq a))
  have h3 := (P.map₂_leftUnitor_hom_heq p).trans
    (CategoryTheory.Bicategory.leftUnitor_hom_heq rfl rfl
      (heq_of_eq (HorizontalGlobular.ext (F.hMap_toPath f))))
  have hcomp : P.map₂ ((R₁.mulIso (R₁.unit a) f).inv ≫ (R₁.unitIso a).inv ▷ p ≫ (λ_ p).hom) ≍
      (R₂.mulIso (R₂.unit (F.obj a)) (F.hGenerator f)).inv ≫
        (R₂.unitIso (F.obj a)).inv ▷ q ≫ (λ_ q).hom := by
    have hmap := (P.map₂_comp (R₁.mulIso (R₁.unit a) f).inv
        ((R₁.unitIso a).inv ▷ p ≫ (λ_ p).hom)).trans
      (congrArg (P.map₂ (R₁.mulIso (R₁.unit a) f).inv ≫ ·)
        (P.map₂_comp ((R₁.unitIso a).inv ▷ p) (λ_ p).hom))
    refine (heq_of_eq hmap).trans ?_
    exact heq_comp (HorizontalGlobular.ext (by simp [P, hF.map_mul, hF.map_unit]; rfl))
      (HorizontalGlobular.ext (by simp [P, hF.map_unit]; rfl))
      (HorizontalGlobular.ext (by simp [P, p, q]; rfl)) h1
      (heq_comp (HorizontalGlobular.ext (by simp [P, hF.map_unit]; rfl))
        (HorizontalGlobular.ext (by simp [P, p, q]; rfl))
        (HorizontalGlobular.ext (by simp [P, p, q]; rfl)) h2 h3)
  rw [BicategoryInductionData.leftUnitor_hom_hom, BicategoryInductionData.leftUnitor_hom_hom]
  exact hcomp

include hF in
/-- A representation-preserving double functor preserves the generator left unitor square,
with the mapped boundaries identified by heterogeneous equality. -/
theorem map_generator_leftUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    F.map (@CategoryTheory.Bicategory.leftUnitor R₁.GeneratorBicategory
      (inferInstance) ⟨a⟩ ⟨b⟩ f).hom.hom.cell ≍
      (@CategoryTheory.Bicategory.leftUnitor R₂.GeneratorBicategory
        (inferInstance) ⟨F.obj a⟩ ⟨F.obj b⟩ (F.hGenerator f)).hom.hom.cell :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (HorizontalGlobular.ext (by simp [hF.map_mul, hF.map_unit]; rfl))
    (HorizontalGlobular.ext (F.hMap_toPath f))).1 (hF.map₂_generator_leftUnitor_heq f)

include hF in
private theorem map₂_generator_rightUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂
        (@CategoryTheory.Bicategory.rightUnitor R₁.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).hom.hom)
      (@CategoryTheory.Bicategory.rightUnitor R₂.GeneratorBicategory _ ⟨F.obj a⟩ ⟨F.obj b⟩
        (F.hGenerator f)).hom.hom := by
  let P := F.toStrictDoubleFunctor.mapHorizontalBicategory
  let p : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩ := ⟨@Quiver.Hom.toPath O₁ H₁ _ _ f⟩
  let q : (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩ :=
    ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f)⟩
  have h1 := (hF.map₂_mulIso_inv_heq f (R₁.unit b)).trans
    (congr_arg_heq (fun k ↦ (R₂.mulIso (F.hGenerator f) k).inv) (hF.map_unit b))
  have h2 := (P.map₂_whisker_left_heq p (R₁.unitIso b).inv).trans
    (CategoryTheory.Bicategory.whiskerLeft_heq rfl rfl rfl
      (heq_of_eq (HorizontalGlobular.ext (F.hMap_toPath f)))
      (heq_of_eq (HorizontalGlobular.ext ((F.hMap_toPath (R₁.unit b)).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_unit b)))))
      (heq_of_eq (HorizontalGlobular.ext (F.hMap_id b)))
      (hF.map₂_unitIso_inv_heq b))
  have h3 := (P.map₂_rightUnitor_hom_heq p).trans
    (CategoryTheory.Bicategory.rightUnitor_hom_heq rfl rfl
      (heq_of_eq (HorizontalGlobular.ext (F.hMap_toPath f))))
  have hcomp : P.map₂ ((R₁.mulIso f (R₁.unit b)).inv ≫ p ◁ (R₁.unitIso b).inv ≫ (ρ_ p).hom) ≍
      (R₂.mulIso (F.hGenerator f) (R₂.unit (F.obj b))).inv ≫
        q ◁ (R₂.unitIso (F.obj b)).inv ≫ (ρ_ q).hom := by
    have hmap := (P.map₂_comp (R₁.mulIso f (R₁.unit b)).inv
        (p ◁ (R₁.unitIso b).inv ≫ (ρ_ p).hom)).trans
      (congrArg (P.map₂ (R₁.mulIso f (R₁.unit b)).inv ≫ ·)
        (P.map₂_comp (p ◁ (R₁.unitIso b).inv) (ρ_ p).hom))
    refine (heq_of_eq hmap).trans ?_
    exact heq_comp (HorizontalGlobular.ext (by simp [P, hF.map_mul, hF.map_unit]; rfl))
      (HorizontalGlobular.ext (by simp [P, hF.map_unit]; rfl))
      (HorizontalGlobular.ext (by simp [P, p, q]; rfl)) h1
      (heq_comp (HorizontalGlobular.ext (by simp [P, hF.map_unit]; rfl))
        (HorizontalGlobular.ext (by simp [P, p, q]; rfl))
        (HorizontalGlobular.ext (by simp [P, p, q]; rfl)) h2 h3)
  rw [BicategoryInductionData.rightUnitor_hom_hom, BicategoryInductionData.rightUnitor_hom_hom]
  exact hcomp

include hF in
/-- A representation-preserving double functor preserves the generator right unitor square,
with the mapped boundaries identified by heterogeneous equality. -/
theorem map_generator_rightUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    F.map (@CategoryTheory.Bicategory.rightUnitor R₁.GeneratorBicategory
      (inferInstance) ⟨a⟩ ⟨b⟩ f).hom.hom.cell ≍
      (@CategoryTheory.Bicategory.rightUnitor R₂.GeneratorBicategory
        (inferInstance) ⟨F.obj a⟩ ⟨F.obj b⟩ (F.hGenerator f)).hom.hom.cell :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (HorizontalGlobular.ext (by simp [hF.map_mul, hF.map_unit]; rfl))
    (HorizontalGlobular.ext (F.hMap_toPath f))).1 (hF.map₂_generator_rightUnitor_heq f)

include hF in
private theorem map₂_rightReduction_heq {a b c d : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) (h : @Quiver.Hom O₁ H₁ c d) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂
        ((D₁.hWhiskerLeft (@Quiver.Hom.toPath O₁ H₁ _ _ f)).map (R₁.mulIso g h).hom ≫
          (R₁.mulIso f (R₁.mul g h)).hom))
      ((D₂.hWhiskerLeft (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f))).map
          (R₂.mulIso (F.hGenerator g) (F.hGenerator h)).hom ≫
        (R₂.mulIso (F.hGenerator f) (R₂.mul (F.hGenerator g) (F.hGenerator h))).hom) := by
  let P := F.toStrictDoubleFunctor.mapHorizontalBicategory
  let p : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩ := ⟨@Quiver.Hom.toPath O₁ H₁ _ _ f⟩
  have h1 := (P.map₂_whisker_left_heq p (R₁.mulIso g h).hom).trans
    (CategoryTheory.Bicategory.whiskerLeft_heq rfl rfl rfl
      (heq_of_eq (HorizontalGlobular.ext (F.hMap_toPath f)))
      (heq_of_eq (HorizontalGlobular.ext (by simp [P]; rfl)))
      (heq_of_eq (HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul g h)).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul g h)))))
      (hF.map₂_mulIso_hom_heq g h))
  have h2 := (hF.map₂_mulIso_hom_heq f (R₁.mul g h)).trans
    (congr_arg_heq (fun k ↦ (R₂.mulIso (F.hGenerator f) k).hom) (hF.map_mul g h))
  have hcomp := (P.map₂_comp (p ◁ (R₁.mulIso g h).hom) (R₁.mulIso f (R₁.mul g h)).hom) ▸
    heq_comp (HorizontalGlobular.ext (by simp [P, p]; rfl))
      (HorizontalGlobular.ext (by simp [P, p, hF.map_mul]; rfl))
      (HorizontalGlobular.ext (by simp [P, hF.map_mul]; rfl)) h1 h2
  exact hcomp

include hF in
/-- A representation-preserving double functor preserves the right-associated reduction,
with the mapped boundaries identified by heterogeneous equality. -/
theorem map_rightReduction_heq {a b c d : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) (h : @Quiver.Hom O₁ H₁ c d) :
    F.map ((D₁.hWhiskerLeft (@Quiver.Hom.toPath O₁ H₁ _ _ f)).map (R₁.mulIso g h).hom ≫
      (R₁.mulIso f (R₁.mul g h)).hom).cell ≍
      ((D₂.hWhiskerLeft (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f))).map
        (R₂.mulIso (F.hGenerator g) (F.hGenerator h)).hom ≫
          (R₂.mulIso (F.hGenerator f) (R₂.mul (F.hGenerator g) (F.hGenerator h))).hom).cell :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (HorizontalGlobular.ext (by simp; rfl))
    (HorizontalGlobular.ext (by simp [hF.map_mul]; rfl))).1 (hF.map₂_rightReduction_heq f g h)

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
  simp only [Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom,
    HorizontalRepresentation.rightReductionIso_hom]
  exact (conj_eqToHom_iff_heq' _ _ _ _).2 (hF.map₂_rightReduction_heq f g h)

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

include hF in
private theorem map₂_leftReduction_heq {a b c d : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) (h : @Quiver.Hom O₁ H₁ c d) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂
        ((R₁.mulIso (R₁.mul f g) h).inv ≫
          (D₁.hWhiskerRight (@Quiver.Hom.toPath O₁ H₁ _ _ h)).map (R₁.mulIso f g).inv))
      ((R₂.mulIso (R₂.mul (F.hGenerator f) (F.hGenerator g)) (F.hGenerator h)).inv ≫
        (D₂.hWhiskerRight (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator h))).map
          (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv) := by
  let P := F.toStrictDoubleFunctor.mapHorizontalBicategory
  let r : (⟨c⟩ : D₁.HorizontalBicategory) ⟶ ⟨d⟩ := ⟨@Quiver.Hom.toPath O₁ H₁ _ _ h⟩
  have hfg : F.hGenerator (R₁.mul f g) = R₂.mul (F.hGenerator f) (F.hGenerator g) :=
    hF.map_mul f g
  have hfgh₁ : F.hGenerator (R₁.mul (R₁.mul f g) h) =
      R₂.mul (R₂.mul (F.hGenerator f) (F.hGenerator g)) (F.hGenerator h) :=
    (hF.map_mul (R₁.mul f g) h).trans (congrArg (fun k ↦ R₂.mul k (F.hGenerator h)) hfg)
  have h1 := (hF.map₂_mulIso_inv_heq (R₁.mul f g) h).trans
    (congr_arg_heq (fun k ↦ (R₂.mulIso k (F.hGenerator h)).inv) hfg)
  have h2 := (P.map₂_whisker_right_heq (R₁.mulIso f g).inv r).trans
    (CategoryTheory.Bicategory.whiskerRight_heq rfl rfl rfl
      (heq_of_eq (HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul f g)).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) hfg))))
      (heq_of_eq (HorizontalGlobular.ext (by simp [P]; rfl)))
      (heq_of_eq (HorizontalGlobular.ext (F.hMap_toPath h)))
      (hF.map₂_mulIso_inv_heq f g))
  have hcomp : P.map₂ ((R₁.mulIso (R₁.mul f g) h).inv ≫ (R₁.mulIso f g).inv ▷ r) ≍
      (R₂.mulIso (R₂.mul (F.hGenerator f) (F.hGenerator g)) (F.hGenerator h)).inv ≫
        (D₂.hWhiskerRight (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator h))).map
          (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv :=
    (heq_of_eq (P.map₂_comp (R₁.mulIso (R₁.mul f g) h).inv ((R₁.mulIso f g).inv ▷ r))).trans
      (heq_comp
        (HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul (R₁.mul f g) h)).trans
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) hfgh₁)))
        (HorizontalGlobular.ext (by simp [P, hfg]; rfl))
        (HorizontalGlobular.ext (by simp [P, r]; rfl)) h1 h2)
  exact hcomp

include hF in
private theorem map₂_generator_associator_comp_heq {a b c d : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) (h : @Quiver.Hom O₁ H₁ c d) :
    let P := F.toStrictDoubleFunctor.mapHorizontalBicategory
    let p : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩ := ⟨@Quiver.Hom.toPath O₁ H₁ _ _ f⟩
    let q : (⟨b⟩ : D₁.HorizontalBicategory) ⟶ ⟨c⟩ := ⟨@Quiver.Hom.toPath O₁ H₁ _ _ g⟩
    let r : (⟨c⟩ : D₁.HorizontalBicategory) ⟶ ⟨d⟩ := ⟨@Quiver.Hom.toPath O₁ H₁ _ _ h⟩
    let p' : (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩ :=
      ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f)⟩
    let q' : (⟨F.obj b⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj c⟩ :=
      ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator g)⟩
    let r' : (⟨F.obj c⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj d⟩ :=
      ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator h)⟩
    HEq (P.map₂
        (((R₁.mulIso (R₁.mul f g) h).inv ≫ (R₁.mulIso f g).inv ▷ r) ≫ (α_ p q r).hom ≫
          (p ◁ (R₁.mulIso g h).hom ≫ (R₁.mulIso f (R₁.mul g h)).hom)))
      (((R₂.mulIso (R₂.mul (F.hGenerator f) (F.hGenerator g)) (F.hGenerator h)).inv ≫
          (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv ▷ r') ≫
        (α_ p' q' r').hom ≫
        (p' ◁ (R₂.mulIso (F.hGenerator g) (F.hGenerator h)).hom ≫
          (R₂.mulIso (F.hGenerator f) (R₂.mul (F.hGenerator g) (F.hGenerator h))).hom)) := by
  intro P p q r p' q' r'
  have hfgh₁ : F.hGenerator (R₁.mul (R₁.mul f g) h) =
      R₂.mul (R₂.mul (F.hGenerator f) (F.hGenerator g)) (F.hGenerator h) :=
    (hF.map_mul (R₁.mul f g) h).trans
      (congrArg (fun k ↦ R₂.mul k (F.hGenerator h)) (hF.map_mul f g))
  have hfgh₂ : F.hGenerator (R₁.mul f (R₁.mul g h)) =
      R₂.mul (F.hGenerator f) (R₂.mul (F.hGenerator g) (F.hGenerator h)) :=
    (hF.map_mul f (R₁.mul g h)).trans (congrArg (R₂.mul (F.hGenerator f)) (hF.map_mul g h))
  have ha := (P.map₂_associator_hom_heq p q r).trans
    (CategoryTheory.Bicategory.associator_hom_heq rfl rfl rfl rfl
      (heq_of_eq (HorizontalGlobular.ext (F.hMap_toPath f)))
      (heq_of_eq (HorizontalGlobular.ext (F.hMap_toPath g)))
      (heq_of_eq (HorizontalGlobular.ext (F.hMap_toPath h))))
  have hmap := (P.map₂_comp ((R₁.mulIso (R₁.mul f g) h).inv ≫ (R₁.mulIso f g).inv ▷ r)
      ((α_ p q r).hom ≫ (p ◁ (R₁.mulIso g h).hom ≫ (R₁.mulIso f (R₁.mul g h)).hom))).trans
    (congrArg _ (P.map₂_comp (α_ p q r).hom
      (p ◁ (R₁.mulIso g h).hom ≫ (R₁.mulIso f (R₁.mul g h)).hom)))
  exact (heq_of_eq hmap).trans (heq_comp
    (HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul (R₁.mul f g) h)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) hfgh₁)))
    (HorizontalGlobular.ext (by simp [P, p, q, r]; rfl))
    (HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul f (R₁.mul g h))).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) hfgh₂)))
    (hF.map₂_leftReduction_heq f g h)
    (heq_comp (HorizontalGlobular.ext (by simp [P, p, q, r]; rfl))
      (HorizontalGlobular.ext (by simp [P, p, q, r]; rfl))
      (HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul f (R₁.mul g h))).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) hfgh₂)))
      ha (hF.map₂_rightReduction_heq f g h)))

include hF in
private theorem map₂_generator_associator_heq {a b c d : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) (h : @Quiver.Hom O₁ H₁ c d) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂
        (@CategoryTheory.Bicategory.associator R₁.GeneratorBicategory _
          ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom.hom)
      (@CategoryTheory.Bicategory.associator R₂.GeneratorBicategory _
        ⟨F.obj a⟩ ⟨F.obj b⟩ ⟨F.obj c⟩ ⟨F.obj d⟩
        (F.hGenerator f) (F.hGenerator g) (F.hGenerator h)).hom.hom := by
  let P := F.toStrictDoubleFunctor.mapHorizontalBicategory
  let p : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩ := ⟨@Quiver.Hom.toPath O₁ H₁ _ _ f⟩
  let q : (⟨b⟩ : D₁.HorizontalBicategory) ⟶ ⟨c⟩ := ⟨@Quiver.Hom.toPath O₁ H₁ _ _ g⟩
  let r : (⟨c⟩ : D₁.HorizontalBicategory) ⟶ ⟨d⟩ := ⟨@Quiver.Hom.toPath O₁ H₁ _ _ h⟩
  let p' : (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩ :=
    ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f)⟩
  let q' : (⟨F.obj b⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj c⟩ :=
    ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator g)⟩
  let r' : (⟨F.obj c⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj d⟩ :=
    ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator h)⟩
  rw [BicategoryInductionData.associator_hom_hom, BicategoryInductionData.associator_hom_hom]
  exact (heq_of_eq (congrArg P.map₂
      (Category.assoc (R₁.mulIso (R₁.mul f g) h).inv ((R₁.mulIso f g).inv ▷ r)
        ((α_ p q r).hom ≫ p ◁ (R₁.mulIso g h).hom ≫
          (R₁.mulIso f (R₁.mul g h)).hom)).symm)).trans
    ((hF.map₂_generator_associator_comp_heq f g h).trans (heq_of_eq
      (Category.assoc
        (R₂.mulIso (R₂.mul (F.hGenerator f) (F.hGenerator g)) (F.hGenerator h)).inv
        ((R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv ▷ r')
        ((α_ p' q' r').hom ≫ p' ◁ (R₂.mulIso (F.hGenerator g) (F.hGenerator h)).hom ≫
          (R₂.mulIso (F.hGenerator f) (R₂.mul (F.hGenerator g) (F.hGenerator h))).hom))))

include hF in
/-- A representation-preserving double functor preserves the generator associator square,
with the mapped boundaries identified by heterogeneous equality. -/
theorem map_generator_associator_heq {a b c d : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) (h : @Quiver.Hom O₁ H₁ c d) :
    F.map (@CategoryTheory.Bicategory.associator R₁.GeneratorBicategory
      (inferInstance) ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom.hom.cell ≍
      (@CategoryTheory.Bicategory.associator R₂.GeneratorBicategory
        (inferInstance) ⟨F.obj a⟩ ⟨F.obj b⟩ ⟨F.obj c⟩ ⟨F.obj d⟩
        (F.hGenerator f) (F.hGenerator g) (F.hGenerator h)).hom.hom.cell := by
  have hfg : F.hGenerator (R₁.mul f g) = R₂.mul (F.hGenerator f) (F.hGenerator g) :=
    hF.map_mul f g
  have hgh : F.hGenerator (R₁.mul g h) = R₂.mul (F.hGenerator g) (F.hGenerator h) :=
    hF.map_mul g h
  have hfgh₁ : F.hGenerator (R₁.mul (R₁.mul f g) h) =
      R₂.mul (R₂.mul (F.hGenerator f) (F.hGenerator g)) (F.hGenerator h) :=
    (hF.map_mul (R₁.mul f g) h).trans (congrArg (fun k ↦ R₂.mul k (F.hGenerator h)) hfg)
  have hfgh₂ : F.hGenerator (R₁.mul f (R₁.mul g h)) =
      R₂.mul (F.hGenerator f) (R₂.mul (F.hGenerator g) (F.hGenerator h)) :=
    (hF.map_mul f (R₁.mul g h)).trans (congrArg (R₂.mul (F.hGenerator f)) hgh)
  exact (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul (R₁.mul f g) h)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) hfgh₁)))
    (HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul f (R₁.mul g h))).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) hfgh₂)))).1
    (hF.map₂_generator_associator_heq f g h)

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
    map₂_whisker_left {_ _ _} f {_ _} α := by
      exact generator_eq_conj_eqToHom_of_map₂_heq (f ◁ α) _ (hF.map_mul f _) (hF.map_mul f _)
        (hF.map₂_generator_whiskerLeft_heq f α)
    map₂_whisker_right {_ _ _} {_ _} α g := by
      exact generator_eq_conj_eqToHom_of_map₂_heq (α ▷ g) _ (hF.map_mul _ g) (hF.map_mul _ g)
        (hF.map₂_generator_whiskerRight_heq α g)
    map₂_left_unitor {a b} f := by
      have h := generator_eq_conj_eqToHom_of_map₂_heq
        (@CategoryTheory.Bicategory.leftUnitor R₁.GeneratorBicategory _ a b f).hom
        (@CategoryTheory.Bicategory.leftUnitor R₂.GeneratorBicategory _
          ⟨F.obj a.obj⟩ ⟨F.obj b.obj⟩ (F.hGenerator f)).hom
        (by simp [hF.map_mul, hF.map_unit]) rfl (hF.map₂_generator_leftUnitor_heq f)
      simp only [eqToHom_refl, Category.comp_id] at h
      exact h
    map₂_right_unitor {a b} f := by
      have h := generator_eq_conj_eqToHom_of_map₂_heq
        (@CategoryTheory.Bicategory.rightUnitor R₁.GeneratorBicategory _ a b f).hom
        (@CategoryTheory.Bicategory.rightUnitor R₂.GeneratorBicategory _
          ⟨F.obj a.obj⟩ ⟨F.obj b.obj⟩ (F.hGenerator f)).hom
        (by simp [hF.map_mul, hF.map_unit]) rfl (hF.map₂_generator_rightUnitor_heq f)
      simp only [eqToHom_refl, Category.comp_id] at h
      exact h
    map₂_associator {a b c d} f g h := by
      exact generator_eq_conj_eqToHom_of_map₂_heq
        (@CategoryTheory.Bicategory.associator R₁.GeneratorBicategory _ a b c d f g h).hom
        (@CategoryTheory.Bicategory.associator R₂.GeneratorBicategory _
          ⟨F.obj a.obj⟩ ⟨F.obj b.obj⟩ ⟨F.obj c.obj⟩ ⟨F.obj d.obj⟩
          (F.hGenerator f) (F.hGenerator g) (F.hGenerator h)).hom
        (by simp [hF.map_mul]) (by simp [hF.map_mul]) (hF.map₂_generator_associator_heq f g h) }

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
