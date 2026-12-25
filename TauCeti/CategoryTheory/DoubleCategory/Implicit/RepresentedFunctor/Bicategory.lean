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

private theorem mapHorizontalBicategory_map_toPath (F : ImplicitDoubleFunctor D₁ D₂)
    {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    F.toStrictDoubleFunctor.mapHorizontalBicategory.map
        (HorizontalGlobular.mk (D := D₁) (@Quiver.Hom.toPath O₁ H₁ _ _ f) :
          (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩) =
      (HorizontalGlobular.mk (D := D₂) (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f)) :
        (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩) :=
  HorizontalGlobular.ext (F.hMap_toPath f)

private theorem mapHorizontalBicategory_map_toPath_eq (F : ImplicitDoubleFunctor D₁ D₂)
    {a b : O₁} {f : @Quiver.Hom O₁ H₁ a b} {g : @Quiver.Hom O₂ H₂ (F.obj a) (F.obj b)}
    (h : F.hGenerator f = g) :
    F.toStrictDoubleFunctor.mapHorizontalBicategory.map
        (HorizontalGlobular.mk (D := D₁) (@Quiver.Hom.toPath O₁ H₁ _ _ f) :
          (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩) =
      (HorizontalGlobular.mk (D := D₂) (@Quiver.Hom.toPath O₂ H₂ _ _ g) :
        (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩) := by
  subst h
  exact mapHorizontalBicategory_map_toPath F f

private theorem mapHorizontalBicategory_map_comp_eq (F : ImplicitDoubleFunctor D₁ D₂)
    {a b c : O₁} {p : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩}
    {q : (⟨b⟩ : D₁.HorizontalBicategory) ⟶ ⟨c⟩}
    {p' : (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩}
    {q' : (⟨F.obj b⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj c⟩}
    (hp : F.toStrictDoubleFunctor.mapHorizontalBicategory.map p = p')
    (hq : F.toStrictDoubleFunctor.mapHorizontalBicategory.map q = q') :
    F.toStrictDoubleFunctor.mapHorizontalBicategory.map (p ≫ q) = p' ≫ q' :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory.map_comp p q).trans (congrArg₂ (· ≫ ·) hp hq)

private theorem mapHorizontalBicategory_map_toPath_comp (F : ImplicitDoubleFunctor D₁ D₂)
    {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) :
    F.toStrictDoubleFunctor.mapHorizontalBicategory.map
        ((HorizontalGlobular.mk (D := D₁) (@Quiver.Hom.toPath O₁ H₁ _ _ f) :
            (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩) ≫
          (HorizontalGlobular.mk (D := D₁) (@Quiver.Hom.toPath O₁ H₁ _ _ g) :
            (⟨b⟩ : D₁.HorizontalBicategory) ⟶ ⟨c⟩)) =
      (HorizontalGlobular.mk (D := D₂) (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f)) :
          (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩) ≫
        (HorizontalGlobular.mk (D := D₂) (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator g)) :
          (⟨F.obj b⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj c⟩) :=
  mapHorizontalBicategory_map_comp_eq F (mapHorizontalBicategory_map_toPath F f)
    (mapHorizontalBicategory_map_toPath F g)

private theorem mapHorizontalBicategory_map_nil (F : ImplicitDoubleFunctor D₁ D₂) (a : O₁) :
    F.toStrictDoubleFunctor.mapHorizontalBicategory.map
        (HorizontalGlobular.mk (D := D₁) (edgeId (pathCategory O₁ H₁) a) :
          (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨a⟩) =
      (HorizontalGlobular.mk (D := D₂) (edgeId (pathCategory O₂ H₂) (F.obj a)) :
        (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj a⟩) :=
  HorizontalGlobular.ext (F.hMap_id a)

include hF in
private theorem mapHorizontalBicategory_map_toPath_unit (a : O₁) :
    F.toStrictDoubleFunctor.mapHorizontalBicategory.map
        (HorizontalGlobular.mk (D := D₁) (@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.unit a)) :
          (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨a⟩) =
      (HorizontalGlobular.mk (D := D₂) (@Quiver.Hom.toPath O₂ H₂ _ _ (R₂.unit (F.obj a))) :
        (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj a⟩) :=
  mapHorizontalBicategory_map_toPath_eq F (hF.map_unit a)

include hF in
private theorem mapHorizontalBicategory_map_toPath_mul {a b c : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) :
    F.toStrictDoubleFunctor.mapHorizontalBicategory.map
        (HorizontalGlobular.mk (D := D₁) (@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.mul f g)) :
          (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨c⟩) =
      (HorizontalGlobular.mk (D := D₂)
          (@Quiver.Hom.toPath O₂ H₂ _ _ (R₂.mul (F.hGenerator f) (F.hGenerator g))) :
        (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj c⟩) :=
  mapHorizontalBicategory_map_toPath_eq F (hF.map_mul f g)

private theorem mapHorizontalBicategory_map₂_generator_heq (F : ImplicitDoubleFunctor D₁ D₂)
    {a b : O₁} {f g : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩} (α : f ⟶ g) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ α.hom)
      ((F.horizontalGeneratorFunctor a b).map α).hom := by
  have hf : F.toStrictDoubleFunctor.mapHorizontalBicategory.map (R₁.inductionData.map f) =
      ⟨@Quiver.Hom.toPath O₂ H₂ _ _ ((F.horizontalGeneratorFunctor a b).obj f)⟩ :=
    mapHorizontalBicategory_map_toPath F f
  have hg : F.toStrictDoubleFunctor.mapHorizontalBicategory.map (R₁.inductionData.map g) =
      ⟨@Quiver.Hom.toPath O₂ H₂ _ _ ((F.horizontalGeneratorFunctor a b).obj g)⟩ :=
    mapHorizontalBicategory_map_toPath F g
  refine (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff hf hg).2 ?_
  dsimp only [ImplicitDoubleFunctor.horizontalGeneratorFunctor, InducedCategory.homMk_hom]
  exact (Cell.cast_heq ..).symm

private theorem horizontalGeneratorFunctor_map_eq_conj (F : ImplicitDoubleFunctor D₁ D₂)
    {a b : O₁} {f g : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩}
    {f' g' : (⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩}
    (α : f ⟶ g) (β : f' ⟶ g') (hf : F.hGenerator f = f') (hg : F.hGenerator g = g')
    (h : HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ α.hom) β.hom) :
    (F.horizontalGeneratorFunctor a b).map α =
      eqToHom (C := ((⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩)) hf ≫
        β ≫ eqToHom (C := ((⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩)) hg.symm := by
  have hf' : F.toStrictDoubleFunctor.mapHorizontalBicategory.map (R₁.inductionData.map f) =
      R₂.inductionData.map f' :=
    (mapHorizontalBicategory_map_toPath F f).trans
      (congrArg (fun x ↦ (HorizontalGlobular.mk (D := D₂) (@Quiver.Hom.toPath O₂ H₂ _ _ x) :
        (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩)) hf)
  have hg' : F.toStrictDoubleFunctor.mapHorizontalBicategory.map (R₁.inductionData.map g) =
      R₂.inductionData.map g' :=
    (mapHorizontalBicategory_map_toPath F g).trans
      (congrArg (fun x ↦ (HorizontalGlobular.mk (D := D₂) (@Quiver.Hom.toPath O₂ H₂ _ _ x) :
        (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩)) hg)
  have hcell : F.map α.hom.cell ≍ β.hom.cell :=
    (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff hf' hg').1 h
  dsimp only [HorizontalRepresentation.inductionData_obj] at f' g' hf hg β hcell ⊢
  subst hf hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply InducedCategory.hom_ext
  apply HorizontalGlobular.hom_ext
  dsimp only [ImplicitDoubleFunctor.horizontalGeneratorFunctor, InducedCategory.homMk_hom]
  exact eq_of_heq ((Cell.cast_heq ..).trans hcell)

private theorem horizontalGeneratorFunctor_map_eq_eqToHom_comp (F : ImplicitDoubleFunctor D₁ D₂)
    {a b : O₁} {f g : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩}
    {f' : (⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩}
    (α : f ⟶ g) (β : f' ⟶ F.hGenerator g) (hf : F.hGenerator f = f')
    (h : HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ α.hom) β.hom) :
    (F.horizontalGeneratorFunctor a b).map α =
      eqToHom (C := ((⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩)) hf ≫ β := by
  simpa only [eqToHom_refl, Category.comp_id] using
    horizontalGeneratorFunctor_map_eq_conj F α β hf rfl h

include hF in
private theorem map₂_unitIso_hom_heq (a : O₁) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (R₁.unitIso a).hom)
      (R₂.unitIso (F.obj a)).hom :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (mapHorizontalBicategory_map_nil F a)
    (mapHorizontalBicategory_map_toPath_unit hF a)).2
    ((heq_of_eq (hF.map_unitIso_hom a)).trans (Cell.cast_heq ..))

include hF in
private theorem map₂_unitIso_inv_heq (a : O₁) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (R₁.unitIso a).inv)
      (R₂.unitIso (F.obj a)).inv :=
  Iso.inv_heq_of_hom_heq (I := Unit)
    (D := fun _ ↦ D₂.HorizontalGlobular (F.obj a) (F.obj a)) (i := ()) (j := ())
    (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map₂Iso (R₁.unitIso a))
    (R₂.unitIso (F.obj a)) rfl
    (heq_of_eq (mapHorizontalBicategory_map_nil F a))
    (heq_of_eq (mapHorizontalBicategory_map_toPath_unit hF a))
    (hF.map₂_unitIso_hom_heq a)

include hF in
/-- The inverse nullary comparison is preserved after identifying its boundaries. -/
theorem map_unitIso_inv_heq (a : O₁) :
    F.map (R₁.unitIso a).inv.cell ≍ (R₂.unitIso (F.obj a)).inv.cell :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (mapHorizontalBicategory_map_toPath_unit hF a)
    (mapHorizontalBicategory_map_nil F a)).1
    (hF.map₂_unitIso_inv_heq a)

include hF in
private theorem map₂_mulIso_hom_heq {a b c : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (R₁.mulIso f g).hom)
      (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).hom :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (mapHorizontalBicategory_map_toPath_comp F f g)
    (mapHorizontalBicategory_map_toPath_mul hF f g)).2
    ((heq_of_eq (hF.map_mulIso_hom f g)).trans (Cell.cast_heq ..))

include hF in
private theorem map₂_mulIso_inv_heq {a b c : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (R₁.mulIso f g).inv)
      (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv :=
  Iso.inv_heq_of_hom_heq (I := Unit)
    (D := fun _ ↦ D₂.HorizontalGlobular (F.obj a) (F.obj c)) (i := ()) (j := ())
    (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map₂Iso (R₁.mulIso f g))
    (R₂.mulIso (F.hGenerator f) (F.hGenerator g)) rfl
    (heq_of_eq (mapHorizontalBicategory_map_toPath_comp F f g))
    (heq_of_eq (mapHorizontalBicategory_map_toPath_mul hF f g))
    (hF.map₂_mulIso_hom_heq f g)

include hF in
/-- The inverse binary comparison is preserved after identifying its boundaries. -/
theorem map_mulIso_inv_heq {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b)
    (g : @Quiver.Hom O₁ H₁ b c) :
    F.map (R₁.mulIso f g).inv.cell ≍ (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv.cell :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (mapHorizontalBicategory_map_toPath_mul hF f g)
    (mapHorizontalBicategory_map_toPath_comp F f g)).1
    (hF.map₂_mulIso_inv_heq f g)

include hF in
private theorem map₂_generator_whiskerLeft_heq {a b c : O₁}
    (f : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩)
    {g g' : (⟨b⟩ : R₁.GeneratorBicategory) ⟶ ⟨c⟩} (α : g ⟶ g') :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂
          (@CategoryTheory.Bicategory.whiskerLeft R₁.GeneratorBicategory inferInstance
            ⟨a⟩ ⟨b⟩ ⟨c⟩ f g g' α).hom)
      (@CategoryTheory.Bicategory.whiskerLeft R₂.GeneratorBicategory inferInstance
        ⟨F.obj a⟩ ⟨F.obj b⟩ ⟨F.obj c⟩ (F.hGenerator f)
        (F.hGenerator g) (F.hGenerator g')
        ((F.horizontalGeneratorFunctor b c).map α)).hom := by
  let MF := F.toStrictDoubleFunctor.mapHorizontalBicategory
  have h₁ := BicategoryInductionData.whiskerLeft_hom (I := R₁.inductionData) f α
  have h₂ := BicategoryInductionData.whiskerLeft_hom (I := R₂.inductionData) (F.hGenerator f)
    ((F.horizontalGeneratorFunctor b c).map α)
  refine (heq_of_eq (congrArg MF.map₂ h₁)).trans
    (Eq.recOn (motive := fun x _ ↦ HEq (MF.map₂ _) x) h₂.symm ?_)
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
  have hw := (MF.map₂_whisker_left_heq (R₁.inductionData.map f) α.hom).trans
    (CategoryTheory.Bicategory.whiskerLeft_heq rfl rfl rfl
      (heq_of_eq (mapHorizontalBicategory_map_toPath F f))
      (heq_of_eq (mapHorizontalBicategory_map_toPath F g))
      (heq_of_eq (mapHorizontalBicategory_map_toPath F g'))
      (mapHorizontalBicategory_map₂_generator_heq F α))
  exact heq_comp (mapHorizontalBicategory_map_toPath_mul hF f g)
    (mapHorizontalBicategory_map_toPath_comp F f g)
    (mapHorizontalBicategory_map_toPath_mul hF f g') (hF.map₂_mulIso_inv_heq f g)
    (heq_comp (mapHorizontalBicategory_map_toPath_comp F f g)
      (mapHorizontalBicategory_map_toPath_comp F f g')
      (mapHorizontalBicategory_map_toPath_mul hF f g') hw (hF.map₂_mulIso_hom_heq f g'))

include hF in
private theorem map₂_generator_whiskerRight_heq {a b c : O₁}
    {f f' : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩}
    (α : f ⟶ f') (g : (⟨b⟩ : R₁.GeneratorBicategory) ⟶ ⟨c⟩) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂
          (@CategoryTheory.Bicategory.whiskerRight R₁.GeneratorBicategory inferInstance
            ⟨a⟩ ⟨b⟩ ⟨c⟩ f f' α g).hom)
      (@CategoryTheory.Bicategory.whiskerRight R₂.GeneratorBicategory inferInstance
        ⟨F.obj a⟩ ⟨F.obj b⟩ ⟨F.obj c⟩ (F.hGenerator f) (F.hGenerator f')
        ((F.horizontalGeneratorFunctor a b).map α) (F.hGenerator g)).hom := by
  let MF := F.toStrictDoubleFunctor.mapHorizontalBicategory
  have h₁ := BicategoryInductionData.whiskerRight_hom (I := R₁.inductionData) α g
  have h₂ := BicategoryInductionData.whiskerRight_hom (I := R₂.inductionData)
    ((F.horizontalGeneratorFunctor a b).map α) (F.hGenerator g)
  refine (heq_of_eq (congrArg MF.map₂ h₁)).trans
    (Eq.recOn (motive := fun x _ ↦ HEq (MF.map₂ _) x) h₂.symm ?_)
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
  have hw := (MF.map₂_whisker_right_heq α.hom (R₁.inductionData.map g)).trans
    (CategoryTheory.Bicategory.whiskerRight_heq rfl rfl rfl
      (heq_of_eq (mapHorizontalBicategory_map_toPath F f))
      (heq_of_eq (mapHorizontalBicategory_map_toPath F f'))
      (heq_of_eq (mapHorizontalBicategory_map_toPath F g))
      (mapHorizontalBicategory_map₂_generator_heq F α))
  exact heq_comp (mapHorizontalBicategory_map_toPath_mul hF f g)
    (mapHorizontalBicategory_map_toPath_comp F f g)
    (mapHorizontalBicategory_map_toPath_mul hF f' g) (hF.map₂_mulIso_inv_heq f g)
    (heq_comp (mapHorizontalBicategory_map_toPath_comp F f g)
      (mapHorizontalBicategory_map_toPath_comp F f' g)
      (mapHorizontalBicategory_map_toPath_mul hF f' g) hw (hF.map₂_mulIso_hom_heq f' g))

include hF in
private theorem map₂_generator_leftUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂
          (@CategoryTheory.Bicategory.leftUnitor R₁.GeneratorBicategory
            inferInstance ⟨a⟩ ⟨b⟩ f).hom.hom)
      (@CategoryTheory.Bicategory.leftUnitor R₂.GeneratorBicategory
        inferInstance ⟨F.obj a⟩ ⟨F.obj b⟩ (F.hGenerator f)).hom.hom := by
  let MF := F.toStrictDoubleFunctor.mapHorizontalBicategory
  rw [BicategoryInductionData.leftUnitor_hom_hom (I := R₁.inductionData),
    BicategoryInductionData.leftUnitor_hom_hom (I := R₂.inductionData),
    PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
  have hm := (hF.map₂_mulIso_inv_heq (R₁.unit a) f).trans
    (congr_arg_heq (fun k ↦ (R₂.mulIso k (F.hGenerator f)).inv) (hF.map_unit a))
  have hw := (MF.map₂_whisker_right_heq (R₁.unitIso a).inv (R₁.inductionData.map f)).trans
    (CategoryTheory.Bicategory.whiskerRight_heq rfl rfl rfl
      (heq_of_eq (mapHorizontalBicategory_map_toPath_unit hF a))
      (heq_of_eq (mapHorizontalBicategory_map_nil F a))
      (heq_of_eq (mapHorizontalBicategory_map_toPath F f)) (hF.map₂_unitIso_inv_heq a))
  have hu := (MF.map₂_leftUnitor_hom_heq (R₁.inductionData.map f)).trans
    (CategoryTheory.Bicategory.leftUnitor_hom_heq rfl rfl
      (heq_of_eq (mapHorizontalBicategory_map_toPath F f)))
  have h₁ := mapHorizontalBicategory_map_toPath_eq F (g := R₂.mul (R₂.unit (F.obj a))
    (F.hGenerator f)) (by rw [hF.map_mul, hF.map_unit])
  have h₂ := mapHorizontalBicategory_map_comp_eq F
    (mapHorizontalBicategory_map_toPath_unit hF a) (mapHorizontalBicategory_map_toPath F f)
  have h₃ := mapHorizontalBicategory_map_comp_eq F
    (mapHorizontalBicategory_map_nil F a) (mapHorizontalBicategory_map_toPath F f)
  exact heq_comp h₁ h₂ (mapHorizontalBicategory_map_toPath F f) hm
    (heq_comp h₂ h₃ (mapHorizontalBicategory_map_toPath F f) hw hu)

include hF in
/-- A representation-preserving double functor preserves the generator left unitor square,
with the mapped boundaries identified by heterogeneous equality. -/
theorem map_generator_leftUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    F.map (@CategoryTheory.Bicategory.leftUnitor R₁.GeneratorBicategory
      (inferInstance) ⟨a⟩ ⟨b⟩ f).hom.hom.cell ≍
      (@CategoryTheory.Bicategory.leftUnitor R₂.GeneratorBicategory
        (inferInstance) ⟨F.obj a⟩ ⟨F.obj b⟩ (F.hGenerator f)).hom.hom.cell :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (mapHorizontalBicategory_map_toPath_eq F (f := R₁.mul (R₁.unit a) f)
      (g := R₂.mul (R₂.unit (F.obj a)) (F.hGenerator f)) (by rw [hF.map_mul, hF.map_unit]))
    (mapHorizontalBicategory_map_toPath F f)).1
    (hF.map₂_generator_leftUnitor_heq f)

include hF in
private theorem map₂_generator_rightUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂
          (@CategoryTheory.Bicategory.rightUnitor R₁.GeneratorBicategory
            inferInstance ⟨a⟩ ⟨b⟩ f).hom.hom)
      (@CategoryTheory.Bicategory.rightUnitor R₂.GeneratorBicategory
        inferInstance ⟨F.obj a⟩ ⟨F.obj b⟩ (F.hGenerator f)).hom.hom := by
  let MF := F.toStrictDoubleFunctor.mapHorizontalBicategory
  rw [BicategoryInductionData.rightUnitor_hom_hom (I := R₁.inductionData),
    BicategoryInductionData.rightUnitor_hom_hom (I := R₂.inductionData),
    PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
  have hm := (hF.map₂_mulIso_inv_heq f (R₁.unit b)).trans
    (congr_arg_heq (fun k ↦ (R₂.mulIso (F.hGenerator f) k).inv) (hF.map_unit b))
  have hw := (MF.map₂_whisker_left_heq (R₁.inductionData.map f) (R₁.unitIso b).inv).trans
    (CategoryTheory.Bicategory.whiskerLeft_heq rfl rfl rfl
      (heq_of_eq (mapHorizontalBicategory_map_toPath F f))
      (heq_of_eq (mapHorizontalBicategory_map_toPath_unit hF b))
      (heq_of_eq (mapHorizontalBicategory_map_nil F b)) (hF.map₂_unitIso_inv_heq b))
  have hu := (MF.map₂_rightUnitor_hom_heq (R₁.inductionData.map f)).trans
    (CategoryTheory.Bicategory.rightUnitor_hom_heq rfl rfl
      (heq_of_eq (mapHorizontalBicategory_map_toPath F f)))
  have h₁ := mapHorizontalBicategory_map_toPath_eq F (f := R₁.mul f (R₁.unit b))
    (g := R₂.mul (F.hGenerator f) (R₂.unit (F.obj b))) (by rw [hF.map_mul, hF.map_unit])
  have h₂ := mapHorizontalBicategory_map_comp_eq F
    (mapHorizontalBicategory_map_toPath F f) (mapHorizontalBicategory_map_toPath_unit hF b)
  have h₃ := mapHorizontalBicategory_map_comp_eq F
    (mapHorizontalBicategory_map_toPath F f) (mapHorizontalBicategory_map_nil F b)
  exact heq_comp h₁ h₂ (mapHorizontalBicategory_map_toPath F f) hm
    (heq_comp h₂ h₃ (mapHorizontalBicategory_map_toPath F f) hw hu)

include hF in
/-- A representation-preserving double functor preserves the generator right unitor square,
with the mapped boundaries identified by heterogeneous equality. -/
theorem map_generator_rightUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    F.map (@CategoryTheory.Bicategory.rightUnitor R₁.GeneratorBicategory
      (inferInstance) ⟨a⟩ ⟨b⟩ f).hom.hom.cell ≍
      (@CategoryTheory.Bicategory.rightUnitor R₂.GeneratorBicategory
        (inferInstance) ⟨F.obj a⟩ ⟨F.obj b⟩ (F.hGenerator f)).hom.hom.cell :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (mapHorizontalBicategory_map_toPath_eq F (f := R₁.mul f (R₁.unit b))
      (g := R₂.mul (F.hGenerator f) (R₂.unit (F.obj b))) (by rw [hF.map_mul, hF.map_unit]))
    (mapHorizontalBicategory_map_toPath F f)).1
    (hF.map₂_generator_rightUnitor_heq f)

include hF in
private theorem map₂_rightReduction_heq {a b c d : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) (h : @Quiver.Hom O₁ H₁ c d) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂
          (R₁.rightReductionIso f g h).hom)
      (R₂.rightReductionIso (F.hGenerator f) (F.hGenerator g) (F.hGenerator h)).hom := by
  let := H₁; let := H₂
  let MF := F.toStrictDoubleFunctor.mapHorizontalBicategory
  let p := R₁.inductionData.map f
  let p' := R₂.inductionData.map (F.hGenerator f)
  have hw := (MF.map₂_whisker_left_heq p (R₁.mulIso g h).hom).trans
    (CategoryTheory.Bicategory.whiskerLeft_heq rfl rfl rfl
      (heq_of_eq (mapHorizontalBicategory_map_toPath F f))
      (heq_of_eq (mapHorizontalBicategory_map_toPath_comp F g h))
      (heq_of_eq (mapHorizontalBicategory_map_toPath_mul hF g h)) (hF.map₂_mulIso_hom_heq g h))
  have hm := (hF.map₂_mulIso_hom_heq f (R₁.mul g h)).trans
    (congr_arg_heq (fun k ↦ (R₂.mulIso (F.hGenerator f) k).hom) (hF.map_mul g h))
  have hcomp := heq_comp
    (mapHorizontalBicategory_map_comp_eq F (mapHorizontalBicategory_map_toPath F f)
      (mapHorizontalBicategory_map_toPath_comp F g h))
    (mapHorizontalBicategory_map_comp_eq F (mapHorizontalBicategory_map_toPath F f)
      (mapHorizontalBicategory_map_toPath_mul hF g h))
    (mapHorizontalBicategory_map_toPath_eq F (g := R₂.mul (F.hGenerator f)
      (R₂.mul (F.hGenerator g) (F.hGenerator h))) (by simp only [hF.map_mul])) hw hm
  have h₁ : MF.map₂ (R₁.rightReductionIso f g h).hom =
      MF.map₂ (p ◁ (R₁.mulIso g h).hom) ≫ MF.map₂ (R₁.mulIso f (R₁.mul g h)).hom :=
    (congrArg MF.map₂ (HorizontalRepresentation.rightReductionIso_hom ..)).trans
      (MF.map₂_comp (p ◁ (R₁.mulIso g h).hom) (R₁.mulIso f (R₁.mul g h)).hom)
  have h₂ : (R₂.rightReductionIso (F.hGenerator f) (F.hGenerator g) (F.hGenerator h)).hom =
      (p' ◁ (R₂.mulIso (F.hGenerator g) (F.hGenerator h)).hom) ≫
        (R₂.mulIso (F.hGenerator f) (R₂.mul (F.hGenerator g) (F.hGenerator h))).hom :=
    HorizontalRepresentation.rightReductionIso_hom ..
  exact (heq_of_eq h₁).trans (hcomp.trans (heq_of_eq h₂.symm))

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
  let := H₁; let := H₂
  have hh := hF.map₂_rightReduction_heq f g h
  rw [HorizontalRepresentation.rightReductionIso_hom,
    HorizontalRepresentation.rightReductionIso_hom] at hh
  exact (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (mapHorizontalBicategory_map_comp_eq F (mapHorizontalBicategory_map_toPath F f)
      (mapHorizontalBicategory_map_toPath_comp F g h))
    (mapHorizontalBicategory_map_toPath_eq F (f := R₁.mul f (R₁.mul g h))
      (g := R₂.mul (F.hGenerator f) (R₂.mul (F.hGenerator g) (F.hGenerator h)))
      (by simp only [hF.map_mul]))).1 hh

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
  let := H₁; let := H₂
  apply Iso.ext
  simp only [Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom]
  exact (conj_eqToHom_iff_heq' _ _
    (mapHorizontalBicategory_map_comp_eq F (mapHorizontalBicategory_map_toPath F f)
      (mapHorizontalBicategory_map_toPath_comp F g h))
    (mapHorizontalBicategory_map_toPath_eq F (f := R₁.mul f (R₁.mul g h))
      (g := R₂.mul (F.hGenerator f) (R₂.mul (F.hGenerator g) (F.hGenerator h)))
      (by simp only [hF.map_mul])).symm).2 (hF.map₂_rightReduction_heq f g h)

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
private theorem map₂_generator_associator_heq {a b c d : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) (h : @Quiver.Hom O₁ H₁ c d) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂
          (@CategoryTheory.Bicategory.associator R₁.GeneratorBicategory
            inferInstance ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom.hom)
      (@CategoryTheory.Bicategory.associator R₂.GeneratorBicategory
        inferInstance ⟨F.obj a⟩ ⟨F.obj b⟩ ⟨F.obj c⟩ ⟨F.obj d⟩
        (F.hGenerator f) (F.hGenerator g) (F.hGenerator h)).hom.hom := by
  let MF := F.toStrictDoubleFunctor.mapHorizontalBicategory
  rw [BicategoryInductionData.associator_hom_hom (I := R₁.inductionData),
    BicategoryInductionData.associator_hom_hom (I := R₂.inductionData)]
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
  have hm₁ := (hF.map₂_mulIso_inv_heq (R₁.mul f g) h).trans
    (congr_arg_heq (fun k ↦ (R₂.mulIso k (F.hGenerator h)).inv) (hF.map_mul f g))
  have hw₁ := (MF.map₂_whisker_right_heq (R₁.mulIso f g).inv (R₁.inductionData.map h)).trans
    (CategoryTheory.Bicategory.whiskerRight_heq rfl rfl rfl
      (heq_of_eq (mapHorizontalBicategory_map_toPath_mul hF f g))
      (heq_of_eq (mapHorizontalBicategory_map_toPath_comp F f g))
      (heq_of_eq (mapHorizontalBicategory_map_toPath F h)) (hF.map₂_mulIso_inv_heq f g))
  have ha := (MF.map₂_associator_hom_heq (R₁.inductionData.map f)
      (R₁.inductionData.map g) (R₁.inductionData.map h)).trans
    (CategoryTheory.Bicategory.associator_hom_heq rfl rfl rfl rfl
      (heq_of_eq (mapHorizontalBicategory_map_toPath F f))
      (heq_of_eq (mapHorizontalBicategory_map_toPath F g))
      (heq_of_eq (mapHorizontalBicategory_map_toPath F h)))
  have hr := hF.map₂_rightReduction_heq f g h
  rw [HorizontalRepresentation.rightReductionIso_hom,
    HorizontalRepresentation.rightReductionIso_hom] at hr
  have hsrc := mapHorizontalBicategory_map_toPath_eq F (f := R₁.mul (R₁.mul f g) h)
    (g := R₂.mul (R₂.mul (F.hGenerator f) (F.hGenerator g)) (F.hGenerator h))
    (by simp only [hF.map_mul])
  have htgt := mapHorizontalBicategory_map_toPath_eq F (f := R₁.mul f (R₁.mul g h))
    (g := R₂.mul (F.hGenerator f) (R₂.mul (F.hGenerator g) (F.hGenerator h)))
    (by simp only [hF.map_mul])
  have h₁ := mapHorizontalBicategory_map_comp_eq F
    (mapHorizontalBicategory_map_toPath_mul hF f g) (mapHorizontalBicategory_map_toPath F h)
  have h₂ := mapHorizontalBicategory_map_comp_eq F
    (mapHorizontalBicategory_map_toPath_comp F f g) (mapHorizontalBicategory_map_toPath F h)
  have h₃ := mapHorizontalBicategory_map_comp_eq F
    (mapHorizontalBicategory_map_toPath F f) (mapHorizontalBicategory_map_toPath_comp F g h)
  exact heq_comp hsrc h₁ htgt hm₁
    (heq_comp h₁ h₂ htgt hw₁ (heq_comp h₂ h₃ htgt ha hr))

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
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (mapHorizontalBicategory_map_toPath_eq F (f := R₁.mul (R₁.mul f g) h)
      (g := R₂.mul (R₂.mul (F.hGenerator f) (F.hGenerator g)) (F.hGenerator h))
      (by simp only [hF.map_mul]))
    (mapHorizontalBicategory_map_toPath_eq F (f := R₁.mul f (R₁.mul g h))
      (g := R₂.mul (F.hGenerator f) (R₂.mul (F.hGenerator g) (F.hGenerator h)))
      (by simp only [hF.map_mul]))).1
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
      exact horizontalGeneratorFunctor_map_eq_conj F (f ◁ α) _ (hF.map_mul f _) (hF.map_mul f _)
        (hF.map₂_generator_whiskerLeft_heq f α)
    map₂_whisker_right {_ _ _} {_ _} α g := by
      exact horizontalGeneratorFunctor_map_eq_conj F (α ▷ g) _ (hF.map_mul _ g) (hF.map_mul _ g)
        (hF.map₂_generator_whiskerRight_heq α g)
    map₂_left_unitor {_ _} f := by
      exact horizontalGeneratorFunctor_map_eq_eqToHom_comp F _ _
        (by
          simp only [CategoryStruct.comp, CategoryStruct.id,
            HorizontalRepresentation.inductionData_mul,
            HorizontalRepresentation.inductionData_unit, hF.map_mul, hF.map_unit])
        (hF.map₂_generator_leftUnitor_heq f)
    map₂_right_unitor {_ _} f := by
      exact horizontalGeneratorFunctor_map_eq_eqToHom_comp F _ _
        (by
          simp only [CategoryStruct.comp, CategoryStruct.id,
            HorizontalRepresentation.inductionData_mul,
            HorizontalRepresentation.inductionData_unit, hF.map_mul, hF.map_unit])
        (hF.map₂_generator_rightUnitor_heq f)
    map₂_associator {_ _ _ _} f g h := by
      exact horizontalGeneratorFunctor_map_eq_conj F _ _
        (by
          simp only [BicategoryInductionData.comp_eq,
            HorizontalRepresentation.inductionData_mul, hF.map_mul])
        (by
          simp only [BicategoryInductionData.comp_eq,
            HorizontalRepresentation.inductionData_mul, hF.map_mul])
        (hF.map₂_generator_associator_heq f g h) }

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
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    exact congr_arg_heq (fun K ↦ K.map α)
      (F.toImplicitDoubleFunctor.comp_verticalGeneratorFunctor G.toImplicitDoubleFunctor
        a.obj b.obj)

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
