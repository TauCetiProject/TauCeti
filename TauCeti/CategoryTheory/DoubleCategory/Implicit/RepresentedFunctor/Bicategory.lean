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

private theorem map_singleton_eq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    F.toStrictDoubleFunctor.mapHorizontalBicategory.map
        (⟨@Quiver.Hom.toPath O₁ H₁ _ _ f⟩ : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩) =
      (⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f)⟩ :
        (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩) :=
  HorizontalGlobular.ext (F.hMap_toPath f)

private theorem map_eq_of_edge_eq {a b : O₁}
    {p : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩}
    {q : (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩}
    (h : F.hMap p.edge = q.edge) :
    F.toStrictDoubleFunctor.mapHorizontalBicategory.map p = q :=
  HorizontalGlobular.ext h

private theorem map₂_comp_heq
    {a b : D₁.HorizontalBicategory} {p q r : a ⟶ b}
    {p' q' r' : F.toStrictDoubleFunctor.mapHorizontalBicategory.obj a ⟶
      F.toStrictDoubleFunctor.mapHorizontalBicategory.obj b}
    {α₁ : p ⟶ q} {β₁ : q ⟶ r} {α₂ : p' ⟶ q'} {β₂ : q' ⟶ r'}
    (hp : F.toStrictDoubleFunctor.mapHorizontalBicategory.map p = p')
    (hq : F.toStrictDoubleFunctor.mapHorizontalBicategory.map q = q')
    (hr : F.toStrictDoubleFunctor.mapHorizontalBicategory.map r = r')
    (hα : HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ α₁) α₂)
    (hβ : HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ β₁) β₂) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (α₁ ≫ β₁)) (α₂ ≫ β₂) := by
  subst hp hq hr
  rw [PrelaxFunctor.map₂_comp, eq_of_heq hα, eq_of_heq hβ]

private theorem map₂_whiskerLeft_heq
    {a b c : D₁.HorizontalBicategory} (f : a ⟶ b) {g h : b ⟶ c}
    {f' : F.toStrictDoubleFunctor.mapHorizontalBicategory.obj a ⟶
      F.toStrictDoubleFunctor.mapHorizontalBicategory.obj b}
    {g' h' : F.toStrictDoubleFunctor.mapHorizontalBicategory.obj b ⟶
      F.toStrictDoubleFunctor.mapHorizontalBicategory.obj c}
    {α₁ : g ⟶ h} {α₂ : g' ⟶ h'}
    (hf : F.toStrictDoubleFunctor.mapHorizontalBicategory.map f = f')
    (hg : F.toStrictDoubleFunctor.mapHorizontalBicategory.map g = g')
    (hh : F.toStrictDoubleFunctor.mapHorizontalBicategory.map h = h')
    (hα : HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ α₁) α₂) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (f ◁ α₁)) (f' ◁ α₂) := by
  subst hf hg hh
  rw [← eq_of_heq hα]
  exact F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂_whisker_left_heq f α₁

private theorem map₂_whiskerRight_heq
    {a b c : D₁.HorizontalBicategory} {f g : a ⟶ b} (h : b ⟶ c)
    {f' g' : F.toStrictDoubleFunctor.mapHorizontalBicategory.obj a ⟶
      F.toStrictDoubleFunctor.mapHorizontalBicategory.obj b}
    {h' : F.toStrictDoubleFunctor.mapHorizontalBicategory.obj b ⟶
      F.toStrictDoubleFunctor.mapHorizontalBicategory.obj c}
    {α₁ : f ⟶ g} {α₂ : f' ⟶ g'}
    (hf : F.toStrictDoubleFunctor.mapHorizontalBicategory.map f = f')
    (hg : F.toStrictDoubleFunctor.mapHorizontalBicategory.map g = g')
    (hh : F.toStrictDoubleFunctor.mapHorizontalBicategory.map h = h')
    (hα : HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ α₁) α₂) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (α₁ ▷ h)) (α₂ ▷ h') := by
  subst hf hg hh
  rw [← eq_of_heq hα]
  exact F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂_whisker_right_heq α₁ h

private theorem map₂_iso_inv_heq
    {a b : D₁.HorizontalBicategory} {p₁ q₁ : a ⟶ b}
    {p₂ q₂ : F.toStrictDoubleFunctor.mapHorizontalBicategory.obj a ⟶
      F.toStrictDoubleFunctor.mapHorizontalBicategory.obj b}
    (e₁ : p₁ ≅ q₁) (e₂ : p₂ ≅ q₂)
    (hp : F.toStrictDoubleFunctor.mapHorizontalBicategory.map p₁ = p₂)
    (hq : F.toStrictDoubleFunctor.mapHorizontalBicategory.map q₁ = q₂)
    (h : HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ e₁.hom) e₂.hom) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ e₁.inv) e₂.inv := by
  subst hp hq
  exact heq_of_eq (congrArg Iso.inv
    (Iso.ext (α := F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.map₂Iso e₁)
      (β := e₂) (eq_of_heq h)))

include hF in
private theorem map₂_unitIso_inv_heq (a : O₁) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (R₁.unitIso a).inv)
      (R₂.unitIso (F.obj a)).inv :=
  map₂_iso_inv_heq (R₁.unitIso a) (R₂.unitIso (F.obj a))
    (map_eq_of_edge_eq (by simp))
    (map_eq_of_edge_eq (by simp [hF.map_unit]))
    ((F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
        (map_eq_of_edge_eq (by simp))
        (map_eq_of_edge_eq (by simp [hF.map_unit]))).2
      ((heq_of_eq (hF.map_unitIso_hom a)).trans (Cell.cast_heq ..)))

include hF in
/-- The inverse nullary comparison is preserved after identifying its boundaries. -/
theorem map_unitIso_inv_heq (a : O₁) :
    F.map (R₁.unitIso a).inv.cell ≍ (R₂.unitIso (F.obj a)).inv.cell :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (map_eq_of_edge_eq (by simp [hF.map_unit]))
    (map_eq_of_edge_eq (by simp))).1 (hF.map₂_unitIso_inv_heq a)

include hF in
private theorem map₂_mulIso_hom_heq {a b c : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (R₁.mulIso f g).hom)
      (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).hom :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
      (map_eq_of_edge_eq (by simp))
      (map_eq_of_edge_eq (by simp [hF.map_mul]))).2
    ((heq_of_eq (hF.map_mulIso_hom f g)).trans (Cell.cast_heq ..))

include hF in
private theorem map₂_mulIso_inv_heq {a b c : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (R₁.mulIso f g).inv)
      (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv :=
  map₂_iso_inv_heq (R₁.mulIso f g) (R₂.mulIso (F.hGenerator f) (F.hGenerator g))
    (map_eq_of_edge_eq (by simp))
    (map_eq_of_edge_eq (by simp [hF.map_mul]))
    (hF.map₂_mulIso_hom_heq f g)

include hF in
/-- The inverse binary comparison is preserved after identifying its boundaries. -/
theorem map_mulIso_inv_heq {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b)
    (g : @Quiver.Hom O₁ H₁ b c) :
    F.map (R₁.mulIso f g).inv.cell ≍ (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv.cell :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (map_eq_of_edge_eq (by simp [hF.map_mul]))
    (map_eq_of_edge_eq (by simp))).1
    (hF.map₂_mulIso_inv_heq f g)

private theorem horizontalGeneratorFunctor_map_eq_conj_eqToHom {a b : O₁}
    {f g : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩} (α : f ⟶ g)
    {f' g' : (⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩} (β : f' ⟶ g')
    (hf : F.hGenerator f = f') (hg : F.hGenerator g = g')
    (h : HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ α.hom) β.hom) :
    (F.horizontalGeneratorFunctor a b).map α =
      eqToHom (C := ((⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩)) hf ≫
        β ≫
        eqToHom (C := ((⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩)) hg.symm := by
  subst hf hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply InducedCategory.hom_ext
  apply HorizontalGlobular.hom_ext
  refine eq_of_heq ((Cell.cast_heq ..).trans ?_)
  exact (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (map_singleton_eq (F := F) f) (map_singleton_eq (F := F) g)).1 h

include hF in
private theorem map₂_generator_whiskerLeft_heq {a b c : O₁}
    (f : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩)
    {g g' : (⟨b⟩ : R₁.GeneratorBicategory) ⟶ ⟨c⟩} (α : g ⟶ g') :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (f ◁ α).hom)
      (@CategoryTheory.Bicategory.whiskerLeft R₂.GeneratorBicategory _ ⟨F.obj a⟩ ⟨F.obj b⟩
        ⟨F.obj c⟩ (F.hGenerator f) (F.hGenerator g) (F.hGenerator g')
        ((F.horizontalGeneratorFunctor b c).map α)).hom := by
  have hα : HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ α.hom)
      ((F.horizontalGeneratorFunctor b c).map α).hom :=
    (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
      (map_singleton_eq (F := F) g) (map_singleton_eq (F := F) g')).2
      (Cell.cast_heq ..).symm
  have hR := @BicategoryInductionData.whiskerLeft_hom D₂.HorizontalBicategory _ O₂ H₂
    R₂.inductionData ⟨F.obj a⟩ ⟨F.obj b⟩ ⟨F.obj c⟩
    (F.hGenerator f) (F.hGenerator g) (F.hGenerator g')
    ((F.horizontalGeneratorFunctor b c).map α)
  rw [BicategoryInductionData.whiskerLeft_hom, hR]
  dsimp only [HorizontalRepresentation.inductionData, CategoryStruct.comp,
    Iso.symm_hom, Iso.symm_inv]
  exact map₂_comp_heq
    (map_eq_of_edge_eq (by simp [hF.map_mul]))
    (map_eq_of_edge_eq (by simp))
    (map_eq_of_edge_eq (by simp [hF.map_mul]))
    (hF.map₂_mulIso_inv_heq f g)
    (map₂_comp_heq
      (map_eq_of_edge_eq (by simp))
      (map_eq_of_edge_eq (by simp))
      (map_eq_of_edge_eq (by simp [hF.map_mul]))
      (map₂_whiskerLeft_heq _
        (map_singleton_eq (F := F) f)
        (map_singleton_eq (F := F) g)
        (map_singleton_eq (F := F) g') hα)
      (hF.map₂_mulIso_hom_heq f g'))

include hF in
private theorem map₂_generator_whiskerRight_heq {a b c : O₁}
    {f f' : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩}
    (α : f ⟶ f') (g : (⟨b⟩ : R₁.GeneratorBicategory) ⟶ ⟨c⟩) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (α ▷ g).hom)
      (@CategoryTheory.Bicategory.whiskerRight R₂.GeneratorBicategory _ ⟨F.obj a⟩ ⟨F.obj b⟩
        ⟨F.obj c⟩ (F.hGenerator f) (F.hGenerator f')
        ((F.horizontalGeneratorFunctor a b).map α) (F.hGenerator g)).hom := by
  have hα : HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ α.hom)
      ((F.horizontalGeneratorFunctor a b).map α).hom :=
    (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
      (map_singleton_eq (F := F) f) (map_singleton_eq (F := F) f')).2
      (Cell.cast_heq ..).symm
  have hR := @BicategoryInductionData.whiskerRight_hom D₂.HorizontalBicategory _ O₂ H₂
    R₂.inductionData ⟨F.obj a⟩ ⟨F.obj b⟩ ⟨F.obj c⟩
    (F.hGenerator f) (F.hGenerator f')
    ((F.horizontalGeneratorFunctor a b).map α) (F.hGenerator g)
  rw [BicategoryInductionData.whiskerRight_hom, hR]
  dsimp only [HorizontalRepresentation.inductionData, CategoryStruct.comp,
    Iso.symm_hom, Iso.symm_inv]
  exact map₂_comp_heq
    (map_eq_of_edge_eq (by simp [hF.map_mul]))
    (map_eq_of_edge_eq (by simp))
    (map_eq_of_edge_eq (by simp [hF.map_mul]))
    (hF.map₂_mulIso_inv_heq f g)
    (map₂_comp_heq
      (map_eq_of_edge_eq (by simp))
      (map_eq_of_edge_eq (by simp))
      (map_eq_of_edge_eq (by simp [hF.map_mul]))
      (map₂_whiskerRight_heq _
        (map_singleton_eq (F := F) f)
        (map_singleton_eq (F := F) f')
        (map_singleton_eq (F := F) g) hα)
      (hF.map₂_mulIso_hom_heq f' g))

include hF in
private theorem map₂_generator_leftUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂
          (@CategoryTheory.Bicategory.leftUnitor R₁.GeneratorBicategory
            inferInstance ⟨a⟩ ⟨b⟩ f).hom.hom)
      (@CategoryTheory.Bicategory.leftUnitor R₂.GeneratorBicategory
        inferInstance ⟨F.obj a⟩ ⟨F.obj b⟩ (F.hGenerator f)).hom.hom := by
  rw [BicategoryInductionData.leftUnitor_hom_hom, BicategoryInductionData.leftUnitor_hom_hom]
  dsimp only [HorizontalRepresentation.inductionData, CategoryStruct.id, CategoryStruct.comp,
    Iso.symm_hom]
  exact map₂_comp_heq
    (map_eq_of_edge_eq (by simp [hF.map_mul, hF.map_unit]))
    (map_eq_of_edge_eq (by simp [hF.map_unit]))
    (map_singleton_eq (F := F) f)
    ((hF.map₂_mulIso_inv_heq (R₁.unit a) f).trans
      (congr_arg_heq (fun k ↦ (R₂.mulIso k (F.hGenerator f)).inv) (hF.map_unit a)))
    (map₂_comp_heq
      (map_eq_of_edge_eq (by simp [hF.map_unit]))
      (map_eq_of_edge_eq (by simp))
      (map_singleton_eq (F := F) f)
      (map₂_whiskerRight_heq _
        (map_eq_of_edge_eq (by simp [hF.map_unit]))
        (map_eq_of_edge_eq (by simp))
        (map_singleton_eq (F := F) f) (hF.map₂_unitIso_inv_heq a))
      ((F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂_leftUnitor_hom_heq _).trans
        (congr_arg_heq (fun x ↦ (λ_ x).hom) (map_singleton_eq (F := F) f))))

include hF in
/-- A representation-preserving double functor preserves the generator left unitor square,
with the mapped boundaries identified by heterogeneous equality. -/
theorem map_generator_leftUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    F.map (@CategoryTheory.Bicategory.leftUnitor R₁.GeneratorBicategory
      (inferInstance) ⟨a⟩ ⟨b⟩ f).hom.hom.cell ≍
      (@CategoryTheory.Bicategory.leftUnitor R₂.GeneratorBicategory
        (inferInstance) ⟨F.obj a⟩ ⟨F.obj b⟩ (F.hGenerator f)).hom.hom.cell :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (map_eq_of_edge_eq (by simp [hF.map_mul, hF.map_unit]))
    (map_singleton_eq (F := F) f)).1 (hF.map₂_generator_leftUnitor_heq f)

include hF in
private theorem map₂_generator_rightUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂
          (@CategoryTheory.Bicategory.rightUnitor R₁.GeneratorBicategory
            inferInstance ⟨a⟩ ⟨b⟩ f).hom.hom)
      (@CategoryTheory.Bicategory.rightUnitor R₂.GeneratorBicategory
        inferInstance ⟨F.obj a⟩ ⟨F.obj b⟩ (F.hGenerator f)).hom.hom := by
  rw [BicategoryInductionData.rightUnitor_hom_hom, BicategoryInductionData.rightUnitor_hom_hom]
  dsimp only [HorizontalRepresentation.inductionData, CategoryStruct.id, CategoryStruct.comp,
    Iso.symm_hom]
  exact map₂_comp_heq
    (map_eq_of_edge_eq (by simp [hF.map_mul, hF.map_unit]))
    (map_eq_of_edge_eq (by simp [hF.map_unit]))
    (map_singleton_eq (F := F) f)
    ((hF.map₂_mulIso_inv_heq f (R₁.unit b)).trans
      (congr_arg_heq (fun k ↦ (R₂.mulIso (F.hGenerator f) k).inv) (hF.map_unit b)))
    (map₂_comp_heq
      (map_eq_of_edge_eq (by simp [hF.map_unit]))
      (map_eq_of_edge_eq (by simp))
      (map_singleton_eq (F := F) f)
      (map₂_whiskerLeft_heq _
        (map_singleton_eq (F := F) f)
        (map_eq_of_edge_eq (by simp [hF.map_unit]))
        (map_eq_of_edge_eq (by simp)) (hF.map₂_unitIso_inv_heq b))
      ((F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂_rightUnitor_hom_heq _).trans
        (congr_arg_heq (fun x ↦ (ρ_ x).hom) (map_singleton_eq (F := F) f))))

include hF in
/-- A representation-preserving double functor preserves the generator right unitor square,
with the mapped boundaries identified by heterogeneous equality. -/
theorem map_generator_rightUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    F.map (@CategoryTheory.Bicategory.rightUnitor R₁.GeneratorBicategory
      (inferInstance) ⟨a⟩ ⟨b⟩ f).hom.hom.cell ≍
      (@CategoryTheory.Bicategory.rightUnitor R₂.GeneratorBicategory
        (inferInstance) ⟨F.obj a⟩ ⟨F.obj b⟩ (F.hGenerator f)).hom.hom.cell :=
  (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (map_eq_of_edge_eq (by simp [hF.map_mul, hF.map_unit]))
    (map_singleton_eq (F := F) f)).1 (hF.map₂_generator_rightUnitor_heq f)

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
  simp only [Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom,
    StrictDoubleFunctor.horizontalGlobularFunctor_map_cell,
    HorizontalGlobular.eqToHom_comp_eqToHom_cell]
  have hr : F.map (R₁.rightReductionIso f g h).hom.cell ≍
      (R₂.rightReductionIso (F.hGenerator f) (F.hGenerator g) (F.hGenerator h)).hom.cell := by
    rw [HorizontalRepresentation.rightReductionIso_hom,
      HorizontalRepresentation.rightReductionIso_hom]
    exact hF.map_rightReduction_heq f g h
  exact eq_of_heq ((Cell.cast_heq ..).trans (hr.trans (Cell.cast_heq ..).symm))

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
  rw [BicategoryInductionData.associator_hom_hom, BicategoryInductionData.associator_hom_hom]
  dsimp only [HorizontalRepresentation.inductionData, CategoryStruct.comp,
    Iso.symm_hom, Iso.symm_inv]
  have hassoc : ∀ {x x' : (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩}
      {y y' : (⟨F.obj b⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj c⟩}
      {z z' : (⟨F.obj c⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj d⟩},
      x = x' → y = y' → z = z' → HEq (α_ x y z).hom (α_ x' y' z').hom := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  exact map₂_comp_heq
    (map_eq_of_edge_eq (by simp [hF.map_mul]))
    (map_eq_of_edge_eq (by simp [hF.map_mul]))
    (map_eq_of_edge_eq (by simp [hF.map_mul]))
    ((hF.map₂_mulIso_inv_heq (R₁.mul f g) h).trans
      (congr_arg_heq (fun k ↦ (R₂.mulIso k (F.hGenerator h)).inv) (hF.map_mul f g)))
    (map₂_comp_heq
      (map_eq_of_edge_eq (by simp [hF.map_mul]))
      (map_eq_of_edge_eq (by simp))
      (map_eq_of_edge_eq (by simp [hF.map_mul]))
      (map₂_whiskerRight_heq _
        (map_eq_of_edge_eq (by simp [hF.map_mul]))
        (map_eq_of_edge_eq (by simp))
        (map_singleton_eq (F := F) h) (hF.map₂_mulIso_inv_heq f g))
      (map₂_comp_heq
        (map_eq_of_edge_eq (by simp))
        (map_eq_of_edge_eq (by simp))
        (map_eq_of_edge_eq (by simp [hF.map_mul]))
        ((F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂_associator_hom_heq _ _ _).trans
          (hassoc (map_singleton_eq (F := F) f) (map_singleton_eq (F := F) g)
            (map_singleton_eq (F := F) h)))
        (map₂_comp_heq
          (map_eq_of_edge_eq (by simp))
          (map_eq_of_edge_eq (by simp [hF.map_mul]))
          (map_eq_of_edge_eq (by simp [hF.map_mul]))
          (map₂_whiskerLeft_heq _ (map_singleton_eq (F := F) f)
            (map_eq_of_edge_eq (by simp))
            (map_eq_of_edge_eq (by simp [hF.map_mul])) (hF.map₂_mulIso_hom_heq g h))
          ((hF.map₂_mulIso_hom_heq f (R₁.mul g h)).trans
            (congr_arg_heq (fun k ↦ (R₂.mulIso (F.hGenerator f) k).hom) (hF.map_mul g h))))))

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
    (map_eq_of_edge_eq (by simp [hF.map_mul]))
    (map_eq_of_edge_eq (by simp [hF.map_mul]))).1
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
      exact horizontalGeneratorFunctor_map_eq_conj_eqToHom (F := F) (f ◁ α) _
        (hF.map_mul f _) (hF.map_mul f _) (hF.map₂_generator_whiskerLeft_heq f α)
    map₂_whisker_right {_ _ _} {_ _} α g := by
      exact horizontalGeneratorFunctor_map_eq_conj_eqToHom (F := F) (α ▷ g) _
        (hF.map_mul _ g) (hF.map_mul _ g) (hF.map₂_generator_whiskerRight_heq α g)
    map₂_left_unitor {a b} f := by
      have h := horizontalGeneratorFunctor_map_eq_conj_eqToHom (F := F)
        (@CategoryTheory.Bicategory.leftUnitor R₁.GeneratorBicategory
          inferInstance a b f).hom _
        ((hF.map_mul (R₁.unit a.obj) f).trans
          (congrArg (fun k ↦ R₂.mul k (F.hGenerator f)) (hF.map_unit a.obj)))
        rfl (hF.map₂_generator_leftUnitor_heq f)
      rw [eqToHom_refl] at h
      exact h.trans (congrArg (eqToHom _ ≫ ·) (Category.comp_id _))
    map₂_right_unitor {a b} f := by
      have h := horizontalGeneratorFunctor_map_eq_conj_eqToHom (F := F)
        (@CategoryTheory.Bicategory.rightUnitor R₁.GeneratorBicategory
          inferInstance a b f).hom _
        ((hF.map_mul f (R₁.unit b.obj)).trans
          (congrArg (R₂.mul (F.hGenerator f)) (hF.map_unit b.obj)))
        rfl (hF.map₂_generator_rightUnitor_heq f)
      rw [eqToHom_refl] at h
      exact h.trans (congrArg (eqToHom _ ≫ ·) (Category.comp_id _))
    map₂_associator {a b c d} f g h := by
      exact horizontalGeneratorFunctor_map_eq_conj_eqToHom (F := F)
        (@CategoryTheory.Bicategory.associator R₁.GeneratorBicategory
          inferInstance a b c d f g h).hom _
        ((hF.map_mul (R₁.mul f g) h).trans
          (congrArg (fun k ↦ R₂.mul k (F.hGenerator h)) (hF.map_mul f g)))
        ((hF.map_mul f (R₁.mul g h)).trans
          (congrArg (R₂.mul (F.hGenerator f)) (hF.map_mul g h)))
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
