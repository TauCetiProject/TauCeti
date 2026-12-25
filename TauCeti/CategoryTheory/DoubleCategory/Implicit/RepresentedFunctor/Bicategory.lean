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

include hF in
private theorem map_repIso_inv_cell_heq {a b : O₁} (p : @Quiver.Path O₁ H₁ a b) :
    F.map (R₁.repIso p).inv.cell ≍ (R₂.repIso (F.hMap p)).inv.cell := by
  have h : F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ (R₁.repIso p).inv ≍
      (R₂.repIso (F.hMap p)).inv := by
    rw [StrictDoubleFunctor.mapHorizontalBicategory_map₂, hF.map_repIso_inv p]
    exact eqToHom_comp_heq _ _
  exact (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff
    (HorizontalGlobular.ext ((F.hMap_toPath (R₁.rep p)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p)))) rfl).1 h

include hF in
/-- The inverse nullary comparison is preserved after identifying its boundaries. -/
theorem map_unitIso_inv_heq (a : O₁) :
    F.map (R₁.unitIso a).inv.cell ≍ (R₂.unitIso (F.obj a)).inv.cell := by
  have h := (map_repIso_inv_cell_heq hF (@Quiver.Path.nil O₁ H₁ a)).trans
    (congr_arg_heq (fun p ↦ (R₂.repIso p).inv.cell) (F.hMap_id a))
  simpa only [HorizontalRepresentation.repIso_nil, HorizontalRepresentation.rep_nil,
    edgeId, Quiver.pathCategory_id] using h

private theorem map_path_leftUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    F.map (@CategoryTheory.Bicategory.leftUnitor D₁.HorizontalBicategory
      (HorizontalBicategory.instBicategory D₁) ⟨a⟩ ⟨b⟩
      (HorizontalGlobular.mk (D := D₁) (@Quiver.Hom.toPath O₁ H₁ _ _ f))).hom.cell ≍
      (@CategoryTheory.Bicategory.leftUnitor D₂.HorizontalBicategory
        (HorizontalBicategory.instBicategory D₂) ⟨F.obj a⟩ ⟨F.obj b⟩
        (HorizontalGlobular.mk (D := D₂)
          (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f)))).hom.cell := by
  simp only [CategoryTheory.Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom]
  exact F.toStrictDoubleFunctor.map_horizontalGlobular_eqToHom_cell_heq _ _ (by simp)

private theorem map_path_rightUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    F.map (@CategoryTheory.Bicategory.rightUnitor D₁.HorizontalBicategory
      (HorizontalBicategory.instBicategory D₁) ⟨a⟩ ⟨b⟩
      (HorizontalGlobular.mk (D := D₁) (@Quiver.Hom.toPath O₁ H₁ _ _ f))).hom.cell ≍
      (@CategoryTheory.Bicategory.rightUnitor D₂.HorizontalBicategory
        (HorizontalBicategory.instBicategory D₂) ⟨F.obj a⟩ ⟨F.obj b⟩
        (HorizontalGlobular.mk (D := D₂)
          (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f)))).hom.cell := by
  simp only [CategoryTheory.Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom]
  exact F.toStrictDoubleFunctor.map_horizontalGlobular_eqToHom_cell_heq _ _ (by simp)

private theorem map_path_associator_heq {a b c d : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) (h : @Quiver.Hom O₁ H₁ c d) :
    F.map (@CategoryTheory.Bicategory.associator D₁.HorizontalBicategory
      (HorizontalBicategory.instBicategory D₁) ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
      (HorizontalGlobular.mk (D := D₁) (@Quiver.Hom.toPath O₁ H₁ _ _ f))
      (HorizontalGlobular.mk (D := D₁) (@Quiver.Hom.toPath O₁ H₁ _ _ g))
      (HorizontalGlobular.mk (D := D₁) (@Quiver.Hom.toPath O₁ H₁ _ _ h))).hom.cell ≍
      (@CategoryTheory.Bicategory.associator D₂.HorizontalBicategory
        (HorizontalBicategory.instBicategory D₂) ⟨F.obj a⟩ ⟨F.obj b⟩ ⟨F.obj c⟩ ⟨F.obj d⟩
        (HorizontalGlobular.mk (D := D₂) (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f)))
        (HorizontalGlobular.mk (D := D₂) (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator g)))
        (HorizontalGlobular.mk (D := D₂)
          (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator h)))).hom.cell := by
  simp only [CategoryTheory.Bicategory.Strict.associator_eqToIso, eqToIso.hom]
  exact F.toStrictDoubleFunctor.map_horizontalGlobular_eqToHom_cell_heq _ _ (by simp)

include hF in
/-- The inverse binary comparison is preserved after identifying its boundaries. -/
theorem map_mulIso_inv_heq {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b)
    (g : @Quiver.Hom O₁ H₁ b c) :
    F.map (R₁.mulIso f g).inv.cell ≍ (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv.cell := by
  let p : @Quiver.Path O₁ H₁ a c :=
    @Quiver.Path.cons O₁ H₁ _ _ _ (@Quiver.Path.cons O₁ H₁ _ _ _ (@Quiver.Path.nil O₁ H₁ a) f) g
  let q : @Quiver.Path O₂ H₂ (F.obj a) (F.obj c) :=
    @Quiver.Path.cons O₂ H₂ _ _ _
      (@Quiver.Path.cons O₂ H₂ _ _ _ (@Quiver.Path.nil O₂ H₂ (F.obj a)) (F.hGenerator f))
      (F.hGenerator g)
  have h := (map_repIso_inv_cell_heq hF p).trans
    (congr_arg_heq (fun r ↦ (R₂.repIso r).inv.cell) (by simp [p, q] : F.hMap p = q))
  have h' : F.map (R₁.mulIso f g).inv.cell ≍
      (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv.cell := by
    rw [← HorizontalRepresentation.repIso_cons_cons_nil (R := R₁) f g,
      ← HorizontalRepresentation.repIso_cons_cons_nil (R := R₂) (F.hGenerator f) (F.hGenerator g)]
    exact h
  exact h'

private theorem map_generator_cell_heq {a b : O₁}
    {f g : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩} (α : f ⟶ g) :
    F.map α.hom.cell ≍ ((F.horizontalGeneratorFunctor a b).map α).hom.cell := by
  let α' : @Quiver.Hom (D₁.HorizontalGenerator a b)
      (InducedCategory.instCategory.toCategoryStruct.toQuiver) f g := α
  exact ((heq_of_eq (F.horizontalGeneratorFunctor_map_hom_cell α')).trans (Cell.cast_heq ..)).symm

include hF in
private theorem hMap_toPath_mul {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b)
    (g : @Quiver.Hom O₁ H₁ b c) :
    F.hMap (@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.mul f g)) =
      @Quiver.Hom.toPath O₂ H₂ _ _ (R₂.mul (F.hGenerator f) (F.hGenerator g)) :=
  (F.hMap_toPath (R₁.mul f g)).trans (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul f g))

private theorem generatorHom_eq_eqToHom_comp_eqToHom_of_cell_heq {a b : O₁}
    {f₁ f₂ : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩} (α : f₁ ⟶ f₂)
    {g₁ g₂ : (⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩} (β : g₁ ⟶ g₂)
    (h₁ : (F.hGenerator f₁ : (⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩) = g₁)
    (h₂ : g₂ = (F.hGenerator f₂ : (⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩))
    (hcell : F.map α.hom.cell ≍ β.hom.cell) :
    (F.horizontalGeneratorFunctor a b).map α =
      eqToHom (C := ((⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩)) h₁ ≫ β ≫
        eqToHom (C := ((⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩)) h₂ := by
  subst h₁ h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply InducedCategory.hom_ext
  apply HorizontalGlobular.hom_ext
  exact eq_of_heq ((map_generator_cell_heq (F := F) (R₁ := R₁) α).symm.trans hcell)

private theorem generatorHom_eq_eqToHom_comp_of_cell_heq {a b : O₁}
    {f₁ f₂ : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩} (α : f₁ ⟶ f₂)
    {g₁ : (⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩}
    (β : g₁ ⟶ (F.hGenerator f₂ : (⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩))
    (h₁ : (F.hGenerator f₁ : (⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩) = g₁)
    (hcell : F.map α.hom.cell ≍ β.hom.cell) :
    (F.horizontalGeneratorFunctor a b).map α =
      eqToHom (C := ((⟨F.obj a⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj b⟩)) h₁ ≫ β := by
  simpa only [eqToHom_refl, Category.comp_id] using
    generatorHom_eq_eqToHom_comp_eqToHom_of_cell_heq (F := F) (R₁ := R₁) (R₂ := R₂)
      α β h₁ rfl hcell

include hF in
private theorem map_generator_whiskerLeft_heq {a b c : O₁}
    (f : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩)
    {g g' : (⟨b⟩ : R₁.GeneratorBicategory) ⟶ ⟨c⟩} (α : g ⟶ g') :
    F.map (f ◁ α).hom.cell ≍
      (CategoryTheory.Bicategory.whiskerLeft (B := R₂.GeneratorBicategory)
        (a := ⟨F.obj a⟩) (b := ⟨F.obj b⟩) (c := ⟨F.obj c⟩)
        (F.hGenerator f) ((F.horizontalGeneratorFunctor b c).map α)).hom.cell := by
  have hw := F.toStrictDoubleFunctor.map_hWhiskerLeft_cell_heq
    (@Quiver.Hom.toPath O₁ H₁ _ _ f) α.hom ((F.horizontalGeneratorFunctor b c).map α).hom
    (F.hMap_toPath f) (F.hMap_toPath g) (F.hMap_toPath g')
    (map_generator_cell_heq (F := F) (R₁ := R₁) α)
  have hwh (x : @Quiver.Hom O₁ H₁ b c) :
      F.hMap ((D₁.hWhiskerLeft (@Quiver.Hom.toPath O₁ H₁ _ _ f)).obj
        ⟨@Quiver.Hom.toPath O₁ H₁ _ _ x⟩).edge =
      ((D₂.hWhiskerLeft (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f))).obj
        ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator x)⟩).edge := by
    simp only [hWhiskerLeft_obj, F.hMap_comp, F.hMap_toPath]
  refine F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq _ _ _ _ ?_ ?_ ?_
    (hF.map_mulIso_inv_heq f g) ?_
  · exact hMap_toPath_mul hF f g
  · exact hwh g
  · exact hMap_toPath_mul hF f g'
  refine F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq _ _ _ _ ?_ ?_ ?_
    hw ((heq_of_eq (hF.map_mulIso_hom f g')).trans (Cell.cast_heq ..))
  · exact hwh g
  · exact hwh g'
  · exact hMap_toPath_mul hF f g'

include hF in
private theorem map_generator_whiskerRight_heq {a b c : O₁}
    {f f' : (⟨a⟩ : R₁.GeneratorBicategory) ⟶ ⟨b⟩} (α : f ⟶ f')
    (g : (⟨b⟩ : R₁.GeneratorBicategory) ⟶ ⟨c⟩) :
    F.map (α ▷ g).hom.cell ≍
      (CategoryTheory.Bicategory.whiskerRight (B := R₂.GeneratorBicategory)
        (a := ⟨F.obj a⟩) (b := ⟨F.obj b⟩) (c := ⟨F.obj c⟩)
        ((F.horizontalGeneratorFunctor a b).map α) (F.hGenerator g)).hom.cell := by
  have hw := F.toStrictDoubleFunctor.map_hWhiskerRight_cell_heq
    (@Quiver.Hom.toPath O₁ H₁ _ _ g) α.hom ((F.horizontalGeneratorFunctor a b).map α).hom
    (F.hMap_toPath g) (F.hMap_toPath f) (F.hMap_toPath f')
    (map_generator_cell_heq (F := F) (R₁ := R₁) α)
  have hwh (x : @Quiver.Hom O₁ H₁ a b) :
      F.hMap ((D₁.hWhiskerRight (@Quiver.Hom.toPath O₁ H₁ _ _ g)).obj
        ⟨@Quiver.Hom.toPath O₁ H₁ _ _ x⟩).edge =
      ((D₂.hWhiskerRight (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator g))).obj
        ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator x)⟩).edge := by
    simp only [hWhiskerRight_obj, F.hMap_comp, F.hMap_toPath]
  refine F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq _ _ _ _ ?_ ?_ ?_
    (hF.map_mulIso_inv_heq f g) ?_
  · exact hMap_toPath_mul hF f g
  · exact hwh f
  · exact hMap_toPath_mul hF f' g
  refine F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq _ _ _ _ ?_ ?_ ?_
    hw ((heq_of_eq (hF.map_mulIso_hom f' g)).trans (Cell.cast_heq ..))
  · exact hwh f
  · exact hwh f'
  · exact hMap_toPath_mul hF f' g

include hF in
/-- A representation-preserving double functor preserves the generator left unitor square,
with the mapped boundaries identified by heterogeneous equality. -/
theorem map_generator_leftUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    F.map (@CategoryTheory.Bicategory.leftUnitor R₁.GeneratorBicategory
      (inferInstance) ⟨a⟩ ⟨b⟩ f).hom.hom.cell ≍
      (@CategoryTheory.Bicategory.leftUnitor R₂.GeneratorBicategory
        (inferInstance) ⟨F.obj a⟩ ⟨F.obj b⟩ (F.hGenerator f)).hom.hom.cell := by
  let p : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩ := ⟨@Quiver.Hom.toPath O₁ H₁ _ _ f⟩
  let q : (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩ :=
    ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f)⟩
  let u₁ := (D₁.hWhiskerRight p.edge).map (R₁.unitIso a).inv
  let u₂ := (D₂.hWhiskerRight q.edge).map (R₂.unitIso (F.obj a)).inv
  have hw := F.toStrictDoubleFunctor.map_hWhiskerRight_cell_heq
    p.edge (R₁.unitIso a).inv (R₂.unitIso (F.obj a)).inv
    (F.hMap_toPath f) (by simp [hF.map_unit]) (by simp)
    (hF.map_unitIso_inv_heq a)
  have h23 := F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    u₁ (λ_ p).hom u₂ (λ_ q).hom
    (by simp [p, q, Quiver.Hom.toPath, hF.map_unit])
    (by simp [p, q, Quiver.Hom.toPath]) (F.hMap_toPath f) hw (map_path_leftUnitor_heq f)
  exact F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    (R₁.mulIso (R₁.unit a) f).inv (u₁ ≫ (λ_ p).hom)
    (R₂.mulIso (R₂.unit (F.obj a)) (F.hGenerator f)).inv (u₂ ≫ (λ_ q).hom)
    (by simp [hF.map_mul, hF.map_unit]) (by simp [Quiver.Hom.toPath, hF.map_unit])
    (F.hMap_toPath f)
    ((hF.map_mulIso_inv_heq (R₁.unit a) f).trans
      (congr_arg_heq (fun k ↦ (R₂.mulIso k (F.hGenerator f)).inv.cell) (hF.map_unit a))) h23

include hF in
/-- A representation-preserving double functor preserves the generator right unitor square,
with the mapped boundaries identified by heterogeneous equality. -/
theorem map_generator_rightUnitor_heq {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    F.map (@CategoryTheory.Bicategory.rightUnitor R₁.GeneratorBicategory
      (inferInstance) ⟨a⟩ ⟨b⟩ f).hom.hom.cell ≍
      (@CategoryTheory.Bicategory.rightUnitor R₂.GeneratorBicategory
        (inferInstance) ⟨F.obj a⟩ ⟨F.obj b⟩ (F.hGenerator f)).hom.hom.cell := by
  let p : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩ := ⟨@Quiver.Hom.toPath O₁ H₁ _ _ f⟩
  let q : (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩ :=
    ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f)⟩
  let u₁ := (D₁.hWhiskerLeft p.edge).map (R₁.unitIso b).inv
  let u₂ := (D₂.hWhiskerLeft q.edge).map (R₂.unitIso (F.obj b)).inv
  have hw := F.toStrictDoubleFunctor.map_hWhiskerLeft_cell_heq
    p.edge (R₁.unitIso b).inv (R₂.unitIso (F.obj b)).inv
    (F.hMap_toPath f) (by simp [hF.map_unit]) (by simp)
    (hF.map_unitIso_inv_heq b)
  have h23 := F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    u₁ (ρ_ p).hom u₂ (ρ_ q).hom
    (by simp [p, q, Quiver.Hom.toPath, hF.map_unit])
    (by simp [p, q, Quiver.Hom.toPath]) (F.hMap_toPath f) hw (map_path_rightUnitor_heq f)
  exact F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    (R₁.mulIso f (R₁.unit b)).inv (u₁ ≫ (ρ_ p).hom)
    (R₂.mulIso (F.hGenerator f) (R₂.unit (F.obj b))).inv (u₂ ≫ (ρ_ q).hom)
    (by simp [hF.map_mul, hF.map_unit]) (by simp [Quiver.Hom.toPath, hF.map_unit])
    (F.hMap_toPath f)
    ((hF.map_mulIso_inv_heq f (R₁.unit b)).trans
      (congr_arg_heq (fun k ↦ (R₂.mulIso (F.hGenerator f) k).inv.cell) (hF.map_unit b))) h23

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
  have hlhs := StrictDoubleFunctor.horizontalGlobularFunctor_map_cell
    F.toStrictDoubleFunctor (R₁.rightReductionIso f g h).hom
  have hrhs := HorizontalGlobular.eqToHom_comp_eqToHom_cell
    (D := D₂)
    (p := (F.toStrictDoubleFunctor.horizontalGlobularFunctor a d).obj
      (HorizontalGlobular.mk
        (@Quiver.Path.cons O₁ H₁ _ _ _ (@Quiver.Path.cons O₁ H₁ _ _ _
          (@Quiver.Hom.toPath O₁ H₁ a b f) g) h)))
    (congrArg HorizontalGlobular.mk (by simp [Quiver.Hom.toPath]))
    (R₂.rightReductionIso (F.hGenerator f) (F.hGenerator g) (F.hGenerator h)).hom
    (congrArg HorizontalGlobular.mk
      ((F.hMap_toPath (R₁.mul f (R₁.mul g h))).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
          ((hF.map_mul f (R₁.mul g h)).trans
            (congrArg (R₂.mul (F.hGenerator f)) (hF.map_mul g h))))).symm)
  simp only [Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom]
  apply eq_of_heq
  refine (heq_of_eq hlhs).trans ((Cell.cast_heq ..).trans ?_)
  refine HEq.trans ?_ ((Cell.cast_heq ..).symm.trans (heq_of_eq hrhs.symm))
  rw [HorizontalRepresentation.rightReductionIso_hom,
    HorizontalRepresentation.rightReductionIso_hom]
  simpa only [hWhiskerLeft_obj, edgeComp, Quiver.pathCategory_comp,
    Quiver.Hom.toPath, Quiver.Path.comp_cons, Quiver.Path.comp_nil]
    using hF.map_rightReduction_heq f g h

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
/-- A representation-preserving double functor preserves the generator associator square,
with the mapped boundaries identified by heterogeneous equality. -/
theorem map_generator_associator_heq {a b c d : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) (h : @Quiver.Hom O₁ H₁ c d) :
    F.map (@CategoryTheory.Bicategory.associator R₁.GeneratorBicategory
      (inferInstance) ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom.hom.cell ≍
      (@CategoryTheory.Bicategory.associator R₂.GeneratorBicategory
        (inferInstance) ⟨F.obj a⟩ ⟨F.obj b⟩ ⟨F.obj c⟩ ⟨F.obj d⟩
        (F.hGenerator f) (F.hGenerator g) (F.hGenerator h)).hom.hom.cell := by
  let p : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩ := ⟨@Quiver.Hom.toPath O₁ H₁ _ _ f⟩
  let q : (⟨b⟩ : D₁.HorizontalBicategory) ⟶ ⟨c⟩ := ⟨@Quiver.Hom.toPath O₁ H₁ _ _ g⟩
  let r : (⟨c⟩ : D₁.HorizontalBicategory) ⟶ ⟨d⟩ := ⟨@Quiver.Hom.toPath O₁ H₁ _ _ h⟩
  let p' : (⟨F.obj a⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj b⟩ :=
    ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f)⟩
  let q' : (⟨F.obj b⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj c⟩ :=
    ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator g)⟩
  let r' : (⟨F.obj c⟩ : D₂.HorizontalBicategory) ⟶ ⟨F.obj d⟩ :=
    ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator h)⟩
  let r₁ := (D₁.hWhiskerLeft p.edge).map (R₁.mulIso g h).hom ≫ (R₁.mulIso f (R₁.mul g h)).hom
  let r₂ := (D₂.hWhiskerLeft p'.edge).map (R₂.mulIso (F.hGenerator g) (F.hGenerator h)).hom ≫
    (R₂.mulIso (F.hGenerator f) (R₂.mul (F.hGenerator g) (F.hGenerator h))).hom
  let w₁ := (D₁.hWhiskerRight r.edge).map (R₁.mulIso f g).inv
  let w₂ := (D₂.hWhiskerRight r'.edge).map (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv
  have h345 := F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    (α_ p q r).hom r₁ (α_ p' q' r').hom r₂
    (by simp [p, q, r, p', q', r', Quiver.Hom.toPath])
    (by simp [p, q, r, p', q', r', Quiver.Hom.toPath]) (by simp [hF.map_mul])
    (map_path_associator_heq f g h) (hF.map_rightReduction_heq f g h)
  have hw := F.toStrictDoubleFunctor.map_hWhiskerRight_cell_heq
    r.edge (R₁.mulIso f g).inv (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv
    (F.hMap_toPath h) (by simp [hF.map_mul]) (by simp) (hF.map_mulIso_inv_heq f g)
  have h2345 := F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    w₁ ((α_ p q r).hom ≫ r₁) w₂ ((α_ p' q' r').hom ≫ r₂)
    (by simp [r, r', hF.map_mul, Quiver.Hom.toPath])
    (by simp [r, r', Quiver.Hom.toPath]) (by simp [hF.map_mul]) hw h345
  exact F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    (R₁.mulIso (R₁.mul f g) h).inv (w₁ ≫ (α_ p q r).hom ≫ r₁)
    (R₂.mulIso (R₂.mul (F.hGenerator f) (F.hGenerator g)) (F.hGenerator h)).inv
    (w₂ ≫ (α_ p' q' r').hom ≫ r₂)
    (by simp [hF.map_mul]) (by simp [hF.map_mul, Quiver.Hom.toPath]) (by simp [hF.map_mul])
    ((hF.map_mulIso_inv_heq (R₁.mul f g) h).trans
      (congr_arg_heq (fun k ↦ (R₂.mulIso k (F.hGenerator h)).inv.cell) (hF.map_mul f g)))
    h2345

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
      exact generatorHom_eq_eqToHom_comp_eqToHom_of_cell_heq (F := F) (R₁ := R₁) (R₂ := R₂)
        (f ◁ α) _ (hF.map_mul f _) (hF.map_mul f _).symm
        (map_generator_whiskerLeft_heq hF f α)
    map₂_whisker_right {_ _ _} {_ _} α g := by
      exact generatorHom_eq_eqToHom_comp_eqToHom_of_cell_heq (F := F) (R₁ := R₁) (R₂ := R₂)
        (α ▷ g) _ (hF.map_mul _ g) (hF.map_mul _ g).symm
        (map_generator_whiskerRight_heq hF α g)
    map₂_left_unitor {_ _} f := by
      exact generatorHom_eq_eqToHom_comp_of_cell_heq (F := F) (R₁ := R₁) (R₂ := R₂)
        (λ_ f).hom _ (by simp [hF.map_mul, hF.map_unit]) (hF.map_generator_leftUnitor_heq f)
    map₂_right_unitor {_ _} f := by
      exact generatorHom_eq_eqToHom_comp_of_cell_heq (F := F) (R₁ := R₁) (R₂ := R₂)
        (ρ_ f).hom _ (by simp [hF.map_mul, hF.map_unit]) (hF.map_generator_rightUnitor_heq f)
    map₂_associator {_ _ _ _} f g h := by
      exact generatorHom_eq_eqToHom_comp_eqToHom_of_cell_heq (F := F) (R₁ := R₁) (R₂ := R₂)
        (α_ f g h).hom _ (by simp [hF.map_mul]) (by simp [hF.map_mul])
        (hF.map_generator_associator_heq f g h) }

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
      (F.toImplicitDoubleFunctor.comp_verticalGeneratorFunctor
        G.toImplicitDoubleFunctor a.obj b.obj)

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
