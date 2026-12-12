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
public import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor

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

private def generatorPrelax : PrelaxFunctor R₁.GeneratorBicategory R₂.GeneratorBicategory where
  obj a := ⟨F.obj a.obj⟩
  map f := F.hGenerator f
  map₂ {a b _ _} α := (F.horizontalGeneratorFunctor a.obj b.obj).map α
  map₂_id f := (F.horizontalGeneratorFunctor _ _).map_id f
  map₂_comp α β := (F.horizontalGeneratorFunctor _ _).map_comp α β

include hF in
/-- The inverse nullary comparison is preserved after identifying its boundaries. -/
theorem map_unitIso_inv_heq (a : O₁) :
    F.map (R₁.unitIso a).inv.cell ≍ (R₂.unitIso (F.obj a)).inv.cell := by
  have hi := congrArg HorizontalGlobular.Hom.cell
    (hF.map_repIso_inv (@Quiver.Path.nil O₁ H₁ a))
  rw [StrictDoubleFunctor.horizontalGlobularFunctor_map_cell] at hi
  erw [HorizontalGlobular.eqToHom_comp_cell] at hi
  have hc := (Cell.cast_heq ..).symm.trans ((heq_of_eq hi).trans (Cell.cast_heq ..))
  have hp : F.hMap (@Quiver.Path.nil O₁ H₁ a) = @Quiver.Path.nil O₂ H₂ (F.obj a) := F.hMap_id a
  have he := hc.trans (congr_arg_heq (fun p ↦ (R₂.repIso p).inv.cell) hp)
  simpa only [HorizontalRepresentation.repIso_nil, HorizontalRepresentation.rep_nil] using he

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
  let := H₁
  let := H₂
  let p : @Quiver.Path O₁ H₁ a c := .cons (.cons .nil f) g
  let q : @Quiver.Path O₂ H₂ (F.obj a) (F.obj c) :=
    .cons (.cons .nil (F.hGenerator f)) (F.hGenerator g)
  have hi := congrArg HorizontalGlobular.Hom.cell (hF.map_repIso_inv p)
  rw [StrictDoubleFunctor.horizontalGlobularFunctor_map_cell] at hi
  erw [HorizontalGlobular.eqToHom_comp_cell] at hi
  have hc := (Cell.cast_heq ..).symm.trans ((heq_of_eq hi).trans (Cell.cast_heq ..))
  have hp : F.hMap p = q := by simp [p, q]
  have he := hc.trans (congr_arg_heq (fun p ↦ (R₂.repIso p).inv.cell) hp)
  dsimp only [p, q] at he
  erw [HorizontalRepresentation.repIso_cons_cons, HorizontalRepresentation.repIso_cons_cons,
    HorizontalRepresentation.repIso_cons_nil, HorizontalRepresentation.repIso_cons_nil,
    Functor.mapIso_refl, Functor.mapIso_refl, Iso.refl_trans, Iso.refl_trans] at he
  -- A singleton represents its generator definitionally; both binary comparisons now agree.
  exact he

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
  rcases α with ⟨⟨σ⟩⟩
  -- Work with raw singleton boundaries to keep the cell transports independent of induced types.
  change @Quiver.Hom O₁ H₁ a b at f
  change @Quiver.Hom O₁ H₁ b c at g g'
  change D₁.Cell (@Quiver.Hom.toPath O₁ H₁ _ _ g) (@Quiver.Hom.toPath O₁ H₁ _ _ g')
    (edgeId (pathCategory O₁ V₁) b) (edgeId (pathCategory O₁ V₁) c) at σ
  let τ := (F.map σ).cast (F.hMap_toPath g) (F.hMap_toPath g') (F.vMap_id b) (F.vMap_id c)
  let β : (⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator g)⟩ :
      D₂.HorizontalGlobular (F.obj b) (F.obj c)) ⟶
      ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator g')⟩ := ⟨τ⟩
  have hw := F.toStrictDoubleFunctor.map_hWhiskerLeft_cell_heq
    (@Quiver.Hom.toPath O₁ H₁ _ _ f) (⟨σ⟩ :
      (⟨@Quiver.Hom.toPath O₁ H₁ _ _ g⟩ : D₁.HorizontalGlobular b c) ⟶
        ⟨@Quiver.Hom.toPath O₁ H₁ _ _ g'⟩) β
    (F.hMap_toPath f) (F.hMap_toPath g) (F.hMap_toPath g') (Cell.cast_heq ..).symm
  have hc := F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    (R₁.mulIso f g).inv ((D₁.hWhiskerLeft (@Quiver.Hom.toPath O₁ H₁ _ _ f)).map ⟨σ⟩)
    (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv
    ((D₂.hWhiskerLeft (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f))).map β)
    (by simp [hF.map_mul]) (by simp) (by simp)
    (hF.map_mulIso_inv_heq f g) hw
  have hc' := F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    ((R₁.mulIso f g).inv ≫
      (D₁.hWhiskerLeft (@Quiver.Hom.toPath O₁ H₁ _ _ f)).map ⟨σ⟩)
    (R₁.mulIso f g').hom
    ((R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv ≫
      (D₂.hWhiskerLeft (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f))).map β)
    (R₂.mulIso (F.hGenerator f) (F.hGenerator g')).hom
    (by simp [hF.map_mul]) (by simp) (by simp [hF.map_mul]) hc
    ((heq_of_eq (hF.map_mulIso_hom f g')).trans (Cell.cast_heq ..))
  erw [Category.assoc, Category.assoc] at hc'
  apply InducedCategory.hom_ext
  dsimp +instances only [generatorPrelax]
  erw [InducedCategory.comp_hom, InducedCategory.comp_hom,
    ← BicategoryInductionData.inclusion_map₂ R₂.inductionData (eqToHom _),
    PrelaxFunctor.map₂_eqToHom,
    ← BicategoryInductionData.inclusion_map₂ R₂.inductionData (eqToHom _),
    PrelaxFunctor.map₂_eqToHom]
  apply HorizontalGlobular.hom_ext
  erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell,
    horizontalGeneratorFunctor_map_hom_cell]
  apply eq_of_heq
  exact (Cell.cast_heq ..).trans (hc'.trans (Cell.cast_heq ..).symm)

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
  rcases α with ⟨⟨σ⟩⟩
  -- Work with raw singleton boundaries to keep the cell transports independent of induced types.
  change @Quiver.Hom O₁ H₁ a b at f f'
  change @Quiver.Hom O₁ H₁ b c at g
  change D₁.Cell (@Quiver.Hom.toPath O₁ H₁ _ _ f) (@Quiver.Hom.toPath O₁ H₁ _ _ f')
    (edgeId (pathCategory O₁ V₁) a) (edgeId (pathCategory O₁ V₁) b) at σ
  let τ := (F.map σ).cast (F.hMap_toPath f) (F.hMap_toPath f') (F.vMap_id a) (F.vMap_id b)
  let β : (⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f)⟩ :
      D₂.HorizontalGlobular (F.obj a) (F.obj b)) ⟶
      ⟨@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator f')⟩ := ⟨τ⟩
  have hw := F.toStrictDoubleFunctor.map_hWhiskerRight_cell_heq
    (@Quiver.Hom.toPath O₁ H₁ _ _ g) (⟨σ⟩ :
      (⟨@Quiver.Hom.toPath O₁ H₁ _ _ f⟩ : D₁.HorizontalGlobular a b) ⟶
        ⟨@Quiver.Hom.toPath O₁ H₁ _ _ f'⟩) β
    (F.hMap_toPath g) (F.hMap_toPath f) (F.hMap_toPath f') (Cell.cast_heq ..).symm
  have hc := F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    (R₁.mulIso f g).inv ((D₁.hWhiskerRight (@Quiver.Hom.toPath O₁ H₁ _ _ g)).map ⟨σ⟩)
    (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv
    ((D₂.hWhiskerRight (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator g))).map β)
    (by simp [hF.map_mul]) (by simp [Quiver.Hom.toPath]) (by simp [Quiver.Hom.toPath])
    (hF.map_mulIso_inv_heq f g) hw
  have hc' := F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    ((R₁.mulIso f g).inv ≫
      (D₁.hWhiskerRight (@Quiver.Hom.toPath O₁ H₁ _ _ g)).map ⟨σ⟩)
    (R₁.mulIso f' g).hom
    ((R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv ≫
      (D₂.hWhiskerRight (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator g))).map β)
    (R₂.mulIso (F.hGenerator f') (F.hGenerator g)).hom
    (by simp [hF.map_mul]) (by simp [Quiver.Hom.toPath]) (by simp [hF.map_mul]) hc
    ((heq_of_eq (hF.map_mulIso_hom f' g)).trans (Cell.cast_heq ..))
  erw [Category.assoc, Category.assoc] at hc'
  apply InducedCategory.hom_ext
  dsimp +instances only [generatorPrelax]
  erw [InducedCategory.comp_hom, InducedCategory.comp_hom,
    ← BicategoryInductionData.inclusion_map₂ R₂.inductionData (eqToHom _),
    PrelaxFunctor.map₂_eqToHom,
    ← BicategoryInductionData.inclusion_map₂ R₂.inductionData (eqToHom _),
    PrelaxFunctor.map₂_eqToHom]
  apply HorizontalGlobular.hom_ext
  erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell,
    horizontalGeneratorFunctor_map_hom_cell]
  apply eq_of_heq
  exact (Cell.cast_heq ..).trans (hc'.trans (Cell.cast_heq ..).symm)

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
  have hw := F.toStrictDoubleFunctor.map_hWhiskerRight_cell_heq
    p.edge (R₁.unitIso a).inv (R₂.unitIso (F.obj a)).inv
    (F.hMap_toPath f) (by simp [hF.map_unit]) (by simp)
    (hF.map_unitIso_inv_heq a)
  have hc := F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    (R₁.mulIso (R₁.unit a) f).inv ((D₁.hWhiskerRight p.edge).map (R₁.unitIso a).inv)
    (R₂.mulIso (R₂.unit (F.obj a)) (F.hGenerator f)).inv
    ((D₂.hWhiskerRight q.edge).map (R₂.unitIso (F.obj a)).inv)
    (by simp [hF.map_mul, hF.map_unit]) (by simp [hF.map_unit]) (by simp [p, q, Quiver.Hom.toPath])
    ((hF.map_mulIso_inv_heq (R₁.unit a) f).trans
      (congr_arg_heq (fun k ↦ (R₂.mulIso k (F.hGenerator f)).inv.cell) (hF.map_unit a))) hw
  have hc' := F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    ((R₁.mulIso (R₁.unit a) f).inv ≫ (D₁.hWhiskerRight p.edge).map (R₁.unitIso a).inv)
    (λ_ p).hom
    ((R₂.mulIso (R₂.unit (F.obj a)) (F.hGenerator f)).inv ≫
      (D₂.hWhiskerRight q.edge).map (R₂.unitIso (F.obj a)).inv)
    (λ_ q).hom (by simp [hF.map_mul, hF.map_unit]) (by simp [p, q, Quiver.Hom.toPath])
      (F.hMap_toPath f) hc
    (map_path_leftUnitor_heq f)
  erw [Category.assoc, Category.assoc] at hc'
  -- This is the defining comparison formula for the induced coherence map.
  exact hc'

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
  have hw := F.toStrictDoubleFunctor.map_hWhiskerLeft_cell_heq
    p.edge (R₁.unitIso b).inv (R₂.unitIso (F.obj b)).inv
    (F.hMap_toPath f) (by simp [hF.map_unit]) (by simp)
    (hF.map_unitIso_inv_heq b)
  have hc := F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    (R₁.mulIso f (R₁.unit b)).inv ((D₁.hWhiskerLeft p.edge).map (R₁.unitIso b).inv)
    (R₂.mulIso (F.hGenerator f) (R₂.unit (F.obj b))).inv
    ((D₂.hWhiskerLeft q.edge).map (R₂.unitIso (F.obj b)).inv)
    (by simp [hF.map_mul, hF.map_unit]) (by simp [hF.map_unit]) (by simp [p, q, Quiver.Hom.toPath])
    ((hF.map_mulIso_inv_heq f (R₁.unit b)).trans
      (congr_arg_heq (fun k ↦ (R₂.mulIso (F.hGenerator f) k).inv.cell) (hF.map_unit b))) hw
  have hc' := F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    ((R₁.mulIso f (R₁.unit b)).inv ≫ (D₁.hWhiskerLeft p.edge).map (R₁.unitIso b).inv)
    (ρ_ p).hom
    ((R₂.mulIso (F.hGenerator f) (R₂.unit (F.obj b))).inv ≫
      (D₂.hWhiskerLeft q.edge).map (R₂.unitIso (F.obj b)).inv)
    (ρ_ q).hom (by simp [hF.map_mul, hF.map_unit]) (by simp [p, q, Quiver.Hom.toPath])
      (F.hMap_toPath f) hc
    (map_path_rightUnitor_heq f)
  erw [Category.assoc, Category.assoc] at hc'
  -- This is the defining comparison formula for the induced coherence map.
  exact hc'

include hF in
private theorem map_leftReduction_heq {a b c d : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) (h : @Quiver.Hom O₁ H₁ c d) :
    F.map ((R₁.mulIso (R₁.mul f g) h).inv ≫
      (D₁.hWhiskerRight (@Quiver.Hom.toPath O₁ H₁ _ _ h)).map (R₁.mulIso f g).inv).cell ≍
      ((R₂.mulIso (R₂.mul (F.hGenerator f) (F.hGenerator g)) (F.hGenerator h)).inv ≫
        (D₂.hWhiskerRight (@Quiver.Hom.toPath O₂ H₂ _ _ (F.hGenerator h))).map
          (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv).cell := by
  have hw := F.toStrictDoubleFunctor.map_hWhiskerRight_cell_heq
    (@Quiver.Hom.toPath O₁ H₁ _ _ h) (R₁.mulIso f g).inv
    (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv
    (F.hMap_toPath h) (by simp [hF.map_mul]) (by simp) (hF.map_mulIso_inv_heq f g)
  exact F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq _ _ _ _
    (by simp [hF.map_mul]) (by simp [hF.map_mul]) (by simp [Quiver.Hom.toPath])
    ((hF.map_mulIso_inv_heq (R₁.mul f g) h).trans
      (congr_arg_heq (fun k ↦ (R₂.mulIso k (F.hGenerator h)).inv.cell) (hF.map_mul f g))) hw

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
  have hc := F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    ((R₁.mulIso (R₁.mul f g) h).inv ≫ (D₁.hWhiskerRight r.edge).map (R₁.mulIso f g).inv)
    (α_ p q r).hom
    ((R₂.mulIso (R₂.mul (F.hGenerator f) (F.hGenerator g)) (F.hGenerator h)).inv ≫
      (D₂.hWhiskerRight r'.edge).map (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv)
    (α_ p' q' r').hom (by simp [hF.map_mul]) (by simp [r, r', Quiver.Hom.toPath])
    (by simp [p, q, r, p', q', r', Quiver.Hom.toPath]) (hF.map_leftReduction_heq f g h)
    (map_path_associator_heq f g h)
  have hc' := F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    (((R₁.mulIso (R₁.mul f g) h).inv ≫ (D₁.hWhiskerRight r.edge).map (R₁.mulIso f g).inv) ≫
      (α_ p q r).hom)
    ((D₁.hWhiskerLeft p.edge).map (R₁.mulIso g h).hom ≫ (R₁.mulIso f (R₁.mul g h)).hom)
    (((R₂.mulIso (R₂.mul (F.hGenerator f) (F.hGenerator g)) (F.hGenerator h)).inv ≫
      (D₂.hWhiskerRight r'.edge).map (R₂.mulIso (F.hGenerator f) (F.hGenerator g)).inv) ≫
        (α_ p' q' r').hom)
    ((D₂.hWhiskerLeft p'.edge).map (R₂.mulIso (F.hGenerator g) (F.hGenerator h)).hom ≫
      (R₂.mulIso (F.hGenerator f) (R₂.mul (F.hGenerator g) (F.hGenerator h))).hom)
    (by simp [hF.map_mul]) (by simp [p, q, r, p', q', r', Quiver.Hom.toPath])
    (by simp [hF.map_mul]) hc (hF.map_rightReduction_heq f g h)
  repeat erw [Category.assoc] at hc'
  repeat erw [@Category.assoc (D₂.HorizontalGlobular (F.obj a) (F.obj d)) _] at hc'
  -- This is the defining comparison formula for the induced coherence map.
  exact hc'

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
    map₂_left_unitor {a b} f := by
      apply InducedCategory.hom_ext
      erw [InducedCategory.comp_hom,
        ← BicategoryInductionData.inclusion_map₂ R₂.inductionData (eqToHom _),
        PrelaxFunctor.map₂_eqToHom]
      apply HorizontalGlobular.hom_ext
      erw [HorizontalGlobular.eqToHom_comp_cell, horizontalGeneratorFunctor_map_hom_cell]
      exact eq_of_heq ((Cell.cast_heq ..).trans
        ((hF.map_generator_leftUnitor_heq f).trans (Cell.cast_heq ..).symm))
    map₂_right_unitor {a b} f := by
      apply InducedCategory.hom_ext
      erw [InducedCategory.comp_hom,
        ← BicategoryInductionData.inclusion_map₂ R₂.inductionData (eqToHom _),
        PrelaxFunctor.map₂_eqToHom]
      apply HorizontalGlobular.hom_ext
      erw [HorizontalGlobular.eqToHom_comp_cell, horizontalGeneratorFunctor_map_hom_cell]
      exact eq_of_heq ((Cell.cast_heq ..).trans
        ((hF.map_generator_rightUnitor_heq f).trans (Cell.cast_heq ..).symm))
    map₂_associator {a b c d} f g h := by
      apply InducedCategory.hom_ext
      erw [InducedCategory.comp_hom, InducedCategory.comp_hom,
        ← BicategoryInductionData.inclusion_map₂ R₂.inductionData (eqToHom _),
        PrelaxFunctor.map₂_eqToHom,
        ← BicategoryInductionData.inclusion_map₂ R₂.inductionData (eqToHom _),
        PrelaxFunctor.map₂_eqToHom]
      apply HorizontalGlobular.hom_ext
      erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell, horizontalGeneratorFunctor_map_hom_cell]
      exact eq_of_heq ((Cell.cast_heq ..).trans
        ((hF.map_generator_associator_heq f g h).trans (Cell.cast_heq ..).symm)) }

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

include hF in
/-- Preservation of chosen generator composition, as a natural isomorphism of
composition bifunctors. Its component at `(f, g)` is the isomorphism induced by
`hF.map_mul f g`. -/
def generatorCompComparison (a b c : O₁) :
    R₁.compFunctor a b c ⋙ F.horizontalGeneratorFunctor a c ≅
      (F.horizontalGeneratorFunctor a b).prod (F.horizontalGeneratorFunctor b c) ⋙
        R₂.compFunctor (F.obj a) (F.obj b) (F.obj c) :=
  eqToIso (congrArg (· ⋙ F.horizontalGeneratorFunctor a c)
      (R₁.generatorBicategory_uncurry_precomposing ⟨a⟩ ⟨b⟩ ⟨c⟩).symm) ≪≫
    hF.generatorPseudofunctor.toPseudofunctor.mapCompNatIso ⟨a⟩ ⟨b⟩ ⟨c⟩ ≪≫
    eqToIso (congrArg
      ((F.horizontalGeneratorFunctor a b).prod (F.horizontalGeneratorFunctor b c) ⋙ ·)
      (R₂.generatorBicategory_uncurry_precomposing ⟨F.obj a⟩ ⟨F.obj b⟩ ⟨F.obj c⟩))

/-- The forward component of `generatorCompComparison` at `(f, g)` is the equality
transport along `hF.map_mul f g`. -/
@[simp]
theorem generatorCompComparison_hom_app {a b c : O₁}
    (f : D₁.HorizontalGenerator a b) (g : D₁.HorizontalGenerator b c) :
    (hF.generatorCompComparison a b c).hom.app (f, g) =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj c)) (hF.map_mul f g) := by
  have h : (hF.generatorCompComparison a b c).hom.app (f, g) =
      (eqToIso (congrArg (· ⋙ F.horizontalGeneratorFunctor a c)
          (R₁.generatorBicategory_uncurry_precomposing ⟨a⟩ ⟨b⟩ ⟨c⟩).symm)).hom.app (f, g) ≫
        (hF.generatorPseudofunctor.toPseudofunctor.mapCompNatIso ⟨a⟩ ⟨b⟩ ⟨c⟩).hom.app
          (f, g) ≫
        (eqToIso (congrArg
          ((F.horizontalGeneratorFunctor a b).prod (F.horizontalGeneratorFunctor b c) ⋙ ·)
          (R₂.generatorBicategory_uncurry_precomposing ⟨F.obj a⟩ ⟨F.obj b⟩
            ⟨F.obj c⟩))).hom.app (f, g) :=
    rfl
  have hmap :
      ((hF.generatorPseudofunctor.toPseudofunctor.mapCompNatIso ⟨a⟩ ⟨b⟩ ⟨c⟩).hom.app (f, g) :
        _ ⟶ _) =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj c)) (hF.map_mul f g) := by
    rw [Pseudofunctor.mapCompNatIso_hom_app, StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom]
    rfl
  rw [h, hmap]
  simp only [eqToIso.hom, eqToHom_app]
  exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)

/-- The inverse component of `generatorCompComparison` at `(f, g)` is the equality
transport along `(hF.map_mul f g).symm`. -/
@[simp]
theorem generatorCompComparison_inv_app {a b c : O₁}
    (f : D₁.HorizontalGenerator a b) (g : D₁.HorizontalGenerator b c) :
    (hF.generatorCompComparison a b c).inv.app (f, g) =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj c)) (hF.map_mul f g).symm :=
  (Iso.inv_eq_inv ((hF.generatorCompComparison a b c).app (f, g))
    (eqToIso (C := D₂.HorizontalGenerator (F.obj a) (F.obj c)) (hF.map_mul f g))).mpr
    (hF.generatorCompComparison_hom_app f g)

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
