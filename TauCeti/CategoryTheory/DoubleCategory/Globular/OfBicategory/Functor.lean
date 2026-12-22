/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Globular.OfBicategory.Basic

/-!
# Functors of globular double presentations

A strict 2-functor between strict bicategories acts on their empty-vertical double
presentations. It sends horizontal arrows and globular cells by its original maps;
vertical arrows are empty paths and are mapped to empty paths. The resulting strict
double functor preserves identities and composition of strict 2-functors.

This supplies functoriality of the double presentation, including for strict
2-categories whose 1-cells are free paths. No vertical representation is required.
Conversely, for any strict double category `D`, `TauCeti.StrictDoubleCategory.ofGlobularDouble`
canonically embeds the globular double presentation of `D.HorizontalBicategory` into `D`,
naturally in strict double functors.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 2.1 and 3.1.
* T. M. Fiore, S. Paoli, and D. A. Pronk, *Model structures on the category of small double
  categories*, Algebraic & Geometric Topology **8** (2008), 1855–1959; Proposition 2.5.
-/

public section

universe s s₁ s₂ w w₁ w₂ w₃ v v₁ v₂ v₃ u u₁ u₂ u₃ h h₁ h₂

namespace CategoryTheory.StrictPseudofunctor

open TauCeti TauCeti.StrictDoubleCategory.GlobularDouble TauCeti.DoubleCategoryStruct
open scoped Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.Strict B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict C]
  {E : Type u₃} [Bicategory.{w₃, v₃} E] [Bicategory.Strict E]

/-- A strict 2-functor acts on the globular double presentations by its original
horizontal-arrow and 2-cell maps. The body is exposed so the boundary object maps
compute in dependent cell types. -/
@[expose]
def globularDoubleFunctor (F : StrictPseudofunctor B C) :
    StrictDoubleFunctor (doubleCategory B) (doubleCategory C) where
  obj := F.obj
  hMap := F.map
  hMap_id := F.map_id
  hMap_comp := F.map_comp
  vMap {a b} l := by
    cases l with
    | nil => exact @Quiver.Path.nil C (emptyQuiver C) (F.obj a)
    | cons _ f => exact f.elim
  vMap_id _ := rfl
  vMap_comp l r := by
    cases l <;> cases r <;> first | rfl | contradiction
  map {a b c d p q l r} α := by
    cases l with
    | cons _ f => exact f.elim
    | nil =>
      cases r with
      | cons _ f => exact f.elim
      | nil => exact (cellEquiv C _ _).symm (F.map₂ (cellEquiv B _ _ α))
  map_hId l := by
    cases l with
    | cons _ f => exact f.elim
    | nil =>
      apply (cellEquiv C _ _).injective
      rw [cellEquiv_cast, cellEquiv_hId]
      simp only [Equiv.apply_symm_apply, cellEquiv_hId, F.map₂_id,
        eqToHom_trans, eqToHom_refl, Category.id_comp]
  map_vId p := by
    simp only [Quiver.pathCategory_id]
    apply (cellEquiv C _ _).injective
    -- Reduce empty-path boundaries when matching the general transport formula.
    erw [cellEquiv_cast, cellEquiv_vId]
    simp only [Equiv.apply_symm_apply, cellEquiv_vId, F.map₂_id,
      eqToHom_refl, Category.comp_id]
  map_hComp {a b c d e f p q r t l m n} α β := by
    cases l <;> cases m <;> cases n <;> try contradiction
    apply (cellEquiv C _ _).injective
    rw [cellEquiv_cast, cellEquiv_hComp]
    simp only [Equiv.apply_symm_apply, cellEquiv_hComp, F.map₂_comp,
      F.map₂_whisker_right, F.map₂_whisker_left]
    simp [F.mapComp_eq_eqToIso, Category.assoc]
  map_vComp {a b c d e f p q r l m n t} α β := by
    cases l <;> cases m <;> cases n <;> cases t <;> try contradiction
    simp only [Quiver.pathCategory_comp, Quiver.Path.comp_nil]
    apply (cellEquiv C _ _).injective
    -- The vertical composition of empty paths is an empty path.
    erw [cellEquiv_cast, cellEquiv_vComp]
    simp only [Equiv.apply_symm_apply, cellEquiv_vComp, F.map₂_comp,
      eqToHom_refl, Category.id_comp, Category.comp_id]

@[simp]
theorem globularDoubleFunctor_obj (F : StrictPseudofunctor B C) (a : B) :
    F.globularDoubleFunctor.obj a = F.obj a := (rfl)

@[simp]
theorem globularDoubleFunctor_hMap (F : StrictPseudofunctor B C) {a b : B} (p : a ⟶ b) :
    F.globularDoubleFunctor.hMap p = F.map p := (rfl)

@[simp]
theorem globularDoubleFunctor_vMap_nil (F : StrictPseudofunctor B C) (a : B) :
    F.globularDoubleFunctor.vMap (@Quiver.Path.nil B (emptyQuiver B) a) =
      @Quiver.Path.nil C (emptyQuiver C) (F.obj a) := (rfl)

/-- On every globular cell the double-functor action is the given 2-cell action. -/
@[simp]
theorem globularDoubleFunctor_map (F : StrictPseudofunctor B C) {a b : B} {p q : a ⟶ b}
    (α : (doubleCategory B).Cell p q (@Quiver.Path.nil B (emptyQuiver B) a)
      (@Quiver.Path.nil B (emptyQuiver B) b)) :
    cellEquiv C _ _ (F.globularDoubleFunctor.map α) = F.map₂ (cellEquiv B _ _ α) := by
  exact Equiv.apply_symm_apply _ _

/-- The double presentation takes the identity strict 2-functor to the identity
strict double functor. -/
@[simp]
theorem id_globularDoubleFunctor :
    (StrictPseudofunctor.id B).globularDoubleFunctor =
      StrictDoubleFunctor.id (doubleCategory B) := by
  apply StrictDoubleFunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b l
    cases l <;> first | rfl | contradiction
  · intro a b c d p q l r α
    cases l <;> cases r <;> try contradiction
    apply heq_of_eq
    apply (cellEquiv B _ _).injective
    simp only [globularDoubleFunctor_map, StrictDoubleFunctor.id_map]
    rfl

/-- The double presentation preserves composition as an equality of strict double
functors, including the action on cells with arbitrary boundaries. -/
@[simp]
theorem comp_globularDoubleFunctor (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C E) :
    (F.comp G).globularDoubleFunctor = F.globularDoubleFunctor.comp G.globularDoubleFunctor := by
  apply StrictDoubleFunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b l
    cases l <;> first | rfl | contradiction
  · intro a b c d p q l r α
    cases l <;> cases r <;> try contradiction
    apply heq_of_eq
    apply (cellEquiv E _ _).injective
    exact (globularDoubleFunctor_map (F.comp G) α).trans
      ((globularDoubleFunctor_map G (F.globularDoubleFunctor.map α)).trans
        (congrArg G.map₂ (globularDoubleFunctor_map F α))).symm

/-- On horizontal edges the double presentation has exactly the original underlying
functor of 1-cells. -/
@[simp]
theorem globularDoubleFunctor_hFunctor (F : StrictPseudofunctor B C) :
    F.globularDoubleFunctor.hFunctor = F.toFunctor := (rfl)

/-- Recovering the hom-categories commutes with applying the double presentation of
any strict 2-functor. Thus the original action on 2-cells is retained. -/
theorem globularDoubleFunctor_homEquivalence (F : StrictPseudofunctor B C) (a b : B) :
    F.globularDoubleFunctor.horizontalGlobularFunctor a b ⋙
        (homEquivalence (B := C) (F.obj a) (F.obj b)).functor =
      (homEquivalence (B := B) a b).functor ⋙ F.mapFunctor a b := by
  -- Compute the common object and arrow maps before comparing dependent cell maps.
  dsimp only [globularDoubleFunctor, StrictDoubleFunctor.horizontalGlobularFunctor,
    Functor.comp, PrelaxFunctor.mapFunctor]
  refine Functor.ext (fun p ↦ ?_) (fun p q α ↦ ?_)
  · simp only [homEquivalence_functor_obj]
  · simp only [homEquivalence_functor_map, F.map₂_comp,
      PrelaxFunctor.map₂_eqToHom, Quiver.pathCategory_id]
    erw [cellEquiv_cast]
    simp [Category.assoc]

end CategoryTheory.StrictPseudofunctor

namespace TauCeti.StrictDoubleCategory

open CategoryTheory DoubleCategoryStruct
open scoped Bicategory

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}
  (D : StrictDoubleCategory.{s} O H V)

private theorem ofGlobularDouble_hId_cell (a : D.HorizontalBicategory) :
    (GlobularDouble.cellEquiv D.HorizontalBicategory (𝟙 a) (𝟙 a)
      ((GlobularDouble.doubleCategory D.HorizontalBicategory).hId
        (@Quiver.Path.nil _ (GlobularDouble.emptyQuiver _) a))).cell =
      (D.hId (edgeId V a.obj)).cast rfl rfl rfl rfl := by
  rw [GlobularDouble.cellEquiv_hId, HorizontalGlobular.id_cell, Cell.cast_rfl]
  exact (D.hId_id a.obj).symm

private theorem ofGlobularDouble_vId_cell {a b : D.HorizontalBicategory} (p : a ⟶ b) :
    (GlobularDouble.cellEquiv D.HorizontalBicategory p p
      ((GlobularDouble.doubleCategory D.HorizontalBicategory).vId p)).cell =
      (D.vId p.edge).cast rfl rfl rfl rfl := by
  rw [GlobularDouble.cellEquiv_vId, HorizontalGlobular.id_cell, Cell.cast_rfl]

private theorem ofGlobularDouble_hComp_cell {a b c : D.HorizontalBicategory}
    {p r : a ⟶ b} {q t : b ⟶ c}
    (α : (GlobularDouble.doubleCategory D.HorizontalBicategory).Cell p r
      (@Quiver.Path.nil _ (GlobularDouble.emptyQuiver _) a)
      (@Quiver.Path.nil _ (GlobularDouble.emptyQuiver _) b))
    (β : (GlobularDouble.doubleCategory D.HorizontalBicategory).Cell q t
      (@Quiver.Path.nil _ (GlobularDouble.emptyQuiver _) b)
      (@Quiver.Path.nil _ (GlobularDouble.emptyQuiver _) c)) :
    (GlobularDouble.cellEquiv D.HorizontalBicategory (p ≫ q) (r ≫ t)
      ((GlobularDouble.doubleCategory D.HorizontalBicategory).hComp α β)).cell =
      (D.hComp (GlobularDouble.cellEquiv D.HorizontalBicategory p r α).cell
        (GlobularDouble.cellEquiv D.HorizontalBicategory q t β).cell).cast rfl rfl rfl rfl := by
  rw [GlobularDouble.cellEquiv_hComp, HorizontalBicategory.hComp_cell, Cell.cast_rfl]

private theorem ofGlobularDouble_vComp_cell {a b : D.HorizontalBicategory}
    {p q r : a ⟶ b}
    (α : (GlobularDouble.doubleCategory D.HorizontalBicategory).Cell p q
      (@Quiver.Path.nil _ (GlobularDouble.emptyQuiver _) a)
      (@Quiver.Path.nil _ (GlobularDouble.emptyQuiver _) b))
    (β : (GlobularDouble.doubleCategory D.HorizontalBicategory).Cell q r
      (@Quiver.Path.nil _ (GlobularDouble.emptyQuiver _) a)
      (@Quiver.Path.nil _ (GlobularDouble.emptyQuiver _) b)) :
    (GlobularDouble.cellEquiv D.HorizontalBicategory p r
      ((GlobularDouble.doubleCategory D.HorizontalBicategory).vComp α β)).cell =
      (D.vComp (GlobularDouble.cellEquiv D.HorizontalBicategory p q α).cell
        (GlobularDouble.cellEquiv D.HorizontalBicategory q r β).cell).cast rfl rfl
        (Category.id_comp (self := V) (edgeId V a.obj))
        (Category.id_comp (self := V) (edgeId V b.obj)) := by
  rw [GlobularDouble.cellEquiv_vComp, HorizontalGlobular.comp_cell]

/-- Include the globular double presentation of `D.HorizontalBicategory` into `D` by
forgetting the globular wrapper on objects, horizontal edges, and cells, and sending empty
vertical paths to vertical identity edges. -/
@[expose]
noncomputable def ofGlobularDouble :
    StrictDoubleFunctor (GlobularDouble.doubleCategory D.HorizontalBicategory) D :=
  let vF : @CategoryTheory.Functor (Paths D.HorizontalBicategory)
      (pathCategory D.HorizontalBicategory (GlobularDouble.emptyQuiver D.HorizontalBicategory))
      O V :=
    @Paths.lift D.HorizontalBicategory (GlobularDouble.emptyQuiver D.HorizontalBicategory)
      O V (@Prefunctor.mk D.HorizontalBicategory (GlobularDouble.emptyQuiver D.HorizontalBicategory)
        O V.toQuiver HorizontalBicategory.obj (fun {_ _} f ↦ f.elim))
  { obj a := a.obj
    hMap p := p.edge
    hMap_id _ := rfl
    hMap_comp _ _ := rfl
    vMap := @CategoryTheory.Functor.map _
      (pathCategory _ (GlobularDouble.emptyQuiver _)) _ V vF
    vMap_id := @CategoryTheory.Functor.map_id _
      (pathCategory _ (GlobularDouble.emptyQuiver _)) _ V vF
    vMap_comp := @CategoryTheory.Functor.map_comp _
      (pathCategory _ (GlobularDouble.emptyQuiver _)) _ V vF
    map {a b c d p q l r} α := by
      induction l using @IsDiscrete.homRec D.HorizontalBicategory
          (pathCategory _ (GlobularDouble.emptyQuiver _)) _ with | id a =>
      induction r using @IsDiscrete.homRec D.HorizontalBicategory
          (pathCategory _ (GlobularDouble.emptyQuiver _)) _ with | id b =>
      exact (GlobularDouble.cellEquiv D.HorizontalBicategory p q α).cell
    map_hId {a _} l := by
      induction l using @IsDiscrete.homRec D.HorizontalBicategory
          (pathCategory _ (GlobularDouble.emptyQuiver _)) _ with | id a =>
      exact ofGlobularDouble_hId_cell D a
    map_vId p := by exact ofGlobularDouble_vId_cell D p
    map_hComp {_ _ _ _ _ _ p q r t l m n} α β := by
      induction l using @IsDiscrete.homRec D.HorizontalBicategory
          (pathCategory _ (GlobularDouble.emptyQuiver _)) _ with | id _ =>
      induction m using @IsDiscrete.homRec D.HorizontalBicategory
          (pathCategory _ (GlobularDouble.emptyQuiver _)) _ with | id _ =>
      induction n using @IsDiscrete.homRec D.HorizontalBicategory
          (pathCategory _ (GlobularDouble.emptyQuiver _)) _ with | id _ =>
      exact ofGlobularDouble_hComp_cell D α β
    map_vComp {_ _ _ _ _ _ p q r l m n t} α β := by
      induction l using @IsDiscrete.homRec D.HorizontalBicategory
          (pathCategory _ (GlobularDouble.emptyQuiver _)) _ with | id _ =>
      induction m using @IsDiscrete.homRec D.HorizontalBicategory
          (pathCategory _ (GlobularDouble.emptyQuiver _)) _ with | id _ =>
      induction n using @IsDiscrete.homRec D.HorizontalBicategory
          (pathCategory _ (GlobularDouble.emptyQuiver _)) _ with | id _ =>
      induction t using @IsDiscrete.homRec D.HorizontalBicategory
          (pathCategory _ (GlobularDouble.emptyQuiver _)) _ with | id _ =>
      exact ofGlobularDouble_vComp_cell D α β }

variable {D}

@[simp]
theorem ofGlobularDouble_obj (a : D.HorizontalBicategory) :
    D.ofGlobularDouble.obj a = a.obj := (rfl)

@[simp]
theorem ofGlobularDouble_hMap {a b : D.HorizontalBicategory}
    (p : Edge (StrictBicategory.category D.HorizontalBicategory) a b) :
    D.ofGlobularDouble.hMap p = p.edge := (rfl)

@[simp]
theorem ofGlobularDouble_vMap_nil (a : D.HorizontalBicategory) :
    D.ofGlobularDouble.vMap
      (@Quiver.Path.nil D.HorizontalBicategory
        (GlobularDouble.emptyQuiver D.HorizontalBicategory) a) =
      edgeId V a.obj := (rfl)

@[simp]
theorem ofGlobularDouble_map {a b : D.HorizontalBicategory} {p q : a ⟶ b}
    (α : (GlobularDouble.doubleCategory D.HorizontalBicategory).Cell p q
      (@Quiver.Path.nil D.HorizontalBicategory
        (GlobularDouble.emptyQuiver D.HorizontalBicategory) a)
      (@Quiver.Path.nil D.HorizontalBicategory
        (GlobularDouble.emptyQuiver D.HorizontalBicategory) b)) :
    D.ofGlobularDouble.map α =
      (GlobularDouble.cellEquiv D.HorizontalBicategory p q α).cell := (rfl)

end TauCeti.StrictDoubleCategory

namespace TauCeti.StrictDoubleFunctor

open CategoryTheory TauCeti.StrictDoubleCategory TauCeti.DoubleCategoryStruct
open scoped Bicategory

variable {O₁ : Type u₁} {H₁ : Category.{h₁} O₁} {V₁ : Category.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Category.{h₂} O₂} {V₂ : Category.{v₂} O₂}
  {D₁ : StrictDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : StrictDoubleCategory.{s₂} O₂ H₂ V₂}

/-- The canonical inclusion `ofGlobularDouble` is natural in all strict double functors. -/
theorem ofGlobularDouble_naturality (F : StrictDoubleFunctor D₁ D₂) :
    F.mapHorizontalBicategory.globularDoubleFunctor.comp D₂.ofGlobularDouble =
      D₁.ofGlobularDouble.comp F := by
  apply StrictDoubleFunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b l
    induction l using @IsDiscrete.homRec D₁.HorizontalBicategory
        (pathCategory _ (GlobularDouble.emptyQuiver _)) _ with | id a =>
    exact heq_of_eq (F.vMap_id a.obj).symm
  · intro a b c d p q l r α
    induction l using @IsDiscrete.homRec D₁.HorizontalBicategory
        (pathCategory _ (GlobularDouble.emptyQuiver _)) _ with | id _ =>
    induction r using @IsDiscrete.homRec D₁.HorizontalBicategory
        (pathCategory _ (GlobularDouble.emptyQuiver _)) _ with | id _ =>
    dsimp only [comp_map]
    -- Unfold the empty-path boundary maps of `globularDoubleFunctor` across the cell equality.
    erw [StrictDoubleCategory.ofGlobularDouble_map, StrictPseudofunctor.globularDoubleFunctor_map,
      mapHorizontalBicategory_map₂_cell]
    exact Cell.cast_heq _ _ _ _ _

end TauCeti.StrictDoubleFunctor

namespace TauCeti.StrictDoubleCategory.GlobularDouble

open CategoryTheory TauCeti.DoubleCategoryStruct
open scoped Bicategory

variable (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- For the globular double presentation of a strict bicategory `B`, `ofGlobularDouble`
agrees with the double functor induced by `evaluation B`. -/
@[simp]
theorem ofGlobularDouble_doubleCategory :
    (doubleCategory B).ofGlobularDouble = (evaluation B).globularDoubleFunctor := by
  apply StrictDoubleFunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b _
    exact heq_of_eq (@Subsingleton.elim _ (Quiver.subsingleton_path_of_isEmpty _ _ _) _ _)
  · intro a b c d p q l r α
    induction l using @IsDiscrete.homRec ((doubleCategory B).HorizontalBicategory)
        (pathCategory _ (GlobularDouble.emptyQuiver _)) _ with | id _ =>
    induction r using @IsDiscrete.homRec ((doubleCategory B).HorizontalBicategory)
        (pathCategory _ (GlobularDouble.emptyQuiver _)) _ with | id _ =>
    apply heq_of_eq
    apply (cellEquiv B _ _).injective
    -- Bridge the `doubleCategory` cell equivalence with `(evaluation B).globularDoubleFunctor`.
    erw [ofGlobularDouble_map]
    exact (StrictPseudofunctor.globularDoubleFunctor_map (evaluation B) α).symm

end TauCeti.StrictDoubleCategory.GlobularDouble
