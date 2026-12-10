/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Globular.OfBicategory.Equivalence

/-!
# Implicit 2-categories and their generator-preserving functors

An implicit 2-category is presented as an implicit double category with empty vertical
generating quiver. Its horizontal globular bicategory is a strict 2-category whose arrows
are free paths. No vertical representation, and hence no vertical identity generator,
is required.

An implicit 2-functor is a Mathlib strict pseudofunctor of these path 2-categories that
sends singleton paths to singleton paths. The generator map is determined by the strict
pseudofunctor. Such functors correspond to generator-preserving double functors between
the empty-vertical presentations, retaining the action on every genuine 2-cell.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 2.1 and 3.1.
-/

public section

universe s₁ s₂ s₃ s₄ u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct
open scoped Bicategory

/-- The empty-vertical double presentation of an implicit 2-category. Its associated
`HorizontalBicategory` has free paths as 1-cells and globular cells as 2-cells. -/
abbrev ImplicitTwoCategory (O : Type u₁) (H : Quiver.{h₁} O) :=
  ImplicitDoubleCategory.{s₁} O H (GlobularDouble.emptyQuiver O)

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂}
  {O₃ : Type u₃} {H₃ : Quiver.{h₃} O₃}

/-- A strict 2-functor between implicit 2-categories that takes generators to generators.
The singleton condition determines the generator map uniquely. -/
structure ImplicitTwoFunctor (D₁ : ImplicitTwoCategory.{s₁} O₁ H₁)
    (D₂ : ImplicitTwoCategory.{s₂} O₂ H₂) extends
    StrictPseudofunctor D₁.HorizontalBicategory D₂.HorizontalBicategory where
  /-- The action on generating arrows, over the object map of the strict 2-functor. -/
  generator {a b : O₁} : @Quiver.Hom O₁ H₁ a b →
    @Quiver.Hom O₂ H₂ (obj ⟨a⟩).obj (obj ⟨b⟩).obj
  /-- The strict 2-functor extends the generator map on singleton paths. -/
  map_singleton {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    (map (⟨@Quiver.Hom.toPath O₁ H₁ a b f⟩ :
      (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩)).edge =
        @Quiver.Hom.toPath O₂ H₂ _ _ (generator f)

namespace ImplicitTwoFunctor

attribute [simp] map_singleton

variable {D₁ : ImplicitTwoCategory.{s₁} O₁ H₁}
  {D₂ : ImplicitTwoCategory.{s₂} O₂ H₂}
  {D₃ : ImplicitTwoCategory.{s₃} O₃ H₃}

/-- An implicit 2-functor has no extra choice of generator map. -/
@[ext]
theorem ext {F G : ImplicitTwoFunctor D₁ D₂}
    (h : F.toStrictPseudofunctor = G.toStrictPseudofunctor) : F = G := by
  rcases F with ⟨F, Fg, hF⟩
  rcases G with ⟨G, Gg, hG⟩
  cases h
  have hg : @Fg = @Gg := by
    funext a b f
    exact Quiver.Hom.toPath_injective (Q := H₂) ((hF f).symm.trans (hG f))
  cases hg
  rfl

/-- Forgetting the double presentation gives a generator-preserving strict 2-functor.
The body is exposed so the object and path maps compute in dependent cell types. -/
@[expose]
def ofDoubleFunctor (F : ImplicitDoubleFunctor D₁ D₂) : ImplicitTwoFunctor D₁ D₂ where
  toStrictPseudofunctor := F.toStrictDoubleFunctor.mapHorizontalBicategory
  generator := F.hGenerator
  map_singleton := F.hMap_toPath

@[simp]
theorem ofDoubleFunctor_generator (F : ImplicitDoubleFunctor D₁ D₂) {a b : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) : (ofDoubleFunctor F).generator f = F.hGenerator f := (rfl)

@[simp]
theorem ofDoubleFunctor_toStrictPseudofunctor (F : ImplicitDoubleFunctor D₁ D₂) :
    (ofDoubleFunctor F).toStrictPseudofunctor =
      F.toStrictDoubleFunctor.mapHorizontalBicategory := (rfl)

/-- The quiver map on generators, with the object map of the strict 2-functor. -/
abbrev prefunctor (F : ImplicitTwoFunctor D₁ D₂) : @Prefunctor O₁ H₁ O₂ H₂ :=
  @Prefunctor.mk O₁ H₁ O₂ H₂ (fun a ↦ (F.obj ⟨a⟩).obj) (fun {_ _} f ↦ F.generator f)

/-- The action on all paths is forced by the action on generators. -/
theorem map_edge_eq_mapPath (F : ImplicitTwoFunctor D₁ D₂) {a b : O₁}
    (p : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩) :
    (F.map p).edge = @Prefunctor.mapPath O₁ H₁ O₂ H₂ F.prefunctor a b p.edge := by
  let : Category O₁ := pathCategory O₁ H₁
  let : Category O₂ := pathCategory O₂ H₂
  let G : @Functor O₁ (pathCategory O₁ H₁) O₂ (pathCategory O₂ H₂) := {
    obj a := (F.obj ⟨a⟩).obj
    map p := (F.map ⟨p⟩).edge
    map_id a := congrArg (HorizontalGlobular.edge (D := D₂)) (F.map_id ⟨a⟩)
    map_comp p q := congrArg (HorizontalGlobular.edge (D := D₂)) (F.map_comp ⟨p⟩ ⟨q⟩) }
  exact G.map_eq_mapPath (Q₁ := H₁) (Q₂ := H₂) F.generator (fun f ↦ F.map_singleton f) p.edge

/-- Recover the double functor from a generator-preserving strict 2-functor. Every vertical
boundary is empty, so the action on globular cells determines the entire cell map.
The body is exposed so the boundary object and path maps compute in dependent cell types. -/
@[expose]
def toDoubleFunctor (F : ImplicitTwoFunctor D₁ D₂) : ImplicitDoubleFunctor D₁ D₂ where
  obj a := (F.obj ⟨a⟩).obj
  hMap p := (F.map ⟨p⟩).edge
  hMap_id a := congrArg (HorizontalGlobular.edge (D := D₂)) (F.map_id ⟨a⟩)
  hMap_comp p q := congrArg (HorizontalGlobular.edge (D := D₂)) (F.map_comp ⟨p⟩ ⟨q⟩)
  vMap {a b} l := @Prefunctor.mapPath O₁ (GlobularDouble.emptyQuiver O₁)
    O₂ (GlobularDouble.emptyQuiver O₂)
    (@Prefunctor.mk O₁ (GlobularDouble.emptyQuiver O₁) O₂ (GlobularDouble.emptyQuiver O₂)
      (fun a ↦ (F.obj ⟨a⟩).obj) (fun {_ _} f ↦ f.elim)) a b l
  vMap_id _ := rfl
  vMap_comp l r := by
    cases l <;> cases r <;> first | rfl | contradiction
  map {a b c d p q l r} α := by
    cases l with
    | cons _ f => exact f.elim
    | nil =>
      cases r with
      | cons _ f => exact f.elim
      | nil => exact (F.map₂ (⟨α⟩ :
          (⟨p⟩ : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩) ⟶ ⟨q⟩)).cell
  map_hId {a b} l := by
    cases l with
    | cons _ f => exact f.elim
    | nil =>
      dsimp only [Prefunctor.mapPath]
      have e : (⟨D₁.hId (@Quiver.Path.nil O₁ (GlobularDouble.emptyQuiver O₁) a)⟩ :
          (𝟙 (⟨a⟩ : D₁.HorizontalBicategory)) ⟶ 𝟙 (⟨a⟩ : D₁.HorizontalBicategory)) =
          𝟙 (𝟙 (⟨a⟩ : D₁.HorizontalBicategory)) :=
        HorizontalGlobular.hom_ext (D₁.hId_id a)
      rw [e]
      erw [F.map₂_id, HorizontalGlobular.id_cell, D₂.hId_id]
      exact (cast_vId (D := D₂.toDoubleCategoryStruct)
        (congrArg (HorizontalGlobular.edge (D := D₂)) (F.map_id ⟨a⟩)).symm).symm
  map_vId p := congrArg HorizontalGlobular.Hom.cell (F.map₂_id ⟨p⟩)
  map_hComp {a b c d e f p q r t l m n} α β := by
    cases l <;> cases m <;> cases n <;> try contradiction
    exact F.toStrictPseudofunctor.map_hComp_cell
      (⟨α⟩ : (⟨p⟩ : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩) ⟶ ⟨r⟩) ⟨β⟩
  map_vComp {a b c d e f p q r l m n t} α β := by
    cases l <;> cases m <;> cases n <;> cases t <;> try contradiction
    exact congrArg HorizontalGlobular.Hom.cell
      (F.map₂_comp (⟨α⟩ :
        (⟨p⟩ : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩) ⟶ ⟨q⟩) ⟨β⟩)
  hGenerator := F.generator
  vGenerator f := f.elim
  hMap_toPath := F.map_singleton
  vMap_toPath f := f.elim

@[simp]
theorem toDoubleFunctor_obj (F : ImplicitTwoFunctor D₁ D₂) (a : O₁) :
    F.toDoubleFunctor.obj a = (F.obj ⟨a⟩).obj := (rfl)

theorem toDoubleFunctor_hMap (F : ImplicitTwoFunctor D₁ D₂) {a b : O₁}
    (p : @Quiver.Path O₁ H₁ a b) :
    F.toDoubleFunctor.hMap p = (F.map ⟨p⟩).edge := (rfl)

@[simp]
theorem toDoubleFunctor_hGenerator (F : ImplicitTwoFunctor D₁ D₂) {a b : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) : F.toDoubleFunctor.hGenerator f = F.generator f := (rfl)

/-- The cell action of the recovered double functor is exactly the 2-cell action. -/
@[simp]
theorem toDoubleFunctor_map (F : ImplicitTwoFunctor D₁ D₂) {a b : O₁}
    {p q : (⟨a⟩ : D₁.HorizontalBicategory) ⟶ ⟨b⟩} (α : p ⟶ q) :
    F.toDoubleFunctor.map α.cell = (F.map₂ α).cell := (rfl)

/-- Recovering a double functor after taking its strict 2-functor loses no cells or
generators, including cells between nonsingleton paths. -/
@[simp]
theorem ofDoubleFunctor_toDoubleFunctor (F : ImplicitDoubleFunctor D₁ D₂) :
    (ofDoubleFunctor F).toDoubleFunctor = F := by
  apply ImplicitDoubleFunctor.ext
  apply StrictDoubleFunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b l
    cases l with
    | cons _ f => exact f.elim
    | nil => exact heq_of_eq (F.vMap_id a).symm
  · intro a b c d p q l r α
    cases l <;> cases r <;> try contradiction
    dsimp only [toDoubleFunctor, ofDoubleFunctor, StrictDoubleFunctor.mapHorizontalBicategory,
      StrictPseudofunctor.mk'']
    rw [StrictDoubleFunctor.horizontalGlobularFunctor_map_cell]
    exact Cell.cast_heq _ _ _ _ _

/-- Passing through the double presentation recovers the original strict 2-functor,
including its specified strict comparison maps. -/
@[simp]
theorem toDoubleFunctor_ofDoubleFunctor (F : ImplicitTwoFunctor D₁ D₂) :
    ofDoubleFunctor F.toDoubleFunctor = F := by
  apply ext
  have hI := F.mapId_eq_eqToIso
  have hC {a b c : D₁.HorizontalBicategory} (f : a ⟶ b) (g : b ⟶ c) :=
    F.mapComp_eq_eqToIso f g
  rcases F with ⟨⟨⟨⟨P, mI, mC, hwl, hwr, ha, hl, hr⟩, hid, hmi⟩, hcomp, hmc⟩, gen, hs⟩
  dsimp only at hid hcomp
  dsimp only at hI hC
  have hi : mI = fun a ↦ eqToIso (hid a) := funext hI
  have hc : @mC = fun a b c f g ↦ eqToIso (hcomp f g) := by
    funext a b c f g
    exact hC f g
  subst mI mC
  rfl

/-- Generator-preserving strict 2-functors and double functors of empty-vertical
presentations are the same data. -/
def doubleFunctorEquiv : ImplicitTwoFunctor D₁ D₂ ≃ ImplicitDoubleFunctor D₁ D₂ where
  toFun := toDoubleFunctor
  invFun := ofDoubleFunctor
  left_inv := toDoubleFunctor_ofDoubleFunctor
  right_inv := ofDoubleFunctor_toDoubleFunctor

@[simp]
theorem doubleFunctorEquiv_apply (F : ImplicitTwoFunctor D₁ D₂) :
    doubleFunctorEquiv F = F.toDoubleFunctor := (rfl)

@[simp]
theorem doubleFunctorEquiv_symm_apply (F : ImplicitDoubleFunctor D₁ D₂) :
    doubleFunctorEquiv.symm F = ofDoubleFunctor F := (rfl)

variable (D₁) in
/-- The identity generator-preserving strict 2-functor. The body is exposed so its object
and path maps compute in dependent cell types. -/
@[expose]
def id : ImplicitTwoFunctor D₁ D₁ := ofDoubleFunctor (ImplicitDoubleFunctor.id D₁)

/-- Composition of implicit 2-functors, in diagrammatic order. The body is exposed so its
object and path maps compute in dependent cell types. -/
@[expose]
def comp (F : ImplicitTwoFunctor D₁ D₂) (G : ImplicitTwoFunctor D₂ D₃) :
    ImplicitTwoFunctor D₁ D₃ := ofDoubleFunctor (F.toDoubleFunctor.comp G.toDoubleFunctor)

@[simp]
theorem id_toStrictPseudofunctor :
    (id D₁).toStrictPseudofunctor = StrictPseudofunctor.id D₁.HorizontalBicategory := (rfl)

/-- Composition retains the original strict 2-functor composition, including its cell map. -/
@[simp]
theorem comp_toStrictPseudofunctor (F : ImplicitTwoFunctor D₁ D₂)
    (G : ImplicitTwoFunctor D₂ D₃) :
    (F.comp G).toStrictPseudofunctor = F.toStrictPseudofunctor.comp G.toStrictPseudofunctor := by
  rw [comp, ofDoubleFunctor_toStrictPseudofunctor, ImplicitDoubleFunctor.comp_toStrictDoubleFunctor,
    StrictDoubleFunctor.comp_mapHorizontalBicategory]
  exact congrArg₂ StrictPseudofunctor.comp
    (congrArg toStrictPseudofunctor (toDoubleFunctor_ofDoubleFunctor F))
    (congrArg toStrictPseudofunctor (toDoubleFunctor_ofDoubleFunctor G))

@[simp]
theorem id_generator {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    (id D₁).generator f = f := (rfl)

@[simp]
theorem comp_generator (F : ImplicitTwoFunctor D₁ D₂) (G : ImplicitTwoFunctor D₂ D₃)
    {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    (F.comp G).generator f = G.generator (F.generator f) := (rfl)

@[simp]
theorem id_toDoubleFunctor : (id D₁).toDoubleFunctor = ImplicitDoubleFunctor.id D₁ :=
  ofDoubleFunctor_toDoubleFunctor _

@[simp]
theorem comp_toDoubleFunctor (F : ImplicitTwoFunctor D₁ D₂) (G : ImplicitTwoFunctor D₂ D₃) :
    (F.comp G).toDoubleFunctor = F.toDoubleFunctor.comp G.toDoubleFunctor :=
  ofDoubleFunctor_toDoubleFunctor _

@[simp]
theorem ofDoubleFunctor_id : ofDoubleFunctor (ImplicitDoubleFunctor.id D₁) = id D₁ := (rfl)

@[simp]
theorem ofDoubleFunctor_comp (F : ImplicitDoubleFunctor D₁ D₂)
    (G : ImplicitDoubleFunctor D₂ D₃) :
    ofDoubleFunctor (F.comp G) = (ofDoubleFunctor F).comp (ofDoubleFunctor G) := by
  simp only [comp, ofDoubleFunctor_toDoubleFunctor]

@[simp]
theorem id_comp (F : ImplicitTwoFunctor D₁ D₂) : (id D₁).comp F = F := by
  apply doubleFunctorEquiv.injective
  simp only [doubleFunctorEquiv, Equiv.coe_fn_mk, comp_toDoubleFunctor,
    id_toDoubleFunctor, ImplicitDoubleFunctor.id_comp]

@[simp]
theorem comp_id (F : ImplicitTwoFunctor D₁ D₂) : F.comp (id D₂) = F := by
  apply doubleFunctorEquiv.injective
  simp only [doubleFunctorEquiv, Equiv.coe_fn_mk, comp_toDoubleFunctor,
    id_toDoubleFunctor, ImplicitDoubleFunctor.comp_id]

/-- Composition of generator-preserving strict 2-functors is associative. -/
theorem comp_assoc {O₄ : Type u₄} {H₄ : Quiver.{h₄} O₄} {D₄ : ImplicitTwoCategory.{s₄} O₄ H₄}
    (F : ImplicitTwoFunctor D₁ D₂) (G : ImplicitTwoFunctor D₂ D₃)
    (K : ImplicitTwoFunctor D₃ D₄) : (F.comp G).comp K = F.comp (G.comp K) := by
  apply doubleFunctorEquiv.injective
  simp only [doubleFunctorEquiv, Equiv.coe_fn_mk, comp_toDoubleFunctor,
    ImplicitDoubleFunctor.comp_assoc]

/-- The horizontal strict 2-functor induced by `toDoubleFunctor` is the original strict
2-functor. -/
@[simp]
theorem toDoubleFunctor_mapHorizontalBicategory (F : ImplicitTwoFunctor D₁ D₂) :
    F.toDoubleFunctor.toStrictDoubleFunctor.mapHorizontalBicategory = F.toStrictPseudofunctor := by
  rw [← ofDoubleFunctor_toStrictPseudofunctor, toDoubleFunctor_ofDoubleFunctor]

/-- The underlying strict double functor of `toDoubleFunctor` agrees with the inverse of
`StrictDoubleCategory.emptyVerticalFunctorEquiv` on the underlying strict 2-functor. -/
theorem toDoubleFunctor_toStrictDoubleFunctor (F : ImplicitTwoFunctor D₁ D₂) :
    F.toDoubleFunctor.toStrictDoubleFunctor =
      StrictDoubleCategory.emptyVerticalFunctorEquiv.symm F.toStrictPseudofunctor := by
  apply StrictDoubleCategory.emptyVerticalFunctorEquiv.injective
  simp only [StrictDoubleCategory.emptyVerticalFunctorEquiv_apply, Equiv.apply_symm_apply,
    toDoubleFunctor_mapHorizontalBicategory]

end ImplicitTwoFunctor

end TauCeti
