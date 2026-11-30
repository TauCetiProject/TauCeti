/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Functor

/-!
# Pulling back double categories along boundary functors

Two functorial maps of edges with a common object map pull back a strict double category.
A cell is an original cell on the mapped boundary; pasting inserts the equalities expressing
preservation of edge composition. The resulting projection is a strict double functor and
is bijective on cells with each fixed boundary. The horizontal functor supplies the common
object map; the vertical map and its functor laws are supplied over that same map.
-/

public section

universe s u₁ u₂ h₁ h₂ v₁ v₂

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O₁ : Type u₁} {H₁ : Category.{h₁} O₁} {V₁ : Category.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Category.{h₂} O₂} {V₂ : Category.{v₂} O₂}

namespace DoubleCategoryStruct

variable (D : DoubleCategoryStruct.{s} O₂ H₂ V₂)
  (F : @Functor O₁ H₁ O₂ H₂)
  (vMap : {a b : O₁} → Edge V₁ a b → Edge V₂ (F.obj a) (F.obj b))
  (vMap_id : ∀ a, vMap (edgeId V₁ a) = edgeId V₂ (F.obj a))
  (vMap_comp : ∀ {a b c} (f : Edge V₁ a b) (g : Edge V₁ b c),
    vMap (edgeComp V₁ f g) = edgeComp V₂ (vMap f) (vMap g))

/-- Pull back cells and both pastings along two edge maps over the same object map.
The body is exposed to make the boundary-indexed cell types compute. -/
@[expose]
def comap : DoubleCategoryStruct.{s} O₁ H₁ V₁ where
  Cell p q l r := D.Cell (F.map p) (F.map q) (vMap l) (vMap r)
  hId f := (D.hId (vMap f)).cast (F.map_id _).symm (F.map_id _).symm rfl rfl
  vId f := (D.vId (F.map f)).cast rfl rfl (vMap_id _).symm (vMap_id _).symm
  hComp α β := (D.hComp α β).cast (F.map_comp _ _).symm (F.map_comp _ _).symm rfl rfl
  vComp α β := (D.vComp α β).cast rfl rfl (vMap_comp _ _).symm (vMap_comp _ _).symm

/-- Transport of pulled-back cells is transport along the mapped boundary equalities. -/
@[simp]
theorem comap_cast {a b c d : O₁} {p p' : Edge H₁ a b} {q q' : Edge H₁ c d}
    {l l' : Edge V₁ a c} {r r' : Edge V₁ b d}
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r')
    (α : (comap D F vMap vMap_id vMap_comp).Cell p q l r) :
    Cell.cast (D := comap D F vMap vMap_id vMap_comp) hp hq hl hr α =
      α.cast (congrArg F.map hp) (congrArg F.map hq) (congrArg vMap hl) (congrArg vMap hr) := by
  subst hp hq hl hr
  rfl

end DoubleCategoryStruct

namespace StrictDoubleCategory

variable (D : StrictDoubleCategory.{s} O₂ H₂ V₂)
  (F : @Functor O₁ H₁ O₂ H₂)
  (vMap : {a b : O₁} → Edge V₁ a b → Edge V₂ (F.obj a) (F.obj b))
  (vMap_id : ∀ a, vMap (edgeId V₁ a) = edgeId V₂ (F.obj a))
  (vMap_comp : ∀ {a b c} (f : Edge V₁ a b) (g : Edge V₁ b c),
    vMap (edgeComp V₁ f g) = edgeComp V₂ (vMap f) (vMap g))

/-- The strict double category pulled back along functorial boundary maps. All laws are
inherited from the original cells, with equality transports on the mapped edges. -/
@[expose]
def comap : StrictDoubleCategory.{s} O₁ H₁ V₁ where
  toDoubleCategoryStruct :=
    DoubleCategoryStruct.comap D.toDoubleCategoryStruct F vMap vMap_id vMap_comp
  hId_hComp α := by
    rw [DoubleCategoryStruct.comap_cast]
    dsimp only [DoubleCategoryStruct.comap]
    erw [hComp_cast_left, D.hId_hComp, Cell.cast_cast, Cell.cast_cast]
  hComp_hId α := by
    rw [DoubleCategoryStruct.comap_cast]
    dsimp only [DoubleCategoryStruct.comap]
    erw [hComp_cast_right, D.hComp_hId, Cell.cast_cast, Cell.cast_cast]
  vId_vComp α := by
    rw [DoubleCategoryStruct.comap_cast]
    dsimp only [DoubleCategoryStruct.comap]
    erw [vComp_cast_top, D.vId_vComp, Cell.cast_cast, Cell.cast_cast]
  vComp_vId α := by
    rw [DoubleCategoryStruct.comap_cast]
    dsimp only [DoubleCategoryStruct.comap]
    erw [vComp_cast_bottom, D.vComp_vId, Cell.cast_cast, Cell.cast_cast]
  hComp_assoc α β γ := by
    rw [DoubleCategoryStruct.comap_cast]
    dsimp only [DoubleCategoryStruct.comap]
    erw [hComp_cast_left, hComp_cast_right, D.hComp_assoc]
    simp only [Cell.cast_cast]
  vComp_assoc α β γ := by
    rw [DoubleCategoryStruct.comap_cast]
    dsimp only [DoubleCategoryStruct.comap]
    erw [vComp_cast_top, vComp_cast_bottom, D.vComp_assoc]
    simp only [Cell.cast_cast]
  interchange α β γ δ := by
    dsimp only [DoubleCategoryStruct.comap]
    erw [vComp_cast_cast, hComp_cast_cast, D.interchange]
    simp only [Cell.cast_cast]
  hId_comp f g := by
    dsimp only [DoubleCategoryStruct.comap]
    erw [vComp_cast_cast, ← D.hId_comp]
    rw [← cast_hId (D := D.toDoubleCategoryStruct) (vMap_comp f g).symm]
    simp only [Cell.cast_cast]
  vId_comp f g := by
    dsimp only [DoubleCategoryStruct.comap]
    erw [hComp_cast_cast, ← D.vId_comp]
    rw [← cast_vId (D := D.toDoubleCategoryStruct) (F.map_comp f g).symm]
    simp only [Cell.cast_cast]
  hId_id a := by
    dsimp only [DoubleCategoryStruct.comap]
    rw [← cast_hId (D := D.toDoubleCategoryStruct) (vMap_id a).symm,
      ← cast_vId (D := D.toDoubleCategoryStruct) (F.map_id a).symm, D.hId_id]
    simp only [Cell.cast_cast]

/-- The projection of a pulled-back double category to its original double category.
Its cell map is the identity on each mapped boundary. -/
@[expose, simps obj hMap vMap map]
def comapProjection : StrictDoubleFunctor (D.comap F vMap vMap_id vMap_comp) D where
  obj := F.obj
  hMap := F.map
  hMap_id := F.map_id
  hMap_comp := F.map_comp
  vMap := vMap
  vMap_id := vMap_id
  vMap_comp := vMap_comp
  map α := α
  map_hId _ := rfl
  map_vId _ := rfl
  map_hComp _ _ := rfl
  map_vComp _ _ := rfl

/-- Cells on a fixed pulled-back boundary are in bijection with the original cells on its
image. This supplies both construction and elimination without unfolding the double category. -/
def comapCellEquiv {a b c d : O₁} (p : Edge H₁ a b) (q : Edge H₁ c d)
    (l : Edge V₁ a c) (r : Edge V₁ b d) :
    (D.comap F vMap vMap_id vMap_comp).Cell p q l r ≃
      D.Cell (F.map p) (F.map q) (vMap l) (vMap r) := Equiv.refl _

/-- The cell bijection is the cell action of the projection. -/
@[simp]
theorem comapCellEquiv_apply {a b c d : O₁} {p : Edge H₁ a b} {q : Edge H₁ c d}
    {l : Edge V₁ a c} {r : Edge V₁ b d}
    (α : (D.comap F vMap vMap_id vMap_comp).Cell p q l r) :
    D.comapCellEquiv F vMap vMap_id vMap_comp p q l r α =
      (D.comapProjection F vMap vMap_id vMap_comp).map α := (rfl)

end StrictDoubleCategory

end TauCeti
