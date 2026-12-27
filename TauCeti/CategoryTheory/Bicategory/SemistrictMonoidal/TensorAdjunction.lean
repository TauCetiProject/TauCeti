/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Tensor
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjunctions between separated tensor words

The strict fixed-slot tensor functors preserve adjunctions. Their composite has the
standard left tensor word and the reverse right tensor word. The inverse tensorator
transports its unit to the standard right word; the forward tensorator transports
its counit. Neither original unit nor counit is required to be invertible.

The fixed-slot and exchange conventions are those of Baez–Neuchl, Higher-Dimensional
Algebra I (1996), Section 2.1, Definition 2 and Lemma 4, printed pages 10–12.
Preservation of adjunctions by 2-functors is described in Lack, A 2-Categories Companion,
Section 2.1, printed pages 9–10. The formulas below are derived from the landed tensor API.
-/

public section

universe w v u

open CategoryTheory Bicategory

namespace TauCeti.SemistrictMonoidal

variable {B : Type u} [Bicategory.{w, v} B]

variable [SemistrictMonoidal B] {a b c d : B}
  {f : a ⟶ b} {f' : b ⟶ a} {g : c ⟶ d} {g' : d ⟶ c}

/-- The two fixed-slot adjunctions compose with the reverse right tensor word. -/
@[expose]
def tensorAdjunctionComposite (af : f ⊣ f') (ag : g ⊣ g') :
    (tensorLeftMap a g ≫ tensorRightMap f d) ⊣
      (tensorRightMap f' d ≫ tensorLeftMap a g') :=
  ((tensorLeft a).mapAdjunction ag).comp ((tensorRight d).mapAdjunction af)

/-- The left triangle after transporting the reverse right tensor word. -/
theorem tensorAdjunction_left_triangle (af : f ⊣ f') (ag : g ⊣ g') :
    leftZigzag
      ((tensorAdjunctionComposite af ag).unit ≫
        (tensorLeftMap a g ≫ tensorRightMap f d) ◁ (tensorator f' g').inv)
      ((tensorator f' g').hom ▷ (tensorLeftMap a g ≫ tensorRightMap f d) ≫
        (tensorAdjunctionComposite af ag).counit) =
      (λ_ (tensorLeftMap a g ≫ tensorRightMap f d)).hom ≫
        (ρ_ (tensorLeftMap a g ≫ tensorRightMap f d)).inv := by
  let l := (tensorLeftMap a g ≫ tensorRightMap f d)
  let adj := tensorAdjunctionComposite af ag
  let e := tensorator f' g'
  calc
    _ = adj.unit ▷ l ⊗≫ l ◁ ((e.inv ≫ e.hom) ▷ l) ⊗≫ l ◁ adj.counit := by
      bicategory
    _ = leftZigzag adj.unit adj.counit := by
      rw [e.inv_hom_id, id_whiskerRight, whiskerLeft_id]
      bicategory
    _ = _ := adj.left_triangle

/-- The right triangle after transporting the reverse right tensor word. -/
theorem tensorAdjunction_right_triangle (af : f ⊣ f') (ag : g ⊣ g') :
    rightZigzag
      ((tensorAdjunctionComposite af ag).unit ≫
        (tensorLeftMap a g ≫ tensorRightMap f d) ◁ (tensorator f' g').inv)
      ((tensorator f' g').hom ▷ (tensorLeftMap a g ≫ tensorRightMap f d) ≫
        (tensorAdjunctionComposite af ag).counit) =
      (ρ_ (tensorLeftMap b g' ≫ tensorRightMap f' c)).hom ≫
        (λ_ (tensorLeftMap b g' ≫ tensorRightMap f' c)).inv := by
  let l := (tensorLeftMap a g ≫ tensorRightMap f d)
  let r := tensorRightMap f' d ≫ tensorLeftMap a g'
  let s := tensorLeftMap b g' ≫ tensorRightMap f' c
  let adj := tensorAdjunctionComposite af ag
  let e := tensorator f' g'
  calc
    _ = s ◁ adj.unit ⊗≫ ((s ≫ l) ◁ e.inv ≫ (e.hom ▷ l) ▷ s) ⊗≫
        adj.counit ▷ s := by
      unfold rightZigzag
      bicategory
    _ = (s ◁ adj.unit ≫ e.hom ▷ (l ≫ r)) ⊗≫
        ((r ≫ l) ◁ e.inv ≫ adj.counit ▷ s) := by
      rw [whisker_exchange (e.hom ▷ l) e.inv]
      bicategory
    _ = e.hom ▷ 𝟙 (a ⊠ c) ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 (b ⊠ d) ◁ e.inv := by
      rw [whisker_exchange e.hom adj.unit, whisker_exchange adj.counit e.inv]
      unfold rightZigzag
      bicategory
    _ = (ρ_ s).hom ≫ e.hom ≫ e.inv ≫ (λ_ s).inv := by
      rw [adj.right_triangle]
      bicategory
    _ = _ := by simp [s]

/-- Tensor two adjunctions using the standard tensor word for both legs. -/
@[expose]
def tensorAdjunction (af : f ⊣ f') (ag : g ⊣ g') :
    (tensorLeftMap a g ≫ tensorRightMap f d) ⊣
      (tensorLeftMap b g' ≫ tensorRightMap f' c) where
  unit := (tensorAdjunctionComposite af ag).unit ≫
    (tensorLeftMap a g ≫ tensorRightMap f d) ◁ (tensorator f' g').inv
  counit := (tensorator f' g').hom ▷ (tensorLeftMap a g ≫ tensorRightMap f d) ≫
    (tensorAdjunctionComposite af ag).counit
  left_triangle := tensorAdjunction_left_triangle af ag
  right_triangle := tensorAdjunction_right_triangle af ag

/-- The transported unit uses the inverse tensorator. -/
@[simp]
theorem tensorAdjunction_unit (af : f ⊣ f') (ag : g ⊣ g') :
    (tensorAdjunction af ag).unit = (tensorAdjunctionComposite af ag).unit ≫
      (tensorLeftMap a g ≫ tensorRightMap f d) ◁ (tensorator f' g').inv := rfl

/-- The transported counit uses the forward tensorator. -/
@[simp]
theorem tensorAdjunction_counit (af : f ⊣ f') (ag : g ⊣ g') :
    (tensorAdjunction af ag).counit = (tensorator f' g').hom ▷
      (tensorLeftMap a g ≫ tensorRightMap f d) ≫
        (tensorAdjunctionComposite af ag).counit := rfl

end TauCeti.SemistrictMonoidal
