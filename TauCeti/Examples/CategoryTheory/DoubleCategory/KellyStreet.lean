/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Category.ULift
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Cat
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Comparison
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Extraction.Cat

/-!
# The Kelly–Street isomorphism on currying adjunctions

In the strict 2-category `Cat.{u, u + 1}`, Bhavik Mehta's currying adjunctions
`Types.tensorProductAdjunction A : tensorLeft A ⊣ coyoneda.obj (Opposite.op A)`
supply non-identity specified vertical adjunctions whose composition is strictly
associative and unital on full adjunction data, including units and counits.

On squares between `tensorLeft` functors induced by functions `h : B × M → N × A`,
we compute the Kelly–Street double isomorphism `ordinaryMatesDoubleIso`, both identity
squares, both pastings (horizontal and vertical, with reversed right-adjoint order),
a `2 × 2` middle-four interchange grid, and agreement with extraction of the
general represented mates isomorphism `representedMatesDoubleIso`. Concrete natural-number
evaluations confirm non-degeneracy. A final section transports the same currying data
along `ULiftHomULiftCategory.equiv` to verify that the local `CategoryTheory.mateEquiv`
retains eight independent universe parameters while matching the fixed-`Cat` formula.

## References

* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), Proposition 2.2.
* E. Cheng, N. Gurski and E. Riehl, *Cyclic multicategories, multivariable adjunctions
  and mates*, Journal of K-Theory **13** (2014), Definition 1.1 and Theorem 1.2.
* Joël Riou's `CategoryTheory.Bicategory.toNatTrans_mateEquiv` and Jakob von Raumer
  and Joël Riou's `CategoryTheory.TwoSquare` in Mathlib.
-/

public section

namespace TauCeti.Examples.KellyStreet

open CategoryTheory CategoryTheory.Bicategory StrictDoubleCategory
open TauCeti.Bicategory

section CurryingAdjunctions

universe u

/-- The category of types in universe `u`, viewed as an object of `Cat.{u, u + 1}`. -/
abbrev typeCat : Cat.{u, u + 1} := Cat.of (Type u)

/-- Left product with `A : Type u` as a 1-cell in `Cat.{u, u + 1}`. -/
@[expose]
noncomputable def tensorLeftHom (A : Type u) : typeCat.{u} ⟶ typeCat.{u} :=
  (MonoidalCategory.tensorLeft A).toCatHom

/-- The currying adjunction `(A × -) ⊣ (A → -)` as a specified vertical edge in
`Cat.{u, u + 1}`. -/
@[expose]
noncomputable def curryingAdj (A : Type u) : Adj.Hom typeCat.{u} typeCat.{u} :=
  Adj.Hom.mk (Types.tensorProductAdjunction A).toCat

/-- Precomposing a currying adjunction with the identity adjunction recovers the full
specified adjunction, including unit and counit. -/
theorem id_comp_curryingAdj (A : Type u) :
    ((𝟙 (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ≫ curryingAdj A :
      (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩)) = curryingAdj A :=
  Adj.id_comp (curryingAdj A)

/-- Postcomposing a currying adjunction with the identity adjunction recovers the full
specified adjunction. -/
theorem comp_id_curryingAdj (A : Type u) :
    ((curryingAdj A ≫ 𝟙 (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) :
      (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩)) = curryingAdj A :=
  Adj.comp_id (curryingAdj A)

/-- Reassociating three currying adjunctions produces strictly equal specified
adjunctions. -/
theorem assoc_curryingAdj (A B C : Type u) :
    (((curryingAdj A ≫ curryingAdj B) ≫ curryingAdj C :
      (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩)) =
      curryingAdj A ≫ (curryingAdj B ≫ curryingAdj C) :=
  Adj.assoc (curryingAdj A) (curryingAdj B) (curryingAdj C)

/-- The two parenthesized triple composites of currying adjunctions have equal units. -/
theorem assoc_curryingAdj_unit (A B C : Type u) :
    HEq (((curryingAdj A ≫ curryingAdj B) ≫ curryingAdj C :
        (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩).adj.unit)
      ((curryingAdj A ≫ (curryingAdj B ≫ curryingAdj C) :
        (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩).adj.unit) :=
  congr_arg_heq
    (fun f : (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩ ↦ f.adj.unit)
    (assoc_curryingAdj A B C)

/-- The two parenthesized triple composites of currying adjunctions have equal counits. -/
theorem assoc_curryingAdj_counit (A B C : Type u) :
    HEq (((curryingAdj A ≫ curryingAdj B) ≫ curryingAdj C :
        (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩).adj.counit)
      ((curryingAdj A ≫ (curryingAdj B ≫ curryingAdj C) :
        (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩).adj.counit) :=
  congr_arg_heq
    (fun f : (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩ ↦ f.adj.counit)
    (assoc_curryingAdj A B C)

/-- The currying adjunction for `Bool` is not the identity adjunction. -/
theorem curryingAdj_bool_ne_id :
    (curryingAdj Bool : (⟨typeCat.{0}⟩ : Adj Cat.{0, 1}) ⟶ ⟨typeCat.{0}⟩) ≠
      𝟙 (⟨typeCat.{0}⟩ : Adj Cat.{0, 1}) := by
  intro h
  have hobj := congrArg (fun f : (⟨typeCat.{0}⟩ : Adj Cat.{0, 1}) ⟶ ⟨typeCat.{0}⟩ ↦
    f.l.toFunctor.obj Unit) h
  dsimp [curryingAdj, Types.tensorProductAdjunction, MonoidalCategory.tensorLeft] at hobj
  rw [types_tensorObj_def] at hobj
  have hsub : Subsingleton (Bool × Unit) := hobj.symm ▸ (inferInstance : Subsingleton Unit)
  have hne : (true, ()) ≠ (false, ()) := by decide
  exact hne (Subsingleton.elim _ _)

end CurryingAdjunctions

section ParametricSquares

universe u

/-- Natural transformation `(B × M × X) → (N × A × X)` induced by a map
`h : B × M → N × A`, forming a left-adjoint `TwoSquare` between currying functors. -/
@[expose]
def curryingNatTrans {A B M N : Type u} (h : B × M → N × A) :
    TwoSquare (MonoidalCategory.tensorLeft M) (MonoidalCategory.tensorLeft A)
      (MonoidalCategory.tensorLeft B) (MonoidalCategory.tensorLeft N) where
  app _ := TypeCat.ofHom fun p ↦
    let q := h (p.1, p.2.1)
    (q.1, q.2, p.2.2)
  naturality _ _ _ := rfl

/-- Evaluate `curryingNatTrans h` at an object `X` and tuple `(b, m, x)`. -/
theorem curryingNatTrans_app {A B M N X : Type u} (h : B × M → N × A)
    (b : B) (m : M) (x : X) :
    (curryingNatTrans h).app X (b, m, x) = ((h (b, m)).1, (h (b, m)).2, x) :=
  rfl

/-- View `curryingNatTrans h` as a cell in `ordinaryLeftAdjointDoubleCategory Cat`. -/
@[expose]
noncomputable def curryingSquare {A B M N : Type u} (h : B × M → N × A) :
    (ordinaryLeftAdjointDoubleCategory Cat.{u, u + 1}).Cell
      (tensorLeftHom M) (tensorLeftHom N) (curryingAdj A) (curryingAdj B) :=
  (ordinaryLeftAdjointDoubleCategory.cellEquiv (tensorLeftHom M) (tensorLeftHom N)
    (curryingAdj A) (curryingAdj B)).symm (curryingNatTrans h).toCatHom₂

/-- Both composites of `ordinaryMatesDoubleIso Cat` with its inverse are the identity
strict double functor. -/
theorem ordinaryMates_inv_comp_hom :
    (ordinaryMatesDoubleIso Cat.{u, u + 1}).inv.comp
      (ordinaryMatesDoubleIso Cat.{u, u + 1}).hom =
      StrictDoubleFunctor.id (ordinaryRightAdjointDoubleCategory Cat.{u, u + 1}) :=
  (ordinaryMatesDoubleIso Cat.{u, u + 1}).inv_hom_id

/-- The forward ordinary mates functor followed by its inverse is the identity strict
double functor. -/
theorem ordinaryMates_hom_comp_inv :
    (ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.comp
      (ordinaryMatesDoubleIso Cat.{u, u + 1}).inv =
      StrictDoubleFunctor.id (ordinaryLeftAdjointDoubleCategory Cat.{u, u + 1}) :=
  (ordinaryMatesDoubleIso Cat.{u, u + 1}).hom_inv_id

/-- The Kelly–Street isomorphism on `curryingSquare h` agrees with `CategoryTheory.mateEquiv`. -/
theorem ordinaryMates_curryingSquare_toNatTrans {A B M N : Type u} (h : B × M → N × A) :
    ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h)).toNatTrans =
      CategoryTheory.mateEquiv (Types.tensorProductAdjunction A)
        (Types.tensorProductAdjunction B) (curryingNatTrans h) := by
  rw [curryingSquare, ordinaryRightAdjointDoubleCategory.toNatTrans_mates_map]
  erw [Equiv.apply_symm_apply]
  rfl

/-- Component formula for the Kelly–Street mate of `curryingSquare h`. -/
theorem ordinaryMates_curryingSquare_app {A B M N Y : Type u} (h : B × M → N × A) :
    ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h)).toNatTrans.app Y =
      TypeCat.ofHom fun p : M × (A ⟶ Y) ↦
        TypeCat.ofHom fun b : B ↦ ((h (b, p.1)).1, p.2 (h (b, p.1)).2) := by
  rw [ordinaryMates_curryingSquare_toNatTrans]
  rfl

/-- Applying the inverse Kelly–Street functor after the forward functor fixes
`curryingSquare h`. -/
theorem ordinaryMates_inv_hom_curryingSquare {A B M N : Type u} (h : B × M → N × A) :
    (ordinaryMatesDoubleIso Cat.{u, u + 1}).inv.map
      ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h)) =
      curryingSquare h :=
  ordinaryRightAdjointDoubleCategory.mates_inv_map_map (curryingSquare h)

/-- Applying the forward Kelly–Street functor after the inverse functor fixes any
right-adjoint square on the same boundary. -/
theorem ordinaryMates_hom_inv_curryingSquare {A B M N : Type u}
    (β : (ordinaryRightAdjointDoubleCategory Cat.{u, u + 1}).Cell
      (tensorLeftHom M) (tensorLeftHom N) (curryingAdj A) (curryingAdj B)) :
    (ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map
      ((ordinaryMatesDoubleIso Cat.{u, u + 1}).inv.map β) = β :=
  ordinaryRightAdjointDoubleCategory.mates_map_inv_map β

/-- Extracting `representedMatesDoubleIso` through `extractOrdinaryIso` agrees with
`ordinaryMatesDoubleIso` on `curryingSquare h`. -/
theorem extract_representedMates_curryingSquare {A B M N : Type u} (h : B × M → N × A) :
    (rightAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).hom.map
      ((representedMatesDoubleIso Cat.{u, u + 1}).extract.hom.map
        ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
          (curryingSquare h))) =
      (ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h) := by
  have hc := StrictDoubleFunctor.hcongr_map
    (congrArg StrictDoubleIso.hom (extract_mates_trans_extractOrdinaryIso Cat.{u, u + 1}))
    ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map (curryingSquare h))
  apply eq_of_heq
  refine hc.trans ?_
  have hl : (leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).hom.map
      ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
        (curryingSquare h)) = curryingSquare h := by
    erw [leftAdjointDoubleCategory.extractOrdinaryIso_hom_map,
      leftAdjointDoubleCategory.extractOrdinaryIso_inv_map, Equiv.apply_symm_apply]
  erw [StrictDoubleIso.trans_hom, StrictDoubleFunctor.comp_map, hl]
  rfl

/-- Extracted `representedMatesDoubleIso` satisfies the same component formula on
`curryingSquare h`. -/
theorem extract_representedMates_curryingSquare_app {A B M N Y : Type u}
    (h : B × M → N × A) :
    ((rightAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).hom.map
      ((representedMatesDoubleIso Cat.{u, u + 1}).extract.hom.map
        ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
          (curryingSquare h)))).toNatTrans.app Y =
      TypeCat.ofHom fun p : M × (A ⟶ Y) ↦
        TypeCat.ofHom fun b : B ↦ ((h (b, p.1)).1, p.2 (h (b, p.1)).2) := by
  rw [extract_representedMates_curryingSquare, ordinaryMates_curryingSquare_app]

/-- Horizontal identity squares under `ordinaryMatesDoubleIso` evaluate to the identity
on `A ⟶ Y`. -/
theorem ordinaryMates_hId_curryingAdj_app {A Y : Type u} :
    ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map
      ((ordinaryLeftAdjointDoubleCategory Cat.{u, u + 1}).hId
        (curryingAdj A))).toNatTrans.app Y =
      TypeCat.ofHom fun g : A ⟶ Y ↦ g := by
  rw [StrictDoubleFunctor.map_hId]
  erw [DoubleCategoryStruct.Cell.cast_rfl, ordinaryRightAdjointDoubleCategory.toNatTrans_hId]
  rfl

/-- Vertical identity squares under `ordinaryMatesDoubleIso` evaluate to the identity on
`M × X`. -/
theorem ordinaryMates_vId_tensorLeft_app {M X : Type u} :
    ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map
      ((ordinaryLeftAdjointDoubleCategory Cat.{u, u + 1}).vId
        (tensorLeftHom M))).toNatTrans.app X =
      TypeCat.ofHom fun p : M × X ↦ p := by
  rw [StrictDoubleFunctor.map_vId]
  erw [DoubleCategoryStruct.Cell.cast_rfl, ordinaryRightAdjointDoubleCategory.toNatTrans_vId]
  rfl

/-- Horizontal pasting of two currying squares under `ordinaryMatesDoubleIso`, computed
at each component. -/
theorem ordinaryMates_hComp_curryingSquare_app {A B C M₁ M₂ N₁ N₂ Y : Type u}
    (h₁ : B × M₁ → N₁ × A) (h₂ : C × M₂ → N₂ × B) :
    ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map
      ((ordinaryLeftAdjointDoubleCategory Cat.{u, u + 1}).hComp
        (curryingSquare h₁) (curryingSquare h₂))).toNatTrans.app Y =
      TypeCat.ofHom fun p : M₂ × M₁ × (A ⟶ Y) ↦
        TypeCat.ofHom fun c : C ↦
          ((h₂ (c, p.1)).1, (h₁ ((h₂ (c, p.1)).2, p.2.1)).1,
            p.2.2 (h₁ ((h₂ (c, p.1)).2, p.2.1)).2) := by
  rw [StrictDoubleFunctor.map_hComp]
  erw [DoubleCategoryStruct.Cell.cast_rfl, ordinaryRightAdjointDoubleCategory.toNatTrans_hComp,
    TwoSquare.vComp_app, ordinaryMates_curryingSquare_app, ordinaryMates_curryingSquare_app]
  rfl

/-- Vertical pasting of two currying squares under `ordinaryMatesDoubleIso`, exhibiting the
reversed composition of right adjoints. -/
theorem ordinaryMates_vComp_curryingSquare_app {A₁ A₂ B₁ B₂ M N P Y : Type u}
    (h₁ : B₁ × M → N × A₁) (h₃ : B₂ × N → P × A₂) :
    ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map
      ((ordinaryLeftAdjointDoubleCategory Cat.{u, u + 1}).vComp
        (curryingSquare h₁) (curryingSquare h₃))).toNatTrans.app Y =
      TypeCat.ofHom fun p : M × (A₁ ⟶ (A₂ ⟶ Y)) ↦
        TypeCat.ofHom fun b₁ : B₁ ↦
          TypeCat.ofHom fun b₂ : B₂ ↦
            ((h₃ (b₂, (h₁ (b₁, p.1)).1)).1,
              (p.2 (h₁ (b₁, p.1)).2) (h₃ (b₂, (h₁ (b₁, p.1)).1)).2) := by
  rw [StrictDoubleFunctor.map_vComp]
  erw [DoubleCategoryStruct.Cell.cast_rfl, ordinaryRightAdjointDoubleCategory.toNatTrans_vComp,
    TwoSquare.hComp_app, ordinaryMates_curryingSquare_app, ordinaryMates_curryingSquare_app]
  rfl

/-- Taking `ordinaryMatesDoubleIso` across a `2 × 2` grid of currying squares commutes with
middle-four interchange. -/
theorem ordinaryMates_interchange_curryingSquare {A₁ A₂ B₁ B₂ C₁ C₂ M₁ M₂ N₁ N₂ P₁ P₂ : Type u}
    (h₁ : B₁ × M₁ → N₁ × A₁) (h₂ : C₁ × M₂ → N₂ × B₁)
    (h₃ : B₂ × N₁ → P₁ × A₂) (h₄ : C₂ × N₂ → P₂ × B₂) :
    (ordinaryRightAdjointDoubleCategory Cat.{u, u + 1}).vComp
      ((ordinaryRightAdjointDoubleCategory Cat.{u, u + 1}).hComp
        ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h₁))
        ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h₂)))
      ((ordinaryRightAdjointDoubleCategory Cat.{u, u + 1}).hComp
        ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h₃))
        ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h₄))) =
      (ordinaryRightAdjointDoubleCategory Cat.{u, u + 1}).hComp
        ((ordinaryRightAdjointDoubleCategory Cat.{u, u + 1}).vComp
          ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h₁))
          ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h₃)))
        ((ordinaryRightAdjointDoubleCategory Cat.{u, u + 1}).vComp
          ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h₂))
          ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h₄))) :=
  (ordinaryRightAdjointDoubleCategory Cat.{u, u + 1}).interchange _ _ _ _

end ParametricSquares

section ConcreteNatComputations

/-- First concrete transition map on `ℕ × ℕ`. -/
def map₁ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (2 * p.1 + p.2, p.1 + 3 * p.2)

/-- Second concrete transition map on `ℕ × ℕ`. -/
def map₂ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + 5 * p.2, 7 * p.1 + p.2)

/-- Third concrete transition map on `ℕ × ℕ`. -/
def map₃ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + 11 * p.2, 13 * p.1 + p.2)

/-- Evaluate the Kelly–Street mate of `curryingSquare map₁` on concrete natural numbers. -/
theorem concrete_mate_value :
    (TypeCat.Hom.hom (X := ℕ × (ℕ ⟶ ℕ)) (Y := ℕ ⟶ ℕ × ℕ)
      (((ordinaryMatesDoubleIso Cat.{0, 1}).hom.map (curryingSquare map₁)).toNatTrans.app ℕ)
      (1, TypeCat.ofHom (fun a : ℕ ↦ 10 * a + 1))) 2 = (5, 51) := by
  rw [ordinaryMates_curryingSquare_app]
  decide

/-- Evaluate horizontal pasting of `curryingSquare map₁` and `curryingSquare map₂` under
`ordinaryMatesDoubleIso`. -/
theorem concrete_hComp_mate_value :
    (TypeCat.Hom.hom (X := ℕ × ℕ × (ℕ ⟶ ℕ)) (Y := ℕ ⟶ ℕ × ℕ × ℕ)
      (((ordinaryMatesDoubleIso Cat.{0, 1}).hom.map
        ((ordinaryLeftAdjointDoubleCategory Cat.{0, 1}).hComp
          (curryingSquare map₁) (curryingSquare map₂))).toNatTrans.app ℕ)
      (1, 2, TypeCat.ofHom (fun a : ℕ ↦ 10 * a + 1))) 1 = (6, 18, 141) := by
  rw [ordinaryMates_hComp_curryingSquare_app]
  decide

/-- Evaluate vertical pasting of `curryingSquare map₁` and `curryingSquare map₃` under
`ordinaryMatesDoubleIso`. -/
theorem concrete_vComp_mate_value :
    ((TypeCat.Hom.hom (X := ℕ × (ℕ ⟶ (ℕ ⟶ ℕ))) (Y := ℕ ⟶ (ℕ ⟶ ℕ × ℕ))
      (((ordinaryMatesDoubleIso Cat.{0, 1}).hom.map
        ((ordinaryLeftAdjointDoubleCategory Cat.{0, 1}).vComp
          (curryingSquare map₁) (curryingSquare map₃))).toNatTrans.app ℕ)
      (1, TypeCat.ofHom (fun a₁ : ℕ ↦ TypeCat.ofHom (fun a₂ : ℕ ↦ 100 * a₁ + a₂))))
      2) 1 = (56, 518) := by
  rw [ordinaryMates_vComp_curryingSquare_app]
  decide

/-- Distinct currying squares have distinct Kelly–Street mates. -/
theorem concrete_mates_ne :
    (ordinaryMatesDoubleIso Cat.{0, 1}).hom.map (curryingSquare map₁) ≠
      (ordinaryMatesDoubleIso Cat.{0, 1}).hom.map (curryingSquare map₂) := by
  intro h
  have hval := congrArg (fun α :
    (ordinaryRightAdjointDoubleCategory Cat.{0, 1}).Cell
      (tensorLeftHom ℕ) (tensorLeftHom ℕ) (curryingAdj ℕ) (curryingAdj ℕ) ↦
    (TypeCat.Hom.hom (X := ℕ × (ℕ ⟶ ℕ)) (Y := ℕ ⟶ ℕ × ℕ)
      (α.toNatTrans.app ℕ) (1, TypeCat.ofHom (fun a : ℕ ↦ 10 * a + 1))) 2) h
  rw [ordinaryMates_curryingSquare_app, ordinaryMates_curryingSquare_app] at hval
  simp [map₁, map₂] at hval

end ConcreteNatComputations

section IndependentUniverseMates

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- Lift `Type 0` to independent object universe `max 1 u` and morphism universe `v`. -/
abbrev liftedType.{v, u} : Type (max 1 u) := ULiftHom.{v} (ULift.{u} (Type 0))

/-- Category instance on `liftedType.{v, u}` with morphism universe `v`. -/
scoped instance liftedTypeCategory : Category.{v} liftedType.{v, u} :=
  letI : Category.{0} (ULift.{u} (Type 0)) := uliftCategory (Type 0)
  ULiftHom.category

/-- Categorical equivalence between `Type 0` and `liftedType.{v, u}`. -/
@[expose]
noncomputable def liftedTypeEquiv.{v, u} : Type 0 ≌ liftedType.{v, u} :=
  letI : Category.{0} (ULift.{u} (Type 0)) := uliftCategory (Type 0)
  ULiftHomULiftCategory.equiv.{v, u} (Type 0)

/-- Transport left tensoring by `M : Type 0` across two independent lifted type categories. -/
@[expose]
noncomputable def liftedTensorLeft.{va, vb, ua, ub} (M : Type 0) :
    liftedType.{va, ua} ⥤ liftedType.{vb, ub} :=
  liftedTypeEquiv.{va, ua}.inverse ⋙ MonoidalCategory.tensorLeft M ⋙
    liftedTypeEquiv.{vb, ub}.functor

/-- Transport the currying adjunction across two independent lifted type categories. -/
@[expose]
noncomputable def liftedCurryingAdj.{va, vb, ua, ub} (A : Type 0) :
    (liftedTypeEquiv.{va, ua}.inverse ⋙ MonoidalCategory.tensorLeft A ⋙
      liftedTypeEquiv.{vb, ub}.functor :
      liftedType.{va, ua} ⥤ liftedType.{vb, ub}) ⊣
    (liftedTypeEquiv.{vb, ub}.inverse ⋙ coyoneda.obj (Opposite.op A) ⋙
      liftedTypeEquiv.{va, ua}.functor :
      liftedType.{vb, ub} ⥤ liftedType.{va, ua}) :=
  (liftedTypeEquiv.{va, ua}.symm.toAdjunction.comp (Types.tensorProductAdjunction A)).comp
    liftedTypeEquiv.{vb, ub}.toAdjunction

/-- Transport `curryingNatTrans h` across four categories with independent universe levels. -/
@[expose]
noncomputable def liftedCurryingNatTrans.{va, vb, vc, vd, ua, ub, uc, ud}
    {A B M N : Type 0} (h : B × M → N × A) :
    TwoSquare (liftedTensorLeft.{va, vb, ua, ub} M)
      (liftedTypeEquiv.{va, ua}.inverse ⋙ MonoidalCategory.tensorLeft A ⋙
        liftedTypeEquiv.{vc, uc}.functor)
      (liftedTypeEquiv.{vb, ub}.inverse ⋙ MonoidalCategory.tensorLeft B ⋙
        liftedTypeEquiv.{vd, ud}.functor)
      (liftedTensorLeft.{vc, vd, uc, ud} N) where
  app X :=
    liftedTypeEquiv.{vd, ud}.functor.map
      ((curryingNatTrans h).app (liftedTypeEquiv.{va, ua}.inverse.obj X))
  naturality _ _ f := by
    have hn := (curryingNatTrans h).naturality (liftedTypeEquiv.{va, ua}.inverse.map f)
    exact (liftedTypeEquiv.{vd, ud}.functor.map_comp _ _).symm.trans
      ((congrArg liftedTypeEquiv.{vd, ud}.functor.map hn).trans
        (liftedTypeEquiv.{vd, ud}.functor.map_comp _ _))

/-- Across four categories with eight independent universe parameters, `CategoryTheory.mateEquiv`
evaluates to the same component map as `ordinaryMatesDoubleIso` in fixed `Cat.{0, 1}`. -/
theorem independentUniverse_mateEquiv_app {A B M N Y : Type 0} (h : B × M → N × A) :
    liftedTypeEquiv.{v₂, u₂}.inverse.map
      ((CategoryTheory.mateEquiv
        (liftedCurryingAdj.{v₁, v₃, u₁, u₃} A)
        (liftedCurryingAdj.{v₂, v₄, u₂, u₄} B)
        (liftedCurryingNatTrans.{v₁, v₂, v₃, v₄, u₁, u₂, u₃, u₄} h)).app
          (liftedTypeEquiv.{v₃, u₃}.functor.obj Y)) =
      TypeCat.ofHom fun p : M × (A ⟶ Y) ↦
        TypeCat.ofHom fun b : B ↦ ((h (b, p.1)).1, p.2 (h (b, p.1)).2) :=
  rfl

/-- The component of `CategoryTheory.mateEquiv` across eight independent universes matches
`ordinaryMatesDoubleIso` in fixed `Cat.{0, 1}`. -/
theorem independentUniverse_mateEquiv_eq_ordinaryMates {A B M N Y : Type 0}
    (h : B × M → N × A) :
    TypeCat.Hom.hom (X := M × (A ⟶ Y)) (Y := B ⟶ N × Y)
      (liftedTypeEquiv.{v₂, u₂}.inverse.map
        ((CategoryTheory.mateEquiv
          (liftedCurryingAdj.{v₁, v₃, u₁, u₃} A)
          (liftedCurryingAdj.{v₂, v₄, u₂, u₄} B)
          (liftedCurryingNatTrans.{v₁, v₂, v₃, v₄, u₁, u₂, u₃, u₄} h)).app
            (liftedTypeEquiv.{v₃, u₃}.functor.obj Y))) =
      TypeCat.Hom.hom (X := M × (A ⟶ Y)) (Y := B ⟶ N × Y)
        (((ordinaryMatesDoubleIso Cat.{0, 1}).hom.map (curryingSquare h)).toNatTrans.app Y) := by
  exact (congrArg (TypeCat.Hom.hom (X := M × (A ⟶ Y)) (Y := B ⟶ N × Y))
    (independentUniverse_mateEquiv_app.{v₁, v₂, v₃, v₄, u₁, u₂, u₃, u₄} h)).trans
    (congrArg (TypeCat.Hom.hom (X := M × (A ⟶ Y)) (Y := B ⟶ N × Y))
      (ordinaryMates_curryingSquare_app h)).symm

end IndependentUniverseMates

end TauCeti.Examples.KellyStreet
