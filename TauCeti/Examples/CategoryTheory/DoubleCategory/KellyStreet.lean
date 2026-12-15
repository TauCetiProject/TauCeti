/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Closed.Types
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Cat
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Comparison
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Expansion
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Extraction.Basic

/-!
# The Kelly–Street isomorphism on currying adjunctions

In the strict 2-category `Cat.{u, u + 1}`, Bhavik Mehta's currying adjunctions
`Types.tensorProductAdjunction A : tensorLeft A ⊣ coyoneda.obj (Opposite.op A)`
supply non-identity specified vertical adjunctions whose composition is strictly
associative and unital on full adjunction data, including units and counits.

On squares between `tensorLeft` functors induced by functions `h : B × M → N × A`,
we compute the Kelly–Street double isomorphism `ordinaryMatesDoubleIso`, both identity
squares, both pastings (horizontal and vertical, with reversed right-adjoint order),
a `2 × 2` middle-four interchange grid, and agreement with both extraction and expansion
of the general represented mates isomorphism `representedMatesDoubleIso`. Concrete natural-number
evaluations confirm non-degeneracy. A final section transports the same currying data
along Adam Topaz's `ULiftHomULiftCategory.equiv` to verify that Mathlib's
`CategoryTheory.mateEquiv` (in `Mathlib.CategoryTheory.Adjunction.Mates`, by Bhavik Mehta,
Emily Riehl, and Joël Riou) retains eight independent universe parameters while matching the
fixed-`Cat` formula.

## References

* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), Proposition 2.2.
* E. Cheng, N. Gurski and E. Riehl, *Cyclic multicategories, multivariable adjunctions
  and mates*, Journal of K-Theory **13** (2014), Definition 1.1 and Theorem 1.2.
* Bhavik Mehta, Emily Riehl, and Joël Riou's `CategoryTheory.mateEquiv` in
  `Mathlib.CategoryTheory.Adjunction.Mates`, Joël Riou's
  `CategoryTheory.Bicategory.toNatTrans_mateEquiv`, and Jakob von Raumer and Joël Riou's
  `CategoryTheory.TwoSquare` in Mathlib.
* Adam Topaz's `CategoryTheory.ULiftHomULiftCategory.equiv` in Mathlib.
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

/- Precomposing a currying adjunction with the identity adjunction recovers the full
specified adjunction, including unit and counit. -/
example (A : Type u) :
    ((𝟙 (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ≫ curryingAdj A :
      (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩)) = curryingAdj A :=
  Adj.id_comp (curryingAdj A)

/- Postcomposing a currying adjunction with the identity adjunction recovers the full
specified adjunction. -/
example (A : Type u) :
    ((curryingAdj A ≫ 𝟙 (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) :
      (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩)) = curryingAdj A :=
  Adj.comp_id (curryingAdj A)

/- Reassociating three currying adjunctions produces strictly equal specified
adjunctions. -/
example (A B C : Type u) :
    (((curryingAdj A ≫ curryingAdj B) ≫ curryingAdj C :
      (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩)) =
      curryingAdj A ≫ (curryingAdj B ≫ curryingAdj C) :=
  Adj.assoc (curryingAdj A) (curryingAdj B) (curryingAdj C)

/- The two parenthesized triple composites of currying adjunctions have equal units. -/
example (A B C : Type u) :
    HEq (((curryingAdj A ≫ curryingAdj B) ≫ curryingAdj C :
        (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩).adj.unit)
      ((curryingAdj A ≫ (curryingAdj B ≫ curryingAdj C) :
        (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩).adj.unit) :=
  congr_arg_heq
    (fun f : (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩ ↦ f.adj.unit)
    (Adj.assoc (curryingAdj A) (curryingAdj B) (curryingAdj C))

/- The two parenthesized triple composites of currying adjunctions have equal counits. -/
example (A B C : Type u) :
    HEq (((curryingAdj A ≫ curryingAdj B) ≫ curryingAdj C :
        (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩).adj.counit)
      ((curryingAdj A ≫ (curryingAdj B ≫ curryingAdj C) :
        (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩).adj.counit) :=
  congr_arg_heq
    (fun f : (⟨typeCat.{u}⟩ : Adj Cat.{u, u + 1}) ⟶ ⟨typeCat.{u}⟩ ↦ f.adj.counit)
    (Adj.assoc (curryingAdj A) (curryingAdj B) (curryingAdj C))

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
def curryingNatTrans {A B M N : Type u} (h : B × M → N × A) :
    TwoSquare (MonoidalCategory.tensorLeft M) (MonoidalCategory.tensorLeft A)
      (MonoidalCategory.tensorLeft B) (MonoidalCategory.tensorLeft N) where
  app _ := TypeCat.ofHom fun p ↦
    let q := h (p.1, p.2.1)
    (q.1, q.2, p.2.2)
  naturality _ _ _ := rfl

/-- Evaluate `curryingNatTrans h` at an object `X` and tuple `(b, m, x)`. -/
@[simp]
theorem curryingNatTrans_app {A B M N X : Type u} (h : B × M → N × A)
    (b : B) (m : M) (x : X) :
    dsimp% (curryingNatTrans h).app X (b, m, x) = ((h (b, m)).1, (h (b, m)).2, x) := by
  rfl

/-- View `curryingNatTrans h` as a cell in `ordinaryLeftAdjointDoubleCategory Cat`. -/
noncomputable def curryingSquare {A B M N : Type u} (h : B × M → N × A) :
    (ordinaryLeftAdjointDoubleCategory Cat.{u, u + 1}).Cell
      (tensorLeftHom M) (tensorLeftHom N) (curryingAdj A) (curryingAdj B) :=
  (ordinaryLeftAdjointDoubleCategory.cellEquiv (tensorLeftHom M) (tensorLeftHom N)
    (curryingAdj A) (curryingAdj B)).symm (curryingNatTrans h).toCatHom₂

/-- Evaluating `curryingSquare h` as an ambient 2-cell recovers `curryingNatTrans h`. -/
@[simp]
theorem cellEquiv_curryingSquare {A B M N : Type u} (h : B × M → N × A) :
    ordinaryLeftAdjointDoubleCategory.cellEquiv (tensorLeftHom M) (tensorLeftHom N)
      (curryingAdj A) (curryingAdj B) (curryingSquare h) =
      (curryingNatTrans h).toCatHom₂ :=
  (ordinaryLeftAdjointDoubleCategory.cellEquiv (tensorLeftHom M) (tensorLeftHom N)
    (curryingAdj A) (curryingAdj B)).apply_symm_apply (curryingNatTrans h).toCatHom₂

/- The inverse ordinary mates functor followed by the forward one is the identity
strict double functor on right-adjoint squares. -/
example :
    (ordinaryMatesDoubleIso Cat.{u, u + 1}).inv.comp
      (ordinaryMatesDoubleIso Cat.{u, u + 1}).hom =
      StrictDoubleFunctor.id (ordinaryRightAdjointDoubleCategory Cat.{u, u + 1}) :=
  (ordinaryMatesDoubleIso Cat.{u, u + 1}).inv_hom_id

/- The forward ordinary mates functor followed by its inverse is the identity strict
double functor. -/
example :
    (ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.comp
      (ordinaryMatesDoubleIso Cat.{u, u + 1}).inv =
      StrictDoubleFunctor.id (ordinaryLeftAdjointDoubleCategory Cat.{u, u + 1}) :=
  (ordinaryMatesDoubleIso Cat.{u, u + 1}).hom_inv_id

private theorem currying_mate_app_of_counit {A B M N Y : Type u} (h : B × M → N × A)
    (ψ : M × (A ⟶ Y) ⟶ (B ⟶ N × Y))
    (hc : (MonoidalCategory.tensorLeft B).map ψ ≫
        (Types.tensorProductAdjunction B).counit.app ((MonoidalCategory.tensorLeft N).obj Y) =
      (curryingNatTrans h).app ((coyoneda.obj (Opposite.op A)).obj Y) ≫
        (MonoidalCategory.tensorLeft N).map ((Types.tensorProductAdjunction A).counit.app Y)) :
    ψ = TypeCat.ofHom fun p : M × (A ⟶ Y) ↦
      TypeCat.ofHom fun b : B ↦ ((h (b, p.1)).1, p.2 (h (b, p.1)).2) := by
  refine ConcreteCategory.hom_ext (C := Type u)
    (X := M × (A ⟶ Y)) (Y := B ⟶ N × Y) _ _ fun ⟨m, f⟩ ↦
    ConcreteCategory.hom_ext (C := Type u) (X := B) (Y := N × Y) _ _ fun b ↦ ?_
  have hval := congrArg (fun φ : B × M × (A ⟶ Y) ⟶ N × Y ↦ φ (b, m, f)) hc
  simp only [comp_apply, MonoidalCategory.curriedTensor_obj_map] at hval
  exact hval

private theorem mateEquiv_curryingNatTrans_app {A B M N Y : Type u} (h : B × M → N × A) :
    (CategoryTheory.mateEquiv (Types.tensorProductAdjunction A)
      (Types.tensorProductAdjunction B) (curryingNatTrans h)).app Y =
      TypeCat.ofHom fun p : M × (A ⟶ Y) ↦
        TypeCat.ofHom fun b : B ↦ ((h (b, p.1)).1, p.2 (h (b, p.1)).2) :=
  currying_mate_app_of_counit h _
    (CategoryTheory.mateEquiv_counit (Types.tensorProductAdjunction A)
      (Types.tensorProductAdjunction B) (curryingNatTrans h) Y)

/-- Component formula for the Kelly–Street mate of `curryingSquare h`. -/
theorem ordinaryMates_curryingSquare_app {A B M N Y : Type u} (h : B × M → N × A) :
    ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h)).toNatTrans.app Y =
      TypeCat.ofHom fun p : M × (A ⟶ Y) ↦
        TypeCat.ofHom fun b : B ↦ ((h (b, p.1)).1, p.2 (h (b, p.1)).2) := by
  have hadj (X : Type u) :
      CategoryTheory.Adjunction.ofCat (curryingAdj X).adj = Types.tensorProductAdjunction X :=
    CategoryTheory.Adjunction.ofCat_toCat (Types.tensorProductAdjunction X)
  have hmate :
      ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h)).toNatTrans =
        CategoryTheory.mateEquiv (Types.tensorProductAdjunction A)
          (Types.tensorProductAdjunction B) (curryingNatTrans h) := by
    rw [ordinaryRightAdjointDoubleCategory.toNatTrans_mates_map, hadj A, hadj B,
      cellEquiv_curryingSquare]
    rfl
  exact (congrArg (fun η ↦ η.app Y) hmate).trans (mateEquiv_curryingNatTrans_app h)

/- Applying the inverse Kelly–Street functor after the forward functor fixes
`curryingSquare h`. -/
example {A B M N : Type u} (h : B × M → N × A) :
    (ordinaryMatesDoubleIso Cat.{u, u + 1}).inv.map
      ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h)) =
      curryingSquare h :=
  ordinaryRightAdjointDoubleCategory.mates_inv_map_map (curryingSquare h)

/- Applying the forward Kelly–Street functor after the inverse functor fixes any
right-adjoint square on the same boundary. -/
example {A B M N : Type u}
    (β : (ordinaryRightAdjointDoubleCategory Cat.{u, u + 1}).Cell
      (tensorLeftHom M) (tensorLeftHom N) (curryingAdj A) (curryingAdj B)) :
    (ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map
      ((ordinaryMatesDoubleIso Cat.{u, u + 1}).inv.map β) = β :=
  ordinaryRightAdjointDoubleCategory.mates_map_inv_map β

/- Extracted `representedMatesDoubleIso` satisfies the same component formula on
`curryingSquare h`. -/
example {A B M N Y : Type u} (h : B × M → N × A) :
    ((rightAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).hom.map
      ((representedMatesDoubleIso Cat.{u, u + 1}).extract.hom.map
        ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
          (curryingSquare h)))).toNatTrans.app Y =
      TypeCat.ofHom fun p : M × (A ⟶ Y) ↦
        TypeCat.ofHom fun b : B ↦ ((h (b, p.1)).1, p.2 (h (b, p.1)).2) := by
  rw [extract_representedMates_map, ordinaryMates_curryingSquare_app]

/- Inverse extracted `representedMatesDoubleIso` agrees with inverse `ordinaryMatesDoubleIso`
on any right-adjoint square on the currying boundary. -/
example {A B M N : Type u}
    (β : (ordinaryRightAdjointDoubleCategory Cat.{u, u + 1}).Cell
      (tensorLeftHom M) (tensorLeftHom N) (curryingAdj A) (curryingAdj B)) :
    (leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).hom.map
      ((representedMatesDoubleIso Cat.{u, u + 1}).extract.inv.map
        ((rightAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map β)) =
      (ordinaryMatesDoubleIso Cat.{u, u + 1}).inv.map β :=
  extract_representedMates_inv_map β

/- Extracted `representedMatesDoubleIso` preserves horizontal and vertical identities on
currying adjunctions and `tensorLeftHom`. -/
example {A : Type u} :
    (representedMatesDoubleIso Cat.{u, u + 1}).extract.hom.map
        ((leftAdjointDoubleCategory.representation Cat.{u, u + 1}).extract.hId
          (curryingAdj A)) =
      (rightAdjointDoubleCategory.representation Cat.{u, u + 1}).extract.hId
        (curryingAdj A) :=
  representedMatesDoubleIso.extract.hom_map_hId (curryingAdj A)

example {M : Type u} :
    (representedMatesDoubleIso Cat.{u, u + 1}).extract.hom.map
        ((leftAdjointDoubleCategory.representation Cat.{u, u + 1}).extract.vId
          (tensorLeftHom M)) =
      (rightAdjointDoubleCategory.representation Cat.{u, u + 1}).extract.vId
        (tensorLeftHom M) :=
  representedMatesDoubleIso.extract.hom_map_vId (tensorLeftHom M)

/- Extracted `representedMatesDoubleIso` preserves horizontal and vertical pasting on
currying squares. -/
example {A B C M₁ M₂ N₁ N₂ : Type u} (h₁ : B × M₁ → N₁ × A) (h₂ : C × M₂ → N₂ × B) :
    (representedMatesDoubleIso Cat.{u, u + 1}).extract.hom.map
        ((leftAdjointDoubleCategory.representation Cat.{u, u + 1}).extract.hComp
          ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
            (curryingSquare h₁))
          ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
            (curryingSquare h₂))) =
      (rightAdjointDoubleCategory.representation Cat.{u, u + 1}).extract.hComp
        ((representedMatesDoubleIso Cat.{u, u + 1}).extract.hom.map
          ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
            (curryingSquare h₁)))
        ((representedMatesDoubleIso Cat.{u, u + 1}).extract.hom.map
          ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
            (curryingSquare h₂))) :=
  representedMatesDoubleIso.extract.hom_map_hComp _ _

example {A₁ A₂ B₁ B₂ M N P : Type u} (h₁ : B₁ × M → N × A₁) (h₃ : B₂ × N → P × A₂) :
    (representedMatesDoubleIso Cat.{u, u + 1}).extract.hom.map
        ((leftAdjointDoubleCategory.representation Cat.{u, u + 1}).extract.vComp
          ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
            (curryingSquare h₁))
          ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
            (curryingSquare h₃))) =
      (rightAdjointDoubleCategory.representation Cat.{u, u + 1}).extract.vComp
        ((representedMatesDoubleIso Cat.{u, u + 1}).extract.hom.map
          ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
            (curryingSquare h₁)))
        ((representedMatesDoubleIso Cat.{u, u + 1}).extract.hom.map
          ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
            (curryingSquare h₃))) :=
  representedMatesDoubleIso.extract.hom_map_vComp _ _

/- Compatibility of `representedMatesDoubleIso` with `expandOrdinaryIso` on a singleton
currying square and on a length-two horizontal pasting of currying squares. -/
example {A B M N : Type u} (h : B × M → N × A) :
    (rightAdjointDoubleCategory.expandOrdinaryIso Cat.{u, u + 1}).hom.map
        ((representedMatesDoubleIso Cat.{u, u + 1}).hom.map
          ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
            (curryingSquare h))) =
      (ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map
        ((leftAdjointDoubleCategory.expandOrdinaryIso Cat.{u, u + 1}).hom.map
          ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
            (curryingSquare h))) :=
  expandOrdinaryIso_hom_map_representedMates_map _

example {A B C M₁ M₂ N₁ N₂ : Type u} (h₁ : B × M₁ → N₁ × A) (h₂ : C × M₂ → N₂ × B) :
    (rightAdjointDoubleCategory.expandOrdinaryIso Cat.{u, u + 1}).hom.map
        ((representedMatesDoubleIso Cat.{u, u + 1}).hom.map
          ((leftAdjointDoubleCategory Cat.{u, u + 1}).hComp
            ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
              (curryingSquare h₁))
            ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
              (curryingSquare h₂)))) =
      (ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map
        ((leftAdjointDoubleCategory.expandOrdinaryIso Cat.{u, u + 1}).hom.map
          ((leftAdjointDoubleCategory Cat.{u, u + 1}).hComp
            ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
              (curryingSquare h₁))
            ((leftAdjointDoubleCategory.extractOrdinaryIso Cat.{u, u + 1}).inv.map
              (curryingSquare h₂)))) :=
  expandOrdinaryIso_hom_map_representedMates_map _

/-- Horizontal identity squares under `ordinaryMatesDoubleIso` evaluate to the identity
on `A ⟶ Y`. -/
theorem ordinaryMates_hId_curryingAdj_app {A Y : Type u} :
    ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map
      ((ordinaryLeftAdjointDoubleCategory Cat.{u, u + 1}).hId
        (curryingAdj A))).toNatTrans.app Y =
      TypeCat.ofHom fun g : A ⟶ Y ↦ g := by
  have h : ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map
      ((ordinaryLeftAdjointDoubleCategory Cat.{u, u + 1}).hId
        (curryingAdj A))).toNatTrans = TwoSquare.vId (curryingAdj A).r.toFunctor := by
    rw [ordinaryRightAdjointDoubleCategory.mates_map_hId,
      ordinaryRightAdjointDoubleCategory.toNatTrans_hId]
  refine (congrArg (fun η ↦ η.app Y) h).trans ((TwoSquare.vId_app _ Y).trans ?_)
  -- Unfold `curryingAdj`, the right adjoint of `Types.tensorProductAdjunction`, and
  -- the `Cat` functor projections to identify its object with `A ⟶ Y`. Otherwise
  -- `hom_ext` retains the bundled object type and `simp` cannot match `id_apply`.
  change (𝟙 (A ⟶ Y) : (A ⟶ Y) ⟶ (A ⟶ Y)) = _
  refine ConcreteCategory.hom_ext (C := Type u) _ _ fun g ↦ ?_
  simp

/-- Vertical identity squares under `ordinaryMatesDoubleIso` evaluate to the identity on
`M × X`. -/
theorem ordinaryMates_vId_tensorLeft_app {M X : Type u} :
    ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map
      ((ordinaryLeftAdjointDoubleCategory Cat.{u, u + 1}).vId
        (tensorLeftHom M))).toNatTrans.app X =
      TypeCat.ofHom fun p : M × X ↦ p := by
  have h : ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map
      ((ordinaryLeftAdjointDoubleCategory Cat.{u, u + 1}).vId
        (tensorLeftHom M))).toNatTrans = TwoSquare.hId (tensorLeftHom M).toFunctor := by
    rw [ordinaryRightAdjointDoubleCategory.mates_map_vId,
      ordinaryRightAdjointDoubleCategory.toNatTrans_vId]
  refine (congrArg (fun η ↦ η.app X) h).trans ((TwoSquare.hId_app _ X).trans ?_)
  -- Unfold `tensorLeftHom`, the `Cat` functor projections, and `tensorLeft.obj`
  -- to identify its object with `M × X`. Otherwise `hom_ext` retains the bundled
  -- object type and `simp` cannot match `id_apply`.
  change (𝟙 (M × X) : (M × X) ⟶ (M × X)) = _
  refine ConcreteCategory.hom_ext (C := Type u) _ _ fun p ↦ ?_
  simp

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
  have h : ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map
      ((ordinaryLeftAdjointDoubleCategory Cat.{u, u + 1}).hComp
        (curryingSquare h₁) (curryingSquare h₂))).toNatTrans =
      TwoSquare.vComp
        ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h₁)).toNatTrans
        ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h₂)).toNatTrans := by
    rw [ordinaryRightAdjointDoubleCategory.mates_map_hComp,
      ordinaryRightAdjointDoubleCategory.toNatTrans_hComp]
  refine (congrArg (fun η ↦ η.app Y) h).trans ((TwoSquare.vComp_app _ _ Y).trans ?_)
  -- Unfold the mates functor's `hMap`/`vMap`, `tensorLeftHom`, `curryingAdj`, and
  -- the `Cat` functor projections to expose `tensorLeft M₂` and the object `N₁ × Y`.
  -- This gives the next component rewrite its explicit currying boundary.
  change (MonoidalCategory.tensorLeft M₂).map
      (((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h₁)).toNatTrans.app Y) ≫
    ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h₂)).toNatTrans.app
      (N₁ × Y) = _
  rw [ordinaryMates_curryingSquare_app h₁, ordinaryMates_curryingSquare_app h₂]
  -- The component rewrites leave dependent `hMap`/`vMap` boundary types folded.
  -- Restate their product and Hom types explicitly so `hom_ext` and `comp_apply`
  -- match the `Type` instances; `tensorLeft.map` reduces to `whiskerLeft`.
  change ((MonoidalCategoryStruct.whiskerLeft M₂
      (TypeCat.ofHom fun p : M₁ × (A ⟶ Y) ↦
        TypeCat.ofHom fun b : B ↦ ((h₁ (b, p.1)).1, p.2 (h₁ (b, p.1)).2)) :
      M₂ × M₁ × (A ⟶ Y) ⟶ M₂ × (B ⟶ N₁ × Y)) ≫
    (TypeCat.ofHom fun p : M₂ × (B ⟶ N₁ × Y) ↦
      TypeCat.ofHom fun c : C ↦ ((h₂ (c, p.1)).1, p.2 (h₂ (c, p.1)).2))) = _
  refine ConcreteCategory.hom_ext (C := Type u) _ _ fun p ↦
    ConcreteCategory.hom_ext (C := Type u) _ _ fun c ↦ ?_
  simp only [comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
  rw [CategoryTheory.whiskerLeft_apply]
  simp only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]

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
  have h : ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map
      ((ordinaryLeftAdjointDoubleCategory Cat.{u, u + 1}).vComp
        (curryingSquare h₁) (curryingSquare h₃))).toNatTrans =
      TwoSquare.hComp
        ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h₃)).toNatTrans
        ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h₁)).toNatTrans := by
    rw [ordinaryRightAdjointDoubleCategory.mates_map_vComp,
      ordinaryRightAdjointDoubleCategory.toNatTrans_vComp]
  refine (congrArg (fun η ↦ η.app Y) h).trans ((TwoSquare.hComp_app _ _ Y).trans ?_)
  -- Unfold the mates functor's `hMap`/`vMap`, `curryingAdj`, and the `Cat` functor
  -- projections: the right adjoints are coyoneda functors, with object `A₂ ⟶ Y`.
  -- This exposes the currying boundary needed by the next component rewrite.
  change ((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h₁)).toNatTrans.app
      (A₂ ⟶ Y) ≫
    (coyoneda.obj (Opposite.op B₁)).map
      (((ordinaryMatesDoubleIso Cat.{u, u + 1}).hom.map (curryingSquare h₃)).toNatTrans.app Y) = _
  rw [ordinaryMates_curryingSquare_app h₁, ordinaryMates_curryingSquare_app h₃]
  -- Normalize the residual `hMap`/`vMap` boundary types to product and Hom types.
  -- Without this typed restatement, `comp_apply` and the coyoneda component lemmas
  -- do not match the composite after `hom_ext`.
  change ((TypeCat.ofHom fun p : M × (A₁ ⟶ (A₂ ⟶ Y)) ↦
        TypeCat.ofHom fun b₁ : B₁ ↦ ((h₁ (b₁, p.1)).1, p.2 (h₁ (b₁, p.1)).2)) ≫
    ((coyoneda.obj (Opposite.op B₁)).map
      (TypeCat.ofHom fun p : N × (A₂ ⟶ Y) ↦
        TypeCat.ofHom fun b₂ : B₂ ↦ ((h₃ (b₂, p.1)).1, p.2 (h₃ (b₂, p.1)).2)) :
      (B₁ ⟶ N × (A₂ ⟶ Y)) ⟶ (B₁ ⟶ (B₂ ⟶ P × Y)))) = _
  refine ConcreteCategory.hom_ext (C := Type u) _ _ fun p ↦
    ConcreteCategory.hom_ext (C := Type u) _ _ fun b₁ ↦
      ConcreteCategory.hom_ext (C := Type u) _ _ fun b₂ ↦ ?_
  simp [comp_apply, Functor.flip_obj_map, yoneda_map_app, TypeCat.Fun.coe_mk]

/- Middle-four interchange for a `2 × 2` grid of right-adjoint currying mates: pasting
horizontally then vertically agrees with pasting vertically then horizontally. -/
example {A₁ A₂ B₁ B₂ C₁ C₂ M₁ M₂ N₁ N₂ P₁ P₂ : Type u}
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

/-- The mates of `curryingSquare map₁` and `curryingSquare map₂` differ, as evaluation
at `(1, 10 * · + 1)` and `2` shows. -/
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

attribute [local instance] CategoryTheory.uliftCategory

/-- Lift `Type 0` to independent object universe `max 1 u` and morphism universe `v`. -/
abbrev liftedType.{v, u} : Type (max 1 u) := ULiftHom.{v} (ULift.{u} (Type 0))

/-- Category instance on `liftedType.{v, u}` with morphism universe `v`. -/
scoped instance liftedTypeCategory : Category.{v} liftedType.{v, u} :=
  ULiftHom.category

/-- Categorical equivalence between `Type 0` and `liftedType.{v, u}`. -/
@[expose]
noncomputable def liftedTypeEquiv.{v, u} : Type 0 ≌ liftedType.{v, u} :=
  ULiftHomULiftCategory.equiv.{v, u} (Type 0)

/-- Transport left tensoring by `M : Type 0` across two independent lifted type categories. -/
@[expose]
noncomputable def liftedTensorLeft.{va, vb, ua, ub} (M : Type 0) :
    liftedType.{va, ua} ⥤ liftedType.{vb, ub} :=
  liftedTypeEquiv.{va, ua}.inverse ⋙ MonoidalCategory.tensorLeft M ⋙
    liftedTypeEquiv.{vb, ub}.functor

/-- Transport the currying adjunction across two independent lifted type categories. -/
noncomputable def liftedCurryingAdj.{va, vb, ua, ub} (A : Type 0) :
    (liftedTypeEquiv.{va, ua}.inverse ⋙ MonoidalCategory.tensorLeft A ⋙
      liftedTypeEquiv.{vb, ub}.functor :
      liftedType.{va, ua} ⥤ liftedType.{vb, ub}) ⊣
    (liftedTypeEquiv.{vb, ub}.inverse ⋙ coyoneda.obj (Opposite.op A) ⋙
      liftedTypeEquiv.{va, ua}.functor :
      liftedType.{vb, ub} ⥤ liftedType.{va, ua}) :=
  (liftedTypeEquiv.{va, ua}.symm.toAdjunction.comp (Types.tensorProductAdjunction A)).comp
    liftedTypeEquiv.{vb, ub}.toAdjunction

/-- `liftedCurryingAdj A` is the composite of `Types.tensorProductAdjunction A` with the
source and target universe-lifting equivalences. -/
theorem liftedCurryingAdj_eq.{va, vb, ua, ub} (A : Type 0) :
    liftedCurryingAdj.{va, vb, ua, ub} A =
      (liftedTypeEquiv.{va, ua}.symm.toAdjunction.comp (Types.tensorProductAdjunction A)).comp
        liftedTypeEquiv.{vb, ub}.toAdjunction := by
  rfl

/-- Transport `curryingNatTrans h` across four categories with independent universe levels. -/
noncomputable def liftedCurryingNatTrans.{va, vb, vc, vd, ua, ub, uc, ud}
    {A B M N : Type 0} (h : B × M → N × A) :
    TwoSquare (liftedTensorLeft.{va, vb, ua, ub} M)
      (liftedTypeEquiv.{va, ua}.inverse ⋙ MonoidalCategory.tensorLeft A ⋙
        liftedTypeEquiv.{vc, uc}.functor)
      (liftedTypeEquiv.{vb, ub}.inverse ⋙ MonoidalCategory.tensorLeft B ⋙
        liftedTypeEquiv.{vd, ud}.functor)
      (liftedTensorLeft.{vc, vd, uc, ud} N) :=
  Functor.whiskerRight
    (Functor.whiskerLeft liftedTypeEquiv.{va, ua}.inverse (curryingNatTrans h))
    liftedTypeEquiv.{vd, ud}.functor

/-- Component formula for `liftedCurryingNatTrans h`. -/
@[simp]
theorem liftedCurryingNatTrans_app.{va, vb, vc, vd, ua, ub, uc, ud}
    {A B M N : Type 0} (h : B × M → N × A) (X : liftedType.{va, ua}) :
    (liftedCurryingNatTrans.{va, vb, vc, vd, ua, ub, uc, ud} h).app X =
      liftedTypeEquiv.{vd, ud}.functor.map
        ((curryingNatTrans h).app (liftedTypeEquiv.{va, ua}.inverse.obj X)) := by
  rfl

-- Record the `eqToIso rfl` counit components of `liftedTypeEquiv` and its roundtrip
-- on objects/morphisms so the universe-transported `mateEquiv_counit` reduction avoids bare `rfl`.
private theorem liftedTypeEquiv_symm_toAdjunction_counit_app.{v, u} (X : Type 0) :
    liftedTypeEquiv.{v, u}.symm.toAdjunction.counit.app X = 𝟙 X :=
  rfl

private theorem liftedTypeEquiv_toAdjunction_counit_app.{v, u} (X : liftedType.{v, u}) :
    liftedTypeEquiv.{v, u}.toAdjunction.counit.app X = 𝟙 X :=
  rfl

private theorem liftedTypeEquiv_inverse_map_functor_map.{v, u} {X Z : Type 0} (k : X ⟶ Z) :
    liftedTypeEquiv.{v, u}.inverse.map (liftedTypeEquiv.{v, u}.functor.map k) = k :=
  rfl

-- Bridge the scoped `liftedTypeCategory` instance with `ULiftHom.category` used by
-- `liftedTypeEquiv`.
private theorem liftedTypeEquiv_inverse_map_comp.{v, u} {X Y Z : liftedType.{v, u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    liftedTypeEquiv.{v, u}.inverse.map (f ≫ g) =
      liftedTypeEquiv.{v, u}.inverse.map f ≫ liftedTypeEquiv.{v, u}.inverse.map g := by
  erw [Functor.map_comp]

private theorem liftedTensorLeft_map.{va, vb, ua, ub} {M : Type 0}
    {X Y : liftedType.{va, ua}} (k : X ⟶ Y) :
    (liftedTensorLeft.{va, vb, ua, ub} M).map k =
      liftedTypeEquiv.{vb, ub}.functor.map
        ((MonoidalCategory.tensorLeft M).map (liftedTypeEquiv.{va, ua}.inverse.map k)) :=
  rfl

private theorem liftedTypeEquiv_inverse_map_liftedCurryingAdj_counit_app.{va, vb, ua, ub}
    (A : Type 0) (Z : liftedType.{vb, ub}) :
    liftedTypeEquiv.{vb, ub}.inverse.map
      ((liftedCurryingAdj.{va, vb, ua, ub} A).counit.app Z) =
      (Types.tensorProductAdjunction A).counit.app (liftedTypeEquiv.{vb, ub}.inverse.obj Z) := by
  rw [liftedCurryingAdj_eq]
  simp only [Adjunction.comp_counit_app,
    liftedTypeEquiv_symm_toAdjunction_counit_app, liftedTypeEquiv_toAdjunction_counit_app]
  erw [liftedTypeEquiv_inverse_map_comp, CategoryTheory.Functor.map_id, Category.comp_id,
    liftedTypeEquiv_inverse_map_functor_map, Category.id_comp]

/-- Across four categories with eight independent universe parameters, the mate component,
transported back to `Type 0`, sends `p` and `b` to
`((h (b, p.1)).1, p.2 (h (b, p.1)).2)`. -/
theorem independentUniverse_mateEquiv_app {A B M N Y : Type 0} (h : B × M → N × A) :
    liftedTypeEquiv.{v₂, u₂}.inverse.map
      ((CategoryTheory.mateEquiv
        (liftedCurryingAdj.{v₁, v₃, u₁, u₃} A)
        (liftedCurryingAdj.{v₂, v₄, u₂, u₄} B)
        (liftedCurryingNatTrans.{v₁, v₂, v₃, v₄, u₁, u₂, u₃, u₄} h)).app
          (liftedTypeEquiv.{v₃, u₃}.functor.obj Y)) =
      TypeCat.ofHom fun p : M × (A ⟶ Y) ↦
        TypeCat.ofHom fun b : B ↦ ((h (b, p.1)).1, p.2 (h (b, p.1)).2) := by
  have hc := congrArg liftedTypeEquiv.{v₄, u₄}.inverse.map
    (CategoryTheory.mateEquiv_counit
      (liftedCurryingAdj.{v₁, v₃, u₁, u₃} A)
      (liftedCurryingAdj.{v₂, v₄, u₂, u₄} B)
      (liftedCurryingNatTrans.{v₁, v₂, v₃, v₄, u₁, u₂, u₃, u₄} h)
      (liftedTypeEquiv.{v₃, u₃}.functor.obj Y))
  rw [liftedTypeEquiv_inverse_map_comp, liftedTypeEquiv_inverse_map_comp,
    Functor.comp_map, Functor.comp_map, liftedTensorLeft_map, liftedCurryingNatTrans_app] at hc
  conv at hc =>
    lhs
    rw [liftedTypeEquiv_inverse_map_functor_map,
      liftedTypeEquiv_inverse_map_liftedCurryingAdj_counit_app]
  conv at hc =>
    rhs
    erw [liftedTypeEquiv_inverse_map_functor_map, liftedTypeEquiv_inverse_map_functor_map,
      liftedTypeEquiv_inverse_map_liftedCurryingAdj_counit_app]
  exact currying_mate_app_of_counit h _ (by exact hc)

/-- The component of `CategoryTheory.mateEquiv` across eight independent universes matches
`ordinaryMatesDoubleIso` in fixed `Cat.{0, 1}`. -/
theorem independentUniverse_mateEquiv_app_eq_ordinaryMates_app {A B M N Y : Type 0}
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
