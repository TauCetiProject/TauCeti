/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Algebra.Ring.Nat
public import TauCeti.CategoryTheory.DoubleCategory.Quintet.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Coherence

/-!
# A nontrivial quintet grid under expansion and extraction

The one-object category with endomorphisms the additive natural numbers admits a
nonidentity endofunctor which doubles every endomorphism. A quintet with this
functor on all four sides can carry any natural number as its component. These
squares are distinct, and positive components are not invertible.

Pasting a two-by-two grid with components `a, b, c, d` gives the component
`4 * a + 2 * b + 2 * c + d`. The same calculation is made after expansion to
path boundaries and extraction of singleton squares. Both comparison
isomorphisms recover the calculated cell, including on nonsingleton paths.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Definition 3.12 and
  Corollary 3.14.
-/

public section

namespace TauCeti.StrictDoubleCategory.quintet

open CategoryTheory
open scoped Bicategory

namespace Doubling

/-- The one-object category with endomorphism monoid the additive natural numbers. -/
abbrev object : Cat := Cat.of (SingleObj (Multiplicative ℕ))

/-- The endofunctor doubling endomorphisms of the additive natural-number category. -/
def arrow : object ⟶ object :=
  (powMonoidHom 2 : Multiplicative ℕ →* Multiplicative ℕ).toFunctor.toCatHom

/-- The unique object is fixed by the doubling functor. -/
@[simp]
theorem arrow_obj (x : object) : arrow.toFunctor.obj x = x := (rfl)

/-- The action of the doubling functor on a natural-number endomorphism. -/
@[simp]
theorem arrow_map {x y : object} (n : x ⟶ y) :
    (arrow.toFunctor.map n).toAdd = 2 * n.toAdd := by
  dsimp [arrow, MonoidHom.toFunctor, SingleObj.mapHom, powMonoidHom]
  -- The Cat object wrapper hides the explicit Multiplicative instance.
  erw [pow_two, toAdd_mul]
  omega

/-- The boundary functor is not the identity: it sends the endomorphism `1` to `2`. -/
theorem arrow_ne_id : arrow ≠ 𝟙 object := by
  intro h
  have hmap := congrArg (fun F : object ⟶ object ↦
    (F.toFunctor.map (X := SingleObj.star (Multiplicative ℕ))
      (Y := SingleObj.star (Multiplicative ℕ))
      (Multiplicative.ofAdd 1)).toAdd) h
  -- Compute the two concrete functors on the endomorphism 1.
  have : (2 : ℕ) = 1 := hmap
  omega

/-- The square on four doubling boundaries with constant component `n`. -/
def square (n : ℕ) : (quintet Cat).Cell arrow arrow arrow arrow :=
  (cellEquiv arrow arrow arrow arrow).symm
    ((SingleObj.natTrans (M := Multiplicative ℕ)
      (C := SingleObj (Multiplicative ℕ)) (F := (arrow ≫ arrow).toFunctor)
      (G := (arrow ≫ arrow).toFunctor)
      (Multiplicative.ofAdd n) (fun k ↦ by
        -- Both functors are the same; composition in SingleObj is reversed multiplication.
        exact mul_comm (Multiplicative.ofAdd n) ((arrow ≫ arrow).toFunctor.map k))).toCatHom₂)

/-- The underlying natural transformation of the square has the prescribed component. -/
@[simp]
theorem square_app (n : ℕ) (x : object) :
    ((cellEquiv arrow arrow arrow arrow (square n)).toNatTrans.app x).toAdd = n := by
  dsimp only [square]
  rw [Equiv.apply_symm_apply]
  rfl

/-- Different natural numbers give different squares on the same nonidentity boundary. -/
theorem square_injective : Function.Injective square := by
  intro m n h
  simpa only [square_app] using congrArg (fun α ↦
    ((cellEquiv arrow arrow arrow arrow α).toNatTrans.app
      (SingleObj.star (Multiplicative ℕ))).toAdd) h

/-- Positive components cannot have inverse natural transformations. -/
theorem not_isIso_square (n : ℕ) (hn : n ≠ 0) :
    ¬ IsIso (cellEquiv arrow arrow arrow arrow (square n)) := by
  intro h
  let α := cellEquiv arrow arrow arrow arrow (square n)
  have hi := congrArg (fun β : arrow ≫ arrow ⟶ arrow ≫ arrow ↦
    (β.toNatTrans.app (SingleObj.star (Multiplicative ℕ))).toAdd) (IsIso.hom_inv_id α)
  simp only [Cat.Hom₂.comp_app, Cat.Hom₂.id_app] at hi
  -- Evaluate the single-object category operations underneath the Cat wrappers.
  erw [SingleObj.comp_as_mul, toAdd_mul, SingleObj.id_as_one, toAdd_one] at hi
  have hz := Nat.eq_zero_of_add_eq_zero_left hi
  exact hn (by simpa only [α, square_app] using hz)

/-- A grid of four squares, pasted by rows and then vertically. -/
def grid (a b c d : ℕ) :
    (quintet Cat).Cell (arrow ≫ arrow) (arrow ≫ arrow) (arrow ≫ arrow) (arrow ≫ arrow) :=
  (quintet Cat).vComp ((quintet Cat).hComp (square a) (square b))
    ((quintet Cat).hComp (square c) (square d))

/-- The value of the grid records both nontrivial whiskerings. -/
@[simp]
theorem grid_app (a b c d : ℕ) (x : object) :
    ((cellEquiv _ _ _ _ (grid a b c d)).toNatTrans.app x).toAdd =
      4 * a + 2 * b + 2 * c + d := by
  simp only [grid, cellEquiv_vComp, cellEquiv_hComp, Cat.Hom₂.comp_app,
    Cat.associator_hom_app, Cat.associator_inv_app, Cat.whiskerLeft_app,
    Cat.whiskerRight_app, eqToHom_refl]
  -- Cat evaluation hides the single-object category from reducible rewriting.
  simp only [Cat.of_α, Cat.Hom.comp_toFunctor, Functor.comp_obj, Category.comp_id,
    Category.id_comp, Functor.map_comp, Category.assoc]
  -- The remaining scalar operations are in the explicit multiplicative type tag.
  erw [toAdd_mul, toAdd_mul]
  simp only [arrow_map, square_app]
  erw [toAdd_mul]
  simp only [arrow_map, square_app]
  omega

/-- The two orders of pasting the grid give the same quintet square. -/
theorem grid_eq_hComp_vComp (a b c d : ℕ) :
    grid a b c d =
      (quintet Cat).hComp ((quintet Cat).vComp (square a) (square c))
        ((quintet Cat).vComp (square b) (square d)) :=
  (quintet Cat).interchange _ _ _ _

-- This proof-specific view supplies singleton boundaries and the required evaluation transport.
private abbrev singletonSquare (n : ℕ) :
    (quintet Cat).expand.Square arrow arrow arrow arrow :=
  ((quintet Cat).expandSquareEquiv arrow arrow arrow arrow).symm (square n)

/-- Paste the four singleton squares in the extracted expansion. -/
def extractedGrid (a b c d : ℕ) :
    (quintet Cat).expandRepresentation.extract.Cell
      (arrow ≫ arrow) (arrow ≫ arrow) (arrow ≫ arrow) (arrow ≫ arrow) :=
  (quintet Cat).expandRepresentation.extract.vComp
    ((quintet Cat).expandRepresentation.extract.hComp (singletonSquare a) (singletonSquare b))
    ((quintet Cat).expandRepresentation.extract.hComp (singletonSquare c) (singletonSquare d))

/-- The comparison recovers the original pasted grid, preserving its nonidentity boundaries. -/
@[simp]
theorem extractExpandIso_map_extractedGrid (a b c d : ℕ) :
    (quintet Cat).extractExpandIso.hom.map (extractedGrid a b c d) = grid a b c d := by
  have hh (m n : ℕ) := (quintet Cat).expandSquareEquiv_hComp
    (singletonSquare m) (singletonSquare n)
  simp only [singletonSquare, Equiv.apply_symm_apply] at hh
  exact ((quintet Cat).expandSquareEquiv_vComp
    ((quintet Cat).expandRepresentation.extract.hComp (singletonSquare a) (singletonSquare b))
    ((quintet Cat).expandRepresentation.extract.hComp
      (singletonSquare c) (singletonSquare d))).trans
      (congrArg₂ (quintet Cat).vComp
        (hh a b) (hh c d))

/-- A path of two doubling arrows, distinct from the singleton composite. -/
def boundary : Quiver.Path object object := arrow.toPath.comp arrow.toPath

/-- The expanded grid has nonsingleton boundaries. -/
theorem boundary_ne_toPath (f : object ⟶ object) : boundary ≠ f.toPath := by
  intro h
  have hlength := congrArg Quiver.Path.length h
  simp [boundary] at hlength

/-- Paste the same grid in the expansion before reducing its path boundaries. -/
def expandedGrid (a b c d : ℕ) :
    (quintet Cat).expand.Cell boundary boundary boundary boundary :=
  (quintet Cat).expand.vComp
    ((quintet Cat).expand.hComp (singletonSquare a) (singletonSquare b))
    ((quintet Cat).expand.hComp (singletonSquare c) (singletonSquare d))

/-- Evaluating the expanded grid gives the original grid. The heterogeneous equality
retains the path-evaluated boundary indices on the left. -/
theorem expandedGrid_heq_grid (a b c d : ℕ) : expandedGrid a b c d ≍ grid a b c d := by
  have hs (n : ℕ) : singletonSquare n ≍ square n := by
    rw [singletonSquare, expandSquareEquiv_symm_apply]
    exact DoubleCategoryStruct.Cell.cast_heq _ _ _ _ _
  have he : composePath arrow.toPath = arrow := composePath_toPath arrow
  have hh (m n : ℕ) :
      (quintet Cat).expand.hComp (singletonSquare m) (singletonSquare n) ≍
        (quintet Cat).hComp (square m) (square n) := by
    rw [(quintet Cat).expand_hComp]
    refine (DoubleCategoryStruct.Cell.cast_heq _ _ _ _ _).trans ?_
    exact (quintet Cat).hComp_heq rfl rfl rfl rfl rfl rfl
      (heq_of_eq he) (heq_of_eq he) (heq_of_eq he) (heq_of_eq he)
      (heq_of_eq he) (heq_of_eq he) (heq_of_eq he) (hs m) (hs n)
  have hb : composePath boundary = arrow ≫ arrow := by
    simp [boundary]
  dsimp only [expandedGrid, grid]
  -- Unfold the named boundary and expanded cell indexing when matching the pasting law.
  erw [(quintet Cat).expand_vComp]
  refine (DoubleCategoryStruct.Cell.cast_heq _ _ _ _ _).trans ?_
  exact (quintet Cat).vComp_heq rfl rfl rfl rfl rfl rfl
    (heq_of_eq hb) (heq_of_eq hb) (heq_of_eq hb)
    (heq_of_eq he) (heq_of_eq he) (heq_of_eq he) (heq_of_eq he) (hh a b) (hh c d)

/-- Both comparisons recover the pasted quintet cell from the expansion with
nonsingleton boundaries, retaining the path-evaluated boundary indices on the left. -/
theorem extractExpandIso_map_expandExtractIso_map_grid (a b c d : ℕ) :
    (quintet Cat).extractExpandIso.hom.map
      ((quintet Cat).expandRepresentation.expandExtractIso.hom.map (expandedGrid a b c d)) ≍
        grid a b c d := by
  have h := (quintet Cat).expandRepresentation_expandExtractIso_hom_map (expandedGrid a b c d)
  have h' : (quintet Cat).extractExpandIso.hom.map
      ((quintet Cat).expandRepresentation.expandExtractIso.hom.map (expandedGrid a b c d)) ≍
        expandedGrid a b c d := by
    -- Unfold expanded cell indexing to apply the singleton evaluation and cancellation laws.
    erw [h, extractExpandIso_hom_map, Equiv.apply_symm_apply]
    rfl
  exact h'.trans (expandedGrid_heq_grid a b c d)

end Doubling

end TauCeti.StrictDoubleCategory.quintet
