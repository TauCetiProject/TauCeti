/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Quintet.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Comap
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Tactic.NormNum

/-!
# A quintet grid with nonidentity arrows and 2-cells

In the one-object category associated to the multiplicative monoid of natural numbers,
the squaring homomorphism defines a nonidentity endofunctor. A natural endomorphism of its
square is specified by any natural number, since multiplication is commutative.

Four quintet squares with components 2, 3, 5 and 7 form a grid. Whiskering on the right
squares a component, whereas whiskering on the left leaves it unchanged. Pasting rows first
has component `(2² * 3)² * (5² * 7) = 25200`. The double-category interchange law identifies
this with the column-first pasting. Thus the grid tests both orders on genuine 2-cells and
nonidentity boundaries.

We also check that the two identity assignments at `natCategory` agree, and pull back
`quintet Cat` along a nontrivial swap of `natCategory` with the empty category to verify that a
double isomorphism with non-identity object and edge maps fixes cells with nonidentity boundaries
after the stated boundary transports.
-/

public section

namespace TauCeti.Examples.Quintet

open CategoryTheory TauCeti.StrictDoubleCategory
open scoped Bicategory

/-- The one-object category of the multiplicative monoid of natural numbers. -/
abbrev natCategory : Cat := Cat.of (SingleObj ℕ)

/-- The endofunctor induced by squaring natural numbers. -/
def squaring : natCategory ⟶ natCategory := (powMonoidHom (α := ℕ) 2).toFunctor.toCatHom

/-- A quintet square whose natural transformation has constant component `n`. -/
noncomputable def scalarSquare (n : ℕ) : (quintet Cat).Cell squaring squaring squaring squaring :=
  (quintet.cellEquiv squaring squaring squaring squaring).symm
    ((SingleObj.natTrans (F := squaring.toFunctor ⋙ squaring.toFunctor)
      (G := squaring.toFunctor ⋙ squaring.toFunctor)
      n (by intro a; exact Nat.mul_comm _ _)).toCatHom₂)

/-- Every component of the 2-cell defining `scalarSquare n` is `n`. -/
@[simp]
theorem scalarSquare_component (n : ℕ) (x : natCategory) :
    (quintet.cellEquiv squaring squaring squaring squaring (scalarSquare n)).toNatTrans.app x =
      n := by
  dsimp only [scalarSquare]
  erw [Equiv.apply_symm_apply]
  rfl

/-- Paste the rows of the grid with components 2, 3, 5 and 7, then paste vertically. -/
noncomputable def rows : (quintet Cat).Cell (squaring ≫ squaring) (squaring ≫ squaring)
    (squaring ≫ squaring) (squaring ≫ squaring) := (quintet Cat).vComp
  ((quintet Cat).hComp (scalarSquare 2) (scalarSquare 3))
  ((quintet Cat).hComp (scalarSquare 5) (scalarSquare 7))

/-- The row-first grid is built using both quintet pasting operations. -/
theorem rows_def : rows = (quintet Cat).vComp
    ((quintet Cat).hComp (scalarSquare 2) (scalarSquare 3))
    ((quintet Cat).hComp (scalarSquare 5) (scalarSquare 7)) := (rfl)

/-- Paste the columns of the same grid, then paste horizontally. -/
noncomputable def columns : (quintet Cat).Cell (squaring ≫ squaring) (squaring ≫ squaring)
    (squaring ≫ squaring) (squaring ≫ squaring) := (quintet Cat).hComp
  ((quintet Cat).vComp (scalarSquare 2) (scalarSquare 5))
  ((quintet Cat).vComp (scalarSquare 3) (scalarSquare 7))

/-- The row-first grid has component 25200. -/
theorem rows_component : (quintet.cellEquiv (squaring ≫ squaring) (squaring ≫ squaring)
    (squaring ≫ squaring) (squaring ≫ squaring) rows).toNatTrans.app
    (SingleObj.star ℕ) = (25200 : ℕ) := by
  dsimp only [rows]
  erw [quintet.cellEquiv_vComp, quintet.cellEquiv_hComp, quintet.cellEquiv_hComp]
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
    Cat.whiskerRight_app, Cat.associator_hom_app, Cat.associator_inv_app,
    scalarSquare_component]
  dsimp [squaring, SingleObj.mapHom, MonoidHom.toFunctor, powMonoidHom]
  norm_num [SingleObj.comp_as_mul, SingleObj.id_as_one]
  rfl

/-- The row-first and column-first grid pastings agree. -/
theorem rows_eq_columns : rows = columns := (quintet Cat).interchange _ _ _ _

/-- Squaring acts nontrivially on the morphism 2. -/
theorem squaring_ne_id : squaring ≠ 𝟙 natCategory := by
  intro h
  have hh := congrArg (fun f : natCategory ⟶ natCategory ↦
    f.toFunctor.map (X := SingleObj.star ℕ) (Y := SingleObj.star ℕ) (2 : ℕ)) h
  dsimp [squaring, MonoidHom.toFunctor, SingleObj.mapHom, powMonoidHom] at hh
  -- Read the functor equality on the endomorphism 2 in the one-object category.
  change (4 : ℕ) = 2 at hh
  norm_num at hh

/-- The square with component 2 is a nonidentity 2-cell. -/
theorem scalarSquare_two_ne_id :
    quintet.cellEquiv squaring squaring squaring squaring (scalarSquare 2) ≠
    𝟙 (squaring ≫ squaring) := by
  intro h
  have hh := congrArg (fun α : squaring ≫ squaring ⟶ squaring ≫ squaring ↦
    α.toNatTrans.app (SingleObj.star ℕ)) h
  dsimp [scalarSquare, SingleObj.natTrans, SingleObj.categoryStruct] at hh
  erw [Equiv.apply_symm_apply] at hh
  -- The component type is the endomorphism monoid ℕ, whose identity is 1.
  change (2 : ℕ) = 1 at hh
  norm_num at hh

/-- The horizontal and vertical identity cells at `natCategory` agree. -/
example : (quintet Cat).hId (𝟙 natCategory) = (quintet Cat).vId (𝟙 natCategory) :=
  (quintet Cat).hId_id natCategory

/-- The empty small category, distinct from `natCategory`. -/
abbrev emptyCat : Cat.{0, 0} := Cat.of (Discrete PEmpty.{1})

/-- `natCategory` is not equal to `emptyCat`. -/
theorem natCategory_ne_emptyCat : natCategory ≠ emptyCat := by
  intro h
  exact (cast (congrArg (fun C : Cat.{0, 0} ↦ (C : Type 0)) h) (SingleObj.star ℕ)).as.elim

/-- Swapping `natCategory` and `emptyCat` gives a non-identity bijection on `Cat.{0, 0}`. -/
noncomputable def swapCat : Cat.{0, 0} ≃ Cat.{0, 0} :=
  letI := Classical.decEq Cat.{0, 0}
  Equiv.swap natCategory emptyCat

private theorem swapCat_functor_comp_inverse :
    (Equivalence.induced swapCat).functor ⋙ (Equivalence.induced swapCat).inverse =
      𝟭 (InducedCategory Cat.{0, 0} swapCat) := by
  refine CategoryTheory.Functor.ext (fun X ↦ ?_) (fun X Y f ↦ ?_)
  · exact @Equiv.symm_apply_apply _ _ swapCat X
  · apply InducedCategory.hom_ext
    dsimp only [Functor.comp_obj, Functor.comp_map, Equivalence.induced,
      inducedFunctor_obj, inducedFunctor_map, InducedCategory.homMk_hom,
      Functor.id_obj, Functor.id_map]
    rw [InducedCategory.comp_hom, InducedCategory.comp_hom]
    simp only [InducedCategory.homMk_hom]
    -- Unfold `Functor.comp_obj` inside the `eqToHom` endpoints.
    erw [InducedCategory.eqToHom_hom, InducedCategory.eqToHom_hom]

private theorem swapCat_inverse_comp_functor :
    (Equivalence.induced swapCat).inverse ⋙ (Equivalence.induced swapCat).functor =
      𝟭 Cat.{0, 0} := by
  refine CategoryTheory.Functor.ext (fun X ↦ ?_) (fun X Y f ↦ ?_)
  · exact @Equiv.apply_symm_apply _ _ swapCat X
  · dsimp only [Functor.comp_obj, Functor.comp_map, Equivalence.induced,
      inducedFunctor_obj, inducedFunctor_map, InducedCategory.homMk_hom,
      Functor.id_obj, Functor.id_map]
    apply eq_of_heq
    exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

private theorem swapCat_hvFG {a b : InducedCategory Cat.{0, 0} swapCat} (f : a ⟶ b) :
    edgeCast (inferInstance : Category (InducedCategory Cat.{0, 0} swapCat))
      (congrArg (fun K ↦ K.obj a) swapCat_functor_comp_inverse)
      (congrArg (fun K ↦ K.obj b) swapCat_functor_comp_inverse)
      ((Equivalence.induced swapCat).inverse.map ((Equivalence.induced swapCat).functor.map f)) =
      f :=
  (Quiver.Hom.cast_eq_iff_heq _ _ _ _).2
    (congr_arg_heq (fun K : InducedCategory Cat.{0, 0} swapCat ⥤
      InducedCategory Cat.{0, 0} swapCat ↦ K.map f) swapCat_functor_comp_inverse)

private theorem swapCat_hvGF {a b : Cat.{0, 0}}
    (f : Edge (StrictBicategory.category Cat.{0, 0}) a b) :
    edgeCast (StrictBicategory.category Cat.{0, 0})
      (congrArg (fun K ↦ K.obj a) swapCat_inverse_comp_functor)
      (congrArg (fun K ↦ K.obj b) swapCat_inverse_comp_functor)
      ((Equivalence.induced swapCat).functor.map ((Equivalence.induced swapCat).inverse.map f)) =
      f :=
  (Quiver.Hom.cast_eq_iff_heq _ _ _ _).2
    (congr_arg_heq (fun K : Cat.{0, 0} ⥤ Cat.{0, 0} ↦ K.map f) swapCat_inverse_comp_functor)

/-- The quintet double category pulled back along the non-identity bijection `swapCat`. -/
noncomputable abbrev swapQuintet :
    StrictDoubleCategory (InducedCategory Cat.{0, 0} swapCat)
      (inferInstance : Category (InducedCategory Cat.{0, 0} swapCat))
      (inferInstance : Category (InducedCategory Cat.{0, 0} swapCat)) :=
  (quintet Cat.{0, 0}).comap (Equivalence.induced swapCat).functor
    (fun f ↦ (Equivalence.induced swapCat).functor.map f)
    (Equivalence.induced swapCat).functor.map_id
    (Equivalence.induced swapCat).functor.map_comp

/-- The canonical strict double isomorphism from `swapQuintet` to `quintet Cat.{0, 0}`, acting
nontrivially on objects (`natCategory ↦ emptyCat`). -/
noncomputable def swapIso : StrictDoubleIso swapQuintet (quintet Cat.{0, 0}) :=
  (quintet Cat.{0, 0}).comapIso (Equivalence.induced swapCat).functor
    (fun f ↦ (Equivalence.induced swapCat).functor.map f)
    (Equivalence.induced swapCat).functor.map_id
    (Equivalence.induced swapCat).functor.map_comp
    (Equivalence.induced swapCat).inverse
    swapCat_functor_comp_inverse swapCat_inverse_comp_functor
    (fun f ↦ (Equivalence.induced swapCat).inverse.map f)
    swapCat_hvFG swapCat_hvGF

/-- `swapIso` moves `natCategory` to `emptyCat`, so it is not the identity on objects. -/
theorem swapIso_hom_obj_natCategory :
    swapIso.hom.obj (natCategory : InducedCategory Cat.{0, 0} swapCat) = emptyCat := by
  have hhom : swapIso.hom = (quintet Cat.{0, 0}).comapProjection
      (Equivalence.induced swapCat).functor
      (fun f ↦ (Equivalence.induced swapCat).functor.map f)
      (Equivalence.induced swapCat).functor.map_id
      (Equivalence.induced swapCat).functor.map_comp :=
    comapIso_hom (quintet Cat.{0, 0}) (Equivalence.induced swapCat).functor
      (fun f ↦ (Equivalence.induced swapCat).functor.map f)
      (Equivalence.induced swapCat).functor.map_id
      (Equivalence.induced swapCat).functor.map_comp
      (Equivalence.induced swapCat).inverse
      swapCat_functor_comp_inverse swapCat_inverse_comp_functor
      (fun f ↦ (Equivalence.induced swapCat).inverse.map f)
      swapCat_hvFG swapCat_hvGF
  rw [hhom, comapProjection_obj]
  dsimp only [Equivalence.induced, inducedFunctor_obj, swapCat]
  exact @Equiv.swap_apply_left _ (Classical.decEq _) natCategory emptyCat

/-- `swapIso` acts nontrivially on `natCategory`. -/
theorem swapIso_hom_obj_ne :
    swapIso.hom.obj (natCategory : InducedCategory Cat.{0, 0} swapCat) ≠ natCategory := by
  rw [swapIso_hom_obj_natCategory]
  exact natCategory_ne_emptyCat.symm

-- Applying `swapIso.inv` and then `swapIso.hom` to `scalarSquare 2` (whose four boundary
-- arrows are the nonidentity arrow `squaring`) recovers `scalarSquare 2` after boundary
-- transport.
example :
    (swapIso.hom.map (swapIso.inv.map (scalarSquare 2))).castObj
      (swapIso.hom_obj_inv_obj natCategory) (swapIso.hom_obj_inv_obj natCategory)
      (swapIso.hom_obj_inv_obj natCategory) (swapIso.hom_obj_inv_obj natCategory)
      (swapIso.hom_hMap_inv_hMap squaring) (swapIso.hom_hMap_inv_hMap squaring)
      (swapIso.hom_vMap_inv_vMap squaring) (swapIso.hom_vMap_inv_vMap squaring) =
      scalarSquare 2 :=
  swapIso.hom_map_inv_map (scalarSquare 2)

-- Applying `swapIso.hom` and then `swapIso.inv` to the pulled-back square
-- `swapIso.inv.map (scalarSquare 2)` recovers it after boundary transport.
example :
    (swapIso.inv.map (swapIso.hom.map (swapIso.inv.map (scalarSquare 2)))).castObj
      (swapIso.inv_obj_hom_obj _) (swapIso.inv_obj_hom_obj _)
      (swapIso.inv_obj_hom_obj _) (swapIso.inv_obj_hom_obj _)
      (swapIso.inv_hMap_hom_hMap _) (swapIso.inv_hMap_hom_hMap _)
      (swapIso.inv_vMap_hom_vMap _) (swapIso.inv_vMap_hom_vMap _) =
      swapIso.inv.map (scalarSquare 2) :=
  swapIso.inv_map_hom_map (swapIso.inv.map (scalarSquare 2))

-- Applying `swapIso.inv` and then `swapIso.hom` to the 2×2 grid `rows` (with composite
-- nonidentity boundary arrows `squaring ≫ squaring`) recovers `rows` after boundary transport.
example :
    (swapIso.hom.map (swapIso.inv.map rows)).castObj
      (swapIso.hom_obj_inv_obj natCategory) (swapIso.hom_obj_inv_obj natCategory)
      (swapIso.hom_obj_inv_obj natCategory) (swapIso.hom_obj_inv_obj natCategory)
      (swapIso.hom_hMap_inv_hMap (squaring ≫ squaring))
      (swapIso.hom_hMap_inv_hMap (squaring ≫ squaring))
      (swapIso.hom_vMap_inv_vMap (squaring ≫ squaring))
      (swapIso.hom_vMap_inv_vMap (squaring ≫ squaring)) = rows :=
  swapIso.hom_map_inv_map rows


end TauCeti.Examples.Quintet
