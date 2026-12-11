/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic

/-!
# Loose arrows of the loose opposite

Reversing loose arrows preserves the category of loose arrows and cells, while exchanging
its source and target functors. `TauCeti.LooseArrow.looseOpIso` gives this identification as
a strict isomorphism of categories. Its compatibility with the source–target functor uses
the swap of the two base factors, so lifting problems can be transported across loose duality.
The loose-unit functors also agree under the identification.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, §§2 and 4.
-/

public section

universe u v w x

namespace TauCeti.LooseArrow

open CategoryTheory PseudoDoubleCategory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

-- The object maps must compute in the dependent types of the cell formulas below.
/-- Forget loose duality, exchanging the source and target of each loose arrow and the two
tight frames of each cell. -/
@[expose]
def unlop : LooseArrow.{u, v, w, x} (LooseOp D) ⥤ LooseArrow.{u, v, w, x} D where
  obj X := ⟨X.tgt.unlop, X.src.unlop, X.loose.unlop⟩
  map φ := ⟨φ.right.hom, φ.left.hom, φ.cell.unlop⟩
  map_id _ := Hom.ext rfl rfl (by simp)
  map_comp _ _ := Hom.ext rfl rfl (by simp)

/-- Regard loose arrows and cells as loose arrows and cells of the loose opposite, with
their endpoints and tight frames exchanged. -/
@[expose]
def lop : LooseArrow.{u, v, w, x} D ⥤ LooseArrow.{u, v, w, x} (LooseOp D) where
  obj X := ⟨LooseOp.lop X.tgt, LooseOp.lop X.src, LooseOp.lopLoose X.loose⟩
  map φ := ⟨LooseOp.lopHom φ.right, LooseOp.lopHom φ.left, LooseOp.lopCell φ.cell⟩
  map_id X := Hom.ext' rfl rfl (heq_of_eq (LooseOp.lopCell_cellId X.loose))
  map_comp φ ψ := Hom.ext' rfl rfl (heq_of_eq (LooseOp.lopCell_vcomp φ.cell ψ.cell rfl rfl))

@[simp]
theorem unlop_obj (X : LooseArrow.{u, v, w, x} (LooseOp D)) :
    unlop.obj X = ⟨X.tgt.unlop, X.src.unlop, X.loose.unlop⟩ := (rfl)

@[simp]
theorem unlop_map {X Y : LooseArrow.{u, v, w, x} (LooseOp D)} (φ : X ⟶ Y) :
    unlop.map φ = ⟨φ.right.hom, φ.left.hom, φ.cell.unlop⟩ := (rfl)

@[simp]
theorem lop_obj (X : LooseArrow.{u, v, w, x} D) :
    lop.obj X = ⟨LooseOp.lop X.tgt, LooseOp.lop X.src, LooseOp.lopLoose X.loose⟩ := (rfl)

@[simp]
theorem lop_map {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) :
    lop.map φ = ⟨LooseOp.lopHom φ.right, LooseOp.lopHom φ.left, LooseOp.lopCell φ.cell⟩ :=
  (rfl)

/-- Loose duality preserves the category of loose arrows, up to strict isomorphism. -/
def looseOpIso : IsoCat (LooseArrow.{u, v, w, x} (LooseOp D)) (LooseArrow.{u, v, w, x} D) where
  functor := unlop
  inverse := lop
  unit_eq := Functor.hext (fun _ => rfl) (fun _ _ φ =>
    heq_of_eq (Hom.ext' rfl rfl (heq_of_eq (LooseOp.lopCell_unlop φ.cell).symm)))
  counit_eq := Functor.hext (fun _ => rfl) (fun _ _ φ =>
    heq_of_eq (Hom.ext' rfl rfl (heq_of_eq (LooseOp.unlop_lopCell φ.cell))))

@[simp]
theorem looseOpIso_functor : (looseOpIso (D := D)).functor = unlop := (rfl)

@[simp]
theorem looseOpIso_inverse : (looseOpIso (D := D)).inverse = lop := (rfl)

/-- The source after forgetting loose duality is the original target. -/
theorem unlop_comp_src :
    unlop ⋙ PseudoDoubleCategory.src D =
      PseudoDoubleCategory.tgt (LooseOp D) ⋙ LooseOp.unlopFunctor := rfl

/-- The target after forgetting loose duality is the original source. -/
theorem unlop_comp_tgt :
    unlop ⋙ PseudoDoubleCategory.tgt D =
      PseudoDoubleCategory.src (LooseOp D) ⋙ LooseOp.unlopFunctor := rfl

/-- The source after introducing loose duality is the original target. -/
theorem lop_comp_src :
    lop ⋙ PseudoDoubleCategory.src (LooseOp D) =
      PseudoDoubleCategory.tgt D ⋙ LooseOp.lopFunctor := rfl

/-- The target after introducing loose duality is the original source. -/
theorem lop_comp_tgt :
    lop ⋙ PseudoDoubleCategory.tgt (LooseOp D) =
      PseudoDoubleCategory.src D ⋙ LooseOp.lopFunctor := rfl

/-- Forgetting loose duality commutes with source–target after swapping the base factors. -/
theorem unlop_comp_srcTgt :
    unlop ⋙ srcTgt D = srcTgt (LooseOp D) ⋙
      (LooseOp.unlopFunctor.prod LooseOp.unlopFunctor) ⋙ CategoryTheory.Prod.swap D D := rfl

/-- Introducing loose duality commutes with source–target after swapping the base factors. -/
theorem lop_comp_srcTgt :
    lop ⋙ srcTgt (LooseOp D) = srcTgt D ⋙
      CategoryTheory.Prod.swap D D ⋙
        (LooseOp.lopFunctor.prod LooseOp.lopFunctor) := rfl

/-- Forgetting loose duality preserves the loose-unit functor. -/
theorem unit_comp_unlop :
    unit (LooseOp D) ⋙ unlop = LooseOp.unlopFunctor ⋙ unit D := rfl

/-- Introducing loose duality preserves the loose-unit functor. -/
theorem unit_comp_lop :
    unit D ⋙ lop = LooseOp.lopFunctor ⋙ unit (LooseOp D) :=
  Functor.hext (fun _ => rfl) (fun _ _ f =>
    heq_of_eq (Hom.ext' rfl rfl (heq_of_eq (LooseOp.lopCell_unitCell f))))

end TauCeti.LooseArrow
