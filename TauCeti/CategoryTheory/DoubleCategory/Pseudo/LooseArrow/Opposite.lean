/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite
public import Mathlib.CategoryTheory.IsoCat

/-!
# Loose arrows of the tight opposite

Reversing the tight direction of a pseudo double category reverses the category of loose
arrows. The strict category isomorphism `TauCeti.LooseArrow.tightOpIso` identifies
`LooseArrow Dᵒᵖ` with `(LooseArrow D)ᵒᵖ`. Its functors commute with source, target, and loose
units, and with the source–target functor through Mathlib's `prodOpEquiv`.

These comparisons connect the tight-opposite construction with ordinary categorical duality:
cartesian lifting problems for the tight opposite can be read as cocartesian lifting problems
for the original source–target functor.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, §§2 and 4.
-/

public section

universe u v w x

namespace TauCeti.LooseArrow

open CategoryTheory Opposite PseudoDoubleCategoryStruct

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Forget the tight-opposite wrappers, reversing morphisms of loose arrows.
The object map is exposed so the underlying framed cells have computable endpoints. -/
@[expose]
def tightOpToOp : LooseArrow.{u, v, w, x} Dᵒᵖ ⥤ (LooseArrow.{u, v, w, x} D)ᵒᵖ where
  obj X := op ⟨X.src.unop, X.tgt.unop, X.loose.unop⟩
  map φ := Quiver.Hom.op ⟨φ.left.unop, φ.right.unop, φ.cell.unop⟩

/-- Regard an arrow and a reversed framed cell as data in the tight opposite.
The object map is exposed so the underlying framed cells have computable endpoints. -/
@[expose]
def tightOpOfOp : (LooseArrow.{u, v, w, x} D)ᵒᵖ ⥤ LooseArrow.{u, v, w, x} Dᵒᵖ where
  obj X := ⟨op X.unop.src, op X.unop.tgt, TightOp.opLoose X.unop.loose⟩
  map φ := ⟨φ.unop.left.op, φ.unop.right.op, TightOp.opCell φ.unop.cell⟩

@[simp]
theorem tightOpToOp_obj (X : LooseArrow.{u, v, w, x} Dᵒᵖ) :
    (tightOpToOp D).obj X = op ⟨X.src.unop, X.tgt.unop, X.loose.unop⟩ := (rfl)

@[simp]
theorem tightOpToOp_map_unop {X Y : LooseArrow.{u, v, w, x} Dᵒᵖ} (φ : X ⟶ Y) :
    ((tightOpToOp D).map φ).unop = ⟨φ.left.unop, φ.right.unop, φ.cell.unop⟩ := (rfl)

@[simp]
theorem tightOpOfOp_obj (X : (LooseArrow.{u, v, w, x} D)ᵒᵖ) :
    (tightOpOfOp D).obj X =
      ⟨op X.unop.src, op X.unop.tgt, TightOp.opLoose X.unop.loose⟩ := (rfl)

@[simp]
theorem tightOpOfOp_map {X Y : (LooseArrow.{u, v, w, x} D)ᵒᵖ} (φ : X ⟶ Y) :
    (tightOpOfOp D).map φ =
      ⟨φ.unop.left.op, φ.unop.right.op, TightOp.opCell φ.unop.cell⟩ := (rfl)

/-- Unwrapping and then wrapping tight-opposite loose arrows is the identity functor. -/
@[simp]
theorem tightOpToOp_comp_tightOpOfOp : tightOpToOp D ⋙ tightOpOfOp D = 𝟭 _ := by
  refine Functor.hext (F := tightOpToOp D ⋙ tightOpOfOp D) (fun _ ↦ rfl) ?_
  intro X Y φ
  apply heq_of_eq
  exact Hom.ext' rfl rfl (heq_of_eq (TightOp.opCell_unop φ.cell))

/-- Wrapping and then unwrapping opposite loose arrows is the identity functor. -/
@[simp]
theorem tightOpOfOp_comp_tightOpToOp : tightOpOfOp D ⋙ tightOpToOp D = 𝟭 _ := by
  refine Functor.hext (F := tightOpOfOp D ⋙ tightOpToOp D) (fun _ ↦ rfl) ?_
  intro X Y φ
  apply heq_of_eq
  apply Quiver.Hom.unop_inj
  exact Hom.ext' rfl rfl (heq_of_eq (TightOp.unop_opCell φ.unop.cell))

/-- The loose-arrow category of the tight opposite is the opposite loose-arrow category. -/
def tightOpIso : IsoCat (LooseArrow.{u, v, w, x} Dᵒᵖ) (LooseArrow.{u, v, w, x} D)ᵒᵖ where
  functor := tightOpToOp D
  inverse := tightOpOfOp D
  unit_eq := (tightOpToOp_comp_tightOpOfOp D).symm
  counit_eq := tightOpOfOp_comp_tightOpToOp D

@[simp]
theorem tightOpIso_functor : (tightOpIso D).functor = tightOpToOp D := (rfl)

@[simp]
theorem tightOpIso_inverse : (tightOpIso D).inverse = tightOpOfOp D := (rfl)

/-- The tight-opposite comparison commutes strictly with source. -/
@[simp]
theorem tightOpToOp_comp_src :
    tightOpToOp D ⋙ (PseudoDoubleCategory.src D).op = PseudoDoubleCategory.src Dᵒᵖ := rfl

/-- The tight-opposite comparison commutes strictly with target. -/
@[simp]
theorem tightOpToOp_comp_tgt :
    tightOpToOp D ⋙ (PseudoDoubleCategory.tgt D).op = PseudoDoubleCategory.tgt Dᵒᵖ := rfl

/-- The inverse tight-opposite comparison commutes strictly with source. -/
@[simp]
theorem tightOpOfOp_comp_src :
    tightOpOfOp D ⋙ PseudoDoubleCategory.src Dᵒᵖ = (PseudoDoubleCategory.src D).op := rfl

/-- The inverse tight-opposite comparison commutes strictly with target. -/
@[simp]
theorem tightOpOfOp_comp_tgt :
    tightOpOfOp D ⋙ PseudoDoubleCategory.tgt Dᵒᵖ = (PseudoDoubleCategory.tgt D).op := rfl

/-- Source–target compatibility identifies the two opposite base categories by `prodOpEquiv`. -/
@[simp]
theorem tightOpToOp_comp_srcTgt :
    tightOpToOp D ⋙ (PseudoDoubleCategory.srcTgt D).op ⋙ (prodOpEquiv D D).functor =
      PseudoDoubleCategory.srcTgt Dᵒᵖ := rfl

/-- Source–target compatibility for the inverse comparison, over the opposite product. -/
@[simp]
theorem tightOpOfOp_comp_srcTgt :
    tightOpOfOp D ⋙ PseudoDoubleCategory.srcTgt Dᵒᵖ ⋙ (prodOpEquiv D D).inverse =
      (PseudoDoubleCategory.srcTgt D).op := rfl

/-- The comparison sends loose units in the tight opposite to opposite loose units. -/
@[simp]
theorem unit_comp_tightOpToOp :
    PseudoDoubleCategory.unit Dᵒᵖ ⋙ tightOpToOp D = (PseudoDoubleCategory.unit D).op := rfl

/-- The inverse comparison sends opposite loose units to loose units in the tight opposite. -/
@[simp]
theorem unit_op_comp_tightOpOfOp :
    (PseudoDoubleCategory.unit D).op ⋙ tightOpOfOp D = PseudoDoubleCategory.unit Dᵒᵖ := by
  refine Functor.hext (F := (PseudoDoubleCategory.unit D).op ⋙ tightOpOfOp D)
    (fun _ ↦ rfl) ?_
  intro X Y f
  apply heq_of_eq
  exact Hom.ext' rfl rfl (heq_of_eq (TightOp.opCell_unitCell f.unop))

end TauCeti.LooseArrow
