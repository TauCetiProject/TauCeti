/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Prod

/-!
# Loose arrows of a product pseudo double category

The category of loose arrows of a product is isomorphic to the product of the categories of
loose arrows. The comparison splits both the loose arrows and the framed cells into their two
components. Its inverse pairs the endpoints, arrows, and cells. These functors commute strictly
with source, target, and loose units. Thus the comparison also identifies the endpoint and
identity-arrow functors in the internal-category description of a pseudo double category.

The construction uses the componentwise product of pseudo double categories, following
M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
20 (2008), §2.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti.LooseArrow

open CategoryTheory PseudoDoubleCategoryStruct

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

-- Expose the object maps so the dependent framed-cell computation lemmas typecheck.
/-- Split loose arrows and framed cells in a product into their two components. -/
@[expose]
def toProd : LooseArrow (D × E) ⥤ LooseArrow D × LooseArrow E where
  obj X := (⟨X.src.1, X.tgt.1, X.loose.1⟩, ⟨X.src.2, X.tgt.2, X.loose.2⟩)
  map φ := (⟨φ.left.1, φ.right.1, φ.cell.1⟩, ⟨φ.left.2, φ.right.2, φ.cell.2⟩)

/-- Pair loose arrows and framed cells, forming a loose arrow or cell in the product. -/
@[expose]
def ofProd : LooseArrow D × LooseArrow E ⥤ LooseArrow (D × E) where
  obj X := ⟨(X.1.src, X.2.src), (X.1.tgt, X.2.tgt), (X.1.loose, X.2.loose)⟩
  map φ := ⟨(φ.1.left, φ.2.left), (φ.1.right, φ.2.right), (φ.1.cell, φ.2.cell)⟩

@[simp]
theorem toProd_obj (X : LooseArrow (D × E)) :
    (toProd (D := D) (E := E)).obj X =
      (⟨X.src.1, X.tgt.1, X.loose.1⟩, ⟨X.src.2, X.tgt.2, X.loose.2⟩) := (rfl)

@[simp]
theorem toProd_map {X Y : LooseArrow (D × E)} (φ : X ⟶ Y) :
    (toProd (D := D) (E := E)).map φ =
      (⟨φ.left.1, φ.right.1, φ.cell.1⟩, ⟨φ.left.2, φ.right.2, φ.cell.2⟩) := (rfl)

@[simp]
theorem ofProd_obj (X : LooseArrow D × LooseArrow E) :
    (ofProd (D := D) (E := E)).obj X =
      ⟨(X.1.src, X.2.src), (X.1.tgt, X.2.tgt), (X.1.loose, X.2.loose)⟩ := (rfl)

@[simp]
theorem ofProd_map {X Y : LooseArrow D × LooseArrow E} (φ : X ⟶ Y) :
    (ofProd (D := D) (E := E)).map φ =
      ⟨(φ.1.left, φ.2.left), (φ.1.right, φ.2.right), (φ.1.cell, φ.2.cell)⟩ := (rfl)

/-- Splitting and then pairing is strictly the identity on the category of loose arrows. -/
@[simp]
theorem toProd_comp_ofProd :
    toProd (D := D) (E := E) ⋙ ofProd = 𝟭 (LooseArrow (D × E)) := by
  apply Functor.hext
  · intro X
    rfl
  · intro X Y φ
    rfl

/-- Pairing and then splitting is strictly the identity on the product category. -/
@[simp]
theorem ofProd_comp_toProd :
    ofProd (D := D) (E := E) ⋙ toProd = 𝟭 (LooseArrow D × LooseArrow E) := by
  apply Functor.hext
  · intro X
    rfl
  · intro X Y φ
    rfl

/-- The category of loose arrows of a product is isomorphic to the product of the categories
of loose arrows. -/
def prodIso : IsoCat (LooseArrow (D × E)) (LooseArrow D × LooseArrow E) where
  functor := toProd
  inverse := ofProd
  unit_eq := toProd_comp_ofProd.symm
  counit_eq := ofProd_comp_toProd

@[simp]
theorem prodIso_functor : (prodIso (D := D) (E := E)).functor = toProd := (rfl)

@[simp]
theorem prodIso_inverse : (prodIso (D := D) (E := E)).inverse = ofProd := (rfl)

/-- The product comparison preserves the source functor strictly. -/
@[simp]
theorem toProd_comp_src :
    toProd (D := D) (E := E) ⋙
        (PseudoDoubleCategory.src D).prod (PseudoDoubleCategory.src E) =
      PseudoDoubleCategory.src (D × E) := (rfl)

/-- The product comparison preserves the target functor strictly. -/
@[simp]
theorem toProd_comp_tgt :
    toProd (D := D) (E := E) ⋙
        (PseudoDoubleCategory.tgt D).prod (PseudoDoubleCategory.tgt E) =
      PseudoDoubleCategory.tgt (D × E) := (rfl)

/-- The inverse product comparison preserves the source functor strictly. -/
@[simp]
theorem ofProd_comp_src :
    ofProd (D := D) (E := E) ⋙ PseudoDoubleCategory.src (D × E) =
      (PseudoDoubleCategory.src D).prod (PseudoDoubleCategory.src E) := (rfl)

/-- The inverse product comparison preserves the target functor strictly. -/
@[simp]
theorem ofProd_comp_tgt :
    ofProd (D := D) (E := E) ⋙ PseudoDoubleCategory.tgt (D × E) =
      (PseudoDoubleCategory.tgt D).prod (PseudoDoubleCategory.tgt E) := (rfl)

/-- Splitting the loose unit in a product gives the pair of loose units. -/
@[simp]
theorem unit_comp_toProd :
    PseudoDoubleCategory.unit (D × E) ⋙ toProd (D := D) (E := E) =
      (PseudoDoubleCategory.unit D).prod (PseudoDoubleCategory.unit E) := (rfl)

/-- Pairing loose units gives the loose unit in the product. -/
@[simp]
theorem prod_unit_comp_ofProd :
    (PseudoDoubleCategory.unit D).prod (PseudoDoubleCategory.unit E) ⋙
        ofProd (D := D) (E := E) = PseudoDoubleCategory.unit (D × E) := (rfl)

end TauCeti.LooseArrow
