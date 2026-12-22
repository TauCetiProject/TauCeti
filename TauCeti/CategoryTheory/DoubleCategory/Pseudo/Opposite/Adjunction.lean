/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Co
import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor

/-!
# Adjunction transport for tight opposites of pseudo double categories

Transport formulas identifying the unit and counit of a 2-cell-dual bicategorical adjunction
`adj.co` in `Bicategory.Co (LooseBicat D)` after mapping along `TightOp.looseBicatOfCo` into
`LooseBicat Dᵒᵖ`.

## Main declarations

* `TauCeti.TightOp.mapAdjunction_co_unit`: the unit of `looseBicatOfCo.mapAdjunction adj.co` is
  `Cell.op adj.counit`.
* `TauCeti.TightOp.mapAdjunction_co_counit`: the counit of `looseBicatOfCo.mapAdjunction adj.co`
  is `Cell.op adj.unit`.
-/

public section

universe u v w x

namespace TauCeti.TightOp

open CategoryTheory

section Lawful

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Transporting the 2-cell dual `adj.co` of an adjunction in `LooseBicat D` along
`looseBicatOfCo` has unit equal to the opposite of `adj.counit`. -/
theorem mapAdjunction_co_unit {a b : D}
    {l : PseudoDoubleCategoryStruct.Loose a b} {r : PseudoDoubleCategoryStruct.Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l r) :
    (looseBicatOfCo.mapAdjunction adj.co).unit = Cell.op adj.counit := by
  have h := looseBicatOfCo.mapAdjunction_unit_heq adj.co
  simp only [looseBicatOfCo_map₂, CategoryTheory.Bicategory.Adjunction.co_unit] at h
  exact eq_of_heq h

/-- Transporting the 2-cell dual `adj.co` of an adjunction in `LooseBicat D` along
`looseBicatOfCo` has counit equal to the opposite of `adj.unit`. -/
theorem mapAdjunction_co_counit {a b : D}
    {l : PseudoDoubleCategoryStruct.Loose a b} {r : PseudoDoubleCategoryStruct.Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l r) :
    (looseBicatOfCo.mapAdjunction adj.co).counit = Cell.op adj.unit := by
  have h := looseBicatOfCo.mapAdjunction_counit_heq adj.co
  simp only [looseBicatOfCo_map₂, CategoryTheory.Bicategory.Adjunction.co_counit] at h
  exact eq_of_heq h

end Lawful

end TauCeti.TightOp
