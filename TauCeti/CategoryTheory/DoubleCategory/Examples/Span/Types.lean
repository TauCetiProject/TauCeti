/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Basic
public import TauCeti.CategoryTheory.Bicategory.Span.Types

/-!
# Spans of types: non-flatness and rigidity

The Boolean span in `SpanDbl (Type u)` has four globular endomorphisms, so its
hom-category is not thin. Product spans, in contrast, have only the identity
endomorphism. These examples distinguish non-flatness from rigidity of a particular span.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2)),
  Examples 2.4, 4.15.
-/

public section

universe u

namespace TauCeti

open CategoryTheory CategoryTheory.Span
open PseudoDoubleCategoryStruct

/-! ### Non-flatness and rigidity examples in `SpanDbl (Type u)` -/

namespace SpanDbl.Types

-- The concrete apex must reduce to apply its maps to lifted Booleans.
/-- The Boolean span `PUnit ← ULift Bool → PUnit` as a loose arrow in `SpanDbl (Type u)`. -/
@[expose]
def boolSpan :
    Loose (⟨PUnit.{u + 1}⟩ : SpanDbl (Type u)) ⟨PUnit.{u + 1}⟩ :=
  TauCeti.Span.boolSpan.{u}

/-- Globular endomorphisms of `boolSpan` in `SpanDbl (Type u)` are in bijection with
`Bool → Bool`. -/
def boolSpanEndEquiv : Globular boolSpan.{u} boolSpan.{u} ≃ (Bool → Bool) :=
  (FramedHom.globularEquiv _ _).trans TauCeti.Span.boolSpanEndEquiv.{u}

@[simp]
theorem boolSpanEndEquiv_apply (α : Globular boolSpan.{u} boolSpan.{u}) (b : Bool) :
    boolSpanEndEquiv.{u} α b = (FramedHom.hom α ⟨b⟩).down := (rfl)

@[simp]
theorem boolSpanEndEquiv_symm_apply_hom (g : Bool → Bool) :
    FramedHom.hom (boolSpanEndEquiv.{u}.symm g) = ↾fun x => ⟨g x.down⟩ := (rfl)

/-- `Globular boolSpan boolSpan` is not a subsingleton, witnessing non-flatness of
`SpanDbl (Type u)`. -/
theorem not_subsingleton_boolSpan_end : ¬ Subsingleton (Globular boolSpan.{u} boolSpan.{u}) := by
  intro _
  have h : (boolSpanEndEquiv.{u}.symm fun _ => true) =
      (boolSpanEndEquiv.{u}.symm fun _ => false) := Subsingleton.elim _ _
  exact Bool.noConfusion (congrFun (congrArg boolSpanEndEquiv.{u} h) true)

/-- The globular hom-category `LooseHom ⟨PUnit⟩ ⟨PUnit⟩` in `SpanDbl (Type u)` is not thin. -/
theorem not_isThin_looseHom_type :
    ¬ Quiver.IsThin (LooseHom (⟨PUnit.{u + 1}⟩ : SpanDbl (Type u)) ⟨PUnit.{u + 1}⟩) :=
  fun _ => not_subsingleton_boolSpan_end.{u} inferInstance

/-- The product span `X ← X × Y → Y` as a loose arrow in `SpanDbl (Type u)`. -/
def prodSpan (X Y : Type u) : Loose (⟨X⟩ : SpanDbl (Type u)) ⟨Y⟩ := TauCeti.Span.prodSpan X Y

/-- The product span `X ← X × Y → Y` has a unique globular endomorphism (the identity). -/
@[instance_reducible]
noncomputable def uniqueEndProdSpan (X Y : Type u) :
    Unique (Globular (prodSpan X Y) (prodSpan X Y)) :=
  @Equiv.unique _ _ (TauCeti.Span.uniqueEndProdSpan X Y) (FramedHom.globularEquiv _ _)

theorem eq_cellId_of_endProdSpan {X Y : Type u} (α : Globular (prodSpan X Y) (prodSpan X Y)) :
    α = cellId (prodSpan X Y) :=
  letI := uniqueEndProdSpan X Y; Subsingleton.elim _ _

end SpanDbl.Types

end TauCeti
