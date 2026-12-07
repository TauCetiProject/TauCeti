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

/-- `Globular boolSpan boolSpan` is not a subsingleton, witnessing non-flatness of
`SpanDbl (Type u)`. -/
theorem not_subsingleton_boolSpan_end :
    ¬ Subsingleton (Globular (D := SpanDbl (Type u))
      TauCeti.Span.boolSpan.{u} TauCeti.Span.boolSpan.{u}) :=
  fun h ↦ TauCeti.Span.not_subsingleton_boolSpan_end
    ((FramedHom.globularEquiv _ _).subsingleton_congr.mp h)

/-- The globular hom-category `LooseHom ⟨PUnit⟩ ⟨PUnit⟩` in `SpanDbl (Type u)` is not thin. -/
theorem not_isThin_looseHom_type :
    ¬ Quiver.IsThin (LooseHom (⟨PUnit.{u + 1}⟩ : SpanDbl (Type u)) ⟨PUnit.{u + 1}⟩) :=
  fun _ => not_subsingleton_boolSpan_end.{u} inferInstance

/-- Every globular endomorphism of the product span `X ← X × Y → Y` in `SpanDbl (Type u)`
is its identity cell. -/
theorem eq_cellId_of_endProdSpan {X Y : Type u}
    (α : Globular (D := SpanDbl (Type u)) (TauCeti.Span.prodSpan X Y)
      (TauCeti.Span.prodSpan X Y)) :
    α = cellId (D := SpanDbl (Type u)) (TauCeti.Span.prodSpan X Y) :=
  (FramedHom.globularEquiv _ _).injective ((TauCeti.Span.isTerminalProdSpan X Y).hom_ext _ _)

end SpanDbl.Types

end TauCeti
