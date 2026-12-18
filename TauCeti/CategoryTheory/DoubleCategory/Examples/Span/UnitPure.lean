/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Tabulator.UnitPure

/-!
# The double category of spans is unit-pure

A cell of `TauCeti.SpanDbl C` from the identity span on `a` to the identity span on `b` with frames
`f` and `g` is a morphism `a ⟶ b` of apexes whose composites with the identity legs are `f` and `g`.
It is therefore equal to both `f` and `g`, so the frames agree and the cell is the unit cell of `f`.
Hence `SpanDbl C` is unit-pure (`TauCeti.SpanDbl.instIsUnitPure`).

## References

* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*, PhD thesis,
  Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)),
  Example 4.3.9.
-/

public section

universe v u

namespace TauCeti.SpanDbl

open CategoryTheory Limits PseudoDoubleCategoryStruct

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-- The double category of spans in a category with pullbacks is unit-pure. -/
instance instIsUnitPure : IsUnitPure (SpanDbl C) where
  eq_of_cell {a b f g} α := by
    -- View `α` as a framed morphism between identity spans, whose legs simplify to identities.
    let β : Span.FramedHom (Span.id a.of) (Span.id b.of) f.hom g.hom := α
    have hl := β.hom_l
    have hr := β.hom_r
    simp only [Span.id_apex, Span.id_l, Span.id_r, Category.comp_id, Category.id_comp] at hl hr
    exact InducedCategory.hom_ext (hl.symm.trans hr)
  eq_unitCell {a b f} α := by
    let β : Span.FramedHom (Span.id a.of) (Span.id b.of) f.hom f.hom := α
    ext
    simpa using β.hom_l

end TauCeti.SpanDbl
