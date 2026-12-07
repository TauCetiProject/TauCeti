/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Span.Basic

/-!
# Spans in the category of types

Concrete non-flatness and rigidity examples for the span double category of types. The span
`PUnit ← ULift Bool → PUnit` has endomorphisms in bijection with `Bool → Bool`, while every product
span `X ← X × Y → Y` has only the identity endomorphism.

## Main declarations

* `TauCeti.Span.boolSpanEndEquiv`: endomorphisms of the Boolean span are Boolean functions.
* `TauCeti.Span.not_isThin_span_type`: the span hom-category from `PUnit` to itself is not thin.
* `TauCeti.Span.uniqueEndProdSpan`: product spans have a unique endomorphism.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories 20 (2008), no. 18, 650–738, [arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2),
  Example 2.4 (Example 2.3 in the published version).
-/

public section

namespace TauCeti.Span

open CategoryTheory

section Examples

/-- The span `PUnit ← ULift Bool → PUnit` in `Type u`. -/
@[expose, implicit_reducible, simps]
def boolSpan : Span (⊤ : MorphismProperty (Type u)) ⊤ PUnit.{u + 1} PUnit.{u + 1} where
  apex := ULift.{u} Bool
  l := ↾fun _ ↦ PUnit.unit
  r := ↾fun _ ↦ PUnit.unit
  wl := trivial
  wr := trivial

/-- Globular endomorphisms of `boolSpan` in `Type u` are in bijection with `Bool → Bool`. -/
@[expose, simps! apply symm_apply_hom]
def boolSpanEndEquiv : (boolSpan.{u} ⟶ boolSpan.{u}) ≃ (Bool → Bool) where
  toFun φ b := (φ.hom ⟨b⟩).down
  invFun f := { hom := ↾fun x ↦ ⟨f x.down⟩ }
  left_inv φ := by ext ⟨b⟩; rfl
  right_inv f := rfl

lemma not_subsingleton_boolSpan_end : ¬ Subsingleton (boolSpan.{u} ⟶ boolSpan.{u}) := by
  intro h
  have h1 : (boolSpanEndEquiv.{u}.symm (fun _ ↦ true)) =
      (boolSpanEndEquiv.{u}.symm (fun _ ↦ false)) := Subsingleton.elim _ _
  have h2 := congrFun (congrArg boolSpanEndEquiv.{u} h1) true
  exact Bool.noConfusion h2

/-- The category of spans from `PUnit` to `PUnit` in `Type u` is not thin. -/
theorem not_isThin_span_type :
    ¬ Quiver.IsThin (Span (⊤ : MorphismProperty (Type u)) ⊤ PUnit.{u + 1} PUnit.{u + 1}) :=
  fun _ ↦ not_subsingleton_boolSpan_end.{u} inferInstance

/-- The product span `X ← X × Y → Y` in `Type u`. -/
@[expose, implicit_reducible, simps]
def prodSpan (X Y : Type u) : Span (⊤ : MorphismProperty (Type u)) ⊤ X Y where
  apex := X × Y
  l := ↾_root_.Prod.fst
  r := ↾_root_.Prod.snd
  wl := trivial
  wr := trivial

/-- Any span `X ← S → Y` in `Type u` has at most one morphism to `prodSpan X Y`. -/
instance _root_.CategoryTheory.Span.subsingleton_hom_prodSpan {X Y : Type u}
    (S : Span (⊤ : MorphismProperty (Type u)) ⊤ X Y) :
    Subsingleton (S ⟶ TauCeti.Span.prodSpan X Y) := by
  refine ⟨fun φ ψ ↦ ?_⟩
  apply CategoryTheory.Span.hom_ext
  apply Limits.BinaryFan.IsLimit.hom_ext (Limits.Types.binaryProductLimit X Y)
  · exact φ.hom_l.trans ψ.hom_l.symm
  · exact φ.hom_r.trans ψ.hom_r.symm

/-- The canonical map from a span of types to the product span pairs its two legs. -/
@[expose, simps]
def _root_.CategoryTheory.Span.toProdSpan {X Y : Type u}
    (S : Span (⊤ : MorphismProperty (Type u)) ⊤ X Y) : S ⟶ prodSpan X Y where
  hom := ↾fun s ↦ (S.l s, S.r s)

/-- The product span is terminal in the category of spans with fixed endpoints. -/
def isTerminalProdSpan (X Y : Type u) : Limits.IsTerminal (prodSpan X Y) :=
  Limits.IsTerminal.ofUniqueHom (fun S ↦ S.toProdSpan) (fun _ _ ↦ Subsingleton.elim _ _)

/-- The product span `X ← X × Y → Y` has a unique globular endomorphism (the identity). -/
@[instance_reducible]
noncomputable def uniqueEndProdSpan (X Y : Type u) :
    Unique (prodSpan X Y ⟶ prodSpan X Y) :=
  ⟨⟨𝟙 (prodSpan X Y)⟩, fun φ ↦ Subsingleton.elim φ _⟩

end Examples

end TauCeti.Span
