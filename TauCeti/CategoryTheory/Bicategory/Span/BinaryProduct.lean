/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Span.Basic

/-!
# Terminal spans from binary products

A binary fan determines a span with unrestricted legs. When the fan is limiting, this span
is terminal among spans with the same endpoints: the universal map pairs the two legs.
This gives, in particular, the rigidity of product spans in the category of types.
-/

public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] {X Y : C}

/-- A binary fan regarded as a span with unrestricted legs. -/
@[expose, implicit_reducible, simps]
def Limits.BinaryFan.toSpan (s : BinaryFan X Y) : Span ⊤ ⊤ X Y where
  apex := s.pt
  l := s.fst
  r := s.snd
  wl := trivial
  wr := trivial

/-- The canonical map to the span of a limiting binary fan pairs the source span's legs. -/
@[expose, simps]
def Span.toBinaryFan (S : Span ⊤ ⊤ X Y) {s : BinaryFan X Y} (hs : IsLimit s) :
    S ⟶ s.toSpan where
  hom := BinaryFan.IsLimit.lift hs S.l S.r

/-- A limiting binary fan gives a terminal span with the same endpoints. -/
def Limits.BinaryFan.IsLimit.isTerminalToSpan {s : BinaryFan X Y} (hs : IsLimit s) :
    IsTerminal s.toSpan := by
  refine IsTerminal.ofUniqueHom (fun S ↦ S.toBinaryFan hs) (fun S φ ↦ ?_)
  apply Span.hom_ext
  apply BinaryFan.IsLimit.hom_ext hs
  · simpa using φ.hom_l
  · simpa using φ.hom_r

end CategoryTheory
