/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.FunctorExtension
import TauCeti.CategoryTheory.Functor.Whiskering

/-!
# Contravariant functors on the Karoubi envelope

Restriction along `(toKaroubi C).op` gives an equivalence for contravariant functors into an
idempotent-complete category `E`. By `Functor.leftOpRightOpEquiv`, this is the covariant
universal property `Idempotents.karoubiUniversal` applied to `Eᵒᵖ`.
-/

public section

namespace CategoryTheory.Idempotents

open CategoryTheory.Functor Opposite

variable (C : Type*) [Category* C] (E : Type*) [Category* E] [IsIdempotentComplete E]

/-- Restriction from the Karoubi envelope is an equivalence on contravariant functors
to an idempotent-complete category. -/
instance isEquivalence_whiskeringLeft_toKaroubi_op :
    ((whiskeringLeft Cᵒᵖ (Karoubi C)ᵒᵖ E).obj (toKaroubi C).op).IsEquivalence :=
  (toKaroubi C).isEquivalence_whiskeringLeft_op (E := E)

end CategoryTheory.Idempotents
