/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu, The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.QuotientAdjunction
public import Mathlib.Data.ZMod.Basic

/-!
# The finite-group consumer for the quotient-induced comparison

This ordinary-import test specializes the function-algebra model to the nontrivial finite group
`C₂`.  It checks distinct delta functions, failure of translation invariance for evaluation at
the identity, the counit component, and the functions-of-translates mate.
-/

public section

open CategoryTheory.Center.QuotientAdjunction

namespace CategoryTheory.Center.QuotientAdjunctionConsumer

/-- The nonidentity element of `C₂`. -/
def c₂Generator : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd 1

theorem c₂Generator_ne_one : c₂Generator ≠ 1 := by
  intro h
  have h' := congrArg Multiplicative.toAdd h
  norm_num [c₂Generator] at h'

example : groupDelta (1 : Multiplicative (ZMod 2)) ≠ groupDelta c₂Generator :=
  groupDelta_one_ne c₂Generator c₂Generator_ne_one

example :
    evaluationAtOne (leftTranslate c₂Generator (groupDelta c₂Generator)) ≠
      evaluationAtOne (groupDelta c₂Generator) :=
  evaluationAtOne_not_translation_invariant c₂Generator c₂Generator_ne_one

example (f : Multiplicative (ZMod 2) → ℤ) : translatesMate f = f :=
  translatesMate_eq f

example (f : Multiplicative (ZMod 2) → ℤ) :
    translatesMate f 1 = evaluationAtOne f :=
  translatesMate_one f

end CategoryTheory.Center.QuotientAdjunctionConsumer
