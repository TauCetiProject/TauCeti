/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Logic.Propositional.TwoSat

/-!
# Regression examples: the implication relation and the 2-SAT criterion

These examples exercise the implication relation and the criterion of Aspvall, Plass and Tarjan
from a downstream module, through public statements only.

* the unit clause `{x}` gives the pair `(¬x, x)`;
* `{{x}, {¬x}}` is unsatisfiable, by the criterion;
* `{∅}` gives no pairs;
* `{{x, y}, {¬x, y}, {¬y}}` is unsatisfiable, by the chains `¬y → x → y` and `y → ¬y`;
* the tautological clause `{x, ¬x}` gives the loops `(x, x)` and `(¬x, ¬x)`;
* a set of clauses with three literals each gives no pairs.
-/

open Std.Sat (Literal)
open TauCeti.Propositional

variable {V : Type*} [DecidableEq V]

-- The unit convention: `{x}` gives the pair `(¬x, x)`.
example (x : Literal V) : Implies {{x}} x.negate x := by
  simp [implies_negate_left_iff]

-- `{{x}, {¬x}}` is unsatisfiable: `x` and `¬x` are joined by implications in both directions.
example (x : Literal V) : ¬Satisfiable ({{x}, {x.negate}} : Set (Clause V)) := by
  rw [satisfiable_iff_not_reflTransGen_implies _ (by simp)]
  rintro ⟨-, hl⟩
  refine hl x ⟨.single ?_, .single ?_⟩
  · simp [implies_iff]
  · simp [implies_negate_left_iff]

-- `{∅}` gives no pairs.
example (a b : Literal V) : ¬Implies {∅} a b := by
  simp [implies_iff]

-- The chains `¬y → x → y` and `y → ¬y` of `{{x, y}, {¬x, y}, {¬y}}` show that it is unsatisfiable.
example (x y : Literal V) :
    ¬Satisfiable ({{x, y}, {x.negate, y}, {y.negate}} : Set (Clause V)) := by
  rw [satisfiable_iff_not_reflTransGen_implies _ (by simp [Finset.card_le_two])]
  rintro ⟨-, hl⟩
  refine hl y ⟨.single ?_, .head (b := x) ?_ (.single ?_)⟩
  · simp [implies_iff]
  · exact implies_negate_left_iff.2 (by rw [Finset.pair_comm]; simp)
  · simp [implies_iff]

-- A tautological clause `{x, ¬x}` gives the two loops `(x, x)` and `(¬x, ¬x)`.
example (x : Literal V) :
    Implies {{x, x.negate}} x x ∧ Implies {{x, x.negate}} x.negate x.negate :=
  ⟨implies_iff.2 (by rw [Finset.pair_comm]; simp), implies_negate_left_iff.2 (by simp)⟩

-- A set of clauses with three literals each gives no pairs.
example (S : Set (Clause V)) (hS : ∀ C ∈ S, C.card = 3) (a b : Literal V) : ¬Implies S a b :=
  fun h ↦ by
    have h₃ := hS _ (implies_iff.1 h)
    have h₂ : ({a.negate, b} : Clause V).card ≤ 2 := Finset.card_le_two
    omega
