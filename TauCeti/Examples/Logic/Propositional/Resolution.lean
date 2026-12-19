/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Logic.Propositional.Resolution.Basic

/-!
# Regression examples: resolvents and resolution derivations

These examples exercise resolution from a downstream module, through public statements only.
The variables are the natural numbers `x = 0`, `y = 1` and `z = 2`.

* `resolve {x, y} {¬x, z} x = {y, z}` and `resolve {x} {¬x} x = ∅`;
* clauses are sets, so no factoring rule is needed: `resolve {x, y} {¬x, y} x = {y}`;
* a resolvent on `x` may still contain `x` when a premise is tautological:
  `resolve {x, ¬x} {¬x, y} x = {¬x, y}`;
* from the four clauses on `x` and `y`, the list `[∅, {¬y}, {y}]` followed by the four clauses is
  a derivation of length `7`;
* the unit clauses `{x}` and `{¬x}` derive the empty clause and so are unsatisfiable.
-/

open Std.Internal.Sat (Literal)
open TauCeti.Propositional

/-! ### Resolvents -/

example : resolve ({(0, true), (1, true)} : Clause ℕ) {(0, false), (2, true)} (0, true) =
    {(1, true), (2, true)} := by
  rw [resolve_def]
  decide

example : resolve ({(0, true)} : Clause ℕ) {(0, false)} (0, true) = ∅ := by
  rw [resolve_def]
  decide

-- No factoring: the two copies of `y` merge.
example : resolve ({(0, true), (1, true)} : Clause ℕ) {(0, false), (1, true)} (0, true) =
    {(1, true)} := by
  rw [resolve_def]
  decide

-- A tautological premise leaves the resolved variable in the resolvent.
example : resolve ({(0, true), (0, false)} : Clause ℕ) {(0, false), (1, true)} (0, true) =
    {(0, false), (1, true)} := by
  rw [resolve_def]
  decide

/-! ### A refutation of the four clauses on two variables -/

-- From the four clauses on `x` and `y`, the list `[∅, {¬y}, {y}]` followed by the four clauses is
-- a derivation, of length `7`.
example : IsDerivation
    {{(0, true), (1, true)}, {(0, false), (1, true)}, {(0, true), (1, false)},
      {(0, false), (1, false)}}
    [∅, {(1, false)}, {(1, true)}, {(0, true), (1, true)}, {(0, false), (1, true)},
      {(0, true), (1, false)}, {(0, false), (1, false)}] := by
  have h₀ : IsDerivation
      {{(0, true), (1, true)}, {(0, false), (1, true)}, {(0, true), (1, false)},
        {(0, false), (1, false)}}
      [{(0, true), (1, true)}, {(0, false), (1, true)}, {(0, true), (1, false)},
        {(0, false), (1, false)}] :=
    .cons_of_mem (by simp) <| .cons_of_mem (by simp) <| .cons_of_mem (by simp) <|
      .cons_of_mem (by simp) .nil
  -- `{y}` resolves `{x, y}` and `{¬x, y}` on `x`.
  have h₁ := h₀.cons_resolve (A := {(0, true), (1, true)}) (B := {(0, false), (1, true)})
    (l := (0, true)) (by simp) (by simp) (by decide) (by decide)
  rw [show resolve ({(0, true), (1, true)} : Clause ℕ) {(0, false), (1, true)} (0, true) =
    {(1, true)} by rw [resolve_def]; decide] at h₁
  -- `{¬y}` resolves `{x, ¬y}` and `{¬x, ¬y}` on `x`.
  have h₂ := h₁.cons_resolve (A := {(0, true), (1, false)}) (B := {(0, false), (1, false)})
    (l := (0, true)) (by simp) (by simp) (by decide) (by decide)
  rw [show resolve ({(0, true), (1, false)} : Clause ℕ) {(0, false), (1, false)} (0, true) =
    {(1, false)} by rw [resolve_def]; decide] at h₂
  -- `∅` resolves `{y}` and `{¬y}` on `y`.
  have h₃ := h₂.cons_resolve (A := {(1, true)}) (B := {(1, false)}) (l := (1, true))
    (by simp) (by simp) (by decide) (by decide)
  rwa [show resolve ({(1, true)} : Clause ℕ) {(1, false)} (1, true) = ∅ by
    rw [resolve_def]; decide] at h₃

/-! ### Soundness on a small refutation -/

-- The unit clauses `{x}` and `{¬x}` derive `∅`, so they are unsatisfiable.
example : ¬Satisfiable ({{(0, true)}, {(0, false)}} : Set (Clause ℕ)) := by
  refine not_satisfiable_of_derivable_empty ?_
  have h := (Derivable.of_mem (S := ({{(0, true)}, {(0, false)}} : Set (Clause ℕ)))
    (C := {(0, true)}) (by simp)).resolve (D := {(0, false)}) (l := (0, true))
    (.of_mem (by simp)) (by decide) (by decide)
  rwa [show resolve ({(0, true)} : Clause ℕ) {(0, false)} (0, true) = ∅ by
    rw [resolve_def]; decide] at h
