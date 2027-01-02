/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Triples with prescribed ends

A triple `f : Fin 3 → α` has ends `f 0 = a` and `f 2 = b` exactly when it is the update at `1` of a
fixed triple `![a, x, b]` (`Matrix.eq_update_vec3_one_iff`). In this form a sum over the triples
with prescribed ends is a sum over their middle entry, by `Fintype.sum_ite_eq_update`.
-/

public section

namespace Matrix

/-- A triple has ends `a` and `b` exactly when it is the update of `![a, x, b]` at `1` by its middle
entry. -/
theorem eq_update_vec3_one_iff {α : Type*} {f : Fin 3 → α} {a b : α} (x : α) :
    f = Function.update ![a, x, b] 1 (f 1) ↔ f 0 = a ∧ f 2 = b := by
  rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp

end Matrix
