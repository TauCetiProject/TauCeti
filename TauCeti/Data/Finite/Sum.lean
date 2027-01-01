/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Sum

/-!
# Finiteness of disjoint unions

Mathlib's `Finite.sum_left` and `Finite.sum_right` say that the parts of a finite disjoint union are
finite. Together with the instance for `α ⊕ β` they give `TauCeti.finite_sum_iff`: a disjoint union
is finite exactly when both parts are.
-/

public section

namespace TauCeti

/-- A disjoint union is finite exactly when both parts are finite. -/
@[simp]
theorem finite_sum_iff {α β : Type*} : Finite (α ⊕ β) ↔ Finite α ∧ Finite β :=
  ⟨fun _ ↦ ⟨.sum_left β, .sum_right α⟩, fun ⟨_, _⟩ ↦ inferInstance⟩

end TauCeti
