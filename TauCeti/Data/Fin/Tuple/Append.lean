/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Equality of concatenated tuples

The concatenation `Fin.append u v` of two tuples determines both of them: two concatenations are
equal exactly when their left parts and their right parts are equal. In particular the
concatenation of two tuples with values in a type with zero is zero exactly when both tuples are
zero.

## Main results

* `Fin.append_inj`: `Fin.append u v = Fin.append u' v' ↔ u = u' ∧ v = v'`.
* `Fin.append_zero_zero`, `Fin.append_eq_zero_iff`: the concatenation of two tuples is zero
  exactly when both tuples are zero.
-/

public section

namespace Fin

variable {m n : ℕ}

/-- Two concatenated tuples are equal exactly when their left parts and their right parts are
equal. -/
theorem append_inj {α : Sort*} {u u' : Fin m → α} {v v' : Fin n → α} :
    append u v = append u' v' ↔ u = u' ∧ v = v' := by
  refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩, fun h ↦ by rw [h.1, h.2]⟩
  · simpa using congrFun h (castAdd n i)
  · simpa using congrFun h (natAdd m i)

/-- The concatenation of two zero tuples is zero. -/
@[simp]
theorem append_zero_zero {α : Type*} [Zero α] : append (0 : Fin m → α) (0 : Fin n → α) = 0 :=
  funext fun i ↦ addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

/-- The concatenation of two tuples is zero exactly when both tuples are zero. -/
@[simp]
theorem append_eq_zero_iff {α : Type*} [Zero α] {u : Fin m → α} {v : Fin n → α} :
    append u v = 0 ↔ u = 0 ∧ v = 0 := by
  rw [← append_zero_zero (m := m) (n := n), append_inj]

end Fin
