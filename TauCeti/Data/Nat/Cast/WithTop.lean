/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Cast.WithTop

/-!
# Finite elements of `WithTop ℕ` as natural-number casts

The recursor `WithTop.recTopCoe` and the characterization `WithTop.ne_top_iff_exists` of the finite
elements are stated with the coercion `WithTop.some`. For `WithTop ℕ` the finite elements are
usually written with `Nat.cast` instead. This file gives the corresponding forms.

## Main results

* `WithTop.recTopCoe_natCast`: the value of the recursor at a natural number.
* `WithTop.exists_eq_natCast`: a finite element of `WithTop ℕ` is a natural number.
-/

public section

namespace WithTop

/-- The recursor of `WithTop ℕ` at a natural number, written with `Nat.cast`. -/
@[simp]
theorem recTopCoe_natCast {C : WithTop ℕ → Sort*} (top : C ⊤) (coe : ∀ m : ℕ, C m) (m : ℕ) :
    @recTopCoe ℕ C top coe m = coe m :=
  recTopCoe_coe top coe m

/-- A finite element of `WithTop ℕ` is a natural number, written with `Nat.cast`. -/
theorem exists_eq_natCast {t : WithTop ℕ} (h : t ≠ ⊤) : ∃ m : ℕ, t = m := by
  obtain ⟨m, rfl⟩ := ne_top_iff_exists.1 h
  exact ⟨m, (Nat.cast_withTop m).symm⟩

end WithTop
