/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Insert
public import Mathlib.Logic.Small.Basic

/-!
# Smallness of finite subsets

The singleton embedding and coercion to sets show that `Finset I` is small in
exactly the same universes as `I`.

## References

* Mathlib, `Finset.singleton_injective`, `Finset.coe_injective` and `small_of_injective`.
-/

public section

universe w u

namespace TauCeti

/-- Finite subsets are small in the same universes as their elements. -/
@[simp] theorem small_finset_iff (I : Type u) : Small.{w} (Finset I) ↔ Small.{w} I :=
  ⟨fun _ => small_of_injective Finset.singleton_injective,
    fun _ => small_of_injective Finset.coe_injective⟩

end TauCeti
