/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Lattice.Nat
public import TauCeti.SetTheory.Cardinal.OmegaJonsson
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Regression examples: `ω`-Jónsson functions

These examples use `ω`-Jónsson functions through the public API:

* the natural numbers have an `ω`-Jónsson function, and a nonempty finite type has none;
* the function `s ↦ sInf s` on the infinite subsets of `ℕ` is not `ω`-Jónsson, although it takes
  every value: on subsets of the set of even numbers it never takes an odd value.
-/

public section

open Cardinal Set

namespace TauCeti.Examples.OmegaJonsson

example : ∃ F : {s : Set ℕ // s.Countable ∧ s.Infinite} → ℕ, IsOmegaJonsson F :=
  exists_isOmegaJonsson ℕ

example : ¬ ∃ F : {s : Set (Fin 3) // s.Countable ∧ s.Infinite} → Fin 3, IsOmegaJonsson F := by
  simpa [exists_isOmegaJonsson_iff] using Finite.of_fintype (Fin 3)

/-- Taking the least element is a surjection from the infinite subsets of `ℕ` onto `ℕ`. -/
theorem surjective_sInf :
    Function.Surjective fun s : {s : Set ℕ // s.Countable ∧ s.Infinite} ↦ sInf s.val :=
  fun n ↦ ⟨⟨Ici n, to_countable _, Ici_infinite n⟩, csInf_Ici⟩

/-- Taking the least element is not an `ω`-Jónsson function for `ℕ`. -/
theorem not_isOmegaJonsson_sInf :
    ¬ IsOmegaJonsson fun s : {s : Set ℕ // s.Countable ∧ s.Infinite} ↦ sInf s.val := by
  intro h
  have hinf : {n : ℕ | Even n}.Infinite :=
    infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2 * n)
      (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left Nat.two_pos h) fun n ↦ even_two_mul n
  have : Infinite {n : ℕ | Even n} := hinf.to_subtype
  obtain ⟨s, hs, h1⟩ := isOmegaJonsson_iff.1 h {n | Even n} (by simp) 1
  have := hs (Nat.sInf_mem s.property.2.nonempty)
  simp_all

end TauCeti.Examples.OmegaJonsson
