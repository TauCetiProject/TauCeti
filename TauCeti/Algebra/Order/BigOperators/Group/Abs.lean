/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Ring.Int.Units

/-!
# Sums of absolute values as suprema of signed sums

In a lattice-ordered commutative group, `|a₁| + ⋯ + |aₙ|` is the least upper bound of the signed
sums `± a₁ ± ⋯ ± aₙ` (`Finset.sum_abs_le_iff_forall_sum_units_smul_le`). The order need not be
linear, so in general no single choice of signs attains the sum of the absolute values.
-/

public section

/-- In a lattice-ordered commutative group, a sum of absolute values lies below `u` exactly when
all signed sums do. -/
theorem Finset.sum_abs_le_iff_forall_sum_units_smul_le {ι E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {s : Finset ι} {a : ι → E} {u : E} :
    ∑ i ∈ s, |a i| ≤ u ↔ ∀ ε : ι → ℤˣ, ∑ i ∈ s, ε i • a i ≤ u := by
  classical
  refine ⟨fun h ε ↦ (sum_le_sum fun i _ ↦ ?_).trans h, fun h ↦ ?_⟩
  · rcases Int.units_eq_one_or (ε i) with hi | hi
    · simpa [hi] using le_abs_self (a i)
    · simpa [hi] using neg_le_abs (a i)
  induction s using Finset.induction_on generalizing u with
  | empty => simpa using h
  | insert j s hj ih =>
    -- Fix the sign at `j` and move that term to the right-hand side.
    have key (c : ℤˣ) : ∑ i ∈ s, |a i| ≤ u - c • a j := ih fun ε ↦ by
      have hε := h (Function.update ε j c)
      rw [sum_insert hj, Function.update_self] at hε
      rw [le_sub_iff_add_le']
      refine (add_le_add_right (sum_le_sum fun i hi ↦ ?_) _).trans hε
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
    rw [sum_insert hj, ← le_sub_iff_add_le]
    refine abs_le'.2 ⟨?_, ?_⟩
    · simpa using le_sub_comm.1 (key 1)
    · exact le_sub_comm.1 (by simpa using key (-1))
