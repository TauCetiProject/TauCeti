/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Induction along a finite cycle

A property that holds at one point of a finite cycle and is preserved by the permutation holds
throughout the cycle. `Equiv.Perm.IsCycleOn.induction` packages this principle for propagating
properties, such as reachability or adjacency, around a cycle.
-/

public section

namespace Equiv.Perm.IsCycleOn

variable {α : Type*} {σ : Equiv.Perm α} {s : Set α} {p : α → Prop} {a b : α}

/-- A property true at one point of a finite cycle and preserved by each step of the permutation
is true at every point of the cycle. -/
theorem induction (hc : σ.IsCycleOn s) (hs : s.Finite) (ha : a ∈ s) (hbase : p a)
    (hstep : ∀ x ∈ s, p x → p (σ x)) (hb : b ∈ s) : p b := by
  obtain ⟨n, rfl⟩ := hc.exists_pow_eq' hs ha hb
  suffices ∀ n : ℕ, p ((σ ^ n) a) from this n
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih =>
    have hmem : (σ ^ n) a ∈ s := by simpa [Equiv.Perm.coe_pow] using hc.1.1.iterate n ha
    simpa [pow_succ', Equiv.Perm.mul_apply] using
      hstep ((σ ^ n) a) hmem ih

end Equiv.Perm.IsCycleOn
