/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The periodic orbit of a point under a permutation of a finite type

For a self-map `f` and a point `a`, Mathlib's `Function.periodicOrbit f a` is the cycle
`[a, f a, …, f^(k - 1) a]`, where `k` is the minimal period `Function.minimalPeriod f a` of `a`.
For a permutation `σ` of a finite type every point is periodic, and
`Equiv.Perm.mem_periodicOrbit_iff_sameCycle` identifies the points of this cycle with the points
`x` such that `σ.SameCycle a x`. This gives an enumeration without repetitions of the cycle of `a`
by the iterates of `a` below its minimal period (`Function.nodup_periodicOrbit`).
-/

public section

open Function

namespace Equiv.Perm

variable {α : Type*} [Finite α] {σ : Perm α} {a x : α}

/-- For a permutation `σ` of a finite type, the periodic orbit of `a` consists of the points on
the cycle of `a`. -/
theorem mem_periodicOrbit_iff_sameCycle : x ∈ periodicOrbit σ a ↔ σ.SameCycle a x := by
  rw [mem_periodicOrbit_iff (σ.injective.mem_periodicPts a)]
  exact ⟨fun ⟨n, hn⟩ => hn ▸ (SameCycle.refl σ a).pow_right, fun h => h.exists_nat_pow_eq⟩

end Equiv.Perm
