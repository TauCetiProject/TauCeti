/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Lyndon.Basic
public import TauCeti.Data.Fin.Tuple.Sort
public import TauCeti.GroupTheory.Perm.ComputedCycleType
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit

/-!
# Lyndon words from stable sorting

Starting just after the least rank of a cycle of the sorting permutation selects
a Lyndon rotation. This gives a canonical word for each cycle in the construction
of the Gessel–Reutenauer bijection.

## References

* I. M. Gessel and C. Reutenauer, *Counting permutations with given cycle structure and
  descent set*, J. Combin. Theory Ser. A 64 (1993), 189–215.
* J. Fulman, *The combinatorics of biased riffle shuffles*, §3, arXiv:math/9712240v1.
-/

open Equiv Function

namespace Tuple

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Reading a cycle of the stable sort just after its least index gives a Lyndon word. -/
public theorem isLyndon_sortReading_of_isCycleMin (i : Fin n → α) {x : Fin n}
    (hx : (sort i).IsCycleMin x) :
    (sortReading i (minimalPeriod (sort i) x) x).IsLyndon := by
  let d := minimalPeriod (sort i) x
  have hd : 0 < d := minimalPeriod_pos_of_mem_periodicPts ((sort i).injective.mem_periodicPts x)
  refine List.isLyndon_iff.mpr ⟨?_, ?_⟩
  · rw [← List.length_pos_iff, length_sortReading]
    exact hd
  intro k hk hkd
  rw [length_sortReading] at hkd
  have hlt : x < (sort i ^ k) x :=
    (hx _ (Perm.SameCycle.refl _ _).pow_right).lt_of_ne
      (Perm.pow_apply_ne_self_of_pos_of_lt_minimalPeriod hk.ne' hkd).symm
  rw [drop_sortReading]
  refine (sortReading_lt_or_prefix i (d - k) d hlt).resolve_right fun ⟨_, h⟩ ↦ ?_
  -- A tie would take the first rank strictly below the minimum when the second returns.
  have hreturn : (sort i ^ (d - k)) ((sort i ^ k) x) = x := by
    rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkd.le, Perm.coe_pow]
    exact iterate_minimalPeriod
  rw [hreturn] at h
  exact (hx _ (Perm.SameCycle.refl _ _).pow_right).not_gt h

end Tuple
