/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import TauCeti.Dynamics.Expansive
import TauCeti.Dynamics.TopologicalEntropy.Separated
import TauCeti.GroupTheory.GroupAction.Period

/-!
# Periodic points of expansive maps

An expansive permutation of a compact metric space, for instance an expansive homeomorphism, and a
positively expansive map of a compact metric space have finitely many points of each period
`n ≥ 1`; continuity is not needed. Two points of period `n` which stay close at the times
`0, …, n - 1` stay close at all times, so they are equal. The points of period `n` therefore have
pairwise far apart orbit segments `(x, T x, …, T^[n - 1] x)`, and there are only finitely many of
them (`Dynamics.finite_of_isSeparated_dynEntourage`).

Expansivity cannot be dropped: every point is fixed by the identity.

## Main results

* `TauCeti.IsExpansive.finite_ptsOfPeriod`: the points of period `n` of an expansive permutation,
  such as an expansive homeomorphism, are finite in number.
* `TauCeti.IsPositivelyExpansive.finite_ptsOfPeriod`: the same for a positively expansive map.
-/

public section

open Dynamics Function Metric Set

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {δ : ℝ} {n : ℕ}

/-- **A positively expansive map of a compact metric space has finitely many points of each period
`n ≥ 1`.** -/
theorem IsPositivelyExpansive.finite_ptsOfPeriod {T : X → X} (h : IsPositivelyExpansive T δ)
    (hδ : 0 < δ) (hn : 0 < n) : (ptsOfPeriod T n).Finite := by
  refine finite_of_isSeparated_dynEntourage (T := T) (n := n) isCompact_univ (mapsTo_univ _ _)
    (uniformity_basis_dist_le.mem_of_mem hδ) (subset_univ _) ?_
  -- Separation means that distinct points are not related.
  rw [SetRel.IsSeparated]
  refine fun x hx y hy hne hxy ↦ hne ?_
  refine h.eq_of_forall_dist_le fun m ↦ ?_
  rw [← (mem_ptsOfPeriod.1 hx).iterate_mod_apply m, ← (mem_ptsOfPeriod.1 hy).iterate_mod_apply m]
  exact mem_dynEntourage.1 hxy _ (Nat.mod_lt m hn)

/-- **An expansive permutation of a compact metric space, for instance an expansive homeomorphism,
has finitely many points of each period `n ≥ 1`.** -/
theorem IsExpansive.finite_ptsOfPeriod {T : Equiv.Perm X} (h : IsExpansive T δ) (hδ : 0 < δ)
    (hn : 0 < n) : (ptsOfPeriod T n).Finite := by
  refine finite_of_isSeparated_dynEntourage (T := T) (n := n) isCompact_univ (mapsTo_univ _ _)
    (uniformity_basis_dist_le.mem_of_mem hδ) (subset_univ _) ?_
  -- Separation means that distinct points are not related.
  rw [SetRel.IsSeparated]
  refine fun x hx y hy hne hxy ↦ hne ?_
  refine h.eq_of_forall_dist_le fun m ↦ ?_
  have hm : 0 ≤ m % n := Int.emod_nonneg m (by lia)
  have hper {z : X} (hz : z ∈ ptsOfPeriod T n) : (T ^ (m % n)) z = (T ^ m) z := by
    have hz' : IsPeriodicPt (T • ·) n z := by
      simpa only [Equiv.Perm.smul_def] using mem_ptsOfPeriod.1 hz
    simpa only [Equiv.Perm.smul_def] using hz'.zpow_emod_smul m
  rw [← hper hx, ← hper hy, ← Int.toNat_of_nonneg hm, zpow_natCast, Equiv.Perm.coe_pow]
  exact mem_dynEntourage.1 hxy _ (by have := Int.emod_lt_of_pos m (by lia : (0 : ℤ) < n); lia)

end TauCeti
