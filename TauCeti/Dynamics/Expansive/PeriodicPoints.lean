/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Expansive
public import Mathlib.Dynamics.PeriodicPts.Defs
import TauCeti.Topology.Homeomorph.Semiconj

/-!
# Periodic points of expansive maps

An expansive homeomorphism of a compact metric space, and a positively expansive continuous map of
a compact metric space, have finitely many points of each period `n ≥ 1`. Two points of period `n`
which stay close at the times `0, …, n - 1` stay close at all times, so the points of period `n`
are isolated in the compact set they form.

Expansivity cannot be dropped: every point is fixed by the identity.

## Main results

* `TauCeti.IsExpansive.finite_ptsOfPeriod`: the points of period `n` of an expansive homeomorphism
  are finite in number.
* `TauCeti.IsPositivelyExpansive.finite_ptsOfPeriod`: the same for a positively expansive map.
-/

public section

open Function Set

namespace TauCeti

variable {X : Type*} [MetricSpace X] [CompactSpace X] {δ : ℝ} {n : ℕ}

/-- If two points of period `n` which stay within `δ` of each other at the times `0, …, n - 1`
are equal, then there are finitely many points of period `n`. -/
private theorem finite_ptsOfPeriod_of_forall_lt {T : X → X} (hT : Continuous T) (hδ : 0 < δ)
    (h : ∀ x ∈ ptsOfPeriod T n, ∀ y ∈ ptsOfPeriod T n,
      (∀ k < n, dist (T^[k] x) (T^[k] y) ≤ δ) → x = y) :
    (ptsOfPeriod T n).Finite := by
  have hclosed : IsClosed (ptsOfPeriod T n) := isClosed_eq (hT.iterate n) continuous_id
  refine hclosed.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx ↦ ?_)
  refine ⟨⋂ k ∈ Finset.range n, {y | dist (T^[k] x) (T^[k] y) < δ},
    isOpen_biInter_finset fun k _ ↦
      isOpen_lt (continuous_const.dist (hT.iterate k)) continuous_const, ?_⟩
  refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 ⟨?_, hx⟩)
  · refine (h x hx y hy.2 fun k hk ↦ ?_).symm
    exact (mem_iInter₂.1 hy.1 k (Finset.mem_range.2 hk)).le
  · exact mem_iInter₂.2 fun k _ ↦ by simpa using hδ

/-- **A positively expansive map has finitely many points of each period.** -/
theorem IsPositivelyExpansive.finite_ptsOfPeriod {T : X → X} (h : IsPositivelyExpansive T δ)
    (hT : Continuous T) (hδ : 0 < δ) (hn : 0 < n) : (ptsOfPeriod T n).Finite := by
  refine finite_ptsOfPeriod_of_forall_lt hT hδ fun x hx y hy hxy ↦ h.eq_of_forall_dist_le fun m ↦ ?_
  have hx' : IsPeriodicPt T n x := hx
  have hy' : IsPeriodicPt T n y := hy
  rw [← hx'.iterate_mod_apply m, ← hy'.iterate_mod_apply m]
  exact hxy _ (Nat.mod_lt m hn)

/-- **An expansive homeomorphism has finitely many points of each period.** -/
theorem IsExpansive.finite_ptsOfPeriod {f : X ≃ₜ X} (h : IsExpansive f.toEquiv δ)
    (hδ : 0 < δ) (hn : 0 < n) : (ptsOfPeriod f n).Finite := by
  refine finite_ptsOfPeriod_of_forall_lt f.continuous hδ fun x hx y hy hxy ↦
    h.eq_of_forall_dist_le fun m ↦ ?_
  have key (z : X) (hz : z ∈ ptsOfPeriod f n) :
      (f.toEquiv ^ m) z = f^[(m % n).toNat] z := by
    have hz' : (f.toEquiv ^ n) z = z := by
      rw [Equiv.Perm.coe_pow]
      exact hz
    have hzpow (l : ℤ) : (f.toEquiv ^ ((n : ℤ) * l)) z = z := by
      rw [zpow_mul, zpow_natCast]
      exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hz' l
    conv_lhs => rw [← Int.emod_add_mul_ediv m n, zpow_add, Equiv.Perm.mul_apply, hzpow,
      ← Int.toNat_of_nonneg (Int.emod_nonneg m (by lia : (n : ℤ) ≠ 0)), zpow_natCast]
    rw [Equiv.Perm.coe_pow]
    rfl
  rw [key x hx, key y hy]
  exact hxy _ (by have := Int.emod_lt_of_pos m (by lia : (0 : ℤ) < n); lia)

end TauCeti
