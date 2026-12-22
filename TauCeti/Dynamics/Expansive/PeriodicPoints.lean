/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Expansive
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Periodic points of expansive maps

An expansive permutation of a compact metric space, for instance an expansive homeomorphism, and a
positively expansive map of a compact metric space have finitely many points of each period
`n ≥ 1`; continuity is not needed. Two points of period `n` which stay close at the times
`0, …, n - 1` stay close at all times, so they are equal. The points of period `n` therefore have
pairwise far apart orbit segments `(x, T x, …, T^[n - 1] x)` in the compact space `Fin n → X`, and
there are only finitely many of them.

Expansivity cannot be dropped: every point is fixed by the identity.

## Main results

* `TauCeti.IsExpansive.finite_ptsOfPeriod`: the points of period `n` of an expansive permutation,
  such as an expansive homeomorphism, are finite in number.
* `TauCeti.IsPositivelyExpansive.finite_ptsOfPeriod`: the same for a positively expansive map.
-/

public section

open Function Metric Set

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {δ : ℝ} {n : ℕ}

/-- If two points of period `n` which stay within `δ` of each other at the times `0, …, n - 1`
are equal, then there are finitely many points of period `n`. -/
private theorem finite_ptsOfPeriod_of_forall_lt {T : X → X} (hδ : 0 < δ)
    (h : ∀ x ∈ ptsOfPeriod T n, ∀ y ∈ ptsOfPeriod T n,
      (∀ k < n, dist (T^[k] x) (T^[k] y) ≤ δ) → x = y) :
    (ptsOfPeriod T n).Finite := by
  let orbit (x : X) : Fin n → X := fun k ↦ T^[k] x
  obtain ⟨t, -, ht, hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_univ (X := Fin n → X)) (half_pos hδ)
  have hsub (c : Fin n → X) : {x | x ∈ ptsOfPeriod T n ∧ orbit x ∈ ball c (δ / 2)}.Subsingleton :=
    fun x hx y hy ↦ h x hx.1 y hy.1 fun k hk ↦
      calc dist (T^[k] x) (T^[k] y) ≤ dist (orbit x) (orbit y) :=
          dist_le_pi_dist (orbit x) (orbit y) ⟨k, hk⟩
        _ ≤ dist (orbit x) c + dist (orbit y) c := dist_triangle_right _ _ _
        _ ≤ δ := by linarith [mem_ball.1 hx.2, mem_ball.1 hy.2]
  refine (ht.biUnion fun c _ ↦ (hsub c).finite).subset fun x hx ↦ ?_
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcover (mem_univ (orbit x)))
  exact mem_iUnion₂.2 ⟨c, hc, hx, hxc⟩

/-- **A positively expansive map of a compact metric space has finitely many points of each period
`n ≥ 1`.** -/
theorem IsPositivelyExpansive.finite_ptsOfPeriod {T : X → X} (h : IsPositivelyExpansive T δ)
    (hδ : 0 < δ) (hn : 0 < n) : (ptsOfPeriod T n).Finite := by
  refine finite_ptsOfPeriod_of_forall_lt hδ fun x hx y hy hxy ↦ h.eq_of_forall_dist_le fun m ↦ ?_
  rw [← (mem_ptsOfPeriod.1 hx).iterate_mod_apply m, ← (mem_ptsOfPeriod.1 hy).iterate_mod_apply m]
  exact hxy _ (Nat.mod_lt m hn)

omit [PseudoMetricSpace X] [CompactSpace X] in
/-- For a point `z` of period `n` of a permutation `T`, the integer power `T ^ m` acts on `z` as
`T ^ (m % n)`. -/
private theorem zpow_emod_apply {T : Equiv.Perm X} {z : X} (hz : IsPeriodicPt T n z) (m : ℤ) :
    (T ^ (m % n)) z = (T ^ m) z := by
  have hz' : (T ^ (n : ℤ)) z = z := by
    rw [zpow_natCast, Equiv.Perm.coe_pow]
    exact hz.eq
  conv_rhs => rw [← Int.emod_add_mul_ediv m n, zpow_add, zpow_mul, Equiv.Perm.mul_apply,
    Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hz']

/-- **An expansive permutation of a compact metric space, for instance an expansive homeomorphism,
has finitely many points of each period `n ≥ 1`.** -/
theorem IsExpansive.finite_ptsOfPeriod {T : Equiv.Perm X} (h : IsExpansive T δ) (hδ : 0 < δ)
    (hn : 0 < n) : (ptsOfPeriod T n).Finite := by
  refine finite_ptsOfPeriod_of_forall_lt hδ fun x hx y hy hxy ↦ h.eq_of_forall_dist_le fun m ↦ ?_
  have hm : 0 ≤ m % n := Int.emod_nonneg m (by lia)
  rw [← zpow_emod_apply (mem_ptsOfPeriod.1 hx), ← zpow_emod_apply (mem_ptsOfPeriod.1 hy),
    ← Int.toNat_of_nonneg hm, zpow_natCast, Equiv.Perm.coe_pow]
  exact hxy _ (by have := Int.emod_lt_of_pos m (by lia : (0 : ℤ) < n); lia)

end TauCeti
