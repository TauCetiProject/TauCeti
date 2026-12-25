/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# Paths of an involution and a perfect matching

Let `f` be an involution, which may have fixed points, and `g` a perfect matching of a type `α`.
Joining each point to its images under `f` and `g` gives a graph in which every point meets
exactly one `g`-edge and at most one `f`-edge. Its connected components are therefore circles and
paths, and a path ends at fixed points of `f`. When `f` is also a perfect matching there are no
paths; `TauCeti/Combinatorics/Enumerative/PerfectMatching.lean` counts the circles in that case.

This file treats the paths. Starting from a fixed point `x` of `f`, the product `f * g` runs along
the path through `x` to its other end and then back again, so the cycle of `x` under `f * g` has
even length (`TauCeti.IsPerfectMatching.even_minimalPeriod_mul`). The other end of the path is the
point halfway round,

  `(f * g) ^ (Function.minimalPeriod (f * g) x / 2) x`,

which is again fixed by `f` (`TauCeti.IsPerfectMatching.apply_pow_minimalPeriod_div_two`), differs
from `x` when `α` is finite (`TauCeti.IsPerfectMatching.pow_minimalPeriod_div_two_apply_ne`), and is
the only other fixed point of `f` on the cycle
(`TauCeti.IsPerfectMatching.eq_or_eq_pow_minimalPeriod_div_two_of_sameCycle`).

In a diagram of a tangle, with `g` joining the two ends of each arc and `f` passing straight
through each crossing while fixing the boundary points, these are the strands of the tangle that
run from boundary point to boundary point.

The proofs read points of the cycle of `x` as integer powers of `f * g` applied to `x`, two of
which agree exactly when their exponents are congruent modulo the minimal period
(`Equiv.Perm.zpow_apply_eq_zpow_apply_iff_minimalPeriod_dvd`).
-/

public section

open Equiv Equiv.Perm Function

namespace Equiv.Perm

variable {α : Type*}

/-- An integer power of a permutation fixes `x` exactly when the exponent is a multiple of the
minimal period of `x`. This is `MulAction.zpow_smul_eq_iff_minimalPeriod_dvd` for the action of
permutations by evaluation. -/
theorem zpow_apply_eq_self_iff_minimalPeriod_dvd (σ : Perm α) (x : α) (n : ℤ) :
    (σ ^ n) x = x ↔ (minimalPeriod σ x : ℤ) ∣ n := by
  have hσ : (fun y : α ↦ σ • y) = ⇑σ := funext fun _ ↦ Perm.smul_def _ _
  rw [← hσ, ← MulAction.zpow_smul_eq_iff_minimalPeriod_dvd, Perm.smul_def]

/-- Two integer powers of a permutation agree at `x` exactly when their exponents differ by a
multiple of the minimal period of `x`. -/
theorem zpow_apply_eq_zpow_apply_iff_minimalPeriod_dvd (σ : Perm α) (x : α) (m n : ℤ) :
    (σ ^ m) x = (σ ^ n) x ↔ (minimalPeriod σ x : ℤ) ∣ m - n := by
  rw [← zpow_apply_eq_self_iff_minimalPeriod_dvd, sub_eq_neg_add, zpow_add, mul_apply, zpow_neg,
    inv_eq_iff_eq]

end Equiv.Perm

namespace TauCeti

variable {α : Type*} {f g : Perm α} {x y : α}

/-- The involution `f` reverses the orbit under `f * g` of a fixed point of `f`. -/
private theorem apply_zpow_mul_apply_of_apply_eq_self (hf : Involutive f) (hg : Involutive g)
    (hx : f x = x) (i : ℤ) : f (((f * g) ^ i) x) = ((f * g) ^ (-i)) x := by
  have hs : Semiconj f ⇑(f * g) ⇑(f * g)⁻¹ := fun z ↦ by
    rw [Perm.inv_def, Equiv.eq_symm_apply, mul_apply, mul_apply, hf (g z), hg z]
  rw [hs.perm_zpow_right i x, hx, inv_zpow, zpow_neg]

/-- The involution `g` reverses the orbit under `f * g` of a fixed point of `f`, shifted by one
step. -/
private theorem apply_zpow_mul_apply_of_apply_eq_self' (hf : Involutive f) (hg : Involutive g)
    (hx : f x = x) (i : ℤ) : g (((f * g) ^ i) x) = ((f * g) ^ (-i - 1)) x := by
  have hgz (z : α) : g z = (f * g)⁻¹ (f z) := by
    rw [Perm.inv_def, Equiv.eq_symm_apply, mul_apply, hg]
  rw [hgz, apply_zpow_mul_apply_of_apply_eq_self hf hg hx, ← mul_apply, ← zpow_neg_one,
    ← zpow_add, neg_add_eq_sub]

/-- **The path through a fixed point has even length.** For an involution `f` and a perfect
matching `g`, a fixed point of `f` has even minimal period under `f * g`. -/
theorem IsPerfectMatching.even_minimalPeriod_mul (hg : IsPerfectMatching g) (hf : Involutive f)
    (hx : f x = x) : Even (minimalPeriod (f * g) x) := by
  obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Nat.even_or_odd (minimalPeriod (f * g) x)
  · exact ⟨m, hm⟩
  · -- For an odd period `2 * m + 1`, the matching `g` would fix the point `m` steps along.
    refine absurd ?_ (hg.apply_ne (((f * g) ^ (m : ℤ)) x))
    rw [apply_zpow_mul_apply_of_apply_eq_self' hf hg.involutive hx,
      zpow_apply_eq_zpow_apply_iff_minimalPeriod_dvd, hm]
    exact ⟨-1, by push_cast; ring⟩

/-- **The other end of the path through a fixed point is fixed.** For an involution `f` and a
perfect matching `g`, the point halfway round the cycle of `f * g` through a fixed point of `f` is
again fixed by `f`. -/
theorem IsPerfectMatching.apply_pow_minimalPeriod_div_two (hg : IsPerfectMatching g)
    (hf : Involutive f) (hx : f x = x) :
    f (((f * g) ^ (minimalPeriod (f * g) x / 2)) x) =
      ((f * g) ^ (minimalPeriod (f * g) x / 2)) x := by
  obtain ⟨m, hm⟩ := hg.even_minimalPeriod_mul hf hx
  rw [← zpow_natCast, apply_zpow_mul_apply_of_apply_eq_self hf hg.involutive hx,
    zpow_apply_eq_zpow_apply_iff_minimalPeriod_dvd, hm]
  exact ⟨-1, by push_cast; omega⟩

/-- **The two ends of a path are distinct.** On a finite type, for an involution `f` and a
perfect matching `g`, the point halfway round the cycle of `f * g` through a fixed point `x` of
`f` is not `x`. -/
theorem IsPerfectMatching.pow_minimalPeriod_div_two_apply_ne [Finite α]
    (hg : IsPerfectMatching g) (hf : Involutive f) (hx : f x = x) :
    ((f * g) ^ (minimalPeriod (f * g) x / 2)) x ≠ x := by
  obtain ⟨m, hm⟩ := hg.even_minimalPeriod_mul hf hx
  have hpos : 0 < minimalPeriod (f * g) x :=
    minimalPeriod_pos_of_mem_periodicPts ⟨orderOf (f * g), orderOf_pos _, by
      rw [IsPeriodicPt, IsFixedPt, ← coe_pow, pow_orderOf_eq_one, coe_one, id]⟩
  rw [← zpow_natCast, Ne, zpow_apply_eq_self_iff_minimalPeriod_dvd, hm,
    show (m + m) / 2 = m by omega]
  intro h
  have := Int.le_of_dvd (by omega) h
  omega

/-- **A path has no fixed points of `f` besides its two ends.** For an involution `f` and a
perfect matching `g`, a fixed point `y` of `f` on the cycle of `f * g` through a fixed point `x`
of `f` is either `x` or the point halfway round. -/
theorem IsPerfectMatching.eq_or_eq_pow_minimalPeriod_div_two_of_sameCycle
    (hg : IsPerfectMatching g) (hf : Involutive f) (hx : f x = x) (hy : f y = y)
    (hxy : (f * g).SameCycle x y) :
    y = x ∨ y = ((f * g) ^ (minimalPeriod (f * g) x / 2)) x := by
  obtain ⟨i, rfl⟩ := hxy
  obtain ⟨m, hm⟩ := hg.even_minimalPeriod_mul hf hx
  -- `f` reflects the cycle, so its fixed points `(f * g) ^ i x` have `2 * i ≡ 0` modulo `2 * m`.
  rw [apply_zpow_mul_apply_of_apply_eq_self hf hg.involutive hx,
    zpow_apply_eq_zpow_apply_iff_minimalPeriod_dvd, hm] at hy
  obtain ⟨c, hc⟩ := hy
  have hi : i = -(m * c) := by
    push_cast at hc
    rw [add_mul] at hc
    omega
  rw [hm, show (m + m) / 2 = m by omega, ← zpow_natCast]
  obtain ⟨d, rfl | rfl⟩ := Int.even_or_odd' c
  · left
    rw [zpow_apply_eq_self_iff_minimalPeriod_dvd, hm]
    exact ⟨-d, by push_cast; rw [hi]; ring⟩
  · right
    rw [zpow_apply_eq_zpow_apply_iff_minimalPeriod_dvd, hm]
    exact ⟨-d - 1, by push_cast; rw [hi]; ring⟩

end TauCeti
