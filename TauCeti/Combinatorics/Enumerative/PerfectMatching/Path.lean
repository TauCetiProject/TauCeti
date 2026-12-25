/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit
public import TauCeti.GroupTheory.Perm.Cycle.Reversal.FixedPoint

/-!
# Paths of an involution and a perfect matching

Let `f` be an involution, which may have fixed points, and `g` a perfect matching of a type `α`.
Joining each point to its images under `f` and `g` gives a graph in which every point meets
exactly one `g`-edge and at most one `f`-edge. When `α` is finite its connected components are
therefore circles and paths, and a path ends at fixed points of `f`. When `f` is also a perfect
matching there are no paths; `TauCeti/Combinatorics/Enumerative/PerfectMatching.lean` counts the
circles in that case.

This file treats the paths. When `α` is finite, starting from a fixed point `x` of `f`, the product
`f * g` runs along the path through `x` to its other end and then back again, so the cycle of `x`
under `f * g` has even length (`TauCeti.IsPerfectMatching.even_minimalPeriod_mul`). The other end
of the path is the point halfway round,

  `(f * g) ^ (Function.minimalPeriod (f * g) x / 2) x`,

which is again fixed by `f` (`TauCeti.IsPerfectMatching.apply_pow_minimalPeriod_div_two_eq_self`),
differs from `x` (`TauCeti.IsPerfectMatching.pow_minimalPeriod_div_two_apply_ne`), and is the only
other fixed point of `f` on the cycle
(`TauCeti.IsPerfectMatching.eq_or_eq_pow_minimalPeriod_div_two_of_sameCycle`).

On an infinite type the component of a fixed point of `f` can instead be a ray, on which `x` is
not periodic under `f * g`. Its minimal period is then `0` and the halfway point is `x` itself.
The results above still hold in that case, except
`TauCeti.IsPerfectMatching.pow_minimalPeriod_div_two_apply_ne`, which assumes `α` finite.

In a diagram of a tangle, with `g` joining the two ends of each arc and `f` passing straight
through each crossing while fixing the boundary points, these are the strands of the tangle that
run from boundary point to boundary point.

The proofs read points of the cycle of `x` as integer powers of `f * g` applied to `x`, two of
which agree exactly when their exponents are congruent modulo the minimal period
(`Equiv.Perm.zpow_apply_eq_zpow_apply_iff_minimalPeriod_dvd`), and use that `f` and `g` reverse
the cycle of a fixed point of `f`
(`Function.Involutive.apply_zpow_mul_apply_of_apply_eq_self`).
-/

public section

open Equiv Equiv.Perm Function

namespace TauCeti

variable {α : Type*} {f g : Perm α} {x y : α}

/-- **The path through a fixed point has even length.** For an involution `f` and a perfect
matching `g`, a fixed point of `f` has even minimal period under `f * g`. -/
theorem IsPerfectMatching.even_minimalPeriod_mul (hg : IsPerfectMatching g) (hf : Involutive f)
    (hx : f x = x) : Even (minimalPeriod (f * g) x) := by
  obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Nat.even_or_odd (minimalPeriod (f * g) x)
  · exact ⟨m, hm⟩
  · -- For an odd period `2 * m + 1`, the matching `g` would fix the point `m` steps along.
    refine absurd ?_ (hg.apply_ne (((f * g) ^ (m : ℤ)) x))
    rw [hf.apply_zpow_mul_apply_of_apply_eq_self' hg.involutive hx,
      zpow_apply_eq_zpow_apply_iff_minimalPeriod_dvd, hm]
    exact ⟨-1, by push_cast; ring⟩

/-- **The other end of the path through a fixed point is fixed.** For an involution `f` and a
perfect matching `g`, the point halfway round the cycle of `f * g` through a fixed point of `f` is
again fixed by `f`. -/
theorem IsPerfectMatching.apply_pow_minimalPeriod_div_two_eq_self (hg : IsPerfectMatching g)
    (hf : Involutive f) (hx : f x = x) :
    f (((f * g) ^ (minimalPeriod (f * g) x / 2)) x) =
      ((f * g) ^ (minimalPeriod (f * g) x / 2)) x := by
  obtain ⟨m, hm⟩ := hg.even_minimalPeriod_mul hf hx
  rw [← zpow_natCast, hf.apply_zpow_mul_apply_of_apply_eq_self hg.involutive hx,
    zpow_apply_eq_zpow_apply_iff_minimalPeriod_dvd, hm]
  exact ⟨-1, by push_cast; omega⟩

/-- **The two ends of a path are distinct.** On a finite type, for a perfect matching `g` and a
fixed point `x` of a permutation `f`, the point halfway round the cycle of `f * g` through `x` is
not `x`. Here `f` need not be an involution. -/
theorem IsPerfectMatching.pow_minimalPeriod_div_two_apply_ne [Finite α]
    (hg : IsPerfectMatching g) (hx : f x = x) :
    ((f * g) ^ (minimalPeriod (f * g) x / 2)) x ≠ x := by
  have hpos : 0 < minimalPeriod (f * g) x :=
    minimalPeriod_pos_of_mem_periodicPts ((f * g).injective.mem_periodicPts x)
  -- A period of `1` would make `x` a fixed point of `g`.
  have hone : minimalPeriod (f * g) x ≠ 1 := fun h ↦
    hg.apply_ne x (f.injective ((minimalPeriod_eq_one_iff_isFixedPt.mp h).trans hx.symm))
  rw [← zpow_natCast, Ne, zpow_apply_eq_self_iff_minimalPeriod_dvd]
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
  rw [hf.apply_zpow_mul_apply_of_apply_eq_self hg.involutive hx,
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
