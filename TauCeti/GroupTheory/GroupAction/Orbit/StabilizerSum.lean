/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Sums over a group restricted to one point of an orbit

Let a group `H` act on `X`, and let a set `R` meet the orbit of `x` only in the point `y = a • x`.
A sum over `u : H` of terms `f (u • x) u` restricted to those `u` with `u • x ∈ R` is a sum over the
stabilizer of `y`, shifted by `a` (`TauCeti.MulAction.tsum_indicator_smul_eq_tsum_stabilizer`).

Adapted from `New.Filling.tsum_indicator_smul_eq_tsum_stabilizer`
(`src/New/Spanning/Unfolding/Climbing.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, Copyright
2026 Anthropic, PBC), which descends from lsernau/grh-lean. There `R` is the set of chosen orbit
representatives and the codomain is `ℝ≥0∞`.
-/

public section

open MulAction

namespace TauCeti.MulAction

variable {H X M : Type*} [Group H] [MulAction H X] [AddCommMonoid M] [TopologicalSpace M]

/-- Let `R` meet the orbit of `x` only in `y = a • x`. Then the sum over `u : H` of `f (u • x) u`,
restricted to `u • x ∈ R`, is the sum of `f y (u * a)` over `u` in the stabilizer of `y`. -/
theorem tsum_indicator_smul_eq_tsum_stabilizer {R : Set X} {x y : X} {a : H} (ha : a • x = y)
    (hR : ∀ u : H, u • x ∈ R ↔ u • x = y) (f : X → H → M) :
    ∑' u : H, R.indicator (f · u) (u • x) = ∑' u : stabilizer H y, f y (u * a) := by
  classical
  have h_mem (u : H) : (u * a) • x ∈ R ↔ u ∈ stabilizer H y := by
    rw [hR, mem_stabilizer_iff, mul_smul, ha]
  calc ∑' u : H, R.indicator (f · u) (u • x)
      = ∑' u : H, R.indicator (f · (u * a)) ((u * a) • x) :=
        ((Equiv.mulRight a).tsum_eq fun u ↦ R.indicator (f · u) (u • x)).symm
    _ = ∑' u : H, (stabilizer H y : Set H).indicator (fun u ↦ f y (u * a)) u := by
        refine tsum_congr fun u ↦ ?_
        by_cases hu : u ∈ stabilizer H y
        · have hy : (u * a) • x = y := by rw [mul_smul, ha]; exact hu
          rw [Set.indicator_of_mem ((h_mem u).2 hu), Set.indicator_of_mem hu, hy]
        · rw [Set.indicator_of_notMem (mt (h_mem u).1 hu), Set.indicator_of_notMem hu]
    _ = ∑' u : stabilizer H y, f y (u * a) := (tsum_subtype _ _).symm

end TauCeti.MulAction
