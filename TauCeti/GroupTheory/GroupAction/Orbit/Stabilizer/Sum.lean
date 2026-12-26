/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Sums over a group restricted to one point of an orbit

Let a group `H` act on `X`, let `x ∈ X` and `a ∈ H`, and let `S` be a subgroup of `H` such that
`(u * a) • x` lies in a set `R` exactly when `u ∈ S`. A sum over `u : H` of terms `f (u • x) u`
restricted to those `u` with `u • x ∈ R` is a sum over `S`, shifted by `a`
(`TauCeti.MulAction.tsum_indicator_smul_eq_tsum_subgroup`). When `R` meets the orbit of `x` only in
the point `y = a • x`, the subgroup `S` is the stabilizer of `y`
(`TauCeti.MulAction.tsum_indicator_smul_eq_tsum_stabilizer`).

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

/-- Let `(u * a) • x ∈ R` hold exactly when `u ∈ S`. Then the sum over `u : H` of `f (u • x) u`,
restricted to `u • x ∈ R`, is the sum of `f ((s * a) • x) (s * a)` over `s ∈ S`. -/
theorem tsum_indicator_smul_eq_tsum_subgroup {R : Set X} {x : X} {a : H} {S : Subgroup H}
    (hR : ∀ u : H, (u * a) • x ∈ R ↔ u ∈ S) (f : X → H → M) :
    ∑' u : H, R.indicator (f · u) (u • x) = ∑' s : S, f (((s : H) * a) • x) (s * a) := by
  classical
  calc ∑' u : H, R.indicator (f · u) (u • x)
      = ∑' u : H, R.indicator (f · (u * a)) ((u * a) • x) :=
        ((Equiv.mulRight a).tsum_eq fun u ↦ R.indicator (f · u) (u • x)).symm
    _ = ∑' u : H, (S : Set H).indicator (fun u ↦ f ((u * a) • x) (u * a)) u := by
        refine tsum_congr fun u ↦ ?_
        by_cases hu : u ∈ S
        · rw [Set.indicator_of_mem ((hR u).2 hu), Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem (mt (hR u).1 hu), Set.indicator_of_notMem hu]
    _ = ∑' s : S, f (((s : H) * a) • x) (s * a) := (tsum_subtype _ _).symm

/-- Let `R` meet the orbit of `x` only in `y = a • x`. Then the sum over `u : H` of `f (u • x) u`,
restricted to `u • x ∈ R`, is the sum of `f y (u * a)` over `u` in the stabilizer of `y`. -/
theorem tsum_indicator_smul_eq_tsum_stabilizer {R : Set X} {x y : X} {a : H} (ha : a • x = y)
    (hR : ∀ u : H, u • x ∈ R ↔ u • x = y) (f : X → H → M) :
    ∑' u : H, R.indicator (f · u) (u • x) = ∑' u : stabilizer H y, f y (u * a) := by
  have h_mem (u : H) : (u * a) • x ∈ R ↔ u ∈ stabilizer H y := by
    rw [hR, mem_stabilizer_iff, mul_smul, ha]
  rw [tsum_indicator_smul_eq_tsum_subgroup h_mem f]
  refine tsum_congr fun u ↦ ?_
  rw [mul_smul, ha, mem_stabilizer_iff.1 u.property]

end TauCeti.MulAction
