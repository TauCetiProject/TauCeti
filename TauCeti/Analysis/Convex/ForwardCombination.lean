/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Order.Filter.SmallSets
public import Mathlib.Topology.Algebra.Module.LocallyConvex

import TauCeti.Analysis.Convex.StdSimplex.Combination

/-!
# Forward convex combinations

A *forward convex combination* of a sequence `x : ℕ → E` is a sequence
`y n = ∑ m, η n m • x m`, where each `η n` is a finitely supported probability vector on `ℕ`
(`Convexity.StdSimplex ℝ ℕ`) vanishing below `n`. Compactness theorems of Komlós type replace a
sequence without convergent subsequences by a convergent sequence of forward convex combinations,
and they are applied repeatedly: to several sequences at once, or to combinations of combinations.
This file proves what makes this possible: forward convex combinations of a convergent sequence keep
its limit, and forward convex combinations of forward convex combinations are forward convex
combinations.

The sequences may be indexed by any directed order, or by any linear order where the weights are
required to vanish below an index, and take values in a locally convex space over an ordered
semiring. The combination is written `w.weights.sum fun i c ↦ c • x i`, as in
`TauCeti.Analysis.Convex.StdSimplex.Combination`, which relates it to convex sets and convex hulls.
That a combination of combinations is the combination with the combined weights
`Convexity.iConvexComb` is Mathlib's `Convexity.iConvexComb_assoc`, and that convex combinations
preserve norm bounds is Mathlib's `norm_sum_smul_le`.

## Main results

* `Convexity.StdSimplex.weights_iConvexComb_eq_zero_of_lt`: forward convex combinations of forward
  convex combinations are forward convex combinations.
* `TauCeti.tendsto_convexHull_smallSets_nhds`: in a locally convex space, the convex hulls of sets
  shrinking to a point shrink to that point.
* `Filter.Tendsto.convexHull_image_Ici`: the convex combinations of the tails of a convergent
  sequence converge to its limit, uniformly over all the convex combinations.
* `Filter.Tendsto.sum_weights_smul_of_forall_lt_eq_zero`: the forward convex combinations of a
  sequence converging to `a` converge to `a`.
-/

public section

open Convexity Filter Set
open scoped Topology

/-- The weights combined from a vector `w` vanishing below `n` and vectors `η k` vanishing
below `k` vanish below `n`: forward convex combinations of forward convex combinations are forward
convex combinations. -/
theorem Convexity.StdSimplex.weights_iConvexComb_eq_zero_of_lt {R κ : Type*} [Semiring R]
    [PartialOrder R] [IsStrictOrderedRing R] [LinearOrder κ] {n m : κ} {w : StdSimplex R κ}
    {η : κ → StdSimplex R κ} (hw : ∀ k < n, w.weights k = 0)
    (hη : ∀ k, ∀ i < k, (η k).weights i = 0) (hm : m < n) :
    (w.iConvexComb η).weights m = 0 := by
  rw [weights_iConvexComb, Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases lt_or_ge k n with hk | hk
  · simp [hw k hk]
  · simp [hη k m (hm.trans_le hk)]

section Limit

variable {R E : Type*} [AddCommMonoid E] [TopologicalSpace E] {a : E}

section Hull

variable (R) [Semiring R] [PartialOrder R] [Module R E] [LocallyConvexSpace R E]

variable (a) in
/-- In a locally convex space, the convex hulls of sets shrinking to `a` shrink to `a`. -/
theorem TauCeti.tendsto_convexHull_smallSets_nhds :
    Tendsto (convexHull R) (𝓝 a).smallSets (𝓝 a).smallSets := by
  refine tendsto_smallSets_iff.2 fun t ht ↦ ?_
  obtain ⟨u, ⟨hu, hu_conv⟩, hut⟩ := (LocallyConvexSpace.convex_basis (𝕜 := R) a).mem_iff.1 ht
  filter_upwards [eventually_smallSets.2 ⟨u, hu, fun s hs ↦ hs⟩] with s hs
  exact (convexHull_min hs hu_conv).trans hut

/-- In a locally convex space, the convex hulls of the tails of a sequence converging to `a`, or of
a family indexed by a directed order, shrink to `a`: the convex combinations of the `x m` with
`n ≤ m` converge to `a` as `n → ∞`, uniformly over all the convex combinations. -/
theorem Filter.Tendsto.convexHull_image_Ici {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {x : ι → E} (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n ↦ convexHull R (x '' Ici n)) atTop (𝓝 a).smallSets :=
  ((TauCeti.tendsto_convexHull_smallSets_nhds R a).comp hx.image_smallSets).comp
    hasAntitoneBasis_atTop.tendsto_smallSets

end Hull

/-- **Forward convex combinations of a convergent sequence** converge to the same limit: if `x m`
tends to `a` and the probability vector `η n` vanishes below `n`, then `∑ m, η n m • x m` tends to
`a`. The indices may form any nonempty linear order. -/
theorem Filter.Tendsto.sum_weights_smul_of_forall_lt_eq_zero [DivisionSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] [Module R E] [LocallyConvexSpace R E] {ι : Type*} [LinearOrder ι]
    [Nonempty ι] {x : ι → E} (hx : Tendsto x atTop (𝓝 a)) {η : ι → StdSimplex R ι}
    (hη : ∀ n, ∀ m < n, (η n).weights m = 0) :
    Tendsto (fun n ↦ (η n).weights.sum fun m c ↦ c • x m) atTop (𝓝 a) := by
  refine (hx.convexHull_image_Ici R).of_smallSets (.of_forall fun n ↦ ?_)
  exact TauCeti.mem_convexHull_image_iff_exists_stdSimplex.2
    ⟨η n, fun m hm ↦ not_lt.1 fun h ↦ hm (hη n m h), rfl⟩

end Limit
