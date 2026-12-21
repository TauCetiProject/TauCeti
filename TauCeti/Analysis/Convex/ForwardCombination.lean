/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Order.Filter.SmallSets
public import Mathlib.Topology.Algebra.Module.LocallyConvex

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Forward convex combinations

A *forward convex combination* of a sequence `x : ℕ → E` is a sequence
`y n = ∑ m, η n m • x m`, where each `η n` is a finitely supported probability vector on `ℕ`
(`Convexity.StdSimplex ℝ ℕ`) vanishing below `n`. Compactness theorems of Komlós type replace a
sequence without convergent subsequences by a convergent sequence of forward convex combinations,
and they are applied repeatedly: to several sequences at once, or to combinations of combinations.
This file collects what makes this possible: forward convex combinations of a convergent sequence
keep its limit, forward convex combinations of forward convex combinations are forward convex
combinations, and convex sets, in particular balls, are stable under them.

The statements are made for a family `x : ι → E` indexed by any type and a probability vector
`w : StdSimplex R ι` where nothing is specific to sequences. The combination is written
`w.weights.sum fun i c ↦ c • x i`, the normal form of `Convexity.iConvexComb` in a module
(`Convexity.iConvexComb_eq_sum`), since a module carries no canonical `ConvexSpace` instance.

## Main results

* `Convex.sum_weights_smul_mem`: a convex set contains the convex combinations of its points.
* `TauCeti.mem_convexHull_image_iff_exists_stdSimplex`: the convex hull of `x '' s` is the set of
  the combinations of `x` with weights supported in `s`.
* `Convexity.StdSimplex.sum_weights_iConvexComb_smul`: a convex combination of convex combinations
  of `x` is the convex combination of `x` with the combined weights.
* `Convexity.StdSimplex.weights_iConvexComb_eq_zero_of_lt`: forward convex combinations of forward
  convex combinations are forward convex combinations.
* `Convexity.StdSimplex.norm_sum_weights_smul_le`: convex combinations preserve norm bounds.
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

namespace Convexity.StdSimplex

variable {R ι κ E : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
  [AddCommMonoid E] [Module R E]

/-- A convex combination of convex combinations of a family `x` is the convex combination of `x`
with the combined weights. -/
theorem sum_weights_iConvexComb_smul (w : StdSimplex R κ) (η : κ → StdSimplex R ι) (x : ι → E) :
    ((w.iConvexComb η).weights.sum fun i c ↦ c • x i) =
      w.weights.sum fun k d ↦ d • (η k).weights.sum fun i c ↦ c • x i := by
  let : ConvexSpace R E := .ofModule
  simpa only [iConvexComb_eq_sum] using (iConvexComb_assoc w η x).symm

/-- The weights combined from a vector `w` vanishing below `n` and vectors `η k` vanishing
below `k` vanish below `n`: forward convex combinations of forward convex combinations are forward
convex combinations. -/
theorem weights_iConvexComb_eq_zero_of_lt [LinearOrder κ] {n m : κ} {w : StdSimplex R κ}
    {η : κ → StdSimplex R κ} (hw : ∀ k < n, w.weights k = 0)
    (hη : ∀ k, ∀ i < k, (η k).weights i = 0) (hm : m < n) :
    (w.iConvexComb η).weights m = 0 := by
  rw [weights_iConvexComb, Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases lt_or_ge k n with hk | hk
  · simp [hw k hk]
  · simp [hη k m (hm.trans_le hk)]

end Convexity.StdSimplex

section ConvexHull

variable {R ι E : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] {x : ι → E}

/-- A convex set contains the convex combinations of a family of its points, where the points of
weight `0` need not be in the set. -/
theorem Convex.sum_weights_smul_mem {s : Set E} (hs : Convex R s) {w : StdSimplex R ι}
    (hx : ∀ i, w.weights i ≠ 0 → x i ∈ s) : (w.weights.sum fun i c ↦ c • x i) ∈ s :=
  hs.sum_mem (fun i _ ↦ w.weights_nonneg i) w.total fun i hi ↦ hx i (Finsupp.mem_support_iff.1 hi)

/-- The convex hull of the image `x '' s` is the set of the convex combinations of `x` whose
weights vanish outside `s`. -/
theorem TauCeti.mem_convexHull_image_iff_exists_stdSimplex {s : Set ι} {y : E} :
    y ∈ convexHull R (x '' s) ↔
      ∃ w : StdSimplex R ι, (∀ i, w.weights i ≠ 0 → i ∈ s) ∧
        (w.weights.sum fun i c ↦ c • x i) = y := by
  constructor
  · refine fun hy ↦ convexHull_min (t := {z | ∃ w : StdSimplex R ι,
      (∀ i, w.weights i ≠ 0 → i ∈ s) ∧ (w.weights.sum fun i c ↦ c • x i) = z}) ?_ ?_ hy
    · rintro _ ⟨i, hi, rfl⟩
      refine ⟨.single i, fun j hj ↦ ?_, by simp⟩
      classical
      obtain rfl : j = i := by simpa [Finsupp.single_apply] using hj
      exact hi
    · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ a b ha hb hab
      refine ⟨convexCombPair a b ha hb hab v w, fun i hi ↦ ?_, ?_⟩
      · by_contra his
        have hvi : v.weights i = 0 := of_not_not fun h ↦ his (hv i h)
        have hwi : w.weights i = 0 := of_not_not fun h ↦ his (hw i h)
        simp [hvi, hwi] at hi
      · simp only [StdSimplex.weights_convexCombPair, ← Finsupp.linearCombination_apply, map_add,
          map_smul]
  · rintro ⟨w, hw, rfl⟩
    exact (convex_convexHull R _).sum_weights_smul_mem fun i hi ↦
      subset_convexHull R _ (mem_image_of_mem x (hw i hi))

end ConvexHull

/-- A convex combination of points of norm at most `C` has norm at most `C`. -/
theorem Convexity.StdSimplex.norm_sum_weights_smul_le {ι E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (w : StdSimplex ℝ ι) {x : ι → E} {C : ℝ}
    (hx : ∀ i, w.weights i ≠ 0 → ‖x i‖ ≤ C) : ‖w.weights.sum fun i c ↦ c • x i‖ ≤ C := by
  simpa using (convex_closedBall (0 : E) C).sum_weights_smul_mem (w := w) (x := x)
    (by simpa using hx)

section Limit

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [LocallyConvexSpace ℝ E]
  {a : E}

variable (a) in
/-- In a locally convex space, the convex hulls of sets shrinking to `a` shrink to `a`. -/
theorem TauCeti.tendsto_convexHull_smallSets_nhds :
    Tendsto (convexHull ℝ) (𝓝 a).smallSets (𝓝 a).smallSets := by
  refine tendsto_smallSets_iff.2 fun t ht ↦ ?_
  obtain ⟨u, ⟨hu, hu_conv⟩, hut⟩ := (LocallyConvexSpace.convex_basis (𝕜 := ℝ) a).mem_iff.1 ht
  filter_upwards [eventually_smallSets.2 ⟨u, hu, fun s hs ↦ hs⟩] with s hs
  exact (convexHull_min hs hu_conv).trans hut

/-- In a locally convex space, the convex hulls of the tails of a sequence converging to `a` shrink
to `a`: the convex combinations of `x n, x (n + 1), …` converge to `a` as `n → ∞`, uniformly over
all the convex combinations. -/
theorem Filter.Tendsto.convexHull_image_Ici {x : ℕ → E} (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n ↦ convexHull ℝ (x '' Ici n)) atTop (𝓝 a).smallSets :=
  ((TauCeti.tendsto_convexHull_smallSets_nhds a).comp hx.image_smallSets).comp
    hasAntitoneBasis_atTop.tendsto_smallSets

/-- **Forward convex combinations of a convergent sequence** converge to the same limit: if `x m`
tends to `a` and the probability vector `η n` vanishes below `n`, then `∑ m, η n m • x m` tends to
`a`. -/
theorem Filter.Tendsto.sum_weights_smul_of_forall_lt_eq_zero {x : ℕ → E}
    (hx : Tendsto x atTop (𝓝 a)) {η : ℕ → StdSimplex ℝ ℕ}
    (hη : ∀ n, ∀ m < n, (η n).weights m = 0) :
    Tendsto (fun n ↦ (η n).weights.sum fun m c ↦ c • x m) atTop (𝓝 a) := by
  refine hx.convexHull_image_Ici.of_smallSets (.of_forall fun n ↦ ?_)
  exact TauCeti.mem_convexHull_image_iff_exists_stdSimplex.2
    ⟨η n, fun m hm ↦ not_lt.1 fun h ↦ hm (hη n m h), rfl⟩

end Limit
