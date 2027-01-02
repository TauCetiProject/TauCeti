/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Convex.ConvexSpace.Module

import TauCeti.Analysis.Convex.Combination

/-!
# Convex combinations in a module with weights in the standard simplex

For a family `x : ι → E` of points of a module and a finitely supported probability vector
`w : Convexity.StdSimplex R ι`, the convex combination of `x` with weights `w` is written
`w.weights.sum fun i c ↦ c • x i`. This is the normal form of `Convexity.iConvexComb` in a module
(`Convexity.iConvexComb_eq_sum`); a module carries no canonical `ConvexSpace` instance.

This file relates these combinations to the predicate `Convex` and to `convexHull`. Only the
weights of the points matter, so conditions on the points are imposed where the weight is nonzero.
The scalars form a linearly ordered division semiring and `E` need not have subtraction, so the
results apply to semimodules over `ℝ≥0`. Over a field, the convex hull of a set `s` is described
with weights on the subtype `s` by Mathlib's `Set.convexHull_eq_range_iConvexComb`; here the weights
are on the index type of a family, as needed for the tails of a sequence.

## Main results

* `Convex.sum_weights_smul_mem`: a convex set contains the convex combinations of its points.
* `TauCeti.mem_convexHull_image_iff_exists_stdSimplex`: the convex hull of `x '' s` is the set of
  the combinations of `x` with weights supported in `s`.
* `TauCeti.exists_sum_smul_eq_of_mem_smul_convexHull`: for a finite family and `0 ≤ c`, the points
  of the dilate `c • convexHull R t`, where `t` consists of points of the family, are combinations
  with nonnegative weights of total `c`.
-/

public section

open Convexity Set
open scoped Pointwise

section OrderedRing

variable {R ι E : Type*} [DivisionSemiring R] [LinearOrder R] [IsOrderedRing R]
  [AddCommMonoid E] [Module R E] {x : ι → E}

/-- A convex set contains the convex combinations of a family of its points, where the points of
weight `0` need not be in the set. This is `Convex.sum_mem_of_ne_zero` for weights given as a point
of the standard simplex. -/
theorem Convex.sum_weights_smul_mem {s : Set E} (hs : Convex R s) {w : StdSimplex R ι}
    (hx : ∀ i, w.weights i ≠ 0 → x i ∈ s) : (w.weights.sum fun i c ↦ c • x i) ∈ s :=
  hs.sum_mem_of_ne_zero (fun i _ ↦ w.nonneg i) w.total fun i _ ↦ hx i

end OrderedRing

variable {R ι E : Type*} [DivisionSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommMonoid E] [Module R E] {x : ι → E}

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
      · let : ConvexSpace R E := .ofModule
        simpa only [StdSimplex.affineMapMk_apply, iConvexComb_eq_sum, convexCombPair_eq_sum] using
          (StdSimplex.affineMapMk (R := R) x).isAffineMap.map_convexCombPair ha hb hab v w
  · rintro ⟨w, hw, rfl⟩
    exact (convex_convexHull R _).sum_weights_smul_mem fun i hi ↦
      subset_convexHull R _ (mem_image_of_mem x (hw i hi))

/-- Let `t` be a set of points of a finite family `x`. For `0 ≤ c`, every point of the dilate
`c • convexHull R t` is a combination of the family with nonnegative weights of total `c` that
vanish at the points outside `t`. -/
theorem TauCeti.exists_sum_smul_eq_of_mem_smul_convexHull [Fintype ι] {c : R} (hc : 0 ≤ c)
    {t : Set E} (ht : t ⊆ Set.range x) {y : E} (hy : y ∈ c • convexHull R t) :
    ∃ w : ι → R, 0 ≤ w ∧ ∑ i, w i = c ∧ (∀ i, w i ≠ 0 → x i ∈ t) ∧ ∑ i, w i • x i = y := by
  obtain ⟨q, hq, rfl⟩ := hy
  rw [← image_preimage_eq_of_subset ht, mem_convexHull_image_iff_exists_stdSimplex] at hq
  obtain ⟨μ, hμ, rfl⟩ := hq
  refine ⟨fun i ↦ c * μ.weights i, fun i ↦ mul_nonneg hc (μ.nonneg i), ?_,
    fun i hi ↦ hμ i (right_ne_zero_of_mul hi), ?_⟩
  · simp [← Finset.mul_sum]
  · simp [Finsupp.sum_fintype, Finset.smul_sum, mul_smul]
