/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sard.Basic
public import TauCeti.Geometry.Manifold.Corners.Stratum
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Sard's theorem for manifolds over region models

A *region model* is a model with corners `I` on `ℝᵈ` whose range is cut out by the nonnegativity
of the coordinates of a set `S`: `range I = {z | ∀ i ∈ S, 0 ≤ z i}`. The half-space, the quadrant
`𝓡c d` and `[0, ∞)ʲ × ℝᵈ⁻ʲ` are region models. For a map from a Lindelöf manifold over a region
model to a finite-dimensional manifold `N`, possibly with corners, the critical values are
chartwise null and the regular values are dense, under the sharp Sard bound `k > dim M - dim N`,
with `k ≥ 1`. The proof applies the boundaryless Sard theorem on each depth stratum
`I.depthStratum M j`.

The critical points of `f` on a stratum are critical for the restriction of `f` to the stratum,
but not conversely: on `[0, ∞)²` the map `(x, y) ↦ x + y` to `ℝ` is regular at the origin, while
its restriction to the origin stratum is critical there.

## Main results

* `TauCeti.isNullSet_image_of_not_isRegularPoint_of_range_eq`: a pointwise version for any set of
  critical points.
* `ContMDiff.isNullSet_image_criticalPoints_of_range_eq`: the critical values are null.
* `ContMDiff.dense_isRegularValue_of_range_eq`: the regular values are dense.

The half-space and quadrant cases are in `TauCeti/Geometry/Manifold/Sard/HalfSpace.lean` and
`TauCeti/Geometry/Manifold/Sard/Quadrant.lean`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013),
  Theorem 6.10, whose reduction from manifolds with boundary to their interior and boundary is
  carried out here stratum by stratum.
-/

public section

open Module Set
open scoped Manifold ContDiff

namespace TauCeti

variable {d : ℕ} {k : ℕ∞ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J k N]

section Region

variable {G : Type*} [TopologicalSpace G] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) G}
  {S : Set (Fin d)}
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I k M] [LindelofSpace M]
  {f : M → N} {s : Set M}

/-- **Sard's theorem for manifolds over a region model**, on a set of critical points. Let `I` be a
model on `ℝᵈ` whose range is cut out by the nonnegativity of the coordinates of `S`, `M` a
Lindelöf `C^k` manifold over `I` and `N` a finite-dimensional real `C^k` manifold. If `f` is `C^k`
at every point of a set `s` of critical points, then `f '' s` is null when `k > d - dim N` and
`k ≥ 1`. -/
theorem isNullSet_image_of_not_isRegularPoint_of_range_eq
    (hI : range I = {z | ∀ i ∈ S, 0 ≤ z i})
    (hk : ((d - finrank ℝ E + 1 : ℕ) : ℕ∞ω) ≤ k)
    (hf : ∀ x ∈ s, ContMDiffAt I J k f x)
    (hs : ∀ x ∈ s, ¬ IsRegularPoint I J f x) : IsNullSet J (f '' s) := by
  -- The depth strata are boundaryless `C^k` manifolds smoothly embedded in `M` that cover `M`.
  -- They are second countable as subspaces of `M`, and a critical point of `f` on a stratum is
  -- critical for the restriction of `f` to it, so the boundaryless Sard theorem applies.
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have : IsManifold I 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.2 hk0)
  have : IsManifold J 1 N := .of_le (ENat.one_le_iff_ne_zero_withTop.2 hk0)
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelof G M
  -- The critical values of `f` on each stratum are critical values of its restriction.
  have hstratum (j : ℕ) : IsNullSet J ((f ∘ Subtype.val) ''
      {x : I.depthStratum M j | (x : M) ∈ s}) := by
    let _ := depthStratumChartedSpaceOfRangeEq j M hI
    have := isManifold_depthStratum_of_range_eq (k := j) (M := M) hI (r := k)
    exact isNullSet_image_comp_of_not_isRegularPoint
      (isSmoothEmbedding_subtypeVal_depthStratum_of_range_eq (k := j) (M := M) hI
        (r := k)).contMDiff (by simp) hk hf hs
  refine (IsNullSet.iUnion hstratum).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_iUnion.2 ⟨I.depth x, ⟨x, ModelWithCorners.mem_depthStratum.2 rfl⟩, hx, rfl⟩

/-- The critical values of a `C^k` map from a Lindelöf `C^k` manifold over a region model on `ℝᵈ`
to a finite-dimensional real `C^k` manifold `N` are null when `k > d - dim N` and `k ≥ 1`. -/
theorem _root_.ContMDiff.isNullSet_image_criticalPoints_of_range_eq
    (hf : ContMDiff I J k f) (hI : range I = {z | ∀ i ∈ S, 0 ≤ z i})
    (hk : ((d - finrank ℝ E + 1 : ℕ) : ℕ∞ω) ≤ k) :
    IsNullSet J (f '' {x | ¬ IsRegularPoint I J f x}) :=
  isNullSet_image_of_not_isRegularPoint_of_range_eq hI hk (fun x _ ↦ hf x) fun _ hx ↦ hx

omit [MeasurableSpace E] [BorelSpace E] in
/-- The regular values of a `C^k` map from a Lindelöf `C^k` manifold over a region model on `ℝᵈ`
to a finite-dimensional real `C^k` manifold `N` are dense when `k > d - dim N` and `k ≥ 1`. -/
theorem _root_.ContMDiff.dense_isRegularValue_of_range_eq
    (hf : ContMDiff I J k f) (hI : range I = {z | ∀ i ∈ S, 0 ≤ z i})
    (hk : ((d - finrank ℝ E + 1 : ℕ) : ℕ∞ω) ≤ k) :
    Dense {y | IsRegularValue I J f y} := by
  borelize E
  rw [setOf_isRegularValue_eq_compl_image]
  exact (hf.isNullSet_image_criticalPoints_of_range_eq hI hk).dense_compl

end Region

end TauCeti
