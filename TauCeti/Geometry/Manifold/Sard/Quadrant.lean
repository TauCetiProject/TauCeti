/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sard.Region

/-!
# Sard's theorem for manifolds with corners

For a map from a Lindelöf manifold modelled on the quadrant `𝓡c d` to a finite-dimensional
manifold `N`, possibly with corners, the critical values are chartwise null and the regular values
are dense, under the sharp Sard bound `k > dim M - dim N`, with `k ≥ 1`. These are the quadrant
cases of the Sard theorems over region models in `TauCeti/Geometry/Manifold/Sard/Region.lean`.

## Main results

* `TauCeti.isNullSet_image_of_not_isRegularPoint_quadrant`: a pointwise version for any set of
  critical points.
* `ContMDiff.isNullSet_image_criticalPoints_quadrant`: the critical values are null.
* `ContMDiff.dense_isRegularValue_quadrant`: the regular values are dense.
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

section Quadrant

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant d) M]
  [IsManifold (𝓡c d) k M] [LindelofSpace M] {f : M → N} {s : Set M}

/-- **Sard's theorem for manifolds with corners**, on a set of critical points. Let `M` be a
Lindelöf `C^k` manifold modelled on the quadrant `𝓡c d` and `N` a finite-dimensional real `C^k`
manifold. If `f` is `C^k` at every point of a set `s` of critical points, then `f '' s` is null
when `k > d - dim N` and `k ≥ 1`. -/
theorem isNullSet_image_of_not_isRegularPoint_quadrant
    (hk : ((d - finrank ℝ E + 1 : ℕ) : ℕ∞ω) ≤ k)
    (hf : ∀ x ∈ s, ContMDiffAt (𝓡c d) J k f x)
    (hs : ∀ x ∈ s, ¬ IsRegularPoint (𝓡c d) J f x) : IsNullSet J (f '' s) :=
  isNullSet_image_of_not_isRegularPoint_of_range_eq
    (ModelWithCorners.range_modelWithCornersEuclideanQuadrant_eq d) hk hf hs

/-- The critical values of a `C^k` map from a Lindelöf `C^k` manifold modelled on the quadrant
`𝓡c d` to a finite-dimensional real `C^k` manifold `N` are null when `k > d - dim N` and `k ≥ 1`.
In particular, this holds for every smooth map. -/
theorem _root_.ContMDiff.isNullSet_image_criticalPoints_quadrant
    (hf : ContMDiff (𝓡c d) J k f)
    (hk : ((d - finrank ℝ E + 1 : ℕ) : ℕ∞ω) ≤ k) :
    IsNullSet J (f '' {x | ¬ IsRegularPoint (𝓡c d) J f x}) :=
  isNullSet_image_of_not_isRegularPoint_quadrant hk (fun x _ ↦ hf x) fun _ hx ↦ hx

omit [MeasurableSpace E] [BorelSpace E] in
/-- The regular values of a `C^k` map from a Lindelöf `C^k` manifold modelled on the quadrant
`𝓡c d` to a finite-dimensional real `C^k` manifold `N` are dense when `k > d - dim N` and
`k ≥ 1`. -/
theorem _root_.ContMDiff.dense_isRegularValue_quadrant
    (hf : ContMDiff (𝓡c d) J k f)
    (hk : ((d - finrank ℝ E + 1 : ℕ) : ℕ∞ω) ≤ k) :
    Dense {y | IsRegularValue (𝓡c d) J f y} :=
  hf.dense_isRegularValue_of_range_eq
    (ModelWithCorners.range_modelWithCornersEuclideanQuadrant_eq d) hk

end Quadrant

end TauCeti
