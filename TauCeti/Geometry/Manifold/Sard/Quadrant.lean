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
# Sard's theorem for manifolds with corners

For a map from a Lindelöf manifold modelled on the quadrant `𝓡c d`, the critical values are
chartwise null, and the regular values are dense. The target may have corners and its model may
have any finite dimension. The regularity bound is the sharp Sard bound `k > dim M - dim N`, with
`k ≥ 1`; in particular smooth maps satisfy it.

The proof goes through the depth strata `(𝓡c d).depthStratum M j`, boundaryless `C^k` manifolds of
dimension `d - j` smoothly embedded in `M` (`TauCeti.isSmoothEmbedding_subtypeVal_depthStratum`),
which cover `M`. A critical point of `f` on a stratum is also critical for the restriction of `f`
to that stratum, because the derivative of the restriction factors through the nonsurjective
ambient derivative. The strata are second countable, as subspaces of `M`, which is second countable
being Lindelöf with second-countable chart domains. The boundaryless Sard theorem applies to each
restriction, with the weaker regularity bound `k > d - j - dim N`, and the critical values of `f`
lie in a countable union of null sets.

The converse implication on critical points is false. On `[0, ∞)²`, whose strata are the open
quadrant, the two open half-axes and the origin, the map `(x, y) ↦ x + y` to `ℝ` is regular at the
origin, while its restriction to the origin stratum is critical there.

## Main results

* `TauCeti.isNullSet_image_of_not_isRegularPoint_quadrant`: a pointwise version for any set of
  critical points.
* `ContMDiff.isNullSet_image_criticalPoints_quadrant`: the critical values are null.
* `ContMDiff.dense_isRegularValue_quadrant`: the regular values are dense.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013),
  Theorem 6.10, whose reduction from manifolds with boundary to their interior and boundary is
  carried out here stratum by stratum.
-/

public section

open Function Module Set
open scoped Manifold ContDiff

namespace TauCeti

variable {d : ℕ} {k : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant d) M]
  [IsManifold (𝓡c d) k M] [LindelofSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J k N]
  {f : M → N} {s : Set M}

/-- **Sard's theorem for manifolds with corners**, on a set of critical points. Let `M` be a
Lindelöf `C^k` manifold modelled on the quadrant `𝓡c d` and `N` a finite-dimensional real `C^k`
manifold. If `f` is `C^k` at every point of a set `s` of critical points, then `f '' s` is null
when `k > d - dim N` and `k ≥ 1`. -/
theorem isNullSet_image_of_not_isRegularPoint_quadrant
    (hk : ((d - finrank ℝ E + 1 : ℕ) : ℕ∞ω) ≤ k)
    (hf : ∀ x ∈ s, ContMDiffAt (𝓡c d) J k f x)
    (hs : ∀ x ∈ s, ¬ IsRegularPoint (𝓡c d) J f x) : IsNullSet J (f '' s) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have : IsManifold (𝓡c d) 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.2 hk0)
  have : IsManifold J 1 N := .of_le (ENat.one_le_iff_ne_zero_withTop.2 hk0)
  have := (𝓡c d).secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelof (EuclideanQuadrant d) M
  -- The critical values of `f` on each stratum are critical values of its restriction.
  have hstratum (j : ℕ) : IsNullSet J ((f ∘ Subtype.val) ''
      {x : (𝓡c d).depthStratum M j | (x : M) ∈ s}) := by
    have hinc :=
      (isSmoothEmbedding_subtypeVal_depthStratum (n := d) (M := M) (k := j) (r := k)).contMDiff
    apply isNullSet_image_of_not_isRegularPoint_of_contMDiffAt
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - j))))
      (f := f ∘ (Subtype.val : (𝓡c d).depthStratum M j → M))
      (le_trans (by simp only [finrank_euclideanSpace, Fintype.card_fin]; gcongr; omega) hk)
      (fun x hx ↦ (hf x hx).comp x (hinc x))
    intro x hx hreg
    apply hs x hx
    rw [isRegularPoint_iff, mfderiv_comp x ((hf x hx).mdifferentiableAt hk0)
      ((hinc x).mdifferentiableAt hk0)] at hreg
    exact isRegularPoint_iff.2 (Surjective.of_comp hreg)
  refine (IsNullSet.iUnion hstratum).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_iUnion.2 ⟨(𝓡c d).depth x, ⟨x, ModelWithCorners.mem_depthStratum.2 rfl⟩, hx, rfl⟩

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
    Dense {y | IsRegularValue (𝓡c d) J f y} := by
  borelize E
  rw [setOf_isRegularValue_eq_compl_image]
  exact (hf.isNullSet_image_criticalPoints_quadrant hk).dense_compl

end TauCeti
