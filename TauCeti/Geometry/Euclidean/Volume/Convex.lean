/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Measure.Closure
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Euclidean Hausdorff measures of convex sets

Let `K` be a nonempty convex set in a finite-dimensional real normed space, and let `n` be the
dimension of its affine span. In the coordinates of its affine span, `K` is a convex set with
interior points in an `n`-dimensional space, so its Hausdorff dimension is `n`
(`Real.Convex.dimH_eq_finrank_vectorSpan`). The Euclidean Hausdorff measure `μHE[k] K` is therefore
`∞` for `k < n` and `0` for `k > n`. In an inner product space it is, for `k = n`, the volume of `K`
in its affine span. The facts on volume in `TauCeti.Analysis.Convex.Measure.Closure` thus hold for
`μHE[k]` in every dimension `k`.

## Main results

* `TauCeti.euclideanHausdorffMeasure_eq_zero_of_finrank_vectorSpan_lt`: `μHE[k] s = 0` for every set
  `s` whose affine span has dimension less than `k`.
* `Convex.euclideanHausdorffMeasure_eq_top_of_lt_finrank_vectorSpan`: `μHE[k] K = ∞` if the
  affine span of `K` has dimension greater than `k`.
* `Convex.euclideanHausdorffMeasure_closure`: `μHE[k] (closure K) = μHE[k] K`.
* `Convex.euclideanHausdorffMeasure_real_eq_zero_of_not_isBounded`: `μHE[k].real K = 0` if `K` is
  unbounded.
-/

public section

open MeasureTheory Measure Module Set
open scoped NNReal

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A set has Euclidean Hausdorff measure `0` in every dimension above the dimension of its affine
span. -/
theorem TauCeti.euclideanHausdorffMeasure_eq_zero_of_finrank_vectorSpan_lt {s : Set E} {k : ℕ}
    (hk : finrank ℝ (vectorSpan ℝ s) < k) : μHE[k] s = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hdim : dimH (affineSpan ℝ s : Set E) < (k : ℝ≥0) := by
    rw [Real.Convex.dimH_eq_finrank_vectorSpan (AffineSubspace.convex _)
      (hne.mono (subset_affineSpan ℝ s)), ← AffineSubspace.direction_eq_vectorSpan,
      direction_affineSpan]
    exact_mod_cast hk
  have h := hausdorffMeasure_of_dimH_lt hdim
  rw [NNReal.coe_natCast] at h
  exact euclideanHausdorffMeasure_eq_zero_iff.2 (measure_mono_null (subset_affineSpan ℝ s) h)

/-- A convex set has Euclidean Hausdorff measure `∞` in every dimension below the
dimension of its affine span. -/
theorem Convex.euclideanHausdorffMeasure_eq_top_of_lt_finrank_vectorSpan {K : Set E}
    (hK : Convex ℝ K) {k : ℕ} (hk : k < finrank ℝ (vectorSpan ℝ K)) : μHE[k] K = ⊤ := by
  have hne : K.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at hk
    exact k.not_lt_zero hk
  have hdim : (k : ℝ≥0) < dimH K := by
    rw [Real.Convex.dimH_eq_finrank_vectorSpan hK hne]
    exact_mod_cast hk
  have h := hausdorffMeasure_of_lt_dimH hdim
  rw [NNReal.coe_natCast] at h
  by_contra htop
  exact (euclideanHausdorffMeasure_lt_top_iff.1 (lt_top_iff_ne_top.2 htop)).ne h

end NormedSpace

namespace Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

/-- A convex set is the isometric image of a convex set in the direction of its affine span. -/
private theorem exists_isometry_image_eq (hK : Convex ℝ K) :
    ∃ (f : (affineSpan ℝ K).direction → E) (S : Set (affineSpan ℝ K).direction),
      Isometry f ∧ Convex ℝ S ∧ f '' S = K := by
  rcases K.eq_empty_or_nonempty with hK₀ | ⟨c, hc⟩
  · exact ⟨_, ∅, isometry_subtypeVal, convex_empty, by rw [hK₀, image_empty]⟩
  refine ⟨fun v ↦ c + v, {v | c + (v : E) ∈ K}, (isometry_add_left c).comp isometry_subtypeVal,
    TauCeti.convex_setOf_add_mem hK, (image_subset_iff.2 fun _ hv ↦ hv).antisymm fun x hx ↦ ?_⟩
  have hxc : x - c ∈ (affineSpan ℝ K).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hx) (subset_affineSpan ℝ K hc)
  exact ⟨⟨x - c, hxc⟩, by simpa using hx, add_sub_cancel c x⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The closure of a convex set has the same Euclidean Hausdorff measure as the set, in every
dimension. In the dimension of the affine span this holds because the relative frontier is null. -/
theorem euclideanHausdorffMeasure_closure (hK : Convex ℝ K) (k : ℕ) :
    μHE[k] (closure K) = μHE[k] K := by
  rcases lt_or_ge k (finrank ℝ (vectorSpan ℝ K)) with hk | hk
  · have htop := hK.euclideanHausdorffMeasure_eq_top_of_lt_finrank_vectorSpan hk
    rw [htop, ← top_le_iff, ← htop]
    exact measure_mono subset_closure
  obtain ⟨f, S, hf, hS, hfS⟩ := hK.exists_isometry_image_eq
  -- `closure K` adds to `K` the image of a subset of the null frontier of `S`.
  have hnull : μHE[k] (closure K \ K) = 0 := by
    refine measure_mono_null (t := f '' frontier S) ?_ ?_
    · have hcl : closure K = f '' closure S := by rw [← hf.isClosedEmbedding.closure_image_eq, hfS]
      exact (sdiff_subset_sdiff hcl.subset hfS.subset).trans <|
        (image_sdiff hf.injective _ _).symm.subset.trans
          (image_mono (sdiff_subset_sdiff_right interior_subset))
    · rw [hf.euclideanHausdorffMeasure_image]
      exact TauCeti.euclideanHausdorffMeasure_eq_zero_of_volume_eq_zero (hS.addHaar_frontier volume)
        (by rwa [direction_affineSpan])
  exact (measure_mono_ae (ae_subset.2 hnull)).antisymm (measure_mono subset_closure)

/-- An unbounded convex set has Euclidean Hausdorff measure `0` or `∞` in every dimension, so its
real-valued measure is `0`. -/
theorem euclideanHausdorffMeasure_real_eq_zero_of_not_isBounded (hK : Convex ℝ K)
    (hb : ¬ Bornology.IsBounded K) (k : ℕ) : (μHE[k] : Measure E).real K = 0 := by
  rcases lt_trichotomy k (finrank ℝ (vectorSpan ℝ K)) with hk | rfl | hk
  · rw [measureReal_def, hK.euclideanHausdorffMeasure_eq_top_of_lt_finrank_vectorSpan hk,
      ENNReal.toReal_top]
  · obtain ⟨f, S, hf, hS, hfS⟩ := hK.exists_isometry_image_eq
    have h := hS.addHaar_real_eq_zero_of_not_isBounded volume fun h ↦
      hb (hfS ▸ hf.lipschitzWith.isBounded_image h)
    rwa [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, measureReal_def,
      ← hf.euclideanHausdorffMeasure_image, hfS, ← measureReal_def, direction_affineSpan] at h
  · rw [measureReal_def, TauCeti.euclideanHausdorffMeasure_eq_zero_of_finrank_vectorSpan_lt hk,
      ENNReal.toReal_zero]

end Convex
