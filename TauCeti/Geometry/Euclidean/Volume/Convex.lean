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
`∞` for `k < n` and `0` for `k > n`. For `k = n` it is a Haar measure of `K` in its affine span, and
in an inner product space it is the volume there. The facts on Haar measure in
`TauCeti.Analysis.Convex.Measure.Closure` thus hold for `μHE[k]` in every dimension `k`.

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

namespace Convex

variable {K : Set E}

/-- In the dimension of the affine span of a convex set `K`, where `μHE` is a Haar measure on the
affine span, `closure K` adds a null set to `K`, and `K` has real-valued measure `0` if it is
unbounded. -/
private theorem euclideanHausdorffMeasure_closure_sdiff_and_real_eq_zero (hK : Convex ℝ K) :
    μHE[finrank ℝ (vectorSpan ℝ K)] (closure K \ K) = 0 ∧
      (¬ Bornology.IsBounded K → (μHE[finrank ℝ (vectorSpan ℝ K)] : Measure E).real K = 0) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · simp
  rw [← direction_affineSpan]
  -- `K` is the image of the convex set `S` of its displacements from `c` under `v ↦ c + v`.
  set S := {v : (affineSpan ℝ K).direction | c + (v : E) ∈ K}
  have hS : Convex ℝ S := TauCeti.convex_setOf_add_mem hK
  have hf : Isometry fun v : (affineSpan ℝ K).direction ↦ c + (v : E) :=
    (isometry_add_left c).comp isometry_subtypeVal
  have hfS : (fun v : (affineSpan ℝ K).direction ↦ c + (v : E)) '' S = K :=
    image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x - c, AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ K hx) (subset_affineSpan ℝ K hc)⟩, add_sub_cancel c x⟩
  have hcl := hf.isClosedEmbedding.closure_image_eq S
  rw [hfS] at hcl
  constructor
  · refine measure_mono_null (t := (fun v : (affineSpan ℝ K).direction ↦ c + (v : E)) '' frontier S)
      ?_ ?_
    · rintro _ ⟨hx, hxK⟩
      obtain ⟨v, hv, rfl⟩ := hcl.subset hx
      exact mem_image_of_mem _ ⟨hv, fun hvS ↦ hxK (hfS.subset (mem_image_of_mem _
        (interior_subset hvS)))⟩
    · exact (hf.euclideanHausdorffMeasure_image _).trans (hS.addHaar_frontier _)
  · intro hb
    have h := hS.addHaar_real_eq_zero_of_not_isBounded
      μHE[finrank ℝ (affineSpan ℝ K).direction] fun h ↦
        hb (hfS ▸ hf.lipschitzWith.isBounded_image h)
    rwa [measureReal_def, ← hf.euclideanHausdorffMeasure_image, hfS, ← measureReal_def] at h

/-- The closure of a convex set has the same Euclidean Hausdorff measure as the set, in every
dimension. In the dimension of the affine span this holds because the relative frontier is null. -/
theorem euclideanHausdorffMeasure_closure (hK : Convex ℝ K) (k : ℕ) :
    μHE[k] (closure K) = μHE[k] K := by
  rcases lt_or_ge k (finrank ℝ (vectorSpan ℝ K)) with hk | hk
  · have htop := hK.euclideanHausdorffMeasure_eq_top_of_lt_finrank_vectorSpan hk
    rw [htop, ← top_le_iff, ← htop]
    exact measure_mono subset_closure
  have hnull : μHE[k] (closure K \ K) = 0 := by
    have h := hK.euclideanHausdorffMeasure_closure_sdiff_and_real_eq_zero.1
    rcases hk.eq_or_lt with rfl | hk
    · exact h
    · exact (euclideanHausdorffMeasure_zero_or_top hk _).resolve_right (by simp [h])
  exact (measure_mono_ae (ae_subset.2 hnull)).antisymm (measure_mono subset_closure)

/-- An unbounded convex set has Euclidean Hausdorff measure `0` or `∞` in every dimension, so its
real-valued measure is `0`. -/
theorem euclideanHausdorffMeasure_real_eq_zero_of_not_isBounded (hK : Convex ℝ K)
    (hb : ¬ Bornology.IsBounded K) (k : ℕ) : (μHE[k] : Measure E).real K = 0 := by
  rcases lt_trichotomy k (finrank ℝ (vectorSpan ℝ K)) with hk | rfl | hk
  · rw [measureReal_def, hK.euclideanHausdorffMeasure_eq_top_of_lt_finrank_vectorSpan hk,
      ENNReal.toReal_top]
  · exact hK.euclideanHausdorffMeasure_closure_sdiff_and_real_eq_zero.2 hb
  · rw [measureReal_def, TauCeti.euclideanHausdorffMeasure_eq_zero_of_finrank_vectorSpan_lt hk,
      ENNReal.toReal_zero]

end Convex
