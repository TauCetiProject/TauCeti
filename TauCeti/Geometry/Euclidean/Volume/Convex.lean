/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Measure
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Euclidean Hausdorff measures of convex sets

Let `K` be a nonempty convex set in a finite-dimensional real normed space, and let `n` be the
dimension of its affine span. In the coordinates of its affine span, `K` is a convex set with
interior points in an `n`-dimensional space, so its Hausdorff dimension is `n`
(`Real.Convex.dimH_eq_finrank_vectorSpan`). The Euclidean Hausdorff measure `μHE[k] K` is therefore
`∞` for `k < n` and `0` for `k > n`. For `k = n` it is a Haar measure of `K` in its affine span, and
in an inner product space it is the volume there. Passing to the closure therefore does not change
`μHE[k] K`, and `μHE[k].real K = 0` for unbounded `K`, in every dimension `k`, as for Haar measures
(`Convex.addHaar_closure_add`, `Convex.addHaar_real_eq_zero_of_not_isBounded`).

## Main results

* `TauCeti.euclideanHausdorffMeasure_eq_zero_of_finrank_vectorSpan_lt`: `μHE[k] s = 0` for every set
  `s` whose affine span has dimension less than `k`.
* `Convex.euclideanHausdorffMeasure_eq_top_of_lt_finrank_vectorSpan`: `μHE[k] K = ∞` if the
  affine span of `K` has dimension greater than `k`.
* `Convex.euclideanHausdorffMeasure_intrinsicFrontier`: the relative frontier of `K` is null for
  `μHE[k]` if the affine span of `K` has dimension at most `k`.
* `Convex.euclideanHausdorffMeasure_closure`: `μHE[k] (closure K) = μHE[k] K`.
* `Convex.euclideanHausdorffMeasure_real_eq_zero_of_not_isBounded`: `μHE[k].real K = 0` if `K` is
  unbounded.
-/

public section

open MeasureTheory Measure Module Set
open scoped NNReal

section Displacements

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : AffineSubspace ℝ E} {c : E}
  {t : Set E}

/-- Adding a point `c` to the directions of an affine subspace is an isometry. -/
private theorem isometry_add_coe_direction (A : AffineSubspace ℝ E) (c : E) :
    Isometry fun v : A.direction ↦ c + (v : E) :=
  (isometry_add_left c).comp isometry_subtypeVal

/-- Adding a point `c` of an affine subspace `A` to the directions of `A` carries the displacements
from `c` into a subset `t` of `A` onto `t`. -/
private theorem image_setOf_add_mem (hc : c ∈ A) (ht : t ⊆ A) :
    (fun v : A.direction ↦ c + (v : E)) '' {v : A.direction | c + (v : E) ∈ t} = t :=
  image_preimage_eq_of_subset fun x hx ↦
    ⟨⟨x - c, AffineSubspace.vsub_mem_direction (ht hx) hc⟩, add_sub_cancel c x⟩

/-- The displacements from a point `c` of an affine subspace `A` into a subset `t` of `A` have the
Euclidean Hausdorff measure of `t`, in every dimension. -/
private theorem euclideanHausdorffMeasure_setOf_add_mem [MeasurableSpace E] [BorelSpace E]
    (hc : c ∈ A) (ht : t ⊆ A) (k : ℕ) :
    μHE[k] {v : A.direction | c + (v : E) ∈ t} = μHE[k] t := by
  rw [← (isometry_add_coe_direction A c).euclideanHausdorffMeasure_image,
    image_setOf_add_mem hc ht]

end Displacements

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

/-- **The relative frontier of a convex set is null** for the Euclidean Hausdorff measure in the
dimension of its affine span, and in every higher dimension. This is `Convex.addHaar_frontier`
inside the affine span. -/
theorem euclideanHausdorffMeasure_intrinsicFrontier (hK : Convex ℝ K) {k : ℕ}
    (hk : finrank ℝ (vectorSpan ℝ K) ≤ k) : μHE[k] (intrinsicFrontier ℝ K) = 0 := by
  have h : μHE[finrank ℝ (vectorSpan ℝ K)] (intrinsicFrontier ℝ K) = 0 := by
    rcases K.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · simp
    -- In the displacements from `c`, the relative frontier is the frontier.
    rw [← direction_affineSpan, ← euclideanHausdorffMeasure_setOf_add_mem
      (subset_affineSpan ℝ K hc)
      (intrinsicFrontier_subset_intrinsicClosure.trans intrinsicClosure_subset_affineSpan)]
    simp only [TauCeti.add_mem_intrinsicFrontier_iff, ofPred_mem_eq]
    exact (TauCeti.convex_setOf_add_mem hK).addHaar_frontier _
  rcases hk.eq_or_lt with rfl | hk
  · exact h
  · exact (euclideanHausdorffMeasure_zero_or_top hk _).resolve_right (by simp [h])

/-- The closure of a convex set has the same Euclidean Hausdorff measure as the set, in every
dimension. From the dimension of the affine span on, this holds because the relative frontier is
null. -/
theorem euclideanHausdorffMeasure_closure (hK : Convex ℝ K) (k : ℕ) :
    μHE[k] (closure K) = μHE[k] K := by
  rcases lt_or_ge k (finrank ℝ (vectorSpan ℝ K)) with hk | hk
  · have htop := hK.euclideanHausdorffMeasure_eq_top_of_lt_finrank_vectorSpan hk
    rw [htop, ← top_le_iff, ← htop]
    exact measure_mono subset_closure
  have hsub : closure K \ K ⊆ intrinsicFrontier ℝ K := by
    rw [← closure_sdiff_intrinsicInterior]
    exact sdiff_subset_sdiff_right intrinsicInterior_subset
  have hnull := measure_mono_null hsub (hK.euclideanHausdorffMeasure_intrinsicFrontier hk)
  exact (measure_mono_ae (ae_subset.2 hnull)).antisymm (measure_mono subset_closure)

/-- An unbounded convex set has Euclidean Hausdorff measure `0` or `∞` in every dimension, so its
real-valued measure is `0`. -/
theorem euclideanHausdorffMeasure_real_eq_zero_of_not_isBounded (hK : Convex ℝ K)
    (hb : ¬ Bornology.IsBounded K) (k : ℕ) : (μHE[k] : Measure E).real K = 0 := by
  rcases lt_trichotomy k (finrank ℝ (vectorSpan ℝ K)) with hk | rfl | hk
  · rw [measureReal_def, hK.euclideanHausdorffMeasure_eq_top_of_lt_finrank_vectorSpan hk,
      ENNReal.toReal_top]
  · rcases K.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · simp
    have hcA := subset_affineSpan ℝ K hc
    have hKA := subset_affineSpan ℝ K
    have h := (TauCeti.convex_setOf_add_mem (c := c) hK).addHaar_real_eq_zero_of_not_isBounded
      μHE[finrank ℝ (affineSpan ℝ K).direction] fun h ↦ hb <| image_setOf_add_mem hcA hKA ▸
        (isometry_add_coe_direction _ c).lipschitzWith.isBounded_image h
    rwa [measureReal_def, euclideanHausdorffMeasure_setOf_add_mem hcA hKA, ← measureReal_def,
      direction_affineSpan] at h
  · rw [measureReal_def, TauCeti.euclideanHausdorffMeasure_eq_zero_of_finrank_vectorSpan_lt hk,
      ENNReal.toReal_zero]

end Convex
