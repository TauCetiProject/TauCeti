/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Geometry.Euclidean.Volume.Measure
import TauCeti.Analysis.Convex.Measure
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Closures of convex sets, unbounded convex sets, and their measures

The frontier of a convex set is null for every additive Haar measure (`Convex.addHaar_frontier`),
and a convex set with interior points has finite measure only if it is bounded
(`MeasureTheory.Measure.isBounded_iff_measure_ne_top_of_convex`). This file draws two consequences
that reduce statements about the volume of convex sets to compact convex sets: a convex set may be
replaced by its closure, and an unbounded convex set has measure `0` or `∞`, hence real-valued
measure `0`. Both are also given for a convex subset of an affine subspace `A` of a real inner
product space, with the Euclidean Hausdorff measure `μHE[k]` of the dimension `k` of `A`, which is
volume on `A`.

## Main results

* `Convex.addHaar_closure_add`: `μ (closure s + t) = μ (s + t)` for convex `s` and `t`.
* `Convex.addHaar_real_eq_zero_of_not_isBounded`: `μ.real s = 0` for unbounded convex `s`.
* `Convex.euclideanHausdorffMeasure_closure_of_subset_affineSubspace`:
  `μHE[k] (closure K) = μHE[k] K` for convex `K ⊆ A`.
* `Convex.euclideanHausdorffMeasure_real_eq_zero_of_subset_affineSubspace_of_not_isBounded`:
  `μHE[k].real K = 0` for unbounded convex `K ⊆ A`.
-/

public section

open MeasureTheory Module Set
open scoped Pointwise

namespace Convex

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {s t : Set E}

/-- Replacing a convex set `s` by its closure does not change the Haar measure of its Minkowski
sum with a convex set `t`. -/
theorem addHaar_closure_add (hs : Convex ℝ s) (ht : Convex ℝ t) :
    μ (closure s + t) = μ (s + t) := by
  refine le_antisymm ?_ (measure_mono (add_subset_add_right subset_closure))
  rw [← measure_closure_of_null_frontier ((hs.add ht).addHaar_frontier μ)]
  refine measure_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact map_mem_closure₂ continuous_add hx (subset_closure hy) fun _ ha _ hb ↦ add_mem_add ha hb

/-- An unbounded convex set has Haar measure `0` or `∞`, so its real-valued measure is `0`. -/
theorem addHaar_real_eq_zero_of_not_isBounded (hs : Convex ℝ s) (hb : ¬ Bornology.IsBounded s) :
    μ.real s = 0 := by
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff, hs.addHaar_eq_zero_iff_interior_eq_empty]
  refine (interior s).eq_empty_or_nonempty.imp_right fun hi ↦ ?_
  by_contra hfin
  exact hb ((μ.isBounded_iff_measure_ne_top_of_convex hs hi).2 hfin)

end Haar

section AffineSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
  {A : AffineSubspace ℝ E}

/-- The directions `v` of `A` with `v +ᵥ q` in a convex set form a convex set. -/
private theorem preimage_coe_vadd [Nonempty A] (hK : Convex ℝ K) (q : A) :
    Convex ℝ ((fun v : A.direction ↦ ((v +ᵥ q : A) : E)) ⁻¹' K) := by
  convert (hK.translate_preimage_left (q : E)).linear_preimage A.direction.subtype using 1
  ext v
  simp only [mem_preimage, AffineSubspace.coe_vadd, vadd_eq_add, Submodule.subtype_apply]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ A.direction]

/-- The closure of a convex subset `K` of an affine subspace `A` has the same Euclidean Hausdorff
measure as `K`, in the dimension of `A`: the relative frontier of `K` is null. -/
theorem euclideanHausdorffMeasure_closure_of_subset_affineSubspace (hK : Convex ℝ K)
    (hKA : K ⊆ A) :
    μHE[finrank ℝ A.direction] (closure K) = μHE[finrank ℝ A.direction] K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp
  have hclA : closure K ⊆ A := closure_minimal hKA A.isClosed_of_finiteDimensional
  lift q to A using hKA hq
  have : Nonempty A := ⟨q⟩
  have h := measure_closure_of_null_frontier ((hK.preimage_coe_vadd q).addHaar_frontier volume)
  rwa [(A.isometry_coe_vadd q).isEmbedding.closure_eq_preimage_closure_image,
    image_preimage_eq_of_subset (hKA.trans (A.range_coe_vadd q).symm.subset),
    A.volume_preimage_coe_vadd q, A.volume_preimage_coe_vadd q, inter_eq_left.2 hKA,
    inter_eq_left.2 hclA] at h

/-- An unbounded convex subset `K` of an affine subspace `A` has Euclidean Hausdorff measure `0`
or `∞` in the dimension of `A`, so its real-valued measure is `0`. -/
theorem euclideanHausdorffMeasure_real_eq_zero_of_subset_affineSubspace_of_not_isBounded
    (hK : Convex ℝ K) (hKA : K ⊆ A) (hb : ¬ Bornology.IsBounded K) :
    (μHE[finrank ℝ A.direction] : Measure E).real K = 0 := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp
  lift q to A using hKA hq
  have : Nonempty A := ⟨q⟩
  have h := (hK.preimage_coe_vadd q).addHaar_real_eq_zero_of_not_isBounded volume fun h ↦ hb <| by
    simpa only [image_preimage_eq_of_subset (hKA.trans (A.range_coe_vadd q).symm.subset)] using
      (A.isometry_coe_vadd q).lipschitzWith.isBounded_image h
  rwa [measureReal_def, A.volume_preimage_coe_vadd q, inter_eq_left.2 hKA, ← measureReal_def] at h

end AffineSubspace

end Convex
