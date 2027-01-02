/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.HyperplaneArrangement.Zaslavsky
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Affine.AsymptoticCone
import TauCeti.Analysis.Convex.Recession.Basic
import TauCeti.Combinatorics.HyperplaneArrangement.Delete
import TauCeti.LinearAlgebra.Matrix.Dual.Basic

/-!
# Relatively bounded regions and the deletion of a hyperplane

Let `A` be an arrangement in `d → ℝ` and `i₀` an index, and let the rank of `A` be the dimension of
the span of its normals. A region of `A` is relatively bounded if it meets that span in a bounded
set. This file treats two degenerate cases of the deletion of `i₀`, in which the relatively bounded
regions of `A` are described without the restriction of `A` to the hyperplane of `i₀`. No finiteness
of the arrangement is needed.

* If another index has the same hyperplane as `i₀`, then `A` and `A ∖ i₀` have the same relatively
  bounded regions.
* If deleting `i₀` lowers the rank, then `A` has no relatively bounded region: some direction in the
  span of the normals is parallel to every hyperplane except that of `i₀`, so each region contains a
  ray in this direction.

## Main results

* `TauCeti.Arrangement.relativelyBoundedRegions_delete_of_hyperplane_eq`: deleting a repeated
  hyperplane keeps the relatively bounded regions.
* `TauCeti.Arrangement.relativelyBoundedRegions_eq_empty_of_finrank_lt`: if deleting some hyperplane
  lowers the rank, no region is relatively bounded.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Lemma 3.11.6.
* The statement about the rank is `Arrangement.numRelBoundedRegions_eq_zero` of
  `EnumerativeCombinatorics/HyperplaneArrangement/Regions.lean` in
  https://github.com/AxiomMath/EnumerativeCombinatorics (commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache 2.0), for finite arrangements; the proof here
  also moves along a direction parallel to all hyperplanes but one.
-/

public section

open Submodule

namespace TauCeti.Arrangement

variable {ι d : Type*} [Fintype d] (A : Arrangement ℝ ι d)

/-- Deleting a hyperplane that another index repeats does not change the relatively bounded
regions. -/
theorem relativelyBoundedRegions_delete_of_hyperplane_eq {i₀ i : ι} (hi : i ≠ i₀)
    (h : A.hyperplane i = A.hyperplane i₀) :
    (A.delete i₀).relativelyBoundedRegions = A.relativelyBoundedRegions := by
  ext R
  simp only [mem_relativelyBoundedRegions_iff, A.regions_delete_of_hyperplane_eq hi h,
    A.span_normal_delete_of_hyperplane_eq hi h]

/-- If deleting one hyperplane lowers the rank, the dimension of the span of the normals, then no
region is relatively bounded. -/
theorem relativelyBoundedRegions_eq_empty_of_finrank_lt {i₀ : ι}
    (h : Module.finrank ℝ (span ℝ (Set.range (A.delete i₀).normal)) <
      Module.finrank ℝ (span ℝ (Set.range A.normal))) :
    A.relativelyBoundedRegions = ∅ := by
  classical
  -- A vector `k` in the span of the normals, orthogonal to all of them except that of `i₀`.
  obtain ⟨f, hf₀, hf⟩ := exists_le_ker_of_notMem (A.finrank_span_normal_delete_lt_iff.1 h)
  obtain ⟨k, hkW, hkf⟩ :=
    TauCeti.exists_mem_span_range_forall_dotProduct_eq A.normal ((dotProductEquiv ℝ d).symm f)
  replace hkf (i : ι) : A.normal i ⬝ᵥ k = f (A.normal i) := by
    rw [hkf, dotProduct_comm, ← dotProductEquiv_apply_apply, LinearEquiv.apply_symm_apply]
  have hk₀ : A.normal i₀ ⬝ᵥ k ≠ 0 := by rwa [hkf]
  have hk (i : ι) (hi : i ≠ i₀) : A.normal i ⬝ᵥ k = 0 :=
    (hkf i).trans (hf (subset_span ⟨⟨i, hi⟩, A.delete_normal i₀ ⟨i, hi⟩⟩))
  refine Set.eq_empty_of_forall_notMem fun R hR ↦ ?_
  obtain ⟨hR, hb⟩ := (A.mem_relativelyBoundedRegions_iff).1 hR
  obtain ⟨p, hpR, hpW⟩ := inter_span_normal_nonempty_of_mem_regions hR
  have hp := subset_complement_of_mem_regions hR hpR
  set e := A.normal i₀ ⬝ᵥ p - A.offset i₀ with he
  have he₀ : e ≠ 0 := sub_ne_zero.2 (mem_complement.1 hp i₀)
  -- The ray from `p` in the direction `u` pointing away from the hyperplane of `i₀` stays in `R`.
  let u := (e / (A.normal i₀ ⬝ᵥ k)) • k
  have hray (t : ℝ) (ht : 0 ≤ t) : p + t • u ∈ R ∩ (span ℝ (Set.range A.normal) : Set (d → ℝ)) := by
    refine ⟨?_, add_mem hpW (smul_mem _ _ (smul_mem _ _ hkW))⟩
    rw [eq_connectedComponentIn_of_mem_regions hR hpR, mem_connectedComponentIn_complement_iff hp]
    intro i
    by_cases hi : i = i₀
    · subst hi
      have : A.normal i ⬝ᵥ (p + t • u) - A.offset i = (1 + t) * e := by
        simp only [u, dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hk₀, he]
        ring
      rw [this, sign_mul, sign_pos (by positivity), one_mul]
    · simp [u, hk i hi]
  have hu : u = 0 := by
    simpa using isBounded_iff_asymptoticCone_subset_singleton.1 hb
      (TauCeti.mem_asymptoticCone_of_forall_add_smul_mem hray)
  have hk' : k ≠ 0 := by
    rintro rfl
    exact hk₀ (dotProduct_zero _)
  exact smul_ne_zero (div_ne_zero he₀ hk₀) hk' hu

end TauCeti.Arrangement
