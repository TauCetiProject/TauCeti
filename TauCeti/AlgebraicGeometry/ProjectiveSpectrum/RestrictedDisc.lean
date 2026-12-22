/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Restricted.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.Topology.KrullDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet

/-!
# Intersections of a restricted analytic arc with projective closed sets

If a map into a projective variety has homogeneous coordinates given by
restricted series in a single disc parameter with finite fibres, every
closed set missing a point of the image has finite preimage. This also
applies to closed subsets of smaller dimension in any continuous projection
of the target.

This abstracts the argument after Lemma 3.3 in Lawrence and Venkatesh.
They use a dimension inequality to put the preimage in a proper analytic
subset. Here a homogeneous form separating one image point from the closed
set gives a nonzero restricted series in one variable. Strassmann's theorem
bounds its zeros, and the finite fibres give finiteness of the preimage.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  [arXiv:1807.02721v3](https://arxiv.org/abs/1807.02721v3), §3.4, p. 19, after Lemma 3.3.
-/

public section

open Topology MvPolynomial

namespace TauCeti.ProjectiveSpectrum

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K L ι X T : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [NormedAlgebra K L] [CompleteSpace L] [TopologicalSpace X]
  {c : ℝ} {z : T → L} {Φ : T → X} {j : X → ProjectiveSpectrum (homogeneousSubmodule ι K)}
  (hj : IsInducing j) (F : ι → PowerSeries.IsRestricted.subring (R := K) c)
  (hF : ∀ t (p : MvPolynomial ι K) (n : ℕ), p.IsHomogeneous n →
    (p ∈ (j (Φ t)).asHomogeneousIdeal ↔
      aeval (fun i ↦ (F i : PowerSeries K).evalAt (z t)) p = 0))
variable (hz : ∀ t, ‖z t‖ ≤ c) (hfin : Filter.TendstoCofinite z)
include hj hF hz hfin

/-- A closed set that misses some point of the image has finite preimage `Φ ⁻¹' Z`
in the parameter space. No dimension assumption is needed. -/
theorem finite_preimage_of_restricted_coordinates {Z : Set X} (hZ : IsClosed Z)
    (hne : ¬ Set.range Φ ⊆ Z) : (Φ ⁻¹' Z).Finite := by
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := Set.not_subset.mp hne
  obtain ⟨_, p, _, _, hp, hsub⟩ :=
    exists_isHomogeneous_aeval_ne_zero_and_preimage_subset hj
      (fun t i ↦ (F i : PowerSeries K).evalAt (z t)) hF hZ ht
  have hzeros := TauCeti.PowerSeries.IsRestricted.finite_setOf_aeval_eq_zero F p hz hfin ⟨t, hp⟩
  exact hzeros.subset hsub

/-- Every infinite subfamily of the parameter space gives the same
Zariski closure of the image as the entire family. -/
theorem closure_image_eq_of_restricted_coordinates {s : Set T} (hs : s.Infinite) :
    closure (Φ '' s) = closure (Set.range Φ) := by
  refine le_antisymm (closure_mono (Set.image_subset_range _ _))
    (closure_minimal ?_ isClosed_closure)
  by_contra h
  have hf := finite_preimage_of_restricted_coordinates hj F hF hz hfin isClosed_closure h
  exact hs (hf.subset fun t ht ↦ subset_closure (Set.mem_image_of_mem Φ ht))

/-- The inverse image of a closed set of smaller dimension than the
closure of the projected image is finite. Taking the identity projection
recovers the dimension criterion on the original target. -/
theorem finite_preimage_of_restricted_coordinates_of_topologicalKrullDim_lt
    {Y : Type*} [TopologicalSpace Y] {π : X → Y} (hπ : Continuous π)
    {Z : Set Y} (hZ : IsClosed Z)
    (hd : topologicalKrullDim Z < topologicalKrullDim (closure (Set.range (π ∘ Φ)))) :
    ((π ∘ Φ) ⁻¹' Z).Finite := by
  apply finite_preimage_of_restricted_coordinates hj F hF hz hfin (hZ.preimage hπ)
  intro h
  have hc : closure (Set.range (π ∘ Φ)) ⊆ Z := by
    refine closure_minimal ?_ hZ
    rintro _ ⟨t, rfl⟩
    exact h ⟨t, rfl⟩
  exact hd.not_ge (IsEmbedding.inclusion hc).isInducing.topologicalKrullDim_le

end TauCeti.ProjectiveSpectrum
