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
of the target. These are the finiteness assertions of §3.19 of the
Mordell–Lawrence–Venkatesh roadmap.
-/

public section

open Topology MvPolynomial

namespace ProjectiveSpectrum

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable {R A ι X T : Type*} [CommRing R] [CommSemiring A] [Algebra R A]
  [TopologicalSpace X] {Φ : T → X} {j : X → ProjectiveSpectrum (homogeneousSubmodule ι R)}

/-- A point outside a closed set yields a single positive-degree form that
separates it from that set, expressed in the given coordinates. -/
theorem exists_form_of_coordinates
    (hj : IsInducing j) (v : T → ι → A)
    (hv : ∀ t (p : MvPolynomial ι R) (n : ℕ), p.IsHomogeneous n →
      (p ∈ (j (Φ t)).asHomogeneousIdeal ↔ aeval (v t) p = 0))
    {Z : Set X} (hZ : IsClosed Z)
    {t : T} (ht : Φ t ∉ Z) :
    ∃ (n : ℕ) (p : MvPolynomial ι R), 0 < n ∧ p.IsHomogeneous n ∧
      aeval (v t) p ≠ 0 ∧
      Φ ⁻¹' Z ⊆ {u | aeval (v u) p = 0} := by
  obtain ⟨W, hW, rfl⟩ := hj.isClosed_iff.mp hZ
  let U : TopologicalSpace.Opens (ProjectiveSpectrum (homogeneousSubmodule ι R)) :=
    ⟨Wᶜ, hW.isOpen_compl⟩
  have htU : {j (Φ t)} ⊆ (U : Set _) := Set.singleton_subset_iff.mpr ht
  obtain ⟨n, hn, p, hp, hx, hu⟩ :=
    exists_basicOpen_superset_le (Set.finite_singleton _) htU
  refine ⟨n, p, hn, hp, ?_, ?_⟩
  · exact (hv t p n hp).not.mp ((mem_basicOpen _ _ _).mp
      (hx (Set.mem_singleton _)))
  · intro u huZ
    apply (hv u p n hp).mp
    by_contra h
    exact hu ((mem_basicOpen _ _ _).mpr h) huZ

end

variable {K L ι X T : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [NormedAlgebra K L] [CompleteSpace L] [TopologicalSpace X]
  {c : ℝ} {z : T → L} {Φ : T → X} {j : X → ProjectiveSpectrum (homogeneousSubmodule ι K)}
  (hj : IsInducing j) (F : ι → PowerSeries.IsRestricted.subring (R := K) c)
  (hF : ∀ t (p : MvPolynomial ι K) (n : ℕ), p.IsHomogeneous n →
    (p ∈ (j (Φ t)).asHomogeneousIdeal ↔
      aeval (fun i ↦ (F i : PowerSeries K).evalAt (z t)) p = 0))
variable (hz : ∀ t, ‖z t‖ ≤ c) (hfin : Filter.TendstoCofinite z)
include hj hF hz hfin

/-- A closed set missing any value of a map in restricted coordinates has
only finitely many inverse images. No dimension assumption is needed. -/
theorem finite_preimage_of_restricted_coordinates {Z : Set X} (hZ : IsClosed Z)
    (hne : ¬ Set.range Φ ⊆ Z) : (Φ ⁻¹' Z).Finite := by
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := Set.not_subset.mp hne
  obtain ⟨_, p, _, _, hp, hsub⟩ := exists_form_of_coordinates hj
    (fun t i ↦ (F i : PowerSeries K).evalAt (z t)) hF hZ ht
  exact (PowerSeries.IsRestricted.finite_setOf_aeval_eq_zero F p hz hfin ⟨t, hp⟩).subset hsub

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
theorem finite_preimage_of_restricted_coordinates_of_dim_lt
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

end ProjectiveSpectrum
