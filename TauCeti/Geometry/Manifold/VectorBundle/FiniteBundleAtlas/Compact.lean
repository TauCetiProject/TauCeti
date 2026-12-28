/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic

/-!
# Compact subsets of the total space in the charts of a finite bundle atlas

Let `A` be a finite bundle atlas of a fibre bundle `V` with normed model fibre `F`. The readings
`A.coord i u y ∈ F` of a section `u` in the charts of `A` are the second components of the bundle
trivializations of `A` at the values of `u`. If the values of `u` lie in a compact subset `K` of the
total space, these readings are bounded by a constant depending only on `K`: the trivialization of
chart `i` is continuous on the part of `K` over the closure of the chart domain, which is compact.

## Main results

* `TauCeti.FiniteBundleAtlas.exists_forall_norm_coord_le`: the readings are bounded.
-/

public section

open Bundle Set

namespace TauCeti.FiniteBundleAtlas

variable {E : Type*} [TopologicalSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

/-- **The readings of the vectors in a compact set are bounded.** Let `K` be a compact subset of the
total space of `V`. There is a constant `δ ≥ 0` with `‖A.coord i u y‖ ≤ δ` for every section `u` of
`V` with values in `K`, every chart `i` and every `y` in the image of chart `i`. -/
theorem exists_forall_norm_coord_le (A : FiniteBundleAtlas E M F V)
    {K : Set (TotalSpace F V)} (hK : IsCompact K) :
    ∃ δ, 0 ≤ δ ∧ ∀ u : ∀ x, V x, (∀ x, TotalSpace.mk' F x (u x) ∈ K) →
      ∀ i, ∀ y ∈ A.image i, ‖A.coord i u y‖ ≤ δ := by
  have h (i : Fin A.n) : ∃ δ, ∀ z ∈ K, z.proj ∈ A.dom i → ‖(A.triv i z).2‖ ≤ δ := by
    have hc : IsCompact (K ∩ TotalSpace.proj ⁻¹' closure (A.dom i)) :=
      hK.inter_right (isClosed_closure.preimage (FiberBundle.continuous_proj F V))
    have hcont : ContinuousOn (fun z ↦ (A.triv i z).2)
        (K ∩ TotalSpace.proj ⁻¹' closure (A.dom i)) :=
      continuous_snd.comp_continuousOn ((A.triv i).continuousOn.mono fun z hz ↦
        (A.triv i).mem_source.2 (A.closure_dom_subset_baseSet i hz.2))
    obtain ⟨δ, hδ⟩ := hc.exists_bound_of_continuousOn hcont
    exact ⟨δ, fun z hz hzi ↦ hδ z ⟨hz, subset_closure hzi⟩⟩
  choose δ hδ using h
  refine ⟨∑ i, |δ i|, Finset.sum_nonneg fun i _ ↦ abs_nonneg _, fun u hu i y hy ↦ ?_⟩
  rw [A.coord_def]
  exact ((hδ i _ (hu _) (A.symm_mem_dom hy)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i ↦ |δ i|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i))

end TauCeti.FiniteBundleAtlas
