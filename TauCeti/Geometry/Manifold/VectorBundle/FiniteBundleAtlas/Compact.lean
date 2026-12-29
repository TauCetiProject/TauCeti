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
Conversely, if the model fibre is proper, the sections whose readings are bounded take their values
in a compact set: the union of the images, under the inverse trivializations, of the products of the
closures of the chart domains with closed balls of `F`.

## Main results

* `TauCeti.FiniteBundleAtlas.exists_forall_norm_coord_le`: the readings are bounded.
* `TauCeti.FiniteBundleAtlas.exists_isCompact_forall_mem_of_norm_coord_le`: the converse.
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

/-- **Sections with bounded readings take values in a compact set.** Let the model fibre `F` be
proper. For constants `C i` there is a compact subset of the total space of `V` which contains the
values of every section `u` of `V` with `‖A.coord i u y‖ ≤ C i` for every chart `i` and every `y` in
the image of chart `i`. This is a converse of
`TauCeti.FiniteBundleAtlas.exists_forall_norm_coord_le`. -/
theorem exists_isCompact_forall_mem_of_norm_coord_le [ProperSpace F]
    (A : FiniteBundleAtlas E M F V) (C : Fin A.n → ℝ) :
    ∃ K : Set (TotalSpace F V), IsCompact K ∧ ∀ u : ∀ x, V x,
      (∀ i, ∀ y ∈ A.image i, ‖A.coord i u y‖ ≤ C i) → ∀ x, TotalSpace.mk' F x (u x) ∈ K := by
  refine ⟨⋃ i, (A.triv i).toOpenPartialHomeomorph.symm ''
      (closure (A.dom i) ×ˢ Metric.closedBall 0 (C i)),
    isCompact_iUnion fun i ↦
      ((A.isCompact_closure_dom i).prod (isCompact_closedBall _ _)).image_of_continuousOn
        ((A.triv i).toOpenPartialHomeomorph.continuousOn_symm.mono fun p hp ↦
          (A.triv i).mem_target.2 (A.closure_dom_subset_baseSet i hp.1)),
    fun u hu x ↦ ?_⟩
  obtain ⟨i, hx⟩ := A.exists_mem_dom x
  have hb : TotalSpace.mk' F x (u x) ∈ (A.triv i).source :=
    (A.triv i).mem_source.2 (A.dom_subset_baseSet i hx)
  refine mem_iUnion.2 ⟨i, A.triv i ⟨x, u x⟩, ?_, (A.triv i).symm_apply_apply hb⟩
  rw [← (A.triv i).mk_proj_snd hb, ← A.coord_chart u hx]
  exact ⟨subset_closure hx, mem_closedBall_zero_iff.2 (hu i _ (A.mem_image.2 ⟨x, hx, rfl⟩))⟩

end TauCeti.FiniteBundleAtlas
