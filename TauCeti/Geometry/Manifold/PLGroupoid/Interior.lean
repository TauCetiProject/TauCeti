/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.PLGroupoid.Map

/-!
# Restriction of PL atlases and maps to the manifold interior
-/

open Function Set Filter Topology
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

private theorem isPLOn_interiorTransition [Nonempty (I.interior M)]
    (c d : OpenPartialHomeomorph M H) (h : c.symm.trans d ∈ PLGroupoid I) :
    IsPLOn ((c.interiorExtend I).symm.trans (d.interiorExtend I))
      ((c.interiorExtend I).symm.trans (d.interiorExtend I)).source := by
  have hdomain {z : E} (hz : z ∈ ((c.interiorExtend I).symm.trans (d.interiorExtend I)).source) :
      z ∈ (c.interiorExtend I).target ∧ c.symm (I.symm z) ∈ d.source := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.interiorExtend_source, mem_inter_iff, mem_preimage] at hz
    exact ⟨hz.1, (c.coe_interiorExtend_symm_apply I hz.1) ▸ hz.2⟩
  refine (((mem_PLGroupoid_iff I).1 h).1.mono fun z hz => ?_).congr fun z hz => ?_
  · obtain ⟨hc, hd⟩ := hdomain hz
    rw [OpenPartialHomeomorph.interiorExtend_target] at hc
    exact ⟨⟨hc.1, hd⟩, interior_subset hc.2⟩
  · simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      OpenPartialHomeomorph.interiorExtend_apply]
    rw [c.coe_interiorExtend_symm_apply I (hdomain hz).1]

/-- The inherited atlas on the interior of a finite-dimensional PL manifold is PL in the
underlying vector-space model. -/
public instance hasGroupoid_PLGroupoid_interior [HasGroupoid M (PLGroupoid I)] :
    HasGroupoid (I.interior M) (PLGroupoid 𝓘(ℝ, E)) where
  compatible := by
    rintro _ _ ⟨h, c, hc, rfl⟩ ⟨_, d, hd, rfl⟩
    let := h
    have hcd : c.symm.trans d ∈ PLGroupoid I := HasGroupoid.compatible hc hd
    have hdc : d.symm.trans c ∈ PLGroupoid I := HasGroupoid.compatible hd hc
    rw [mem_PLGroupoid_iff]
    constructor
    · simpa only [mfld_simps] using
        isPLOn_interiorTransition c d hcd
    · rw [← OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
      simpa only [mfld_simps] using isPLOn_interiorTransition d c hdc

/-- Restricting the source of a PL germ to the interior gives a PL germ in the vector model. -/
public theorem IsPLMapAt.comp_interior_val {K F N : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K] [TopologicalSpace N]
    [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    {f : M → N} {x : I.interior M} (h : IsPLMapAt I J f (x : M)) :
    IsPLMapAt 𝓘(ℝ, E) J (f ∘ Subtype.val) x := by
  rw [isPLMapAt_iff] at h ⊢
  refine ⟨h.1.comp continuous_subtypeVal.continuousAt, ?_⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id,
    range_id, I.chartAt_interior_apply]
  let S := (chartAt E x).target
  have hxS : I (chartAt H (x : M) x) ∈ S := by
    rw [← I.chartAt_interior_apply x x]
    exact (chartAt E x).map_source (mem_chart_source E x)
  have hS : S ⊆ range I := by
    intro z hz
    change z ∈ (chartAt E x).target at hz
    rw [I.chartAt_interior_target] at hz
    exact interior_subset hz.2
  have hcoord : EqOn
      (J ∘ (chartAt K (f x)) ∘ f ∘ Subtype.val ∘ (chartAt E x).symm)
      (J ∘ (chartAt K (f x)) ∘ f ∘ (chartAt H (x : M)).symm ∘ I.symm) S := by
    intro z hz
    simp only [Function.comp_apply, I.coe_chartAt_interior_symm_apply x hz]
  have h' := (h.2.mono hS).congr hcoord (hcoord hxS)
  exact h'.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    ((chartAt E x).open_target.mem_nhds hxS))

/-- Reading a map in the interior target or in the ambient target gives the same PL germ. -/
public theorem isPLMapAt_interior_val_comp_iff {K F N : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K] [TopologicalSpace N]
    [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    (f : N → I.interior M) (x : N) :
    IsPLMapAt J I (Subtype.val ∘ f) x ↔ IsPLMapAt J 𝓘(ℝ, E) f x := by
  rw [isPLMapAt_iff, isPLMapAt_iff]
  have hcont : ContinuousAt (Subtype.val ∘ f) x ↔ ContinuousAt f x :=
    IsInducing.subtypeVal.continuousAt_iff.symm
  rw [hcont]
  simp only [modelWithCornersSelf_coe, Function.comp_def, id_eq, I.chartAt_interior_apply]

end TauCeti
