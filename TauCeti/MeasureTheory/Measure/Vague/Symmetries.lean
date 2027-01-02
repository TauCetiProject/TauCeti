/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import TauCeti.MeasureTheory.Group.Translation.Stabilizer
public import TauCeti.MeasureTheory.Measure.Vague.Limit

/-!
# Symmetries of vague limits

For a continuous action, `HasVagueLimit.measurePreserving_smul` gives invariance of a
regular vague limit under a limit of group elements. It suffices that the elements
frequently preserve the corresponding measures.
For a constant family this gives closedness of the stabilizer of a regular
measure and of its identity component.
-/

public section

open Set Filter Topology

namespace MeasureTheory.HasVagueLimit

variable {X ι : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : ι → Measure X} {l : Filter ι}
  {ν : Measure X} [ν.Regular] (h : HasVagueLimit μ l ν)
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G X] [ContinuousSMul G X]

include h

private theorem measure_preimage_le {f : ι → G} {g : G} (ht : Tendsto f l (𝓝 g))
    (hf : ∃ᶠ i in l, MeasurePreserving (f i • ·) (μ i) (μ i))
    {U : Set X} (hu : IsOpen U) : ν ((g • ·) ⁻¹' U) ≤ ν U := by
  have ho := hu.preimage (continuous_const_smul g)
  rw [ho.measure_eq_iSup_isCompact]
  refine iSup_le fun K ↦ iSup_le fun hku ↦ iSup_le fun hk ↦ ?_
  obtain ⟨D, hd, hkd, hdu⟩ := exists_compact_between (hk.image (continuous_const_smul g))
    hu (image_subset_iff.mpr hku)
  obtain ⟨V, W, hv, hw, hgv, hkw, htube⟩ := generalized_tube_lemma
    (isCompact_singleton (x := g)) hk
    (isOpen_interior.preimage (continuous_fst.smul continuous_snd))
    (by rintro ⟨a, x⟩ ⟨ha, hx⟩; obtain rfl := mem_singleton_iff.mp ha; exact hkd ⟨x, hx, rfl⟩)
  refine (measure_mono hkw).trans ((h.le_liminf hw).trans
    ((liminf_le_limsup_of_frequently_le ?_).trans ((h.limsup_le hd).trans (measure_mono hdu))))
  refine (hf.and_eventually (ht (hv.mem_nhds (hgv rfl)))).mono fun i hi ↦ ?_
  rw [← hi.1.measure_preimage_emb (measurableEmbedding_const_smul (f i)) D]
  refine measure_mono fun x hx ↦ ?_
  have hpair : (f i, x) ∈ V ×ˢ W := ⟨hi.2, hx⟩
  rw [mem_preimage]
  exact interior_subset (htube hpair)

/-- If a converging family of group elements frequently preserves the corresponding
measures, then its limit preserves the vague limit measure. -/
theorem measurePreserving_smul [ContinuousInv G] {f : ι → G} {g : G} (ht : Tendsto f l (𝓝 g))
    (hf : ∃ᶠ i in l, MeasurePreserving (f i • ·) (μ i) (μ i)) :
    MeasurePreserving (g • ·) ν ν := by
  have : (Measure.map (g • ·) ν).OuterRegular :=
    Measure.OuterRegular.map (Homeomorph.smul g) ν
  refine ⟨measurable_const_smul g, Measure.OuterRegular.ext_isOpen fun U hu ↦ ?_⟩
  rw [Measure.map_apply (measurable_const_smul g) hu.measurableSet]
  refine le_antisymm (h.measure_preimage_le ht hf hu) ?_
  have hi : ∃ᶠ i in l, MeasurePreserving ((f i)⁻¹ • ·) (μ i) (μ i) := by
    refine hf.mono fun i hi ↦ ?_
    -- The scalar map is the underlying function of the measurable equivalence.
    have hinv := MeasurePreserving.symm (MeasurableEquiv.smul (f i)) hi
    rw [MeasurableEquiv.symm_smul] at hinv
    exact hinv
  have hh := h.measure_preimage_le ht.inv hi (hu.preimage (continuous_const_smul g))
  simpa only [preimage_preimage, Function.comp_def, smul_inv_smul, preimage_id'] using hh

end MeasureTheory.HasVagueLimit

namespace MeasureTheory.Measure

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [ν.Regular]
  (G : Type*) [Group G] [TopologicalSpace G] [MulAction G X] [ContinuousSMul G X]

/-- For a continuous action on a locally compact space, the stabilizer of a
regular measure is closed if inversion is continuous. -/
theorem isClosed_smulStabilizer_of_regular [ContinuousInv G] :
    IsClosed (ν.smulStabilizer G : Set G) := by
  refine isClosed_of_closure_subset fun g hg ↦ mem_smulStabilizer.mpr ?_
  have hν : HasVagueLimit (fun _ : G ↦ ν) (𝓝 g) ν :=
    ⟨fun _ ↦ by simp only [liminf_const, le_refl], fun _ ↦ by simp only [limsup_const, le_refl]⟩
  exact hν.measurePreserving_smul tendsto_id
    ((mem_closure_iff_frequently.mp hg).mono fun _ he ↦ mem_smulStabilizer.mp he)

/-- The identity component of the stabilizer of a regular measure is closed
for a continuous action of a topological group on a locally compact space. -/
theorem isClosed_connectedSMulStabilizer_of_regular [IsTopologicalGroup G] :
    IsClosed (ν.connectedSMulStabilizer G : Set G) := by
  rw [connectedSMulStabilizer_def]
  exact Subgroup.isClosed_ambientConnectedComponentOfOne (ν.isClosed_smulStabilizer_of_regular G)

end MeasureTheory.Measure
