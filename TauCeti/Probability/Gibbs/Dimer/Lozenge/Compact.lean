/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Dynamics.Ergodic.Action.Map
import TauCeti.MeasureTheory.Group.TypeTags

/-!
# Weak compactness of lozenge Gibbs measures

The bijection `TauCeti.lozengeConfigEquiv` between configurations on the edges of the triangular
lattice and on the edges of `hexGraph` is a homeomorphism for the product topologies
(`TauCeti.lozengeConfigHomeomorph`). Push-forward along it identifies the lozenge Gibbs probability
measures with the dimer Gibbs probability measures of `hexGraph` for unit weights
(`TauCeti.setOf_isLozengeGibbs_eq_image`), and the invariant ones with the invariant dimer Gibbs
measures (`TauCeti.setOf_mem_lozengeGibbsInvariant_eq_image`). Transporting
`SimpleGraph.isCompact_setOf_isDimerGibbs` and `SimpleGraph.isCompact_setOf_mem_dimerGibbsInvariant`
gives:

* `TauCeti.isCompact_setOf_isLozengeGibbs`: the lozenge Gibbs probability measures form a weakly
  compact set;
* `TauCeti.isCompact_setOf_mem_lozengeGibbsInvariant`: so do the translation-invariant ones,
  `𝒢_inv` for lozenge tilings.

Together with `TauCeti.convex_lozengeGibbsInvariant`, these are the inputs for the compactness and
convexity of the slope fibres of `𝒢_inv`.
-/

public section

noncomputable section

open MeasureTheory Set SimpleGraph TauCeti.MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- `lozengeConfigEquiv` as a homeomorphism for the product topologies: each coordinate of the
image is a coordinate of the argument. -/
def lozengeConfigHomeomorph : (TriEdge → Bool) ≃ₜ (hexGraph.edgeSet → Bool) where
  toEquiv := lozengeConfigEquiv.toEquiv
  continuous_toFun := by
    refine continuous_pi fun s => ?_
    change Continuous fun ω : TriEdge → Bool => lozengeConfigEquiv ω s
    simp_rw [lozengeConfigEquiv_apply']
    exact continuous_apply _
  continuous_invFun := by
    refine continuous_pi fun e => ?_
    change Continuous fun ω : hexGraph.edgeSet → Bool => lozengeConfigEquiv.symm ω e
    simp_rw [lozengeConfigEquiv_symm_apply]
    exact continuous_apply _

@[simp] theorem coe_lozengeConfigHomeomorph :
    ⇑lozengeConfigHomeomorph = lozengeConfigEquiv :=
  (rfl)

@[simp] theorem coe_lozengeConfigHomeomorph_symm :
    ⇑lozengeConfigHomeomorph.symm = lozengeConfigEquiv.symm :=
  (rfl)

/-- A set of probability measures on configurations on the edges of the triangular lattice is the
image of its push-forward along `lozengeConfigEquiv` under push-forward along the inverse. -/
private theorem setOf_eq_image_map_symm (P : Measure (TriEdge → Bool) → Prop) :
    {μ : ProbabilityMeasure (TriEdge → Bool) | P μ} =
      (fun ν : ProbabilityMeasure (hexGraph.edgeSet → Bool) => ν.map lozengeConfigEquiv.symm) ''
        {ν | P ((ν : Measure (hexGraph.edgeSet → Bool)).map lozengeConfigEquiv.symm)} := by
  ext μ
  simp only [mem_ofPred_eq, mem_image]
  constructor
  · intro hμ
    refine ⟨μ.map lozengeConfigEquiv, ?_, ?_⟩
    · rwa [ProbabilityMeasure.toMeasure_map, Measure.map_map lozengeConfigEquiv.symm.measurable
        lozengeConfigEquiv.measurable, MeasurableEquiv.symm_comp_self, Measure.map_id]
    · apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map lozengeConfigEquiv.symm.measurable lozengeConfigEquiv.measurable,
        MeasurableEquiv.symm_comp_self, Measure.map_id]
  · rintro ⟨ν, hν, rfl⟩
    rwa [ProbabilityMeasure.toMeasure_map]

/-- The lozenge Gibbs probability measures are the push-forwards along `lozengeConfigEquiv.symm`
of the dimer Gibbs probability measures of `hexGraph` for unit weights. -/
theorem setOf_isLozengeGibbs_eq_image :
    {μ : ProbabilityMeasure (TriEdge → Bool) | IsLozengeGibbs μ} =
      (fun ν : ProbabilityMeasure (hexGraph.edgeSet → Bool) => ν.map lozengeConfigEquiv.symm) ''
        {ν | hexGraph.IsDimerGibbs 1 ν} := by
  rw [setOf_eq_image_map_symm]
  congr 1
  ext ν
  rw [mem_ofPred_eq, mem_ofPred_eq, isLozengeGibbs_iff_isDimerGibbs,
    Measure.map_map lozengeConfigEquiv.measurable lozengeConfigEquiv.symm.measurable,
    MeasurableEquiv.self_comp_symm, Measure.map_id]

/-- **Lozenge Gibbs measures form a weakly compact set.** -/
theorem isCompact_setOf_isLozengeGibbs :
    IsCompact {μ : ProbabilityMeasure (TriEdge → Bool) | IsLozengeGibbs μ} := by
  rw [setOf_isLozengeGibbs_eq_image]
  exact (isCompact_setOf_isDimerGibbs fun _ => one_pos).image
    (ProbabilityMeasure.continuous_map lozengeConfigHomeomorph.symm.continuous)

/-- The invariant lozenge Gibbs probability measures are the push-forwards along
`lozengeConfigEquiv.symm` of the invariant dimer Gibbs probability measures of `hexGraph` for unit
weights, `Multiplicative (ℤ × ℤ)` acting by translations. -/
theorem setOf_mem_lozengeGibbsInvariant_eq_image :
    letI := hexGraphConfigMulAction
    {μ : ProbabilityMeasure (TriEdge → Bool) | (μ : Measure (TriEdge → Bool)) ∈
        lozengeGibbsInvariant} =
      (fun ν : ProbabilityMeasure (hexGraph.edgeSet → Bool) => ν.map lozengeConfigEquiv.symm) ''
        {ν | (ν : Measure (hexGraph.edgeSet → Bool)) ∈
          hexGraph.dimerGibbsInvariant (Multiplicative (ℤ × ℤ)) 1} := by
  let _ := hexGraphEdgeSetMulAction
  let _ := hexGraphConfigMulAction
  rw [setOf_eq_image_map_symm]
  congr 1
  ext ν
  change (ν : Measure (hexGraph.edgeSet → Bool)).map lozengeConfigEquiv.symm ∈
      lozengeGibbsInvariant ↔ (ν : Measure (hexGraph.edgeSet → Bool)) ∈
      hexGraph.dimerGibbsInvariant (Multiplicative (ℤ × ℤ)) 1
  have hmap : ((ν : Measure (hexGraph.edgeSet → Bool)).map lozengeConfigEquiv.symm).map
      lozengeConfigEquiv = ν := by
    rw [Measure.map_map lozengeConfigEquiv.measurable lozengeConfigEquiv.symm.measurable,
      MeasurableEquiv.self_comp_symm, Measure.map_id]
  rw [mem_lozengeGibbsInvariant_iff, isLozengeGibbs_iff_isDimerGibbs, hmap,
    mem_dimerGibbsInvariant_iff, mem_invariantMeasuresOfMeasureUnivEq_iff,
    vaddInvariantMeasure_iff_smulInvariantMeasure_multiplicative,
    ← lozengeConfigEquiv.measurableEmbedding.smulInvariantMeasure_map_iff
      fun g ω => lozengeConfigEquiv_vadd g.toAdd ω, hmap]
  simp only [measure_univ, and_true]
  exact and_comm

/-- **Invariant lozenge Gibbs measures form a weakly compact set.** -/
theorem isCompact_setOf_mem_lozengeGibbsInvariant :
    IsCompact {μ : ProbabilityMeasure (TriEdge → Bool) |
      (μ : Measure (TriEdge → Bool)) ∈ lozengeGibbsInvariant} := by
  let _ := hexGraphEdgeSetMulAction
  let _ := hexGraphConfigMulAction
  rw [setOf_mem_lozengeGibbsInvariant_eq_image]
  exact (isCompact_setOf_mem_dimerGibbsInvariant hexGraphConfigMulAction_smul
    fun _ => one_pos).image
    (ProbabilityMeasure.continuous_map lozengeConfigHomeomorph.symm.continuous)

/-- The invariant lozenge Gibbs measures form a convex set. -/
theorem convex_lozengeGibbsInvariant : Convex ℝ≥0∞ lozengeGibbsInvariant := by
  intro μ hμ ν hν a b ha hb hab
  rw [mem_lozengeGibbsInvariant_iff] at hμ hν ⊢
  have := hμ.2
  have := hν.2
  exact ⟨convex_setOf_isLozengeGibbs hμ.1 hν.1 ha hb hab, inferInstance⟩

end TauCeti
