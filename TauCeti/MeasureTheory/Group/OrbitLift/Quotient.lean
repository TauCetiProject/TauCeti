/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.MeasureTheory.Group.Action
import TauCeti.Dynamics.Ergodic.Action.Map
import TauCeti.GroupTheory.GroupAction.Quotient.Basic

/-!
# A measure on the quotient by a point stabilizer

If the orbit map from the quotient is a measurable embedding, a measure
carried by the orbit lifts to the quotient. The orbit need not be closed.
The lift of an invariant measure is invariant.
-/

public section

open Set MeasureTheory

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] {x : X}
  [MeasurableSpace (G ⧸ stabilizer G x)] {μ : Measure X}

/-- The orbit map sends the pullback of a measure carried by the orbit
to the original measure. No invariance assumption is necessary. -/
theorem measurePreserving_ofQuotientStabilizer
    (hf : MeasurableEmbedding (ofQuotientStabilizer G x)) (h : μ (orbit G x)ᶜ = 0) :
    MeasurePreserving (ofQuotientStabilizer G x) (μ.comap (ofQuotientStabilizer G x)) μ := by
  refine ⟨hf.measurable, ?_⟩
  rw [hf.map_comap, TauCeti.range_eq_orbit (ofQuotientStabilizer_smul G x),
    ofQuotientStabilizer_mk, one_smul]
  exact Measure.restrict_eq_self_of_ae_mem h

/-- An invariant measure comes from an invariant measure on the quotient
by the point stabilizer if and only if the orbit has full measure. -/
theorem exists_smulInvariantMeasure_quotientStabilizer_iff
    [SMulInvariantMeasure G X μ] (hf : MeasurableEmbedding (ofQuotientStabilizer G x)) :
    (∃ ν : Measure (G ⧸ stabilizer G x), SMulInvariantMeasure G (G ⧸ stabilizer G x) ν ∧
      MeasurePreserving (ofQuotientStabilizer G x) ν μ) ↔ μ (orbit G x)ᶜ = 0 := by
  constructor
  · rintro ⟨ν, _, hν⟩
    rw [← hν.map_eq, hf.map_apply, preimage_compl,
      preimage_eq_univ_iff.mpr (range_subset_iff.mpr (ofQuotientStabilizer_mem_orbit G x)),
      compl_univ, measure_empty]
  · intro h
    have hp := measurePreserving_ofQuotientStabilizer hf h
    refine ⟨_, ?_, hp⟩
    rw [← hf.smulInvariantMeasure_map_iff (ofQuotientStabilizer_smul G x), hp.map_eq]
    infer_instance

end MulAction
