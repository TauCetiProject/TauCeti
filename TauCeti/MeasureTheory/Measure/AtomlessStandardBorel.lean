/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import TauCeti.Probability.Quantile

import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Atomless standard-Borel transport to the unit interval

This file proves that an atomless standard-Borel probability space is measure-preservingly
isomorphic modulo null sets to the unit interval with Lebesgue measure. The real-line
construction uses the cumulative distribution function and the generalized inverse already
provided by `MeasureTheory.Measure.quantile`, then transports a standard-Borel space to `ℝ`
by `embeddingReal`.

The CDF/quantile route is adapted from Cameron Freer's independent implementation in
`Graphon/MeasureIso.lean` at commit `9f7be59fa754d260a544b4cfd83d6a5b94f7552e`:
<https://github.com/cameronfreer/graphon/commit/9f7be59fa754d260a544b4cfd83d6a5b94f7552e>.
The graphon-specific packaging was removed. The original work is copyright Cameron Freer
and licensed under Apache 2.0. The underlying measure-preserving equivalence is also the
standard-Borel transport theorem in S. Janson, *Graphons, cut norm and distance, couplings
and rearrangements*, Theorem A.7.

Here `NullSingletonClass μ` is the formal hypothesis. On a standard-Borel space it gives the
atomlessness used by the CDF argument; the class itself only asserts that every singleton is
null. The mod-zero isomorphism machinery it composes is
`TauCeti.Mod0MeasureIso`; this module composes the two transports and
exports the resulting theorem `exists_mpModNull_equiv_unitInterval`.
Normalizing two finite measures of the same positive mass gives the isomorphism
`exists_mod0MeasureIso_of_measure_univ_eq`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal unitInterval

public section

noncomputable section

namespace MeasureTheory.Measure

/-! ### The atomless real-line isomorphism

The mod-zero isomorphism between an atomless standard-Borel probability space and Lebesgue
measure on the unit interval is the composite of the standard-Borel transport into `ℝ` with the
CDF/quantile transport along `ℝ`. -/

private def atomless_standardBorel_mod0MeasureIso (α) [MeasurableSpace α]
    [StandardBorelSpace α] (μ : Measure α) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    TauCeti.Mod0MeasureIso α ℝ μ (volume.restrict (Set.Icc 0 1)) := by
  have hne : Nonempty α := nonempty_of_isProbabilityMeasure μ
  have hprob : IsProbabilityMeasure (Measure.map (embeddingReal α) μ) := inferInstance
  have hnull : NullSingletonClass (Measure.map (embeddingReal α) μ) :=
    nullSingletonClass_map_of_injective
      (measurableEmbedding_embeddingReal α).measurable.aemeasurable
      (measurableEmbedding_embeddingReal α).injective
  exact ((measurableEmbedding_embeddingReal α).mod0MeasureIso rfl).trans
    (@realMod0MeasureIso (Measure.map (embeddingReal α) μ) hprob hnull)

/-- A measure-preserving map in each direction between an atomless standard-Borel
probability space and the unit interval, with the two maps mutually inverse almost everywhere. -/
theorem exists_mpModNull_equiv_unitInterval
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ (f : Ω → I) (g : I → Ω),
      MeasurePreserving f μ (volume : Measure I) ∧
      MeasurePreserving g (volume : Measure I) μ ∧
      (∀ᵐ x ∂μ, g (f x) = x) ∧
      (∀ᵐ y ∂(volume : Measure I), f (g y) = y) :=
  (atomless_standardBorel_mod0MeasureIso Ω μ).exists_measurePreserving_unitInterval

/-- Two atomless finite standard Borel measures of the same positive mass are isomorphic
modulo null sets. -/
theorem exists_mod0MeasureIso_of_measure_univ_eq
    {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] (hμ : μ univ ≠ 0)
    (h : μ univ = ν univ) : Nonempty (TauCeti.Mod0MeasureIso α β μ ν) := by
  let c := μ univ
  have hc : c ≠ ∞ := measure_ne_top μ univ
  have hnormμ : c • (c⁻¹ • μ) = μ := by
    rw [smul_smul, ENNReal.mul_inv_cancel hμ hc, one_smul]
  have hnormν : c • (c⁻¹ • ν) = ν := by
    rw [smul_smul, ENNReal.mul_inv_cancel hμ hc, one_smul]
  have : IsProbabilityMeasure (c⁻¹ • μ) := ⟨by
    simp [_root_.smul_apply, c, ENNReal.inv_mul_cancel hμ hc]⟩
  have : IsProbabilityMeasure (c⁻¹ • ν) := ⟨by
    rw [_root_.smul_apply, ← h]
    exact ENNReal.inv_mul_cancel hμ hc⟩
  have : NullSingletonClass (c⁻¹ • μ) := ⟨fun x ↦ by simp [_root_.smul_apply]⟩
  have : NullSingletonClass (c⁻¹ • ν) := ⟨fun x ↦ by simp [_root_.smul_apply]⟩
  obtain ⟨f, g, hf, hg, hfg, hgf⟩ := (c⁻¹ • μ).exists_mpModNull_equiv_unitInterval
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := (c⁻¹ • ν).exists_mpModNull_equiv_unitInterval
  let e := (TauCeti.Mod0MeasureIso.ofMeasurePreserving hf hg hfg hgf).trans
    (TauCeti.Mod0MeasureIso.ofMeasurePreserving hu hv huv hvu).symm
  have he := e.measurePreserving.smul_measure c
  have he' := e.measurePreserving_invFun.smul_measure c
  rw [hnormμ, hnormν] at he
  rw [hnormν, hnormμ] at he'
  have hl := ae_smul_measure e.left_inv_ae c
  have hr := ae_smul_measure e.right_inv_ae c
  rw [hnormμ] at hl
  rw [hnormν] at hr
  exact ⟨TauCeti.Mod0MeasureIso.ofMeasurePreserving he he' hl hr⟩

end MeasureTheory.Measure
