/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.MeasureTheory.Measure.WithDensity.Fibre

/-!
# Coset measures from orbit cutoffs

`MeasureTheory.Measure.cosetMeasure μ ν i` is `μ` weighted on `G` by a cutoff for the left
translation action through `i`. The quotient interpretation concerns left `i(H)`-invariant
integrands: the cutoff must be normalized for `ν`, with the measurability and measure invariance
hypotheses of the orbit-cutoff integration theorems.

For a closed embedding `i` of second-countable locally compact groups, with `G` Hausdorff and
both measurable spaces Borel, `MeasureTheory.Measure.measurePreserving_cosetMeasure` unfolds
`(μ.cosetMeasure ν i).prod ν` to `μ` under `(g, a) ↦ i(a) * g`. Here `μ` and `ν` are left Haar
measures and `ν` is also right invariant.

A weight `w` on `G` need not integrate to `1` along every orbit `i(H) g`: if its orbit integrals
are the indicator of a set `U`, then integrating a left `i(H)`-invariant function against `μ`
weighted by `w` is integrating it over `U` for the coset measure
(`MeasureTheory.Measure.integral_withDensity_eq_setIntegral_cosetMeasure`). Such weights arise
from finite sets of cosets weighted by inverse multiplicities.

## Main results

* `MeasureTheory.Measure.measurePreserving_cosetMeasure`: the unfolding `(g, a) ↦ i(a) g`.
* `MeasureTheory.Measure.identDistrib_withDensity_cosetMeasure`: a left `i(H)`-invariant function
  has the same law under `μ` weighted by `w` as under the coset measure weighted by the orbit
  integrals of `w`.
* `MeasureTheory.Measure.lintegral_withDensity_eq_lintegral_cosetMeasure`: integrating against
  `μ` weighted by `w` is integrating against the coset measure weighted by the orbit integrals of
  `w`.
* `MeasureTheory.Measure.lintegral_withDensity_eq_setLIntegral_cosetMeasure`,
  `MeasureTheory.Measure.integral_withDensity_eq_setIntegral_cosetMeasure`: integrals against a
  weight whose orbit integrals are the indicator of `U` are coset integrals over `U`.

## References

* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC), `src/Lib/Adelic/QuotientMeasure/UnfoldingInStages.lean` (`New.cosetMeasure`). The
integrals against a weight with given orbit integrals are adapted from
`New.Seesaw.integral_quotMeasure_eq_integral_withDensity` in
`src/New/UpperBound/Seesaw/IntegralAsCosetSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from grh-lean), where `H` is a Bessel subgroup of an adelic unitary group and the
quotient is by its rational points; here they are stated for the coset measure of any closed
embedding.
-/

public section

open MeasureTheory Set Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {G H : Type*} [Group G] [MeasurableSpace G] [Group H] [MeasurableSpace H]

/-- The cutoff-weighted measure on `G` for the action of `H` by left translation through `i`,
using `μ` on `G` and `ν` on `H`. It represents quotient integrals of invariant functions under
the orbit-cutoff and measure hypotheses, not for arbitrary inputs. -/
noncomputable def cosetMeasure (μ : Measure G) (ν : Measure H) (i : H →* G) : Measure G :=
  letI := MulAction.compHom G i
  ν.cutoffMeasure μ

/-- The measure `μ.cosetMeasure ν i` is `ν.cutoffMeasure μ` for the action of `H` on `G` by left
translation through `i`. -/
theorem cosetMeasure_def (μ : Measure G) (ν : Measure H) (i : H →* G) :
    μ.cosetMeasure ν i = letI := MulAction.compHom G i; ν.cutoffMeasure μ :=
  (rfl)

/-- The coset measure of the zero measure is zero. -/
@[simp]
theorem cosetMeasure_zero (ν : Measure H) (i : H →* G) : (0 : Measure G).cosetMeasure ν i = 0 := by
  let := MulAction.compHom G i
  rw [cosetMeasure_def, cutoffMeasure_zero]

/-- The coset measure is additive in the measure on `G`. -/
theorem cosetMeasure_add (μ μ' : Measure G) (ν : Measure H) (i : H →* G) :
    (μ + μ').cosetMeasure ν i = μ.cosetMeasure ν i + μ'.cosetMeasure ν i := by
  let := MulAction.compHom G i
  rw [cosetMeasure_def, cosetMeasure_def, cosetMeasure_def, cutoffMeasure_add]

/-- The coset measure commutes with scaling the measure on `G`. -/
theorem cosetMeasure_smul (c : ℝ≥0∞) (μ : Measure G) (ν : Measure H) (i : H →* G) :
    (c • μ).cosetMeasure ν i = c • μ.cosetMeasure ν i := by
  let := MulAction.compHom G i
  rw [cosetMeasure_def, cosetMeasure_def, cutoffMeasure_smul]

instance (μ : Measure G) [SFinite μ] (ν : Measure H) (i : H →* G) :
    SFinite (μ.cosetMeasure ν i) := by
  let := MulAction.compHom G i
  rw [cosetMeasure_def]
  infer_instance

/-- **Unfolding along a closed subgroup.** For a closed embedding `i : H → G`, a left Haar measure
`μ` on `G` and a left Haar measure `ν` on `H` that is also right invariant, the map
`(g, a) ↦ i(a) g` carries `μ.cosetMeasure ν i × ν` to `μ`. -/
theorem measurePreserving_cosetMeasure [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace G]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [BorelSpace H] (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    [ν.IsMulRightInvariant] {i : H →* G} (hi : IsClosedEmbedding i) :
    MeasurePreserving (fun p : G × H ↦ i p.2 * p.1) ((μ.cosetMeasure ν i).prod ν) μ := by
  -- `μ.cosetMeasure ν i` is the cutoff measure of the proper action of `H` through `i`, and
  -- `h • g` is `i h * g` for this action.
  let := MulAction.compHom G i
  have : SMulInvariantMeasure H G μ := ⟨by simp [MulAction.compHom_smul_def]⟩
  have : MeasurableSMul₂ H G :=
    ⟨((hi.continuous.comp continuous_fst).mul continuous_snd).measurable⟩
  have : ProperSMul H G := properSMul_of_isClosedEmbedding i hi fun _ _ ↦ rfl
  have : ν.IsInvInvariant := isInvInvariant_of_isMulRightInvariant ν
  rw [cosetMeasure_def]
  exact measurePreserving_cutoffMeasure

section Weight

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [BorelSpace G] [TopologicalSpace H] [IsTopologicalGroup H]
  [BorelSpace H] (μ : Measure G)
  [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] {i : H →* G}
  {w : G → ℝ≥0∞} {U : Set G}

/-- **Weighted unfolding.** Let `i : H → G` be a closed embedding, `μ` and `ν` left Haar measures
with `ν` also right invariant, and `w` a measurable weight on `G`. Then a measurable left
`i(H)`-invariant `F` has the same distribution under `μ` weighted by `w` as under the coset measure
weighted by `W(g) = ∫_H w (i(a) g) da`, the integral of `w` along the orbit `i(H) g`. -/
theorem identDistrib_withDensity_cosetMeasure {E : Type*} [MeasurableSpace E]
    (hi : IsClosedEmbedding i) (hw : Measurable w) {F : G → E} (hF : Measurable F)
    (hF_inv : ∀ a g, F (i a * g) = F g) :
    ProbabilityTheory.IdentDistrib F F (μ.withDensity w)
      ((μ.cosetMeasure ν i).withDensity fun g ↦ ∫⁻ a, w (i a * g) ∂ν) := by
  have : LocallyCompactSpace H := hi.locallyCompactSpace
  have : SecondCountableTopology H := hi.isEmbedding.secondCountableTopology
  exact (measurePreserving_cosetMeasure μ ν hi).identDistrib_withDensity_of_lintegral hw hF hF
    (.of_forall fun p ↦ hF_inv p.2 p.1)

/-- **Integrals against a weight.** Let `i : H → G` be a closed embedding, `μ` and `ν` left Haar
measures with `ν` also right invariant, and `w` a measurable weight on `G`. Then a measurable left
`i(H)`-invariant `F ≥ 0` has `∫ F w dμ = ∫ W F` for the coset measure, where
`W(g) = ∫_H w (i(a) g) da` is the integral of `w` along the orbit `i(H) g`. -/
theorem lintegral_withDensity_eq_lintegral_cosetMeasure (hi : IsClosedEmbedding i)
    (hw : Measurable w) {F : G → ℝ≥0∞} (hF : Measurable F) (hF_inv : ∀ a g, F (i a * g) = F g) :
    ∫⁻ g, F g ∂μ.withDensity w = ∫⁻ g, (∫⁻ a, w (i a * g) ∂ν) * F g ∂μ.cosetMeasure ν i := by
  have : LocallyCompactSpace H := hi.locallyCompactSpace
  have : SecondCountableTopology H := hi.isEmbedding.secondCountableTopology
  have hW : Measurable fun g ↦ ∫⁻ a, w (i a * g) ∂ν :=
    (hw.comp ((hi.continuous.measurable.comp measurable_snd).mul measurable_fst)
      ).lintegral_prod_right' (f := fun p : G × H ↦ w (i p.2 * p.1))
  rw [(identDistrib_withDensity_cosetMeasure μ ν hi hw hF hF_inv).lintegral_eq]
  exact lintegral_withDensity_eq_lintegral_mul _ hW hF

/-- **Integrals against a weight with given orbit integrals.** Let `i : H → G` be a closed
embedding, `μ` and `ν` left Haar measures with `ν` also right invariant, and `w` a measurable
weight on `G` whose integral along every orbit `i(H) g` is `1` for `g ∈ U` and `0` for `g ∉ U`.
Then a measurable left `i(H)`-invariant `F ≥ 0` has `∫ F w dμ = ∫_U F` for the coset measure. -/
theorem lintegral_withDensity_eq_setLIntegral_cosetMeasure (hi : IsClosedEmbedding i)
    (hw : Measurable w) (hU : MeasurableSet U) (hwU : ∀ g, ∫⁻ a, w (i a * g) ∂ν = U.indicator 1 g)
    {F : G → ℝ≥0∞} (hF : Measurable F) (hF_inv : ∀ a g, F (i a * g) = F g) :
    ∫⁻ g, F g ∂μ.withDensity w = ∫⁻ g in U, F g ∂μ.cosetMeasure ν i := by
  rw [lintegral_withDensity_eq_lintegral_cosetMeasure μ ν hi hw hF hF_inv, ← lintegral_indicator hU]
  refine lintegral_congr fun g ↦ ?_
  by_cases hg : g ∈ U <;> simp [hwU, hg]

/-- **Integrals against a weight with given orbit integrals.** Let `i : H → G` be a closed
embedding, `μ` and `ν` left Haar measures with `ν` also right invariant, and `w` a measurable
weight on `G` whose integral along every orbit `i(H) g` is `1` for `g ∈ U` and `0` for `g ∉ U`.
Then a measurable left `i(H)`-invariant function `F` has the same integral against `μ` weighted by
`w` as over `U` for the coset measure. -/
theorem integral_withDensity_eq_setIntegral_cosetMeasure {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] (hi : IsClosedEmbedding i)
    (hw : Measurable w) (hU : MeasurableSet U) (hwU : ∀ g, ∫⁻ a, w (i a * g) ∂ν = U.indicator 1 g)
    {F : G → V} (hF : Measurable F) (hF_inv : ∀ a g, F (i a * g) = F g) :
    ∫ g, F g ∂μ.withDensity w = ∫ g in U, F g ∂μ.cosetMeasure ν i := by
  have h := identDistrib_withDensity_cosetMeasure μ ν hi hw hF hF_inv
  rw [show (fun g ↦ ∫⁻ a, w (i a * g) ∂ν) = U.indicator 1 from funext hwU,
    withDensity_indicator hU, withDensity_one] at h
  exact h.integral_eq

end Weight

end MeasureTheory.Measure
