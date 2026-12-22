/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete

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

In the same setting, a measurable left `i(H)`-invariant property holds almost everywhere for
`μ.cosetMeasure ν i` exactly when it does for `μ` (`MeasureTheory.Measure.ae_cosetMeasure_iff`). So
two continuous invariant functions with values in a Hausdorff space that agree almost everywhere for
the coset measure are equal (`Continuous.ae_eq_cosetMeasure_iff_eq`), and a continuous, integrable
invariant function `ρ ≥ 0` with integral zero is zero
(`Continuous.eq_zero_of_integral_cosetMeasure_eq_zero`).

## References

* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC), `src/Lib/Adelic/QuotientMeasure/UnfoldingInStages.lean` (`New.cosetMeasure`).
`Continuous.eq_zero_of_integral_cosetMeasure_eq_zero` is adapted from
`New.eq_zero_of_integral_cosetMeasure_eq_zero` in the same file of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache
2.0, Copyright 2026 Anthropic, PBC), which descends from grh-lean.
-/

public section

open MeasureTheory Topology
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

section ClosedEmbedding

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [BorelSpace G] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [BorelSpace H]

/-- For a closed embedding `i`, the action of `H` on `G` by left translation through `i` is
measurable, preserves `μ` and has an orbit cutoff for `ν`. -/
private theorem compHom_action_props (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H)
    [ν.IsHaarMeasure] [ν.IsMulRightInvariant] {i : H →* G} (hi : IsClosedEmbedding i) :
    letI := MulAction.compHom G i
    MeasurableSMul₂ H G ∧ SMulInvariantMeasure H G μ ∧ HasOrbitCutoff ν G := by
  let := MulAction.compHom G i
  have : MeasurableSMul₂ H G :=
    ⟨((hi.continuous.comp continuous_fst).mul continuous_snd).measurable⟩
  have : ProperSMul H G := properSMul_of_isClosedEmbedding i hi fun _ _ ↦ rfl
  exact ⟨inferInstance, ⟨by simp [MulAction.compHom_smul_def]⟩, inferInstance⟩

/-- **Unfolding along a closed subgroup.** For a closed embedding `i : H → G`, a left Haar measure
`μ` on `G` and a left Haar measure `ν` on `H` that is also right invariant, the map
`(g, a) ↦ i(a) g` carries `μ.cosetMeasure ν i × ν` to `μ`. -/
theorem measurePreserving_cosetMeasure (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H)
    [ν.IsHaarMeasure] [ν.IsMulRightInvariant] {i : H →* G} (hi : IsClosedEmbedding i) :
    MeasurePreserving (fun p : G × H ↦ i p.2 * p.1) ((μ.cosetMeasure ν i).prod ν) μ := by
  -- `μ.cosetMeasure ν i` is the cutoff measure of the proper action of `H` through `i`, and
  -- `h • g` is `i h * g` for this action.
  let := MulAction.compHom G i
  obtain ⟨_, _, _⟩ := compHom_action_props μ ν hi
  have : ν.IsInvInvariant := isInvInvariant_of_isMulRightInvariant ν
  rw [cosetMeasure_def]
  exact measurePreserving_cutoffMeasure

variable {μ : Measure G} [μ.IsHaarMeasure] {ν : Measure H} [ν.IsHaarMeasure]
  [ν.IsMulRightInvariant] {i : H →* G}

/-- **Null sets of the coset measure.** Let `i : H → G` be a closed embedding. A measurable property
of `g ∈ G` that is invariant under left translation by `i(H)` holds almost everywhere for
`μ.cosetMeasure ν i` exactly when it holds almost everywhere for `μ`. -/
theorem ae_cosetMeasure_iff (hi : IsClosedEmbedding i) {p : G → Prop} (hp : MeasurableSet {g | p g})
    (hp_inv : ∀ a g, p (i a * g) ↔ p g) :
    (∀ᵐ g ∂μ.cosetMeasure ν i, p g) ↔ ∀ᵐ g ∂μ, p g := by
  let := MulAction.compHom G i
  obtain ⟨_, _, _⟩ := compHom_action_props μ ν hi
  have : ν.IsInvInvariant := isInvInvariant_of_isMulRightInvariant ν
  rw [cosetMeasure_def]
  exact ae_cutoffMeasure_iff hp fun a g ↦ by
    simpa only [MulAction.compHom_smul_def, smul_eq_mul] using hp_inv a g

/-- Two continuous functions on `G` that are invariant under left translation by `i(H)` agree almost
everywhere for `μ.cosetMeasure ν i` exactly when they are equal. -/
theorem _root_.Continuous.ae_eq_cosetMeasure_iff_eq {V : Type*} [TopologicalSpace V] [T2Space V]
    {F F' : G → V} (hF : Continuous F) (hF' : Continuous F') (hi : IsClosedEmbedding i)
    (hF_inv : ∀ a g, F (i a * g) = F g) (hF'_inv : ∀ a g, F' (i a * g) = F' g) :
    F =ᵐ[μ.cosetMeasure ν i] F' ↔ F = F' :=
  (ae_cosetMeasure_iff hi (isClosed_eq hF hF').measurableSet
    fun a g ↦ by rw [hF_inv, hF'_inv]).trans (hF.ae_eq_iff_eq μ hF')

/-- A continuous function `ρ ≥ 0` on `G` that is invariant under left translation by `i(H)`, and
integrable with integral zero for `μ.cosetMeasure ν i`, is zero. -/
theorem _root_.Continuous.eq_zero_of_integral_cosetMeasure_eq_zero {ρ : G → ℝ} (hρ : Continuous ρ)
    (hi : IsClosedEmbedding i) (hρ_nonneg : 0 ≤ ρ) (hρ_inv : ∀ a g, ρ (i a * g) = ρ g)
    (hρ_int : Integrable ρ (μ.cosetMeasure ν i)) (h : ∫ g, ρ g ∂μ.cosetMeasure ν i = 0) : ρ = 0 :=
  (hρ.ae_eq_cosetMeasure_iff_eq continuous_zero hi hρ_inv fun _ _ ↦ rfl).1
    ((integral_eq_zero_iff_of_nonneg hρ_nonneg hρ_int).1 h)

end ClosedEmbedding

end MeasureTheory.Measure
