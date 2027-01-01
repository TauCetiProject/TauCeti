/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ConditionalProbability

import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Conditional
import TauCeti.Probability.Kernel.Disintegration.Countable

/-!
# The Kullback–Leibler divergence along a discrete statistic

Let `f` be a measurable map from `Ω` to a countable space with measurable singletons, for instance
the indicator of an event.
The Kullback–Leibler divergence of two finite measures on `Ω` is the divergence of the laws of `f`,
plus the sum of the divergences of the measures conditioned on the fibres of `f`, weighted by the
masses of the fibres under the first measure. No hypothesis is made on `Ω`: conditioning on a fibre
is the elementary `ProbabilityTheory.cond`.

Mathlib's `cond μ s` is the zero measure when `μ s = 0`. A fibre which is null for the first measure
does not contribute. If a fibre is null for the second measure only, both sides are infinite.

## Main statements

* `TauCeti.klDiv_eq_klDiv_map_add_tsum_cond`: the chain rule along a measurable map to a
  countable space with measurable singletons.
* `TauCeti.klDiv_eq_klDiv_map_decide_add_add`: the **chain rule for an event** `s`, in which the
  first term is the divergence of the laws of the indicator of `s` and the other terms are weighted
  by `μ s` and `μ sᶜ`.

## Provenance

The chain rule for an event is adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/Divergence/KullbackLeibler/Event.lean` by Rémy Degenne, declaration
`klDiv_eq_klDiv_boolMeasure_add_add`. The proof here is different.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω}

section Countable

variable [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] {f : Ω → ι}

/-- **Chain rule along a discrete statistic.** For a measurable map `f` to a countable space with
measurable singletons, the divergence of two finite measures is the divergence of the laws of `f`,
plus the sum over the values `i` of `f` of the divergences of the measures conditioned on `f = i`,
weighted by the mass of `f = i` under the first measure. -/
theorem klDiv_eq_klDiv_map_add_tsum_cond [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hf : Measurable f) :
    klDiv μ ν = klDiv (μ.map f) (ν.map f) +
      ∑' i, μ (f ⁻¹' {i}) * klDiv μ[|f ⁻¹' {i}] ν[|f ⁻¹' {i}] := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp [Measure.eq_zero_of_isEmpty μ, Measure.eq_zero_of_isEmpty ν]
  have hg : Measurable fun x ↦ (f x, x) := hf.prodMk measurable_id'
  have hdis (ρ : Measure Ω) [IsFiniteMeasure ρ] :
      ρ.map (fun x ↦ (f x, x)) = ρ.map f ⊗ₘ (ρ.map fun x ↦ (f x, x)).countableCondKernel := by
    conv_lhs => rw [← Measure.compProd_countableCondKernel (ρ.map fun x ↦ (f x, x)),
      Measure.fst_map_prodMk hf measurable_id']
  rw [← Measure.klDiv_map_of_leftInverse μ ν hg measurable_snd fun _ ↦ rfl, hdis μ, hdis ν,
    Measure.klDiv_compProd_eq_add_condKL, condKL_eq_tsum]
  -- If the law of `f` is not absolutely continuous, both sides are infinite.
  by_cases hac : μ.map f ≪ ν.map f
  swap
  · simp [klDiv_of_not_ac hac]
  congr 1
  refine tsum_congr fun i ↦ ?_
  rw [Measure.map_apply hf (measurableSet_singleton i)]
  rcases eq_or_ne (μ (f ⁻¹' {i})) 0 with hμi | hμi
  · simp [hμi]
  have hνi : ν (f ⁻¹' {i}) ≠ 0 := fun h ↦ hμi <| by
    rw [← Measure.map_apply hf (measurableSet_singleton i)] at h ⊢
    exact hac h
  rw [Measure.countableCondKernel_map_prodMk_of_ne_zero hf measurable_id' hμi,
    Measure.countableCondKernel_map_prodMk_of_ne_zero hf measurable_id' hνi, Measure.map_id',
    Measure.map_id']

end Countable

/-- **Chain rule for an event**: the divergence of two finite measures is the divergence of the laws
of the indicator of `s`, plus the divergences of the measures conditioned on `s` and on `sᶜ`,
weighted by the masses of `s` and `sᶜ` under the first measure. -/
theorem klDiv_eq_klDiv_map_decide_add_add [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set Ω}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    klDiv μ ν = klDiv (μ.map fun x ↦ decide (x ∈ s)) (ν.map fun x ↦ decide (x ∈ s)) +
      μ s * klDiv μ[|s] ν[|s] + μ sᶜ * klDiv μ[|sᶜ] ν[|sᶜ] := by
  have htrue : (fun x ↦ decide (x ∈ s)) ⁻¹' {true} = s := by ext; simp
  have hfalse : (fun x ↦ decide (x ∈ s)) ⁻¹' {false} = sᶜ := by ext; simp
  rw [klDiv_eq_klDiv_map_add_tsum_cond (measurable_to_bool (htrue.symm ▸ hs)), tsum_bool, htrue,
    hfalse, add_comm (μ sᶜ * _), add_assoc]

end TauCeti
