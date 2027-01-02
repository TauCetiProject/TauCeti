/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Bochner.SetwiseConvergence
import TauCeti.MeasureTheory.Measure.SetwiseLimit

/-!
# Compactness of the sublevel sets of relative entropy

Let `μ` be a finite measure and `C < ∞`. The set of probability measures `ν` with
`klDiv ν μ ≤ C` is compact for the weak topology. No hypothesis is needed on the topological space
that carries the measures, except that its open sets are measurable: neither tightness of `μ` nor
a separation axiom.

The proof gives more than weak compactness. The entropy inequality makes the measures `ν` with
`klDiv ν μ ≤ C` uniformly absolutely continuous with respect to `μ`, so along an ultrafilter their
values converge, on every measurable set, to those of a probability measure `ρ`. The integrals of
all bounded measurable functions then converge, and the Donsker–Varadhan formula gives
`klDiv ρ μ ≤ C`.

## Main results

* `TauCeti.exists_pos_forall_measure_le_of_klDiv_le`: measures of bounded relative entropy with
  respect to a finite measure `μ` are uniformly absolutely continuous with respect to `μ`.
* `TauCeti.isCompact_setOf_klDiv_le`: the sublevel sets of `ν ↦ klDiv ν μ` are compact in the space
  of probability measures.

## References

* A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer
  (1998), Section 6.2, for the compactness of the sublevel sets in the topology of setwise
  convergence.
-/

public section

open MeasureTheory InformationTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace TauCeti

variable {α : Type*} [MeasurableSpace α]

/-- **Bounded relative entropy gives uniform absolute continuity.** For a finite measure `μ`, a
finite `C` and `ε > 0` there is a `δ > 0` such that every set `s` with `μ s ≤ δ` has `ν s ≤ ε` for
all finite measures `ν` with `klDiv ν μ ≤ C`. The set `s` need not be measurable. -/
theorem exists_pos_forall_measure_le_of_klDiv_le (μ : Measure α) [IsFiniteMeasure μ] {C : ℝ≥0∞}
    (hC : C ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ s : Set α, μ s ≤ δ → ∀ ν : Measure α, IsFiniteMeasure ν → klDiv ν μ ≤ C →
      ν s ≤ ε := by
  rcases eq_or_ne ε ∞ with rfl | hε'
  · exact ⟨1, one_pos, fun _ _ _ _ _ ↦ le_top⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε'
  -- With `t = (C + 1) / ε`, the entropy inequality gives `ν s ≤ ε` once `μ s ≤ exp (-t)`.
  set t := (C.toReal + 1) / ε.toReal with ht
  have ht0 : 0 < t := by positivity
  refine ⟨ENNReal.ofReal (Real.exp (-t)), by positivity, fun s hs ν hν hkl ↦ ?_⟩
  have hs' : μ.real s ≤ Real.exp (-t) := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hs
  have h := (ENNReal.ofReal_le_iff_le_toReal hC).1
    ((ofReal_mul_measureReal_sub_le_klDiv (s := s) t).trans hkl)
  have h1 : (Real.exp t - 1) * μ.real s ≤ 1 := by
    calc (Real.exp t - 1) * μ.real s ≤ Real.exp t * Real.exp (-t) := by gcongr; linarith
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : t * ν.real s ≤ t * ε.toReal := by
    rw [ht, div_mul_cancel₀ _ he.ne', ← ht]
    linarith
  exact (ENNReal.toReal_le_toReal (measure_ne_top ν s) hε').1 (le_of_mul_le_mul_left h2 ht0)

/-- **The sublevel sets of relative entropy are compact.** For a finite measure `μ` and a finite
`C`, the set of probability measures `ν` with `klDiv ν μ ≤ C` is compact for the topology of
convergence in distribution. The underlying topological space is arbitrary, with measurable open
sets, and `μ` need not be tight. -/
theorem isCompact_setOf_klDiv_le [TopologicalSpace α] [OpensMeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {C : ℝ≥0∞} (hC : C ≠ ∞) :
    IsCompact {ν : ProbabilityMeasure α | klDiv (ν : Measure α) μ ≤ C} := by
  refine isCompact_iff_ultrafilter_le_nhds.2 fun U hU ↦ ?_
  have hU' : ∀ᶠ ν : ProbabilityMeasure α in U, klDiv (ν : Measure α) μ ≤ C := le_principal_iff.1 hU
  -- The values on measurable sets converge along the ultrafilter to those of a measure `ρ`.
  have hlim (s : Set α) : ∃ a, Tendsto (fun ν : ProbabilityMeasure α ↦ (ν : Measure α) s) U (𝓝 a) :=
    ⟨_, (U.map fun ν : ProbabilityMeasure α ↦ (ν : Measure α) s).le_nhds_lim⟩
  choose m hm using hlim
  obtain ⟨ρ, hρ⟩ := exists_measure_eq_of_tendsto (fun s _ ↦ hm s) (μ := μ) fun ε hε ↦ by
    obtain ⟨δ, hδ, h⟩ := exists_pos_forall_measure_le_of_klDiv_le μ hC hε
    exact ⟨δ, hδ, fun s _ hs ↦ hU'.mono fun ν hν ↦ h s hs ν inferInstance hν⟩
  have hρ1 : IsProbabilityMeasure ρ :=
    ⟨tendsto_nhds_unique (hρ univ .univ ▸ hm univ) (by simp)⟩
  let ρ' : ProbabilityMeasure α := ⟨ρ, hρ1⟩
  -- Hence the integrals of bounded measurable functions converge to those against `ρ`.
  have hint {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
      Tendsto (fun ν : ProbabilityMeasure α ↦ ∫ x, f x ∂(ν : Measure α)) U (𝓝 (∫ x, f x ∂ρ)) :=
    tendsto_integral_of_forall_tendsto_measureReal (fun s hs ↦
      (ENNReal.tendsto_toReal (measure_ne_top ρ s)).comp (hρ s hs ▸ hm s)) hf hB
  suffices h : klDiv ρ μ ≤ C from ⟨ρ', h, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
    fun f ↦ hint f.continuous.measurable f.norm_coe_le_norm⟩
  -- Pass to the limit in the variational formula.
  rw [klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨B, hB⟩ ↦ le_of_tendsto
    (ENNReal.tendsto_ofReal ((hint hf hB).sub_const _)) (hU'.mono fun ν hν ↦ le_trans ?_ hν)
  rw [klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  exact le_iSup₂_of_le f hf (le_iSup_of_le ⟨B, hB⟩ le_rfl)

end TauCeti
