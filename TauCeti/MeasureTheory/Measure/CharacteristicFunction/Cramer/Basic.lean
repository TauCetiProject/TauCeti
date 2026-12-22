/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice.Law
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.WithDensity

/-!
# Cramér's condition

A measure `P` on a real inner product space satisfies *Cramér's condition* when its
characteristic function is bounded by a constant `c < 1` outside some ball:
`∃ c < 1, ∃ R, ∀ t, R ≤ ‖t‖ → ‖charFun P t‖ ≤ c`. For a probability law this is
`limsup_{‖t‖ → ∞} ‖charFun P t‖ < 1`. On the zero space it holds for every measure, since no
`t` has `‖t‖ ≥ R` once `R > 0`.

If a probability law `P` dominates a nonzero measure `ν` (that is, `ν ≤ P`) of total mass `α`,
then `‖charFun P t‖ ≤ (1 - α) + ‖charFun ν t‖` (`MeasureTheory.Measure.norm_charFun_le_of_le`).
When the characteristic function of `ν` tends to `0` at infinity, `P` therefore satisfies
Cramér's condition, with limsup at most `1 - α`. By the Riemann–Lebesgue lemma this applies to
every nonzero absolutely continuous component `ν = volume.withDensity f ≤ P` on a
finite-dimensional space.

On `ℝ`, a probability law whose characteristic function tends to `0` at infinity is not a lattice
law, so it satisfies the stronger form of Cramér's condition: for every `δ > 0` there is `η < 1`
with `‖charFun P t‖ ≤ η` on `δ ≤ |t|`.

## Main definitions

* `MeasureTheory.Measure.SatisfiesCramerCondition P`: Cramér's condition.

## Main results

* `MeasureTheory.Measure.satisfiesCramerCondition_iff_eventually_cobounded`: Cramér's condition
  is a bound `c < 1` on `‖charFun P‖` eventually along the cobounded filter.
* `MeasureTheory.Measure.SatisfiesCramerCondition.of_eventually_cocompact`: a bound `c < 1`
  outside a compact set gives Cramér's condition.
* `MeasureTheory.Measure.SatisfiesCramerCondition.of_le_of_tendsto`: a probability law that
  dominates a nonzero measure whose characteristic function tends to `0` at infinity satisfies
  Cramér's condition.
* `MeasureTheory.Measure.satisfiesCramerCondition_of_withDensity_le`: on a finite-dimensional
  space, a probability law with a nonzero absolutely continuous component
  `volume.withDensity f ≤ P` satisfies Cramér's condition.
* `MeasureTheory.Measure.AbsolutelyContinuous.tendsto_charFun_cocompact`: the Riemann-Lebesgue
  lemma for absolutely continuous measures.
* `MeasureTheory.Measure.exists_lt_one_forall_norm_charFun_le_of_tendsto_cocompact`: the stronger
  form of Cramér's condition, `‖charFun P t‖ ≤ η < 1` on `δ ≤ |t|` for every `δ > 0`, for a
  probability law on `ℝ` whose characteristic function tends to `0` at infinity.

## References

* P. Hall, *The Bootstrap and Edgeworth Expansion*, Springer, 1992, (2.34), p. 56, and p. 57
  (proved on pp. 65–66).

The definition is adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), `CKSD/Asymptotics/Expansions.lean`
(`SatisfiesCramerCondition`).
-/

public section

open Filter Bornology Complex
open scoped Topology ENNReal Real

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- **Cramér's condition**: the characteristic function of `P` is bounded by a constant `c < 1`
outside some ball. For a probability law this is `limsup_{‖t‖ → ∞} ‖charFun P t‖ < 1`. -/
def SatisfiesCramerCondition (P : Measure E) : Prop :=
  ∃ c < 1, ∃ R : ℝ, ∀ t : E, R ≤ ‖t‖ → ‖charFun P t‖ ≤ c

/-- Unfolding `SatisfiesCramerCondition`. -/
theorem satisfiesCramerCondition_def (P : Measure E) :
    P.SatisfiesCramerCondition ↔ ∃ c < 1, ∃ R : ℝ, ∀ t : E, R ≤ ‖t‖ → ‖charFun P t‖ ≤ c :=
  Iff.rfl

/-- Cramér's condition says that `‖charFun P‖` is eventually bounded by some `c < 1` along the
cobounded filter, that is, outside a bounded set. -/
theorem satisfiesCramerCondition_iff_eventually_cobounded (P : Measure E) :
    P.SatisfiesCramerCondition ↔ ∃ c < 1, ∀ᶠ t in cobounded E, ‖charFun P t‖ ≤ c := by
  simp only [satisfiesCramerCondition_def, ← comap_norm_atTop, eventually_comap,
    eventually_atTop]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ⟨fun ⟨R, hR⟩ ↦ ⟨R, fun r hr t ht ↦
    hR t (ht ▸ hr)⟩, fun ⟨R, hR⟩ ↦ ⟨R, fun t ht ↦ hR ‖t‖ ht t rfl⟩⟩

/-- A bound `‖charFun P t‖ ≤ c < 1` outside a compact set gives Cramér's condition. -/
theorem SatisfiesCramerCondition.of_eventually_cocompact {P : Measure E} {c : ℝ} (hc : c < 1)
    (h : ∀ᶠ t in cocompact E, ‖charFun P t‖ ≤ c) : P.SatisfiesCramerCondition :=
  (satisfiesCramerCondition_iff_eventually_cobounded P).2
    ⟨c, hc, Metric.cobounded_le_cocompact h⟩

/-- **Cramér's condition from a dominated component.** A probability law `P` that dominates a
nonzero measure `ν` whose characteristic function tends to `0` at infinity satisfies Cramér's
condition. -/
theorem SatisfiesCramerCondition.of_le_of_tendsto {P ν : Measure E} [IsProbabilityMeasure P]
    (hle : ν ≤ P) (hν : ν ≠ 0) (hdecay : Tendsto (charFun ν) (cocompact E) (𝓝 0)) :
    P.SatisfiesCramerCondition := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le P hle
  have hα : 0 < ν.real Set.univ :=
    ENNReal.toReal_pos (measure_univ_ne_zero.2 hν) (measure_ne_top ν _)
  refine .of_eventually_cocompact (c := 1 - ν.real Set.univ / 2) (by linarith) ?_
  have h0 : Tendsto (fun t ↦ ‖charFun ν t‖) (cocompact E) (𝓝 0) := by
    simpa using hdecay.norm
  filter_upwards [h0.eventually (eventually_le_nhds (half_pos hα))] with t ht
  have h := norm_charFun_le_of_le hle t
  rw [probReal_univ] at h
  linarith

/-- **The Riemann-Lebesgue lemma for absolutely continuous measures.** The characteristic function
of a measure that is absolutely continuous with respect to Lebesgue measure tends to `0` at
infinity. For a finite measure this is the Riemann-Lebesgue lemma, applied to its density.

For an infinite measure the characteristic function is identically `0` by the convention of the
Bochner integral. -/
theorem AbsolutelyContinuous.tendsto_charFun_cocompact [FiniteDimensional ℝ E] [BorelSpace E]
    {P : Measure E} (h : P ≪ volume) :
    Tendsto (charFun P) (cocompact E) (𝓝 0) := by
  by_cases hP : IsFiniteMeasure P
  swap
  · rw [TauCeti.charFun_of_not_isFiniteMeasure hP]
    exact tendsto_const_nhds
  have hc : (-(2 * π)⁻¹ : ℝ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hscale : Tendsto (fun t : E ↦ (-(2 * π)⁻¹ : ℝ) • t) (cocompact E) (cocompact E) :=
    (Homeomorph.smulOfNeZero _ hc).isClosedEmbedding.tendsto_cocompact
  rw [← withDensity_rnDeriv_eq P volume h,
    funext (charFun_withDensity_eq_fourier (measurable_rnDeriv P volume).aemeasurable
      (rnDeriv_lt_top P volume))]
  exact (tendsto_integral_exp_inner_smul_cocompact _).comp hscale

/-- **Cramér's condition for a law with an absolutely continuous component.** On a
finite-dimensional real inner product space, a probability law `P` that dominates a nonzero
measure `volume.withDensity f` satisfies Cramér's condition. The density `f` need not be
measurable. -/
theorem satisfiesCramerCondition_of_withDensity_le [FiniteDimensional ℝ E] [BorelSpace E]
    (P : Measure E) [IsProbabilityMeasure P] (f : E → ℝ≥0∞) (hf : volume.withDensity f ≤ P)
    (hpos : volume.withDensity f ≠ 0) : P.SatisfiesCramerCondition :=
  .of_le_of_tendsto hf hpos (withDensity_absolutelyContinuous _ _).tendsto_charFun_cocompact

/-- **Cramér's condition, stronger form.** If the characteristic function of a probability law
on `ℝ` tends to `0` at infinity, then for every `δ > 0` it is bounded by some `η < 1` on
`δ ≤ |t|`. This is stronger than `MeasureTheory.Measure.SatisfiesCramerCondition`, which gives
such a bound only for large `|t|`. -/
theorem exists_lt_one_forall_norm_charFun_le_of_tendsto_cocompact {P : Measure ℝ}
    [IsProbabilityMeasure P] (hdecay : Tendsto (charFun P) (cocompact ℝ) (𝓝 0)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ η < 1, ∀ t : ℝ, δ ≤ |t| → ‖charFun P t‖ ≤ η := by
  -- Outside a compact set `K` the modulus is at most `1 / 2`; on the rest it is bounded by
  -- compactness.
  obtain ⟨K, hK, hKc⟩ := (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_closedBall).1
    hdecay (1 / 2) (by norm_num)
  have hK' : IsCompact (K ∩ {t : ℝ | δ ≤ |t|}) :=
    hK.inter_right (isClosed_le continuous_const continuous_abs)
  obtain ⟨c, hc, hle⟩ := exists_lt_one_forall_norm_charFun_le_of_not_isLatticeLaw
    (not_isLatticeLaw_of_tendsto_cocompact hdecay) hK'
    fun h ↦ by simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, abs_zero] at h; linarith [h.2]
  refine ⟨max c (1 / 2), max_lt hc (by norm_num), fun t ht ↦ ?_⟩
  by_cases htK : t ∈ K
  · exact (hle t ⟨htK, ht⟩).trans (le_max_left _ _)
  · have := hKc t htK
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_right _ _)

end MeasureTheory.Measure
