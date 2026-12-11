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
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.WithDensity

/-!
# Cramér's condition

A measure `P` on a real inner product space satisfies *Cramér's condition* when its
characteristic function is bounded by a constant `c < 1` outside some ball:
`∃ c < 1, ∃ R, ∀ t, R ≤ ‖t‖ → ‖charFun P t‖ ≤ c`. For a probability law this is
`limsup_{‖t‖ → ∞} ‖charFun P t‖ < 1`. On the zero space it holds for every measure, since no
`t` has `‖t‖ ≥ R` once `R > 0`.

If a probability law `P` dominates a nonzero measure `ν` (that is, `ν ≤ P`) of total mass `α`,
then `‖charFun P t‖ ≤ (1 - α) + ‖charFun ν t‖`. When the characteristic function of `ν` tends to
`0` at infinity, `P` therefore satisfies Cramér's condition, with limsup at most `1 - α`. By the
Riemann–Lebesgue lemma this applies to every nonzero absolutely continuous component
`ν = volume.withDensity f ≤ P` on a finite-dimensional space.

## Main definitions

* `MeasureTheory.Measure.SatisfiesCramerCondition P`: Cramér's condition.

## Main results

* `MeasureTheory.Measure.satisfiesCramerCondition_iff_eventually_cobounded`: Cramér's condition
  is a bound `c < 1` on `‖charFun P‖` eventually along the cobounded filter.
* `MeasureTheory.Measure.SatisfiesCramerCondition.of_eventually_cocompact`: a bound `c < 1`
  outside a compact set gives Cramér's condition.
* `MeasureTheory.Measure.norm_charFun_le_of_le`: for finite measures `ν ≤ P`,
  `‖charFun P t‖ ≤ P(E) - ν(E) + ‖charFun ν t‖`.
* `MeasureTheory.Measure.SatisfiesCramerCondition.of_le_of_tendsto`: a probability law that
  dominates a nonzero measure whose characteristic function tends to `0` at infinity satisfies
  Cramér's condition.
* `MeasureTheory.Measure.satisfiesCramerCondition_of_withDensity_le`: on a finite-dimensional
  space, a probability law with a nonzero absolutely continuous component
  `volume.withDensity f ≤ P` satisfies Cramér's condition.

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

/-- If a finite measure `P` dominates a measure `ν`, then the characteristic function of `P` is
bounded by the mass of `P - ν` plus the modulus of the characteristic function of `ν`:
`‖charFun P t‖ ≤ P(E) - ν(E) + ‖charFun ν t‖`. -/
theorem norm_charFun_le_of_le {P ν : Measure E} [IsFiniteMeasure P] (hle : ν ≤ P) (t : E) :
    ‖charFun P t‖ ≤ P.real Set.univ - ν.real Set.univ + ‖charFun ν t‖ := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le P hle
  have hP : P - ν + ν = P := sub_add_cancel_of_le hle
  -- If the kernel is not measurable for `P`, then `charFun P t` is the junk value `0`.
  by_cases hk : AEStronglyMeasurable (fun x ↦ cexp (inner ℝ x t * I)) P
  swap
  · rw [charFun_apply, integral_undef fun h ↦ hk h.1, norm_zero]
    have : ν.real Set.univ ≤ P.real Set.univ :=
      ENNReal.toReal_mono (measure_ne_top P _) (hle Set.univ)
    rw [← sub_nonneg] at this
    positivity
  have hint : Integrable (fun x ↦ cexp (inner ℝ x t * I)) P :=
    .of_bound hk 1 (.of_forall fun x ↦ (norm_exp_ofReal_mul_I _).le)
  have hadd : charFun P t = charFun (P - ν) t + charFun ν t := by
    conv_lhs => rw [← hP]
    simp only [charFun_apply]
    exact integral_add_measure (hint.mono_measure sub_le) (hint.mono_measure hle)
  have hsub : ‖charFun (P - ν) t‖ ≤ (P - ν).real Set.univ := by
    rw [charFun_apply]
    simpa using norm_integral_le_of_norm_le_const (μ := P - ν) (C := 1)
      (.of_forall fun x ↦ (norm_exp_ofReal_mul_I _).le)
  have hmass : P.real Set.univ = (P - ν).real Set.univ + ν.real Set.univ := by
    conv_lhs => rw [← hP]
    exact measureReal_add_apply
  calc ‖charFun P t‖ ≤ (P - ν).real Set.univ + ‖charFun ν t‖ := by
        rw [hadd]
        exact (norm_add_le _ _).trans (by gcongr)
    _ = P.real Set.univ - ν.real Set.univ + ‖charFun ν t‖ := by rw [hmass, add_sub_cancel_right]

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

/-- **Cramér's condition for a law with an absolutely continuous component.** On a
finite-dimensional real inner product space, a probability law `P` that dominates a nonzero
measure `volume.withDensity f` satisfies Cramér's condition. The density `f` need not be
measurable. -/
theorem satisfiesCramerCondition_of_withDensity_le [FiniteDimensional ℝ E] [BorelSpace E]
    (P : Measure E) [IsProbabilityMeasure P] (f : E → ℝ≥0∞) (hf : volume.withDensity f ≤ P)
    (hpos : volume.withDensity f ≠ 0) : P.SatisfiesCramerCondition := by
  set ν := volume.withDensity f
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le P hf
  refine .of_le_of_tendsto hf hpos ?_
  have hc : (-(2 * π)⁻¹ : ℝ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hscale : Tendsto (fun t : E ↦ (-(2 * π)⁻¹ : ℝ) • t) (cocompact E) (cocompact E) :=
    (Homeomorph.smulOfNeZero _ hc).isClosedEmbedding.tendsto_cocompact
  rw [← withDensity_rnDeriv_eq ν volume (withDensity_absolutelyContinuous _ _),
    funext (charFun_withDensity_eq_fourier (measurable_rnDeriv ν volume).aemeasurable
      (rnDeriv_lt_top ν volume))]
  exact (tendsto_integral_exp_inner_smul_cocompact _).comp hscale

end MeasureTheory.Measure
