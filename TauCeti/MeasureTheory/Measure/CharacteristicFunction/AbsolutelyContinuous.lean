/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice.Law
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.WithDensity

/-!
# Characteristic functions of absolutely continuous laws

A measure `P` on a finite-dimensional real inner product space that is absolutely continuous with
respect to Lebesgue measure has a characteristic function that tends to `0` at infinity: this is
the Riemann-Lebesgue lemma, applied to the Radon-Nikodym density of `P`. On the real line such a
law gives measure `0` to every countable set, so it is not a lattice law. A probability law on
`ℝ` that is not a lattice law and whose characteristic function tends to `0` at infinity then
satisfies Cramér's condition: for every `δ > 0` its characteristic function is bounded by some
`η < 1` on `δ ≤ |t|`.

A square-integrable real random variable whose law is not a lattice law is not almost surely
constant, so its variance is positive.

## Main results

* `MeasureTheory.Measure.AbsolutelyContinuous.tendsto_charFun_cocompact`: the Riemann-Lebesgue
  lemma for absolutely continuous measures.
* `MeasureTheory.Measure.AbsolutelyContinuous.not_isLatticeLaw`: a nonzero measure on `ℝ` that is
  absolutely continuous with respect to Lebesgue measure is not a lattice law.
* `MeasureTheory.Measure.exists_lt_one_forall_norm_charFun_le_of_tendsto_cocompact`: Cramér's
  condition for a nonlattice probability law whose characteristic function vanishes at infinity.
* `MeasureTheory.Measure.AbsolutelyContinuous.exists_lt_one_forall_norm_charFun_le`: Cramér's
  condition for an absolutely continuous probability law on `ℝ`.
* `TauCeti.Probability.variance_pos_of_not_isLatticeLaw`: a square-integrable random variable
  whose law is not a lattice law has positive variance.
-/

public section

open Filter Set
open scoped Topology ENNReal Real

namespace MeasureTheory.Measure

/-- **The Riemann-Lebesgue lemma for absolutely continuous measures.** The characteristic function
of a measure that is absolutely continuous with respect to Lebesgue measure tends to `0` at
infinity. -/
theorem AbsolutelyContinuous.tendsto_charFun_cocompact {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {P : Measure V} (h : P ≪ volume) :
    Tendsto (charFun P) (cocompact V) (𝓝 0) := by
  by_cases hP : IsFiniteMeasure P
  swap
  · rw [TauCeti.charFun_of_not_isFiniteMeasure hP]
    exact tendsto_const_nhds
  have hc : (-(2 * π)⁻¹ : ℝ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hscale : Tendsto (fun t : V ↦ (-(2 * π)⁻¹ : ℝ) • t) (cocompact V) (cocompact V) :=
    (Homeomorph.smulOfNeZero _ hc).isClosedEmbedding.tendsto_cocompact
  rw [← withDensity_rnDeriv_eq P volume h,
    funext (charFun_withDensity_eq_fourier (measurable_rnDeriv P volume).aemeasurable
      (rnDeriv_lt_top P volume))]
  exact (tendsto_integral_exp_inner_smul_cocompact _).comp hscale

/-- A nonzero measure on `ℝ` that is absolutely continuous with respect to Lebesgue measure is not
a lattice law: it gives measure `0` to every countable set. -/
theorem AbsolutelyContinuous.not_isLatticeLaw {P : Measure ℝ} (h : P ≪ volume) (hP : P ≠ 0) :
    ¬ P.IsLatticeLaw := by
  rw [isLatticeLaw_def]
  rintro ⟨a, b, -, hb⟩
  have hnull : P (range fun k : ℤ ↦ a + b * k) = 0 := h ((countable_range _).measure_zero volume)
  apply hP
  rw [← measure_univ_eq_zero, ← union_compl_self (range fun k : ℤ ↦ a + b * k)]
  exact measure_union_null hnull hb

/-- **Cramér's condition.** If the characteristic function of a nonlattice probability law on `ℝ`
tends to `0` at infinity, then for every `δ > 0` it is bounded by some `η < 1` on `δ ≤ |t|`. -/
theorem exists_lt_one_forall_norm_charFun_le_of_tendsto_cocompact {P : Measure ℝ}
    [IsProbabilityMeasure P] (hP : ¬ P.IsLatticeLaw)
    (hdecay : Tendsto (charFun P) (cocompact ℝ) (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η < 1, ∀ t : ℝ, δ ≤ |t| → ‖charFun P t‖ ≤ η := by
  -- Outside a compact set `K` the modulus is at most `1 / 2`; on the rest it is bounded by
  -- compactness.
  obtain ⟨K, hK, hKc⟩ := (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_closedBall).1
    hdecay (1 / 2) (by norm_num)
  have hK' : IsCompact (K ∩ {t : ℝ | δ ≤ |t|}) :=
    hK.inter_right (isClosed_le continuous_const continuous_abs)
  obtain ⟨c, hc, hle⟩ := exists_lt_one_forall_norm_charFun_le_of_not_isLatticeLaw hP hK'
    fun h ↦ by simp only [mem_inter_iff, mem_ofPred_eq, abs_zero] at h; linarith [h.2]
  refine ⟨max c (1 / 2), max_lt hc (by norm_num), fun t ht ↦ ?_⟩
  by_cases htK : t ∈ K
  · exact (hle t ⟨htK, ht⟩).trans (le_max_left _ _)
  · have := hKc t htK
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_right _ _)

/-- **Cramér's condition for absolutely continuous laws.** The characteristic function of a
probability law on `ℝ` that is absolutely continuous with respect to Lebesgue measure is bounded,
for every `δ > 0`, by some `η < 1` on `δ ≤ |t|`. -/
theorem AbsolutelyContinuous.exists_lt_one_forall_norm_charFun_le {P : Measure ℝ}
    [IsProbabilityMeasure P] (h : P ≪ volume) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η < 1, ∀ t : ℝ, δ ≤ |t| → ‖charFun P t‖ ≤ η :=
  exists_lt_one_forall_norm_charFun_le_of_tendsto_cocompact
    (h.not_isLatticeLaw (IsProbabilityMeasure.ne_zero P)) h.tendsto_charFun_cocompact hδ

end MeasureTheory.Measure

namespace TauCeti.Probability

open MeasureTheory ProbabilityTheory

/-- A square-integrable real random variable whose law is not a lattice law has positive
variance: a variance `0` would make it almost surely constant, and a point mass is a lattice
law. -/
theorem variance_pos_of_not_isLatticeLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (h : ¬ (P.map X).IsLatticeLaw) :
    0 < Var[X; P] := by
  refine (variance_nonneg X P).lt_of_ne fun h0 ↦ h ?_
  rw [Measure.map_congr (ae_eq_integral_of_variance_eq_zero hX h0.symm), Measure.map_const]
  obtain ⟨a, b, hb, hab⟩ := (Measure.isLatticeLaw_def _).1 (Measure.isLatticeLaw_dirac P[X])
  exact (Measure.isLatticeLaw_def _).2 ⟨a, b, hb, by simp [hab]⟩

end TauCeti.Probability
