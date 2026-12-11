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
the Riemann-Lebesgue lemma, applied to the Radon-Nikodym density of `P`. A probability law on `ℝ`
whose characteristic function tends to `0` at infinity is not a lattice law, since the
characteristic function of a lattice law has modulus one at arbitrarily large frequencies. It
then satisfies Cramér's condition: for every `δ > 0` its characteristic function is bounded by
some `η < 1` on `δ ≤ |t|`.

A square-integrable real random variable whose law is not a lattice law is not almost surely
constant, so its variance is positive.

## Main results

* `MeasureTheory.Measure.AbsolutelyContinuous.tendsto_charFun_cocompact`: the Riemann-Lebesgue
  lemma for absolutely continuous measures.
* `MeasureTheory.Measure.not_isLatticeLaw_of_tendsto_cocompact`: a probability law on `ℝ` whose
  characteristic function vanishes at infinity is not a lattice law.
* `MeasureTheory.Measure.exists_lt_one_forall_norm_charFun_le_of_tendsto_cocompact`: Cramér's
  condition for a probability law whose characteristic function vanishes at infinity.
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

/-- A probability law on `ℝ` whose characteristic function tends to `0` at infinity is not a
lattice law: a law carried by `a + hℤ` is also carried by `a + (h / k)ℤ`, so its characteristic
function has modulus one at every frequency `2πk / h`. -/
theorem not_isLatticeLaw_of_tendsto_cocompact {P : Measure ℝ} [IsProbabilityMeasure P]
    (hdecay : Tendsto (charFun P) (cocompact ℝ) (𝓝 0)) : ¬ P.IsLatticeLaw := by
  intro hP
  obtain ⟨a, h, hh, ha⟩ := (isLatticeLaw_def P).1 hP
  have h1 (k : ℕ) : ‖charFun P (2 * π / (h / (k + 1)))‖ = 1 := by
    refine (norm_charFun_two_pi_div_eq_one_iff (by positivity)).2 ⟨a, measure_mono_null
      (compl_subset_compl.2 (range_subset_iff.2 fun j ↦ ⟨j * (k + 1), ?_⟩)) ha⟩
    push_cast
    field_simp
  have ht : Tendsto (fun k : ℕ ↦ 2 * π / (h / (k + 1))) atTop atTop := by
    have h₀ := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    refine (h₀.atTop_mul_const (div_pos Real.two_pi_pos hh)).congr fun k ↦ ?_
    field_simp
  have hlim := (hdecay.comp (ht.mono_right atTop_le_cocompact)).norm
  rw [norm_zero] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (hlim.congr h1))

/-- **Cramér's condition.** If the characteristic function of a probability law on `ℝ` tends
to `0` at infinity, then for every `δ > 0` it is bounded by some `η < 1` on `δ ≤ |t|`. -/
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
  exists_lt_one_forall_norm_charFun_le_of_tendsto_cocompact h.tendsto_charFun_cocompact hδ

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
