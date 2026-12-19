/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.IndependentSeries.ThreeSeries
import Mathlib.Analysis.PSeries

/-!
# Series with random signs

Let `ε i` be independent random signs, each with the Rademacher law, so that `ε i = ±1` with
probability `1 / 2` each, and let `a i` be real coefficients. The random series `∑ a i ε i`
converges almost surely exactly when `∑ a i ^ 2 < ∞`, with no assumption on the coefficients.
The terms `a i ε i` are centred with variance `a i ^ 2`, so this is the special case of the
two-series theorem and of its converse for uniformly bounded summands from
`TauCeti.Probability.IndependentSeries.ThreeSeries`.

For the coefficients `(i + 1) ^ (-α)` this says that `∑ ±(i + 1) ^ (-α)` converges almost surely
exactly for `α > 1 / 2`, although it converges absolutely only for `α > 1`.

## Main results

* `TauCeti.Probability.ae_exists_tendsto_sum_mul_rademacher_iff`: a random-sign series
  `∑ a i ε i` converges almost surely if and only if `∑ a i ^ 2 < ∞`.
* `TauCeti.Probability.ae_exists_tendsto_sum_rpow_mul_rademacher_iff`: the series
  `∑ (i + 1) ^ (-α) ε i` converges almost surely if and only if `1 / 2 < α`.

## References

* N. Moshayedi, *Lectures on Probability Theory*, arXiv:2010.16280, Example 8.12.
* R. Durrett, *Probability: Theory and Examples*, 5th edition, Example 2.5.7.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Series with random signs.** For independent random signs `ε i` with the Rademacher law and
real coefficients `a i`, the series `∑ a i ε i` converges almost surely if and only if the
squares `a i ^ 2` are summable. -/
theorem ae_exists_tendsto_sum_mul_rademacher_iff (ε : ℕ → Ω → ℝ) (hind : iIndepFun ε μ)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure μ) (a : ℕ → ℝ) :
    (∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ ∑ i ∈ range n, a i * ε i ω) atTop (𝓝 l)) ↔
      Summable fun i ↦ a i ^ 2 := by
  have := hind.isProbabilityMeasure
  let X (i : ℕ) (ω : Ω) := a i * ε i ω
  have hXind : iIndepFun X μ :=
    hind.comp (fun i x ↦ a i * x) fun i ↦ measurable_const.mul measurable_id
  have hXm (i : ℕ) : AEMeasurable (X i) μ := (hε i).aemeasurable.const_mul (a i)
  have hsign : ∀ᵐ ω ∂μ, ∀ i, |ε i ω| = 1 :=
    ae_all_iff.2 fun i ↦ by
      simpa only [Real.norm_eq_abs] using (hε i).ae_norm_eq_one_of_rademacherMeasure
  have hmean (i : ℕ) : μ[X i] = 0 := by
    simp only [X, integral_const_mul, (hε i).integral_rademacherMeasure, mul_zero]
  have hvar (i : ℕ) : variance (X i) μ = a i ^ 2 := by
    simp only [X, variance_const_mul, (hε i).variance_rademacherMeasure, mul_one]
  constructor
  · intro h
    -- On a path where the series converges, the terms `a i ε i`, of absolute value `|a i|`,
    -- tend to zero, so the coefficients are bounded.
    obtain ⟨ω, ⟨l, hl⟩, hω⟩ := (h.and hsign).exists
    have hzero : Tendsto (fun i ↦ |a i|) atTop (𝓝 0) := by
      have hterm := (hl.comp (tendsto_add_atTop_nat 1)).sub hl
      simp only [Function.comp_def, sum_range_succ, add_sub_cancel_left, sub_self] at hterm
      simpa only [abs_mul, hω, mul_one, abs_zero] using hterm.abs
    obtain ⟨C, hC⟩ := hzero.bddAbove_range
    have hXb (i : ℕ) : ∀ᵐ ω ∂μ, |X i ω| ≤ C := hsign.mono fun ω hω ↦ by
      simpa only [X, abs_mul, hω, mul_one] using hC (Set.mem_range_self i)
    have hS := ((ae_exists_tendsto_partialSum_iff_of_abs_le X hXind hXm hXb).1
      (by simpa only [partialSum_apply] using h)).2
    simpa only [hvar] using hS
  · intro hsum
    have hL2 (i : ℕ) : MemLp (X i) 2 μ :=
      (MemLp.of_bound (hε i).aemeasurable.aestronglyMeasurable 1
        ((hε i).ae_norm_eq_one_of_rademacherMeasure.mono fun _ h ↦ h.le)).const_mul (a i)
    simpa only [partialSum_apply] using ae_exists_tendsto_partialSum_of_summable_variance X
      hXind hL2 ⟨0, by simp only [hmean, sum_const_zero, tendsto_const_nhds]⟩
      (by simpa only [hvar] using hsum)

/-- **Random signs on a power sequence.** For independent random signs `ε i` with the Rademacher
law, the series `∑ (i + 1) ^ (-α) ε i` converges almost surely if and only if `1 / 2 < α`. -/
theorem ae_exists_tendsto_sum_rpow_mul_rademacher_iff (ε : ℕ → Ω → ℝ) (hind : iIndepFun ε μ)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure μ) (α : ℝ) :
    (∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ ∑ i ∈ range n, ((i : ℝ) + 1) ^ (-α) * ε i ω) atTop (𝓝 l)) ↔
      1 / 2 < α := by
  rw [ae_exists_tendsto_sum_mul_rademacher_iff ε hind hε]
  have hsq (i : ℕ) : (((i : ℝ) + 1) ^ (-α)) ^ 2 = (((i + 1 : ℕ) : ℝ) ^ (2 * α))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
    push_cast
    ring_nf
  simp only [hsq]
  rw [summable_nat_add_iff 1 (f := fun n : ℕ ↦ ((n : ℝ) ^ (2 * α))⁻¹), Real.summable_nat_rpow_inv]
  constructor <;> intro h <;> linarith

end TauCeti.Probability
