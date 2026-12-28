/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Convolution masses on the natural numbers

Convolution on `ℕ` is a finite discrete convolution at every singleton, for the masses and, if the
measures are σ-finite, for the real masses. This formula allows renewal equations on integer time to
be solved recursively. If one factor is restricted to a set `s`, only the terms with `j ∈ s` remain.
This gives a comparison of the tails `H < j ≤ n` of two convolution sums with a common factor.

Weighting a measure on `ℕ` by the state, `μ ↦ μ.withDensity (fun n => n)` (size-biasing up to
normalisation), obeys a Leibniz rule for convolution. For convolution powers this gives the
exchangeability identity `k E[S_j 1{S_k = n}] = j n P(S_k = n)` for sums `S_r` of independent
variables of a common law and `j ≤ k`, which is the combinatorial input of Dwass's formula for
the total progeny of a Galton–Watson process.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- The mass of a singleton under convolution on `ℕ` is a finite convolution sum. -/
theorem conv_apply_singleton_nat (μ ν : Measure ℕ) [SFinite ν] (n : ℕ) :
    (μ ∗ ν) {n} = ∑ j ∈ Finset.range (n + 1), μ {j} * ν {n - j} := by
  rw [conv, map_apply measurable_add (measurableSet_singleton n),
    prod_apply (by measurability), lintegral_countable']
  have hterm (j : ℕ) :
      ν (Prod.mk j ⁻¹' ((fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n})) =
        if j ≤ n then ν {n - j} else 0 := by
    split_ifs with hj
    · congr 1
      ext k
      simp only [mem_preimage, mem_singleton_iff]
      omega
    · have he : Prod.mk j ⁻¹' ((fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n}) = ∅ := by
        ext k
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        omega
      simp [he]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun j hj ↦ by
    have : ¬ j ≤ n := by simpa using hj
    simp [this])]
  exact Finset.sum_congr rfl fun j hj ↦ by
    simp [Nat.le_of_lt_succ (Finset.mem_range.1 hj), mul_comm]

/-- The real mass of a singleton under convolution of σ-finite measures on `ℕ` is a finite
convolution sum of real masses. Without σ-finiteness an atom can have infinite mass, which
`Measure.real` sends to `0`, and the formula can fail. -/
theorem conv_real_singleton_nat (μ ν : Measure ℕ) [SigmaFinite μ] [SigmaFinite ν] (n : ℕ) :
    (μ ∗ ν).real {n} = ∑ j ∈ Finset.range (n + 1), μ.real {j} * ν.real {n - j} := by
  simp only [measureReal_def, conv_apply_singleton_nat]
  rw [ENNReal.toReal_sum fun j _ ↦
    ENNReal.mul_ne_top measure_singleton_lt_top.ne measure_singleton_lt_top.ne]
  exact Finset.sum_congr rfl fun j _ ↦ ENNReal.toReal_mul

/-- The real mass at `n` of the convolution of the restriction of `μ` to `s` with `ρ` is the part
`j ∈ s` of the convolution sum of `μ` and `ρ`, for σ-finite measures on `ℕ`. -/
theorem restrict_conv_real_singleton_nat (μ ρ : Measure ℕ) [SigmaFinite μ] [SigmaFinite ρ]
    (s : Set ℕ) [DecidablePred (· ∈ s)] (n : ℕ) :
    (μ.restrict s ∗ ρ).real {n} =
      ∑ j ∈ Finset.range (n + 1) with j ∈ s, μ.real {j} * ρ.real {n - j} := by
  rw [conv_real_singleton_nat, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [measureReal_restrict_apply (measurableSet_singleton j)]
  split_ifs with hj
  · rw [singleton_inter_of_mem hj]
  · rw [singleton_inter_of_notMem hj, measureReal_empty, zero_mul]

/-- **Comparison of the tail of a convolution.** If the real masses of `ν` at `H < j ≤ n` are at
most `A` times those of `μ`, then the part `H < j ≤ n` of the convolution sum of `ν` and `ρ` at
`n` is at most `A` times the mass at `n` of the convolution of the restriction of `μ` to `j > H`
with `ρ`. The constant `A` can have any sign, and `ν` is an arbitrary measure. -/
theorem sum_Ioc_mul_le_mul_restrict_conv_real_singleton_nat (μ ν ρ : Measure ℕ)
    [SigmaFinite μ] [SigmaFinite ρ] {H n : ℕ} {A : ℝ}
    (hA : ∀ j, H < j → j ≤ n → ν.real {j} ≤ A * μ.real {j}) :
    ∑ j ∈ Finset.Ioc H n, ν.real {j} * ρ.real {n - j} ≤
      A * (μ.restrict (Ioi H) ∗ ρ).real {n} := by
  have hIoc : {j ∈ Finset.range (n + 1) | j ∈ Ioi H} = Finset.Ioc H n := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, mem_Ioi, Finset.mem_Ioc]
    omega
  rw [restrict_conv_real_singleton_nat, hIoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_Ioc] at hj
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hA j hj.1 hj.2) measureReal_nonneg

/-- **Exponential tilting commutes with convolution powers on `ℕ`.** If the masses of `μ` are those
of `ν` tilted by `c` and normalized by `d`, in the form `d * μ {k} = c ^ k * ν {k}` (so
`μ {k} = c ^ k ν {k} / d` when `0 < d < ∞`), then the convolution powers are tilted by `c` and
normalized by `d ^ a`: `d ^ a * μ^{*a} {b} = c ^ b * ν^{*a} {b}`. For `d = c` with `0 < c < ∞`,
this says that `μ^{*a} {b} = c ^ (b - a) ν^{*a} {b}`, with an integer exponent. -/
theorem pow_mul_convolutionPower_singleton {μ ν : Measure ℕ} {c d : ℝ≥0∞}
    (h : ∀ k, d * μ {k} = c ^ k * ν {k}) (a b : ℕ) :
    d ^ a * μ.convolutionPower a {b} = c ^ b * ν.convolutionPower a {b} := by
  induction a generalizing b with
  | zero => rcases b with _ | b <;> simp
  | succ a ih =>
    rw [convolutionPower_succ, convolutionPower_succ, conv_apply_singleton_nat,
      conv_apply_singleton_nat, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjb : j + (b - j) = b := Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 hj))
    calc d ^ (a + 1) * (μ.convolutionPower a {j} * μ {b - j})
        = (d ^ a * μ.convolutionPower a {j}) * (d * μ {b - j}) := by ring
      _ = (c ^ j * ν.convolutionPower a {j}) * (c ^ (b - j) * ν {b - j}) := by rw [ih, h]
      _ = c ^ b * (ν.convolutionPower a {j} * ν {b - j}) := by
        rw [← hjb, pow_add, Nat.add_sub_cancel_left]
        ring

/-- The **Leibniz rule** for size-biasing: weighting the convolution of two measures on `ℕ` by the
state is the sum of the two convolutions in which one factor is weighted. -/
theorem withDensity_natCast_conv (μ ρ : Measure ℕ) :
    (μ ∗ ρ).withDensity (fun n => (n : ℝ≥0∞)) =
      μ.withDensity (fun n => (n : ℝ≥0∞)) ∗ ρ + μ ∗ ρ.withDensity (fun n => (n : ℝ≥0∞)) := by
  refine ext_of_singleton fun n => ?_
  simp only [add_apply, withDensity_apply_singleton (measurable_of_countable _),
    conv_apply_singleton_nat, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  have hcast : (n : ℝ≥0∞) = i + (n - i : ℕ) := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' hin]
  rw [hcast]
  ring

/-- Size-biasing the convolution power `ν^{*(k+1)}` gives `k + 1` times the convolution of the
size-biased `ν` with `ν^{*k}`. -/
theorem withDensity_natCast_convolutionPower_succ (ν : Measure ℕ) (k : ℕ) :
    (ν.convolutionPower (k + 1)).withDensity (fun n => (n : ℝ≥0∞)) =
      ((k + 1 : ℕ) : ℝ≥0∞) • (ν.withDensity (fun n => (n : ℝ≥0∞)) ∗ ν.convolutionPower k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [convolutionPower_succ, withDensity_natCast_conv, ih, conv_smul_left, conv_assoc,
      ← convolutionPower_succ, conv_comm (ν.convolutionPower (k + 1)), Nat.cast_succ (k + 1),
      add_smul, one_smul]

/-- The exchangeability identity behind Dwass's formula: for sums `S_r` of independent variables
of law `ν` and `j ≤ k`, `k E[S_j 1{S_k = n}] = j n P(S_k = n)`, written with the size-biased law
of `S_j` convolved with the law `ν^{*(k-j)}` of the remaining sum. -/
theorem natCast_mul_withDensity_convolutionPower_conv_apply (ν : Measure ℕ) {j k : ℕ}
    (hjk : j ≤ k) (n : ℕ) :
    (k : ℝ≥0∞) * ((ν.convolutionPower j).withDensity (fun n => (n : ℝ≥0∞)) ∗
        ν.convolutionPower (k - j)) {n} =
      j * (n * ν.convolutionPower k {n}) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · -- the size-biased point mass at `0` vanishes
    simp [dirac_withDensity]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjk
  -- write `k = j + 1 + r` as `j + r + 1`, the index at which the Leibniz rule applies, and
  -- evaluate the Leibniz rule for `ν^{*(j+r+1)}` at `{n}`
  rw [Nat.add_sub_cancel_left, Nat.add_right_comm j 1 r]
  have hD := congrArg (fun μ : Measure ℕ => μ {n})
    (withDensity_natCast_convolutionPower_succ ν (j + r))
  rw [withDensity_natCast_convolutionPower_succ, conv_smul_left, conv_assoc,
    ← convolutionPower_add]
  simp only [withDensity_apply_singleton (measurable_of_countable _), smul_apply,
    smul_eq_mul] at hD ⊢
  rw [hD]
  push_cast
  ring

end MeasureTheory.Measure
