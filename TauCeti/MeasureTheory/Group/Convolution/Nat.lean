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

Convolution on `ℕ` is a finite discrete convolution at every singleton. This formula
allows renewal equations on integer time to be solved recursively. It also shows that exponential
tilting, replacing the masses `ν{k}` by multiples of `t ^ k ν{k}`, commutes with convolution
powers (`MeasureTheory.Measure.pow_mul_convolutionPower_singleton`). This is the computation
behind the duality principle for Galton–Watson processes.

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

/-- **Exponential tilting commutes with convolution powers.** If `c ν'{k} = t ^ k ν{k}` for every
`k`, then `c ^ n ν'^{*n}{k} = t ^ k ν^{*n}{k}` for all `n` and `k`.

For example, take `c = t` with `0 < t < ∞`, so that `ν'` has masses `t ^ (k - 1) ν{k}`, with an
integer exponent. Then `ν'^{*n}` has masses `t ^ (k - n) ν^{*n}{k}`. -/
theorem pow_mul_convolutionPower_singleton (ν : Measure ℕ) {ν' : Measure ℕ} {c t : ℝ≥0∞}
    (h : ∀ k, c * ν' {k} = t ^ k * ν {k}) (n k : ℕ) :
    c ^ n * ν'.convolutionPower n {k} = t ^ k * ν.convolutionPower n {k} := by
  induction n generalizing k with
  | zero =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [dirac_apply', hk]
  | succ n ih =>
    simp only [convolutionPower_succ, conv_apply_singleton_nat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hpow : t ^ j * t ^ (k - j) = t ^ k := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 hj))]
    calc c ^ (n + 1) * (ν'.convolutionPower n {j} * ν' {k - j})
        = c ^ n * ν'.convolutionPower n {j} * (c * ν' {k - j}) := by ring
      _ = t ^ j * ν.convolutionPower n {j} * (t ^ (k - j) * ν {k - j}) := by rw [ih, h]
      _ = t ^ k * (ν.convolutionPower n {j} * ν {k - j}) := by rw [← hpow]; ring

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
