/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecificLimits.GeometricSubsequence

/-!
# Geometric blocks in accumulated variance

Write `B n = ∑ k < n, ∫ ω, X k ω ^ 2 ∂P`. For independent centered summands this is the
variance of the partial sum. Kolmogorov's condition bounds `|X n|` almost surely by constants
`m n` with `m n / √(B (n + 1) / log (log (B (n + 1)))) → 0` and requires `B n → ∞`.

This file proves that each increment of `B` is negligible relative to `B`, and constructs
monotone first-crossing indices `n k → ∞` with `B (n k) / q ^ k → 1` for every `q > 1`.
Thus neither the initial zero variances nor the overshoot at a geometric level obstructs
blocking on the variance scale. The argument only needs a finite measure, the absolute
bounds and divergence; measurability, independence and centering are unnecessary here.

## References

* A. Kolmogoroff, *Über das Gesetz des iterierten Logarithmus*, Mathematische Annalen 101
  (1929), 126–135, §§2–3: geometric blocking on the accumulated-variance scale.
-/

public section

open Filter MeasureTheory Finset Real
open scoped Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {X : ℕ → Ω → ℝ} {m : ℕ → ℝ}

/-- Summands eventually bounded by `m n = o(√(b n / log (log (b n))))` have second moments `o(b n)`
for any scale `b n → ∞`, under a finite measure. No measurability is required. -/
theorem tendsto_integral_sq_div_of_abs_le {b : ℕ → ℝ}
    (hb : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P, |X n ω| ≤ m n) (hb_top : Tendsto b atTop atTop)
    (hm : Tendsto (fun n ↦ m n / √(b n / log (log (b n)))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∫ ω, X n ω ^ 2 ∂P) / b n) atTop (𝓝 0) := by
  have hL : Tendsto (fun n ↦ log (log (b n))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp hb_top)
  have hv : ∀ᶠ n : ℕ in atTop, (∫ ω, X n ω ^ 2 ∂P) ≤ m n ^ 2 * P.real Set.univ := by
    filter_upwards [hb] with n hn
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le_const (f := fun ω ↦ X n ω ^ 2)
        (hn.mono fun ω hω ↦ by
          simpa only [Real.norm_eq_abs, abs_pow] using
            pow_le_pow_left₀ (abs_nonneg _) hω 2))
  have hupper := (hm.pow 2).mul_const (P.real Set.univ)
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hb_top.eventually_ge_atTop 0] with n hn
    exact div_nonneg (integral_nonneg fun ω ↦ sq_nonneg _) hn
  filter_upwards [hb_top.eventually_gt_atTop 0, hL.eventually_ge_atTop 1, hv] with n hn hLn hvn
  have hLn0 : 0 < log (log (b n)) := by linarith
  have hden : 0 < b n / log (log (b n)) := div_pos hn hLn0
  calc (∫ ω, X n ω ^ 2 ∂P) / b n
      ≤ (m n ^ 2 * P.real Set.univ) / b n :=
        div_le_div_of_nonneg_right hvn hn.le
    _ ≤ (m n ^ 2 * P.real Set.univ) / (b n / log (log (b n))) :=
        div_le_div_of_nonneg_left (by positivity) hden (div_le_self hn.le hLn)
    _ = (m n / √(b n / log (log (b n)))) ^ 2 * P.real Set.univ := by
        rw [div_pow, sq_sqrt hden.le]
        ring

/-- **Geometric variance blocks.** Under Kolmogorov's bound, for every `q > 1` there are
monotone indices `n k → ∞` whose accumulated second moments are asymptotic to `q ^ k`.
Each index is the first crossing of its level. For independent centered summands these
are geometric blocks in the variance of the partial sums. -/
theorem exists_geometric_subseq_sum_integral_sq_of_abs_le
    (hb : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P, |X n ω| ≤ m n)
    (hB : Tendsto (fun n ↦ ∑ k ∈ range n, ∫ ω, X k ω ^ 2 ∂P) atTop atTop)
    (hm : Tendsto (fun n ↦ m n /
      √((∑ k ∈ range (n + 1), ∫ ω, X k ω ^ 2 ∂P) /
        log (log (∑ k ∈ range (n + 1), ∫ ω, X k ω ^ 2 ∂P)))) atTop (𝓝 0))
    {q : ℝ} (hq : 1 < q) :
    ∃ n : ℕ → ℕ, Monotone n ∧ Tendsto n atTop atTop ∧
      Tendsto (fun j ↦ (∑ k ∈ range (n j), ∫ ω, X k ω ^ 2 ∂P) / q ^ j) atTop (𝓝 1) ∧
      (∀ j, q ^ j ≤ ∑ k ∈ range (n j), ∫ ω, X k ω ^ 2 ∂P) ∧
      (∀ j i, i < n j → (∑ k ∈ range i, ∫ ω, X k ω ^ 2 ∂P) < q ^ j) := by
  let B : ℕ → ℝ := fun n ↦ ∑ k ∈ range n, ∫ ω, X k ω ^ 2 ∂P
  have hBs := hB.comp (tendsto_add_atTop_nat 1)
  have hsmall := tendsto_integral_sq_div_of_abs_le hb hBs hm
  have hratio : Tendsto (fun n ↦ B n / B (n + 1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hsmall
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hBs.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply] at hn ⊢
    dsimp only [B]
    rw [← div_self (ne_of_gt hn), ← sub_div, sum_range_succ]
    ring
  refine TauCeti.exists_monotone_subseq_tendsto_div_pow ?_ hratio hq
  refine not_bddAbove_iff.2 fun r ↦ ?_
  obtain ⟨n, hn⟩ := (hB.eventually_gt_atTop r).exists
  exact ⟨B n, ⟨n, rfl⟩, hn⟩

end TauCeti.Probability
