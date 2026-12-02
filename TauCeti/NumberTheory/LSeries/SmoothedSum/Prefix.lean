/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.SeriesTail

/-!
# From a large smoothed Dirichlet series to a finite prefix

An exponentially weighted Dirichlet-series tail that is large at `s + δ`, with `δ ≥ 0`,
forces a large unsmoothed prefix at `s`. The upper cutoff is the smoothing scale times a
squared logarithm, so the resulting prefixes can be used in finite mean-value estimates.
This is the truncation and partial summation step for the first class of zeros in the proof
of Théorème 20 of E. Bombieri, *Le grand crible dans la théorie analytique des nombres*,
Astérisque 18 (1987), §10, pp. 78–79.
-/

public section

open Filter Finset Real

namespace TauCeti.LSeries

/-- The exponentially weighted block at `s + δ` is bounded by the largest norm of an
unweighted prefix at `s`, times the weight of the first term. The prefix bound includes the
empty prefix, and for `M ≤ X` only this empty prefix is needed. -/
theorem norm_sum_Ioc_exp_smul_term_add_le_of_prefix {a : ℕ → ℂ} {s : ℂ} {X M : ℕ} {Y δ B : ℝ}
    (hY : 0 ≤ Y) (hδ : 0 ≤ δ)
    (hprefix : ∀ j ∈ Icc X (max X M), ‖∑ n ∈ Ioc X j, _root_.LSeries.term a s n‖ ≤ B) :
    ‖∑ n ∈ Ioc X M, exp (-(n : ℝ) / Y) • _root_.LSeries.term a (s + δ) n‖ ≤
      B * (((X : ℝ) + 1) ^ (-δ) * exp (-((X : ℝ) + 1) / Y)) := by
  let w (n : ℕ) := (n : ℝ) ^ (-δ) * exp (-(n : ℝ) / Y)
  have hw : AntitoneOn w (Set.Ici 1) := by
    intro i hi j _ hij
    have hi₀ : (0 : ℝ) < i := Nat.cast_pos.mpr hi
    exact mul_le_mul (rpow_le_rpow_of_nonpos hi₀ (Nat.cast_le.mpr hij) (neg_nonpos.mpr hδ))
      (exp_le_exp.mpr (by gcongr)) (exp_nonneg _) (by positivity)
  have hp (k : ℕ) (hk : k ≤ M - X) :
      ‖∑ i ∈ range k, _root_.LSeries.term a s (X + 1 + i)‖ ≤ B := by
    have h := hprefix (X + k) (mem_Icc.mpr ⟨by omega, by omega⟩)
    rwa [sum_Ioc_eq_sum_range, Nat.add_sub_cancel_left] at h
  have hAbel := norm_sum_range_smul_le_of_antitoneOn (n := M - X)
    (w := fun i ↦ w (X + 1 + i)) hp
    (fun i _ j _ hij ↦ hw (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega))
      (Nat.add_le_add_left hij _)) (by positivity)
  simp only [Nat.add_zero, w, Nat.cast_add, Nat.cast_one] at hAbel
  apply le_trans (le_of_eq ?_) hAbel
  congr 1
  rw [sum_Ioc_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  let n := X + 1 + k
  have hn : n ≠ 0 := by dsimp only [n]; omega
  have hpow : (((n : ℝ) ^ (-δ) : ℝ) : ℂ) = (n : ℂ) ^ (-(δ : ℂ)) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.ofReal_natCast]
  -- Factor the displacement of the real part out of the Dirichlet term.
  have hterm : _root_.LSeries.term a (s + δ) n = (n : ℝ) ^ (-δ) • _root_.LSeries.term a s n := by
    rw [_root_.LSeries.term_of_ne_zero hn, _root_.LSeries.term_of_ne_zero hn,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.real_smul, hpow, Complex.cpow_neg]
    ring
  simpa only [n, smul_smul, mul_comm, Nat.cast_add, Nat.cast_one] using
    congrArg (exp (-(n : ℝ) / Y) • ·) hterm

/-- Suppose `0 < Y ≤ D^A` and the terms at `s + δ` beyond both cutoffs `X` and `⌊Y log² D⌋₊`
are bounded by `n^d`. For large `D`, if the exponential sum over `n > X` at `s + δ` has norm
greater than `B + η`, where `δ ≥ 0`, then an unweighted prefix at `s`, ending at or before
`⌊Y log² D⌋₊`, has norm greater than `B`. The threshold in `D` is uniform in `Y`, the
coefficients, the lower cutoff, and `s, δ, B`. -/
theorem eventually_exists_large_prefix_of_exponential_tail (d A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ D : ℝ in atTop, ∀ {Y : ℝ}, 0 < Y → Y ≤ D ^ A →
      ∀ (a : ℕ → ℂ) (X : ℕ) (s : ℂ) {δ B : ℝ}, 0 ≤ δ → 0 ≤ B →
        (∀ n > max X ⌊Y * log D ^ 2⌋₊, ‖_root_.LSeries.term a (s + δ) n‖ ≤ (n : ℝ) ^ d) →
        B + η < ‖∑' n : ℕ, if X < n then exp (-(n : ℝ) / Y) •
          _root_.LSeries.term a (s + δ) n else 0‖ →
        ∃ j ∈ Ioc X ⌊Y * log D ^ 2⌋₊, B < ‖∑ n ∈ Ioc X j, _root_.LSeries.term a s n‖ := by
  filter_upwards [eventually_summable_and_norm_tsum_exp_smul_nat_add_le (d := d) A hη]
    with D htail Y hY hYA a X s δ B hδ hB ha hlarge
  let M := max X ⌊Y * log D ^ 2⌋₊
  let u (n : ℕ) := _root_.LSeries.term a (s + δ) n
  let f (n : ℕ) := if X < n then exp (-(n : ℝ) / Y) • u n else 0
  have hxM : X ≤ M := le_max_left ..
  have hM : Y * log D ^ 2 ≤ (M : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le.trans (add_le_add_left (Nat.cast_le.mpr (le_max_right ..)) 1)
  obtain ⟨hs, hsmall⟩ := htail u M hY hYA hM ha
  have hshift (k : ℕ) : f (k + (M + 1)) =
      exp (-((k + (M + 1) : ℕ) : ℝ) / Y) • u (k + (M + 1)) := by
    exact ite_eq_left (by omega)
  have hf := (summable_nat_add_iff (M + 1)).mp (hs.congr fun k ↦ (hshift k).symm)
  have hlarge' : B < ‖∑ n ∈ Ioc X M, exp (-(n : ℝ) / Y) • u n‖ := by
    have hb := norm_add_le (∑ n ∈ range (M + 1), f n) (∑' k, f (k + (M + 1)))
    rw [hf.sum_add_tsum_nat_add, tsum_congr hshift] at hb
    have hsum : ∑ n ∈ range (M + 1), f n = ∑ n ∈ Ioc X M, exp (-(n : ℝ) / Y) • u n := by
      rw [← sum_filter]
      congr 1
      ext n
      simp only [mem_filter, mem_range, mem_Ioc]
      omega
    rw [hsum] at hb
    linarith only [hlarge, hsmall, hb]
  by_contra! hsmallPrefix
  have hp (j : ℕ) (hj : j ∈ Icc X M) : ‖∑ n ∈ Ioc X j, _root_.LSeries.term a s n‖ ≤ B := by
    rcases (mem_Icc.mp hj).1.eq_or_lt with rfl | hj'
    · simpa using hB
    · have hJ := (mem_Icc.mp hj).2
      dsimp only [M] at hJ
      exact hsmallPrefix j (mem_Ioc.mpr ⟨hj', by omega⟩)
  refine hlarge'.not_ge ((norm_sum_Ioc_exp_smul_term_add_le_of_prefix hY.le hδ
    (by simpa only [max_eq_right hxM] using hp)).trans
    (mul_le_of_le_one_right hB ?_))
  have hpow : ((X : ℝ) + 1) ^ (-δ) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) X]) (neg_nonpos.mpr hδ)
  exact (mul_le_of_le_one_left (exp_nonneg _) hpow).trans
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hY.le))

end TauCeti.LSeries
