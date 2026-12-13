/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Box
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Truncation
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.BoxBound
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.Truncation

/-!
# Twisted prime sums in a zero-free box

A zero-free box for a nonprincipal Dirichlet character gives a uniform bound on the increment
of its first Riesz sum after cancellation of the linear term. Taking a short forward difference
then bounds the error in truncating the logarithmic derivative at one. Mertens' estimate gives
a log-log bound for the value itself.

The zero-free-box and short-difference method is from Levent Alpöge's
[formalization of Dirichlet GRH](https://github.com/leanprover-community/riemann-hypothesis).
-/

public section

open Complex (mem_reProdIm)
open Finset Real Set
open scoped ArithmeticFunction.vonMangoldt

namespace TauCeti

-- Normalize the vertical, horizontal and tail errors of the Dirichlet Riesz contour at `Q/2`.
private theorem exists_riesz_box_error_le {A σ : ℝ} (hA : 0 ≤ A) (hσ : σ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Q z η : ℝ}, 3 ≤ Q → 0 ≤ z → 0 ≤ η →
      (4 * (A * log Q) * η * z ^ σ * log (1 + Q / 2 / (1 - σ)) +
        (20 * (A * log Q) - 10 * (logDeriv riemannZeta 2).re) * z ^ 2 / (Q / 2)) / (2 * π) ≤
        K * log Q * (η * z ^ σ * log Q + z ^ 2 / Q) := by
  let b := 1 / (2 * (1 - σ))
  let B := log (1 + b)
  let D := |(logDeriv riemannZeta 2).re|
  have hg : 0 < 1 - σ := sub_pos.mpr hσ
  have hb : 0 ≤ b := one_div_nonneg.mpr (mul_nonneg (by norm_num) hg.le)
  have hB : 0 ≤ B := log_nonneg (by linarith)
  let K := max (4 * A * (1 + B)) (40 * A + 20 * D) + 1
  have hK₁ : 4 * A * (1 + B) ≤ K := (le_max_left ..).trans (le_add_of_nonneg_right zero_le_one)
  have hKpos : 0 < K := add_pos_of_nonneg_of_pos
    ((by positivity : 0 ≤ 4 * A * (1 + B)).trans (le_max_left ..)) zero_lt_one
  refine ⟨K, hKpos, fun {Q z η} hQ hz hη ↦ ?_⟩
  have hlog := (Real.one_lt_log_of_three_le hQ).le
  -- The length factor from the shifted vertical edge costs a second `log Q`.
  have hvertical : log (1 + Q / 2 / (1 - σ)) ≤ (1 + B) * log Q := by
    calc
      _ ≤ log (Q * (1 + b)) := by
        apply log_le_log (by positivity)
        simp only [b, div_div, mul_add, mul_one, mul_one_div]
        linarith
      _ = log Q + B := log_mul (by positivity) (by positivity)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hlog hB]
  have hmain : 4 * (A * log Q) * η * z ^ σ * log (1 + Q / 2 / (1 - σ)) ≤
      K * log Q * (η * z ^ σ * log Q) := by
    calc
      _ ≤ 4 * (A * log Q) * η * z ^ σ * ((1 + B) * log Q) := by gcongr
      _ = (4 * A * (1 + B)) * (log Q * (η * z ^ σ * log Q)) := by ring
      _ ≤ K * (log Q * (η * z ^ σ * log Q)) := by gcongr
      _ = _ := by ring
  -- The horizontal edges and tails incur no extra length factor.
  have hK : 40 * A + 20 * D ≤ K := (le_max_right ..).trans (le_add_of_nonneg_right zero_le_one)
  have htail : 20 * (A * log Q) - 10 * (logDeriv riemannZeta 2).re ≤ K * log Q / 2 := by
    have hD : -(logDeriv riemannZeta 2).re ≤ D := neg_le_abs _
    linarith [mul_le_mul_of_nonneg_left hlog (abs_nonneg (logDeriv riemannZeta 2).re),
      mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ log Q)]
  have hrest : (20 * (A * log Q) - 10 * (logDeriv riemannZeta 2).re) * z ^ 2 / (Q / 2) ≤
      K * log Q * (z ^ 2 / Q) := by
    calc
      _ ≤ (K * log Q / 2) * z ^ 2 / (Q / 2) := by gcongr
      _ = _ := by ring
  have hπ : (1 : ℝ) ≤ 2 * π := by linarith [one_le_pi_div_two]
  apply div_le_of_le_mul₀ (by positivity) (by positivity)
  rw [mul_add (K * log Q)]
  exact (add_le_add hmain hrest).trans (le_mul_of_one_le_right (by positivity) hπ)

/-- The increment of the first Riesz sum of `χ(n) Λ(n)` with its linear term canceled is
bounded by `K log Q (η z^(1 - δ₀ + δ) log Q + z²/Q)` in a zero-free box of width `δ₀`
and height `Q`. The constant depends only on the box width and the offset `δ`. -/
theorem exists_norm_rieszSum_sub_add_mul_logDeriv_le_of_zeroFree_box {δ₀ δ : ℝ}
    (hδ : 0 < δ) (hδlt : δ < δ₀) (hδ₀ : δ₀ ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ {Q : ℝ}, (q : ℝ) ≤ Q →
        (∀ s : ℂ, 1 - δ₀ < s.re → |s.im| ≤ Q → χ.LFunction s ≠ 0) →
        ∀ {z η : ℝ}, 1 ≤ z → 0 ≤ η → η ≤ 1 →
        ‖rieszSum (fun n ↦ χ n * Λ n) (z * (1 + η)) - rieszSum (fun n ↦ χ n * Λ n) z +
          (z * η : ℝ) * logDeriv χ.LFunction 1‖ ≤
          K * log Q * (η * z ^ (1 - δ₀ + δ) * log Q + z ^ 2 / Q) := by
  obtain ⟨C, hC, hbox⟩ := exists_norm_logDeriv_LFunction_le_of_zeroFree_box
  let σ := 1 - δ₀ + δ
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hσ₁ : σ < 1 := by dsimp [σ]; linarith
  obtain ⟨K, hK, herr⟩ := exists_riesz_box_error_le (A := C * (1 + 1 / δ ^ 2))
    (by positivity) hσ₁
  refine ⟨K, hK, fun {q} _ χ hχ {Q} hq hzero {z η} hz hη hη₁ ↦ ?_⟩
  have hq₃ : (3 : ℝ) ≤ q := by exact_mod_cast χ.three_le_level_of_ne_one hχ
  have hQ := hq₃.trans hq
  have hT : 1 ≤ Q / 2 := by linarith
  have h := χ.norm_rieszSum_sub_add_mul_logDeriv_le_of_box_bound hχ hz hη hη₁ hσ hσ₁ hT
    (fun s hs ↦ hzero s (by linarith [(mem_reProdIm.mp hs).1.1])
      ((abs_le.mpr (mem_reProdIm.mp hs).2).trans (by linarith)))
    (fun s hs ↦ hbox χ hχ hq (by linarith) hδ hzero
      (mem_reProdIm.mp hs).1.1 (abs_le.mpr (mem_reProdIm.mp hs).2))
  exact h.trans (herr hQ (zero_le_one.trans hz) hη)

/-- In a zero-free box of width `δ₀` and height `Q`, truncating `−L′/L(1, χ)` at
`x^(1/δ₀)` has error at most `K x^(-1+δ/δ₀) (log Q)²` if `Q ≥ x^(1/δ₀+3)`.
The constant is uniform in the nonprincipal character and the height. -/
theorem exists_norm_logDeriv_add_sum_vonMangoldt_div_le_of_zeroFree_box {δ₀ δ : ℝ}
    (hδ : 0 < δ) (hδlt : δ < δ₀) (hδ₀ : δ₀ ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ {Q : ℝ}, (q : ℝ) ≤ Q →
        (∀ s : ℂ, 1 - δ₀ < s.re → |s.im| ≤ Q → χ.LFunction s ≠ 0) →
        ∀ {x : ℝ}, 2 ≤ x → x ^ (1 / δ₀ + 3) ≤ Q →
        ‖logDeriv χ.LFunction 1 + ∑ n ∈ Ioc 0 ⌊x ^ (1 / δ₀)⌋₊,
          χ n * (Λ n : ℂ) / n‖ ≤ K * x ^ (-1 + δ / δ₀) * log Q ^ 2 := by
  obtain ⟨K, hK, hinc⟩ := exists_norm_rieszSum_sub_add_mul_logDeriv_le_of_zeroFree_box hδ hδlt hδ₀
  refine ⟨2 * K + 2, by positivity, fun {_} _ χ hχ {_} hq hzero {x} hx hxQ ↦ ?_⟩
  have hx₁ : 1 ≤ x := by linarith
  have hδ₀pos := hδ.trans hδlt
  have hz : 1 ≤ x ^ (1 / δ₀) := one_le_rpow hx₁ (by positivity)
  have hη : x ^ (-2 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hx₁ (by norm_num)
  rw [← Finset.Icc_succ_left_eq_Ioc]
  exact χ.norm_logDeriv_add_sum_vonMangoldt_div_le_at_rpow hx hδ₀pos (by linarith) hδ.le hxQ
    (hinc χ hχ hq hzero hz (by positivity) hη)

/-- A zero-free box of width `δ₀` and height `Q ≥ q` bounds `|L′/L(1, χ)|` by
`((2 + ε) / δ₀) log log Q + C`, with `C` depending only on `δ₀` and `ε`. -/
theorem exists_norm_logDeriv_one_le_log_log_of_zeroFree_box {δ₀ ε : ℝ}
    (hδ₀ : 0 < δ₀) (hwidth : δ₀ ≤ 1 / 2) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ {Q : ℝ}, (q : ℝ) ≤ Q →
        (∀ s : ℂ, 1 - δ₀ < s.re → |s.im| ≤ Q → χ.LFunction s ≠ 0) →
        ‖logDeriv χ.LFunction 1‖ ≤ ((2 + ε) / δ₀) * log (log Q) + C := by
  let δ := δ₀ * ε / (2 + ε)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδlt : δ < δ₀ := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  obtain ⟨K, _, hK⟩ :=
    exists_norm_logDeriv_add_sum_vonMangoldt_div_le_of_zeroFree_box hδ hδlt hwidth
  obtain ⟨C, hC⟩ := TauCeti.DirichletCharacter.exists_norm_logDeriv_one_le_log_log_of_truncation
    hδ₀ (by linarith : -2 < ε)
    ⟨K, fun _ _ χ hχ _ hq _ hzero _ hx hxQ ↦ by
      simpa only [mul_assoc] using hK χ hχ hq hzero hx hxQ⟩
  refine ⟨C, fun {q} _ χ hχ {Q} hq hzero ↦ hC q χ hχ Q hq ?_ hzero⟩
  have hq₃ : (3 : ℝ) ≤ q := by exact_mod_cast χ.three_le_level_of_ne_one hχ
  linarith

end TauCeti
