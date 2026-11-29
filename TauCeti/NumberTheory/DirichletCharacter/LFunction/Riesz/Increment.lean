/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Box
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Truncation
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.BoxBound
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.Truncation

/-!
# Riesz increments in a zero-free box

A zero-free box for a nonprincipal Dirichlet L-function gives a uniform bound for the
increment of the twisted first Riesz sum after cancellation of the residue at one.
Finite differencing recovers a truncated von Mangoldt expansion at one. In particular,
the logarithmic derivative at one is bounded by `((2 + ε) / δ₀) log log Q + O(1)`,
where `δ₀` is the box width and `Q` its height. Both bounds apply to imprimitive
characters as well.

The zero-free-box method and its fixed-width estimates are from Levent Alpöge's
[formal proof](https://github.com/leanprover-community/riemann-hypothesis).
-/

public section

open Finset Real
open scoped ArithmeticFunction

namespace TauCeti.DirichletCharacter

-- The logarithm from integrating on the shifted vertical edge costs one factor of `log Q`.
private theorem exists_box_contour_log_bound {d : ℝ} (hd : 0 < d) :
    ∃ B : ℝ, 0 < B ∧ ∀ Q : ℝ, 2 ≤ Q →
      log (1 + Q / 2 / d) ≤ B * log Q := by
  let m := 1 / 2 + 1 / (2 * d)
  have hm : 0 < m := by dsimp [m]; positivity
  refine ⟨1 + |log m| / log 2, by positivity, fun Q hQ ↦ ?_⟩
  have hQ₀ : 0 < Q := by linarith
  have hlog₂ : 0 < log 2 := log_pos (by norm_num)
  have hlog := log_le_log (by norm_num : (0 : ℝ) < 2) hQ
  calc
    log (1 + Q / 2 / d) ≤ log (Q * m) := by
      apply log_le_log (by positivity)
      have heq : Q * m = Q / 2 + Q / 2 / d := by dsimp [m]; ring
      rw [heq]
      nlinarith
    _ = log Q + log m := log_mul hQ₀.ne' hm.ne'
    _ ≤ (1 + |log m| / log 2) * log Q := by
      have h := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ |log m| / log 2)
      rw [div_mul_cancel₀ _ hlog₂.ne'] at h
      linarith [le_abs_self (log m)]

/-- In a zero-free box of width `δ₀` and height `Q`, the residue-corrected increment of the
first Riesz sum is bounded uniformly in the nonprincipal character. The smaller width
`δ₀ - δ` is the distance from the shifted contour to the line `Re s = 1`. -/
theorem exists_norm_rieszSum_sub_add_mul_logDeriv_le_of_zeroFree_box {δ₀ δ : ℝ}
    (hδ : 0 < δ) (hδδ₀ : δ < δ₀) (hδ₀ : δ₀ ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ {Q : ℝ}, (q : ℝ) ≤ Q →
        (∀ s : ℂ, 1 - δ₀ < s.re → |s.im| ≤ Q → χ.LFunction s ≠ 0) →
        ∀ {z η : ℝ}, 1 ≤ z → 0 ≤ η → η ≤ 1 →
          ‖rieszSum (fun n ↦ χ n * Λ n) (z * (1 + η)) - rieszSum (fun n ↦ χ n * Λ n) z +
            (z * η : ℝ) * logDeriv χ.LFunction 1‖ ≤
            K * log Q * (η * z ^ (1 - δ₀ + δ) * log Q + z ^ 2 / Q) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_logDeriv_LFunction_le_of_zeroFree_box
  obtain ⟨B, hB, hlogbound⟩ := exists_box_contour_log_bound (sub_pos.mpr hδδ₀)
  let A := C * (1 + 1 / δ ^ 2)
  let D := |(logDeriv riemannZeta 2).re|
  let M := max (4 * A * B) (2 * (20 * A + 10 * D / log 2))
  let K := M / (2 * π)
  have hK : 0 < K := div_pos ((by dsimp [A]; positivity : 0 < 4 * A * B).trans_le
    (le_max_left ..)) (by positivity)
  refine ⟨K, hK, fun {q} _ χ hχ {Q} hq hbox {z η} hz hη hη₁ ↦ ?_⟩
  have hlevel : (3 : ℝ) ≤ q := by
    exact_mod_cast _root_.DirichletCharacter.three_le_level_of_ne_one hχ
  have hQ : 2 ≤ Q := by linarith
  have hlog : 0 < log Q := log_pos (by linarith)
  have hlow : log 2 ≤ log Q := log_le_log (by norm_num) hQ
  have hD : D ≤ (D / log 2) * log Q := by
    simpa only [div_mul_cancel₀ _ (log_pos (by norm_num : (1 : ℝ) < 2)).ne'] using
      mul_le_mul_of_nonneg_left hlow (by dsimp [D]; positivity : 0 ≤ D / log 2)
  let σ := 1 - δ₀ + δ
  have hs₀ : 0 < σ := by dsimp [σ]; linarith
  have hs₁ : σ < 1 := by dsimp [σ]; linarith
  have h := χ.norm_rieszSum_sub_add_mul_logDeriv_le_of_box_bound hχ hz hη hη₁ hs₀ hs₁
    (T := Q / 2) (A := A * log Q) (by linarith)
    (fun s hs ↦ hbox s (lt_of_lt_of_le (by dsimp [σ]; linarith) hs.1.1)
      ((abs_le.mpr hs.2).trans (by linarith)))
    (fun s hs ↦ hbound χ hχ hq (by linarith) hδ hbox hs.1.1 (abs_le.mpr hs.2))
  have hgap : 1 - σ = δ₀ - δ := by dsimp [σ]; ring
  have hL : log (1 + Q / 2 / (1 - σ)) ≤ B * log Q := hgap ▸ hlogbound Q hQ
  have hcoeff : 20 * (A * log Q) - 10 * (logDeriv riemannZeta 2).re ≤
      (20 * A + 10 * D / log 2) * log Q := by
    calc
      _ ≤ 20 * (A * log Q) + 10 * D := by
        rw [sub_eq_add_neg, ← mul_neg]
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          (neg_le_abs (logDeriv riemannZeta 2).re) (by norm_num : (0 : ℝ) ≤ 10)) _
      _ ≤ 20 * (A * log Q) + 10 * (D / log 2 * log Q) := by gcongr
      _ = _ := by ring
  have hv : 4 * (A * log Q) * η * z ^ σ * log (1 + Q / 2 / (1 - σ)) ≤
      M * (log Q * (η * z ^ σ * log Q)) := calc
    _ ≤ 4 * (A * log Q) * η * z ^ σ * (B * log Q) := by gcongr
    _ = (4 * A * B) * (log Q * (η * z ^ σ * log Q)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  have ht : (20 * (A * log Q) - 10 * (logDeriv riemannZeta 2).re) * z ^ 2 / (Q / 2) ≤
      M * (log Q * (z ^ 2 / Q)) := calc
    _ ≤ ((20 * A + 10 * D / log 2) * log Q) * z ^ 2 / (Q / 2) := by gcongr
    _ = (2 * (20 * A + 10 * D / log 2)) * (log Q * (z ^ 2 / Q)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  exact h.trans ((div_le_div_of_nonneg_right (add_le_add hv ht) (by positivity)).trans_eq
    (by dsimp only [K, σ]; ring))

/-- Truncate `−L′/L(1, χ)` at `x^(1/δ₀)` when the zero-free box of width `δ₀` has
height at least `x^(1/δ₀ + 3)`. The error constant depends only on the width and offset. -/
theorem exists_norm_logDeriv_add_sum_vonMangoldt_div_le_of_zeroFree_box {δ₀ δ : ℝ}
    (hδ : 0 < δ) (hδδ₀ : δ < δ₀) (hδ₀ : δ₀ ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ {Q : ℝ}, (q : ℝ) ≤ Q →
        (∀ s : ℂ, 1 - δ₀ < s.re → |s.im| ≤ Q → χ.LFunction s ≠ 0) →
        ∀ {x : ℝ}, 2 ≤ x → x ^ (1 / δ₀ + 3) ≤ Q →
          ‖logDeriv χ.LFunction 1 + ∑ n ∈ Icc 1 ⌊x ^ (1 / δ₀)⌋₊,
            χ n * (Λ n : ℂ) / n‖ ≤ K * x ^ (-1 + δ / δ₀) * log Q ^ 2 := by
  obtain ⟨K, hK, hinc⟩ := exists_norm_rieszSum_sub_add_mul_logDeriv_le_of_zeroFree_box hδ hδδ₀ hδ₀
  refine ⟨2 * K + 2, by positivity, fun {q} _ χ hχ {Q} hq hbox {x} hx hxQ ↦ ?_⟩
  have hwidth : 0 < δ₀ := hδ.trans hδδ₀
  have hx₁ : 1 ≤ x := by linarith
  exact χ.norm_logDeriv_add_sum_vonMangoldt_div_le_at_rpow hx hwidth (by linarith) hδ.le hxQ
    (hinc χ hχ hq hbox (one_le_rpow hx₁ (by positivity)) (by positivity)
      (rpow_le_one_of_one_le_of_nonpos hx₁ (by norm_num)))

/-- In a zero-free box of width `δ₀` and height `Q`, `|L′/L(1, χ)|` is at most
`((2 + ε) / δ₀) * log (log Q)` plus a constant depending only on `δ₀` and `ε`. -/
theorem exists_norm_logDeriv_one_le_log_log_of_zeroFree_box {δ₀ ε : ℝ}
    (hδ₀ : 0 < δ₀) (hwidth : δ₀ ≤ 1 / 2) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ {Q : ℝ}, (q : ℝ) ≤ Q →
        (∀ s : ℂ, 1 - δ₀ < s.re → |s.im| ≤ Q → χ.LFunction s ≠ 0) →
        ‖logDeriv χ.LFunction 1‖ ≤ ((2 + ε) / δ₀) * log (log Q) + C := by
  let δ := δ₀ * ε / (2 + ε)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδlt : δ < δ₀ := by
    dsimp only [δ]
    rw [div_lt_iff₀ (by positivity : 0 < 2 + ε)]
    nlinarith
  obtain ⟨K, -, hK⟩ :=
    exists_norm_logDeriv_add_sum_vonMangoldt_div_le_of_zeroFree_box hδ hδlt hwidth
  obtain ⟨C, hC⟩ := exists_norm_logDeriv_one_le_log_log_of_truncation hδ₀
    (by linarith : -2 < ε) ⟨K, fun q _ χ hχ Q hq _ hbox x hx hxQ ↦ by
      rw [← Finset.Icc_succ_left_eq_Ioc]
      exact (hK χ hχ hq hbox hx hxQ).trans_eq (by ring)⟩
  refine ⟨C, fun {q} _ χ hχ {Q} hq hbox ↦ hC q χ hχ Q hq ?_ hbox⟩
  have hlevel : (3 : ℝ) ≤ q := by
    exact_mod_cast _root_.DirichletCharacter.three_le_level_of_ne_one hχ
  linarith

end TauCeti.DirichletCharacter
