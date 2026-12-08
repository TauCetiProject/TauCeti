/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Argument
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.BacklundArgument
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ContinuousAngle
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.Bounds
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic

/-!
# Backlund's bound `S(T) = O(log T)`

Titchmarsh's `S(T)` (`TauCeti.LFunctions.riemannZetaS`) is the error term of the Riemann–von
Mangoldt formula. At every height `T ≥ 2` at which `ζ` has no zero `σ + iT` with `1/2 ≤ σ < 1`,
`|S(T)| ≤ 2 + log (12 T + 60) / log (7 / 6)`, and so `S(T) = O(log T)`.

`S(T)` is `π⁻¹` times the variation of a continuous argument of `ζ` along the path
`2 → 2 + iT → 1/2 + iT`. On the vertical segment `Re ζ ≥ 2 - π² / 6 > 0`, so the argument varies
by at most `π`. On the horizontal segment Backlund's bound
`TauCeti.abs_sub_continuousArgument_le_backlund` controls the variation by the number of zeros of
`Re ζ(σ + iT)`, which Jensen's formula bounds on the disc of radius `7/4` about `2 + iT`. That disc
avoids the pole of `ζ`, and `‖ζ‖ ≤ 4 T + 20` on its boundary circle, by the explicit bound
`TauCeti.norm_riemannZeta_le_of_re_pos`.

## Main results

* `TauCeti.LFunctions.abs_riemannZetaS_le`: `|S(T)| ≤ 2 + log (12 T + 60) / log (7 / 6)` for
  `T ≥ 2` such that `ζ(σ + iT) ≠ 0` for `1/2 ≤ σ < 1`.
* `TauCeti.LFunctions.exists_abs_riemannZetaS_le_mul_log`: `|S(T)| ≤ C log T` for `T ≥ 2` such
  that `ζ(σ + iT) ≠ 0` for `1/2 ≤ σ < 1`.

## References

* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., §9.4, Theorem 9.4.
* R. J. Backlund, *Über die Nullstellen der Riemannschen Zetafunktion*, Acta Math. 41 (1918).
* Axiom Math, `ZetaZerosV2`,
  [`Backlund.lean`](https://github.com/AxiomMath/ZetaZerosV2/blob/1d7edeb4e67096f9da1b37cd4b763e8b73886655/ZetaZeros/ZeroCount/Backlund.lean#L168-L304)
  (prior formalization of Backlund's argument for `ζ`).
-/

public section

open Complex Metric Set
open scoped Real

namespace TauCeti.LFunctions

/-- On the circle of radius `7/4` about `2 + iT`, `T ≥ 2`, the Riemann zeta function is bounded by
`4 T + 20`. -/
private theorem norm_riemannZeta_le_of_mem_sphere {T : ℝ} (hT : 2 ≤ T) {z : ℂ}
    (hz : z ∈ sphere ((2 : ℂ) + T * I) (7 / 4)) : ‖riemannZeta z‖ ≤ 4 * T + 20 := by
  rw [mem_sphere_iff_norm] at hz
  have hre := (abs_le.mp ((abs_re_le_norm _).trans hz.le)).1
  have him := (abs_le.mp ((abs_im_le_norm _).trans hz.le)).1
  simp only [sub_re, add_re, sub_im, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    re_ofNat, im_ofNat] at hre him
  have hzim : 1 / 4 ≤ (z - 1).im := by simp only [sub_im, one_im]; linarith
  have hinv : ‖z - 1‖⁻¹ ≤ 4 :=
    inv_le_of_inv_le₀ (by norm_num) (by linarith [(le_abs_self _).trans (abs_im_le_norm (z - 1))])
  have hnorm : ‖z‖ ≤ T + 15 / 4 := by
    calc ‖z‖ ≤ ‖z - (2 + T * I)‖ + ‖(2 : ℂ) + T * I‖ := norm_le_norm_sub_add z _
      _ ≤ 7 / 4 + (2 + T) := by
          gcongr
          · exact hz.le
          · refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
            norm_num
      _ = T + 15 / 4 := by ring
  have hdiv : ‖z‖ / z.re ≤ 4 * T + 15 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg z]
  linarith [norm_riemannZeta_le_of_re_pos (by linarith : 0 < z.re)]

/-- On the vertical segment from `2` to `2 + iT`, `Re ζ > 0`, so a continuous argument of `ζ`
along the path varies by at most `π` there. -/
private theorem abs_sub_le_pi_of_riemannZetaSPath {T : ℝ} {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc 0 2))
    (hlift : ∀ t ∈ Icc (0 : ℝ) 2,
      riemannZeta (riemannZetaSPath T t) = ‖riemannZeta (riemannZetaSPath T t)‖ * exp (I * θ t)) :
    |θ 1 - θ 0| ≤ π := by
  have hempty : {x | x ∈ Ioo (0 : ℝ) 1 ∧ Real.cos (θ x) = 0} = ∅ := by
    refine eq_empty_of_forall_notMem fun t ⟨ht, hcos⟩ ↦ ?_
    have h := congrArg re (hlift t ⟨ht.1.le, ht.2.le.trans one_le_two⟩)
    simp only [mul_comm I, re_ofReal_mul, exp_ofReal_mul_I_re, hcos, mul_zero,
      riemannZetaSPath_of_le_one ht.2.le] at h
    have hpos := two_sub_pi_sq_div_six_le_riemannZeta_re (s := 2 + t * T * I) (by simp)
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h := abs_sub_le_ncard_add_one_mul_pi zero_le_one
    (hθ.mono (Icc_subset_Icc le_rfl one_le_two)) (hempty ▸ finite_empty)
  rwa [hempty, ncard_empty, Nat.cast_zero, zero_add, one_mul] at h

/-- **Backlund's bound for `S(T)`.** At every height `T ≥ 2` at which `ζ` has no zero with
`1/2 ≤ Re s < 1`, `|S(T)| ≤ 2 + log (12 T + 60) / log (7 / 6)`. -/
theorem abs_riemannZetaS_le {T : ℝ} (hT : 2 ≤ T)
    (havoid : ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) :
    |riemannZetaS T| ≤ 2 + Real.log (12 * T + 60) / Real.log (7 / 6) := by
  obtain ⟨θ, hθ, hlift, hθ0, hS⟩ := exists_riemannZetaS_eq_div_pi (by linarith) havoid
  have hvert := abs_sub_le_pi_of_riemannZetaSPath hθ hlift
  have hc : (0 : ℝ) < 2 - π ^ 2 / 6 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hc3 : (1 : ℝ) / 3 ≤ 2 - π ^ 2 / 6 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  -- On the horizontal segment, reparametrized by `σ ∈ [1/2, 2]`, apply Backlund's bound.
  set φ : ℝ → ℝ := fun x ↦ θ ((7 - 2 * x) / 3) with hφdef
  have hφ : ContinuousOn φ (Icc (1 / 2) 2) :=
    hθ.comp (by fun_prop) fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have harg : ∀ x ∈ Icc (1 / 2 : ℝ) 2, (‖riemannZeta ((x : ℂ) + T * I)‖ : ℂ) *
      exp ((φ x : ℂ) * I) = riemannZeta ((x : ℂ) + T * I) := by
    intro x hx
    have h := hlift ((7 - 2 * x) / 3) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [riemannZetaSPath_of_one_le (by linarith [hx.2]),
      show (2 : ℂ) - 3 / 2 * (((7 - 2 * x) / 3 : ℝ) - 1) + T * I = x + T * I by
        push_cast; ring] at h
    simp only [hφdef]
    rw [mul_comm (θ _ : ℂ) I]
    exact h.symm
  have hcen : ((2 : ℝ) : ℂ) + T * I = 2 + T * I := by norm_num
  have hre := two_sub_pi_sq_div_six_le_riemannZeta_re (s := 2 + T * I) (by simp)
  have hback := abs_sub_continuousArgument_le_backlund (a := 2) (b := 1 / 2) (R := 7 / 4)
    (M := 4 * T + 20) (by norm_num) (by norm_num)
    (analyticOnNhd_riemannZeta_closedBall (by
      rw [show (((2 : ℝ) : ℂ) + T * I).im = T by simp, abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)]
      linarith))
    (by rw [hcen]; exact (hc.trans_le hre).ne')
    (fun z hz ↦ norm_riemannZeta_le_of_mem_sphere hT (by rwa [hcen] at hz)) hφ harg
  have hφ2 : φ 2 = θ 1 := by norm_num [hφdef]
  have hφ12 : φ (1 / 2) = θ 2 := by norm_num [hφdef]
  rw [hcen, abs_of_pos (hc.trans_le hre), hφ2, hφ12,
    show (7 / 4 : ℝ) / (2 - 1 / 2) = 7 / 6 by norm_num] at hback
  -- Compare the logarithm in Backlund's bound with `log (12 T + 60)`.
  have hlog : Real.log ((4 * T + 20) / (riemannZeta (2 + T * I)).re) ≤
      Real.log (12 * T + 60) := by
    gcongr
    · exact div_pos (by linarith) (hc.trans_le hre)
    · rw [div_le_iff₀ (hc.trans_le hre)]
      nlinarith
  have hhor : |θ 1 - θ 2| ≤ (1 + Real.log (12 * T + 60) / Real.log (7 / 6)) * π :=
    hback.trans (by gcongr)
  rw [hS, abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
  calc |θ 2| = |(θ 1 - θ 0) - (θ 1 - θ 2)| := by rw [hθ0]; ring_nf
    _ ≤ |θ 1 - θ 0| + |θ 1 - θ 2| := abs_sub _ _
    _ ≤ π + (1 + Real.log (12 * T + 60) / Real.log (7 / 6)) * π := add_le_add hvert hhor
    _ = (2 + Real.log (12 * T + 60) / Real.log (7 / 6)) * π := by ring

/-- **`S(T) = O(log T)`.** There is a constant `C` such that `|S(T)| ≤ C log T` at every height
`T ≥ 2` at which `ζ` has no zero with `1/2 ≤ Re s < 1`. -/
theorem exists_abs_riemannZetaS_le_mul_log :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → (∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) →
      |riemannZetaS T| ≤ C * Real.log T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨2 / Real.log 2 + (Real.log 42 / Real.log 2 + 1) / Real.log (7 / 6),
    fun T hT havoid ↦ (abs_riemannZetaS_le hT havoid).trans ?_⟩
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log two_pos hT
  -- `log (12 T + 60) ≤ log (42 T) = log 42 + log T`, and `1 ≤ log T / log 2`.
  have h42 : Real.log (12 * T + 60) ≤ Real.log 42 + Real.log T := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hone : 1 ≤ Real.log T / Real.log 2 := (one_le_div hlog2).mpr hlogT
  have hl42 : 0 ≤ Real.log 42 := Real.log_nonneg (by norm_num)
  calc 2 + Real.log (12 * T + 60) / Real.log (7 / 6)
      ≤ 2 * (Real.log T / Real.log 2) +
          (Real.log 42 * (Real.log T / Real.log 2) + Real.log T) / Real.log (7 / 6) := by
        gcongr
        · linarith
        · exact h42.trans (by nlinarith)
    _ = (2 / Real.log 2 + (Real.log 42 / Real.log 2 + 1) / Real.log (7 / 6)) * Real.log T := by
        field_simp

end TauCeti.LFunctions
