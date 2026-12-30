/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Real
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# An upper bound for `√x Ai(x) Bi(x)` on the positive axis

For `x ≥ 0` the product `√x Ai(x) Bi(x)` tends to `1/(2π)` at `+∞`, but it exceeds this limit for
moderate `x`. This file proves the bound `√x Ai(x) Bi(x) < 2/(3π)` for every `x ≥ 0`. It follows
from the Wronskian `Ai Bi′ − Ai′ Bi = 1/π` and lower bounds for the two logarithmic derivatives:
`−Ai′ > √x Ai`, which is `Real.sqrt_mul_airyAi_lt_neg_deriv_airyAi`, and `2 Bi′ > √x Bi`, proved
here.

## Main results

* `Real.sqrt_mul_airyBi_lt_two_mul_deriv_airyBi`: `√x Bi(x) < 2 Bi′(x)` for `x ≥ 0`.
* `Real.sqrt_mul_airyAi_mul_airyBi_lt`: `√x Ai(x) Bi(x) < 2/(3π)` for `x ≥ 0`.
-/

public section

open Set
open scoped Real

namespace TauCeti

/-- `Bi(0) ≤ 2.1 Bi′(0)`; the ratio is `3^{−1/3} Γ(1/3)/Γ(2/3)`. -/
private theorem airyBi_zero_le_mul_deriv : Real.airyBi 0 ≤ 21 / 10 * deriv Real.airyBi 0 := by
  have h1 : Real.Gamma (1 / 3) ≤ 3 := by
    have h := Real.Gamma_add_one (by norm_num : (1 / 3 : ℝ) ≠ 0)
    have h' := Real.Gamma_le_one_of_mem_Icc (s := 1 / 3 + 1) (by constructor <;> norm_num)
    linarith
  have h2 : 1 ≤ Real.Gamma (2 / 3) := by
    simpa using Real.Gamma_strictAntiOn_Ioc.antitoneOn (a := 2 / 3) (b := 1)
      (by constructor <;> norm_num) (by simp) (by norm_num)
  -- `3^{-2/3} ≤ (7/10) 3^{-1/3}`, since `(10/7)³ ≤ 3`
  have h3 : (3 : ℝ) ^ (-2 / 3 : ℝ) ≤ 7 / 10 * 3 ^ (-1 / 3 : ℝ) := by
    have hc : ((3 : ℝ) ^ (-1 / 3 : ℝ)) ^ 3 = 1 / 3 := by
      rw [show (-1 / 3 : ℝ) = -((3 : ℕ) : ℝ)⁻¹ by norm_num, Real.rpow_neg zero_le_three, inv_pow,
        Real.rpow_inv_natCast_pow zero_le_three three_ne_zero, one_div]
    have hs : (3 : ℝ) ^ (-2 / 3 : ℝ) = (3 ^ (-1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_mul_natCast (by norm_num)]
      norm_num
    have hp : (0 : ℝ) < 3 ^ (-1 / 3 : ℝ) := by positivity
    have hle : (3 : ℝ) ^ (-1 / 3 : ℝ) ≤ 7 / 10 := by
      refine le_of_pow_le_pow_left₀ three_ne_zero (by norm_num) ?_
      rw [hc]
      norm_num
    rw [hs, sq]
    exact mul_le_mul_of_nonneg_right hle hp.le
  have hA : Real.airyAi 0 ≤ 21 / 10 * -deriv Real.airyAi 0 := by
    rw [realAiryAi_zero, deriv_realAiryAi_zero, neg_neg]
    calc (3 : ℝ) ^ (-2 / 3 : ℝ) / Real.Gamma (2 / 3) ≤ 7 / 10 * 3 ^ (-1 / 3 : ℝ) :=
          (div_le_self (by positivity) h2).trans h3
      _ = 21 / 10 * (3 ^ (-1 / 3 : ℝ) / 3) := by ring
      _ ≤ 21 / 10 * (3 ^ (-1 / 3 : ℝ) / Real.Gamma (1 / 3)) := by gcongr
  rw [realAiryBi_zero, deriv_realAiryBi_zero]
  linarith [mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg 3)]

/-- `Bi(x) ≤ (2.1 + x) Bi′(x)` for `x ≥ 0`. -/
private theorem airyBi_le_mul_deriv {x : ℝ} (hx : 0 ≤ x) :
    Real.airyBi x ≤ (21 / 10 + x) * deriv Real.airyBi x := by
  -- `x Bi′ − Bi` and `Bi′` have the nonnegative derivatives `x² Bi` and `x Bi`.
  have h1 := monotoneOn_of_hasDerivAt_nonneg (convex_Ici (0 : ℝ))
    (fun y _ ↦ ((hasDerivAt_id y).mul (Real.hasDerivAt_deriv_airyBi y)).sub
      (Real.differentiable_airyBi y).hasDerivAt)
    (fun y hy ↦ by
      have := Real.airyBi_pos (interior_subset hy)
      simp only [id]
      nlinarith [mul_nonneg (sq_nonneg y) this.le]) self_mem_Ici hx hx
  have h2 := monotoneOn_of_hasDerivAt_nonneg (convex_Ici (0 : ℝ))
    (fun y _ ↦ Real.hasDerivAt_deriv_airyBi y)
    (fun y hy ↦ mul_nonneg (interior_subset hy) (Real.airyBi_pos (interior_subset hy)).le)
    self_mem_Ici hx hx
  simp only [Pi.sub_apply, Pi.mul_apply, id] at h1
  linarith [airyBi_zero_le_mul_deriv]

/-- `x Bi(x)² < 4 Bi′(x)²` for `x ≥ 0`. -/
private theorem mul_airyBi_sq_lt {x : ℝ} (hx : 0 ≤ x) :
    x * Real.airyBi x ^ 2 < 4 * deriv Real.airyBi x ^ 2 := by
  -- On `[0, 1/2]` this follows from `Bi ≤ (2.1 + x) Bi′`.
  have hsmall {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1 / 2) :
      y * Real.airyBi y ^ 2 < 4 * deriv Real.airyBi y ^ 2 := by
    have hB' := Real.deriv_airyBi_pos hy
    have h : Real.airyBi y ≤ 13 / 5 * deriv Real.airyBi y :=
      (airyBi_le_mul_deriv hy).trans (by gcongr; linarith)
    calc y * Real.airyBi y ^ 2 ≤ 1 / 2 * (13 / 5 * deriv Real.airyBi y) ^ 2 := by
          have := Real.airyBi_pos hy
          gcongr
      _ < 4 * deriv Real.airyBi y ^ 2 := by nlinarith [pow_pos hB' 2]
  rcases le_total x (1 / 2) with hx' | hx'
  · exact hsmall hx hx'
  -- On `[1/2, ∞)` the function `6 y Bi′ − Bi` is increasing and nonnegative, and
  -- `4 Bi′² − y Bi²` has the derivative `Bi (6 y Bi′ − Bi)`.
  have hpos {y : ℝ} (hy : y ∈ Ici (1 / 2 : ℝ)) : 0 ≤ y := by linarith [mem_Ici.1 hy]
  have h1 : ∀ y ∈ Ici (1 / 2 : ℝ), Real.airyBi y ≤ 6 * y * deriv Real.airyBi y := by
    intro y hy
    refine (airyBi_le_mul_deriv (hpos hy)).trans ?_
    have := Real.deriv_airyBi_pos (hpos hy)
    gcongr
    linarith [mem_Ici.1 hy]
  have h2 := monotoneOn_of_hasDerivAt_nonneg (convex_Ici (1 / 2 : ℝ))
    (fun y _ ↦ (((Real.hasDerivAt_deriv_airyBi y).pow 2).const_mul 4).sub
      ((hasDerivAt_id y).mul ((Real.differentiable_airyBi y).hasDerivAt.pow 2)))
    (fun y hy ↦ by
      have h := h1 y (interior_subset hy)
      have := mul_nonneg (Real.airyBi_pos (hpos (interior_subset hy))).le (sub_nonneg.2 h)
      simp only [id, Pi.pow_apply]
      norm_num
      nlinarith) self_mem_Ici hx' hx'
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id] at h2
  linarith [hsmall (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl]

/-- The lower bound `√x Bi(x) < 2 Bi′(x)` for the logarithmic derivative of `Bi`, for `x ≥ 0`. -/
theorem _root_.Real.sqrt_mul_airyBi_lt_two_mul_deriv_airyBi {x : ℝ} (hx : 0 ≤ x) :
    √x * Real.airyBi x < 2 * deriv Real.airyBi x := by
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith [Real.deriv_airyBi_pos hx]) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hx]
  linarith [mul_airyBi_sq_lt hx]

/-- `√x Ai(x) Bi(x) < 2/(3π)` for `x ≥ 0`. The left side tends to `1/(2π)` as `x → ∞`. -/
theorem _root_.Real.sqrt_mul_airyAi_mul_airyBi_lt {x : ℝ} (hx : 0 ≤ x) :
    √x * (Real.airyAi x * Real.airyBi x) < 2 / (3 * π) := by
  have hW := Real.wronskian_airyAi_airyBi x
  have hA := mul_lt_mul_of_pos_right (Real.sqrt_mul_airyAi_lt_neg_deriv_airyAi hx)
    (Real.airyBi_pos hx)
  have hB := mul_lt_mul_of_pos_left (Real.sqrt_mul_airyBi_lt_two_mul_deriv_airyBi hx)
    (Real.airyAi_pos hx)
  rw [show 2 / (3 * π) = 2 / 3 * π⁻¹ by field_simp]
  linarith

end TauCeti
