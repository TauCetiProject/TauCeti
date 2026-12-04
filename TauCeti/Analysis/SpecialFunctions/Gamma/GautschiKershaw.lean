/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex
import TauCeti.Analysis.SpecialFunctions.Log.LogarithmicMean

/-!
# Gautschi's and Kershaw's inequalities

For `0 < s < 1` the ratio `Γ(x + 1)/Γ(x + s)` satisfies Gautschi's inequality (DLMF 5.6.4)

`x^{1−s} < Γ(x + 1)/Γ(x + s) < (x + 1)^{1−s}`, for `x ≥ 0`,

and, for `0 ≤ s ≤ 1`, Kershaw's inequality (DLMF 5.6.5, due to Elezović, Giordano and Pečarić)

`exp((1 − s) ψ(x + √s)) ≤ Γ(x + 1)/Γ(x + s) ≤ exp((1 − s) ψ(x + (s + 1)/2))`, for `x > 0`.

Gautschi's inequality is the strict form of Wendel's inequalities, from the strict bound
`Γ(y + a)/Γ(y) < y^a` (`Real.Gamma_add_div_Gamma_lt_rpow`). For Kershaw's inequality, the step
`y ↦ y + 1` changes `log (Γ(y + 1)/Γ(y + s)) − (1 − s) ψ(y + c)` by
`log ((y + 1)/(y + s)) − (1 − s)/(y + c)`, whose sign is fixed for `c = √s` and `c = (s + 1)/2`
by the comparison of the logarithmic mean of `y + s` and `y + 1` with their geometric and
arithmetic means; since the difference tends to `0` as `y → ∞`, it has the sign of its steps.

## Main results

* `Real.gautschi`: Gautschi's inequality.
* `Real.tendsto_log_Gamma_add_one_div_Gamma_add_sub_mul_digamma`: for all real `s` and `c`,
  `log (Γ(x + 1)/Γ(x + s)) − (1 − s) ψ(x + c) → 0` as `x → ∞`.
* `Real.kershaw`: Kershaw's inequality.

The proofs are adapted from `Gamma_ratio_bounds`, `tendsto_log_Gamma_ratio_sub_digamma`,
`nonneg_of_antitone_step_of_tendsto` and `Gamma_ratio_digamma_bounds` in
`DLMF/Gamma/Inequalities.lean` of B. Braams' lean-DLMF (<https://github.com/bjbraams/lean-DLMF>,
Apache-2.0).

## References

* NIST *Digital Library of Mathematical Functions*, 5.6.4–5.6.5, <https://dlmf.nist.gov/5.6>.
* N. Elezović, C. Giordano, J. Pečarić, *The best bounds in Gautschi's inequality*, Math.
  Inequal. Appl. 3 (2000), 239–252.
-/

public section

open Filter Topology Asymptotics

namespace Real

/-- **Gautschi's inequality** (DLMF 5.6.4): for `x ≥ 0` and `0 < s < 1`,
`x^{1−s} < Γ(x + 1)/Γ(x + s) < (x + 1)^{1−s}`. -/
theorem gautschi {x s : ℝ} (hx : 0 ≤ x) (hs₀ : 0 < s) (hs₁ : s < 1) :
    x ^ (1 - s) < Gamma (x + 1) / Gamma (x + s) ∧
      Gamma (x + 1) / Gamma (x + s) < (x + 1) ^ (1 - s) := by
  have hxs : 0 < x + s := by linarith
  constructor
  · rcases hx.eq_or_lt with rfl | hx
    · rw [zero_rpow (by linarith), zero_add, zero_add, Gamma_one]
      exact one_div_pos.2 (Gamma_pos_of_pos hs₀)
    have h := (div_lt_iff₀ (Gamma_pos_of_pos hx)).1 (Gamma_add_div_Gamma_lt_rpow hx hs₀ hs₁)
    rw [lt_div_iff₀ (Gamma_pos_of_pos hxs), Gamma_add_one hx.ne']
    calc x ^ (1 - s) * Gamma (x + s) < x ^ (1 - s) * (x ^ s * Gamma x) :=
          mul_lt_mul_of_pos_left h (rpow_pos_of_pos hx _)
      _ = x * Gamma x := by rw [← mul_assoc, ← rpow_add hx, sub_add_cancel, rpow_one]
  · have h := Gamma_add_div_Gamma_lt_rpow hxs (sub_pos.2 hs₁) (by linarith : 1 - s < 1)
    rw [add_add_sub_cancel] at h
    exact h.trans (rpow_lt_rpow hxs.le (by linarith) (sub_pos.2 hs₁))

/-- For all real `s` and `c`, `log (Γ(x + 1)/Γ(x + s)) − (1 − s) ψ(x + c) → 0` as `x → ∞`: the
ratio is asymptotic to `x^{1−s}`, and `ψ(x + c) − log x → 0`. -/
theorem tendsto_log_Gamma_add_one_div_Gamma_add_sub_mul_digamma (s c : ℝ) :
    Tendsto (fun x : ℝ => log (Gamma (x + 1) / Gamma (x + s)) - (1 - s) * digamma (x + c))
      atTop (𝓝 0) := by
  -- `log (Γ(x + 1)/Γ(x + s)) − (1 − s) log x → 0`
  have hΓ : Tendsto (fun x : ℝ => log (Gamma (x + 1) / Gamma (x + s)) - (1 - s) * log x)
      atTop (𝓝 0) := by
    have h := (isEquivalent_iff_tendsto_one ((eventually_gt_atTop 0).mono fun x hx =>
      (rpow_pos_of_pos hx (1 - s)).ne')).1 (isEquivalent_Gamma_add_one_div_Gamma_add s)
    have hl := (continuousAt_log one_ne_zero).tendsto.comp h
    rw [log_one] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-s))] with x hx
    have hx0 : 0 < x := (le_max_left _ _).trans_lt hx
    have hxs : 0 < x + s := by linarith [le_max_right 0 (-s)]
    have hr : Gamma (x + 1) / Gamma (x + s) ≠ 0 :=
      (div_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos hxs)).ne'
    simp only [Function.comp_apply, Pi.div_apply]
    rw [log_div hr (rpow_pos_of_pos hx0 _).ne', log_rpow hx0]
  -- `ψ(x + c) − log x → 0`
  have hψ : Tendsto (fun x : ℝ => digamma (x + c) - log x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => digamma x - log x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
      filter_upwards [eventually_gt_atTop 0] with x hx
      simpa [one_div] using abs_digamma_sub_log_le hx
    have h2 := (h1.comp (tendsto_atTop_add_const_right _ c tendsto_id)).add
      (tendsto_log_comp_add_sub_log c)
    rw [add_zero] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp_apply, id]
    ring
  have h := hΓ.sub (hψ.const_mul (1 - s))
  rw [mul_zero, sub_zero] at h
  refine h.congr fun x => ?_
  ring

/-- The step `y ↦ y + 1` multiplies `Γ(y + 1)/Γ(y + s)` by `(y + 1)/(y + s)`, so it adds
`log ((y + 1)/(y + s))` to its logarithm, for `y + 1 > 0` and `y + s > 0`. -/
private lemma log_Gamma_add_one_div_Gamma_add_step {y s : ℝ} (hy : 0 < y + 1) (hys : 0 < y + s) :
    log (Gamma (y + 1 + 1) / Gamma (y + 1 + s)) =
      log (Gamma (y + 1) / Gamma (y + s)) + log ((y + 1) / (y + s)) := by
  have hΓ := Gamma_pos_of_pos hys
  have hΓ1 := Gamma_pos_of_pos hy
  rw [← log_mul (div_pos hΓ1 hΓ).ne' (div_pos (by linarith) hys).ne', add_right_comm y 1 s,
    Gamma_add_one hy.ne', Gamma_add_one hys.ne']
  congr 1
  field_simp

/-- **Kershaw's inequality** (DLMF 5.6.5): for `x > 0` and `0 ≤ s ≤ 1`,
`exp((1 − s) ψ(x + √s)) ≤ Γ(x + 1)/Γ(x + s) ≤ exp((1 − s) ψ(x + (s + 1)/2))`. -/
theorem kershaw {x s : ℝ} (hx : 0 < x) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    exp ((1 - s) * digamma (x + √s)) ≤ Gamma (x + 1) / Gamma (x + s) ∧
      Gamma (x + 1) / Gamma (x + s) ≤ exp ((1 - s) * digamma (x + (s + 1) / 2)) := by
  have hR : 0 < Gamma (x + 1) / Gamma (x + s) :=
    div_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos (by linarith))
  -- `ψ(y + 1 + c) = ψ(y + c) + 1/(y + c)` for `y + c > 0`
  have hψ {y c : ℝ} (h : 0 < y + c) : digamma (y + 1 + c) = digamma (y + c) + 1 / (y + c) := by
    rw [add_right_comm, digamma_apply_add_one fun m hm => by
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]]
  have hsq := sqrt_nonneg s
  -- a function with `F (y + 1) ≤ F y` for `y > 0` and `F y → 0` as `y → ∞` is nonnegative at `x`
  have hnonneg {F : ℝ → ℝ} (hstep : ∀ y, 0 < y → F (y + 1) ≤ F y)
      (hlim : Tendsto F atTop (𝓝 0)) : 0 ≤ F x := by
    have hanti : Antitone fun k : ℕ => F (x + k) := antitone_nat_of_succ_le fun k => by
      rw [Nat.cast_succ, ← add_assoc]
      exact hstep _ (by positivity)
    simpa using hanti.le_of_tendsto
      (hlim.comp (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop)) 0
  constructor
  · rw [← le_log_iff_exp_le hR, ← sub_nonneg]
    refine hnonneg (fun y hy => ?_)
      (tendsto_log_Gamma_add_one_div_Gamma_add_sub_mul_digamma s √s)
    rw [log_Gamma_add_one_div_Gamma_add_step (s := s) (by linarith) (by linarith),
      hψ (c := √s) (by linarith)]
    -- `log ((y + 1)/(y + s)) ≤ (1 − s)/√((y + s)(y + 1)) ≤ (1 − s)/(y + √s)`
    have hmean := log_div_le_sub_div_sqrt_mul (b := y + 1) (by linarith : 0 < y + s) (by linarith)
    have hgeo : y + √s ≤ √((y + s) * (y + 1)) := by
      rw [le_sqrt (by positivity) (by positivity)]
      nlinarith [sq_sqrt hs₀, mul_nonneg hy.le (sq_nonneg (1 - √s))]
    have hfrac : (y + 1 - (y + s)) / √((y + s) * (y + 1)) ≤ (1 - s) * (1 / (y + √s)) := by
      rw [show y + 1 - (y + s) = 1 - s by ring, ← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) hgeo
    linarith
  · rw [← log_le_iff_le_exp hR, ← sub_nonneg]
    refine hnonneg (F := fun y => (1 - s) * digamma (y + (s + 1) / 2) -
      log (Gamma (y + 1) / Gamma (y + s))) (fun y hy => ?_)
      (by simpa using (tendsto_log_Gamma_add_one_div_Gamma_add_sub_mul_digamma s
        ((s + 1) / 2)).neg)
    rw [log_Gamma_add_one_div_Gamma_add_step (s := s) (by linarith) (by linarith),
      hψ (c := (s + 1) / 2) (by linarith)]
    -- `(1 − s)/(y + (s + 1)/2) = 2 (1 − s)/((y + s) + (y + 1)) ≤ log ((y + 1)/(y + s))`
    have hmean :=
      two_mul_sub_div_add_le_log_div (b := y + 1) (by linarith : 0 < y + s) (by linarith)
    have harith : 2 * (y + 1 - (y + s)) / (y + s + (y + 1)) =
        (1 - s) * (1 / (y + (s + 1) / 2)) := by
      field_simp
      ring
    linarith

end Real
