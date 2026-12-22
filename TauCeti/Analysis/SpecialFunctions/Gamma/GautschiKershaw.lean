/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex
import TauCeti.Analysis.SpecialFunctions.Log.LogarithmicMean
import TauCeti.Analysis.SpecialFunctions.Log.OneAddInv
import TauCeti.Topology.Order.Monotone.Step

/-!
# Gautschi's and Kershaw's inequalities

For `0 < s < 1` the ratio `Γ(x + 1)/Γ(x + s)` satisfies Gautschi's inequality (DLMF 5.6.4)

`x^{1−s} < Γ(x + 1)/Γ(x + s) < (x + 1)^{1−s}`, for `x ≥ 0`,

and, for `0 ≤ s ≤ 1`, Kershaw's inequality (DLMF 5.6.5, due to Kershaw)

`exp((1 − s) ψ(x + √s)) ≤ Γ(x + 1)/Γ(x + s) ≤ exp((1 − s) ψ(x + (s + 1)/2))`, for `x > 0`.

Elezović, Giordano and Pečarić later studied optimal bounds and sharpened the lower bound.

Gautschi's inequality is the strict form of Wendel's inequalities, from the strict bound
`Γ(y + a)/Γ(y) < y^a` (`Real.Gamma_add_div_Gamma_lt_rpow`). Following Kershaw's
step-and-limit argument, the step
`y ↦ y + 1` changes `log (Γ(y + 1)/Γ(y + s)) − (1 − s) ψ(y + c)` by
`log ((y + 1)/(y + s)) − (1 − s)/(y + c)`, whose sign is fixed for `c = √s` and `c = (s + 1)/2`
by the comparison of the logarithmic mean of `y + s` and `y + 1` with their geometric and
arithmetic means. Since the difference tends to `0` as `y → ∞`, nonpositive steps imply a
nonnegative difference, and nonnegative steps imply a nonpositive difference.

## Main results

* `Real.gautschi`: Gautschi's inequality.
* `Real.tendsto_log_Gamma_add_one_div_Gamma_add_sub_mul_digamma`: for all real `s` and `c`,
  `log (Γ(x + 1)/Γ(x + s)) − (1 − s) ψ(x + c) → 0` as `x → ∞`.
* `Real.kershaw`: Kershaw's inequality.
* `Real.add_one_div_four_add_le_sq_Gamma_add_one_div_Gamma_add_half`: for `x ≥ 0`,
  `x + 1/4 + 1/(64 (x + 1)) ≤ (Γ(x + 1)/Γ(x + 1/2))²`, a lower bound at `s = 1/2` beyond
  Gautschi's `x < (Γ(x + 1)/Γ(x + 1/2))²`, by the same step-and-limit argument with Gautschi's
  inequality supplying the limit. It controls the gap between `√k` and the mean length
  `√2 Γ((k + 1)/2)/Γ(k/2)` of a standard Gaussian vector in dimension `k`.

The proofs are adapted from `Gamma_ratio_bounds`, `tendsto_log_Gamma_ratio_sub_digamma`,
`nonneg_of_antitone_step_of_tendsto` and `Gamma_ratio_digamma_bounds` in
`DLMF/Gamma/Inequalities.lean` of B. Braams' lean-DLMF (<https://github.com/bjbraams/lean-DLMF>,
Apache-2.0).

## References

* NIST *Digital Library of Mathematical Functions*, 5.6.4–5.6.5, <https://dlmf.nist.gov/5.6>.
* W. Gautschi, *Some elementary inequalities relating to the gamma and incomplete gamma
  function*, J. Math. Phys. 38 (1959), 77–81.
* D. Kershaw, *Some extensions of W. Gautschi's inequalities for the gamma function*,
  Math. Comp. 41 (1983), 607–611.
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
  have h := hΓ.sub ((tendsto_digamma_add_sub_log_atTop c).const_mul (1 - s))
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
  constructor
  · rw [← le_log_iff_exp_le hR, ← sub_nonneg]
    refine TauCeti.le_of_add_one_le_of_tendsto (f := fun y =>
      log (Gamma (y + 1) / Gamma (y + s)) - (1 - s) * digamma (y + √s)) (fun y hxy => ?_)
      (tendsto_log_Gamma_add_one_div_Gamma_add_sub_mul_digamma s √s)
    have hy : 0 < y := hx.trans_le hxy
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
    refine TauCeti.le_of_add_one_le_of_tendsto (f := fun y => (1 - s) * digamma (y + (s + 1) / 2) -
      log (Gamma (y + 1) / Gamma (y + s))) (fun y hxy => ?_)
      (by simpa using (tendsto_log_Gamma_add_one_div_Gamma_add_sub_mul_digamma s
        ((s + 1) / 2)).neg)
    have hy : 0 < y := hx.trans_le hxy
    rw [log_Gamma_add_one_div_Gamma_add_step (s := s) (by linarith) (by linarith),
      hψ (c := (s + 1) / 2) (by linarith)]
    -- `(1 − s)/(y + (s + 1)/2) = 2 (1 − s)/((y + s) + (y + 1)) ≤ log ((y + 1)/(y + s))`
    have hmean :=
      two_mul_sub_one_div_add_one_le_log (x := (y + 1) / (y + s))
        ((one_le_div (by linarith)).2 (by linarith))
    have harith : 2 * ((y + 1) / (y + s) - 1) / ((y + 1) / (y + s) + 1) =
        (1 - s) * (1 / (y + (s + 1) / 2)) := by
      field_simp
      ring
    linarith

/-- A lower bound for `Γ(x + 1)/Γ(x + 1/2)` that sharpens Gautschi's `x < (Γ(x + 1)/Γ(x + 1/2))²`:
for `x ≥ 0`, `x + 1/4 + 1/(64 (x + 1)) ≤ (Γ(x + 1)/Γ(x + 1/2))²`. -/
theorem add_one_div_four_add_le_sq_Gamma_add_one_div_Gamma_add_half {x : ℝ} (hx : 0 ≤ x) :
    x + 1 / 4 + 1 / (64 * (x + 1)) ≤ (Gamma (x + 1) / Gamma (x + 1 / 2)) ^ 2 := by
  set L : ℝ → ℝ := fun y => y + 1 / 4 + 1 / (64 * (y + 1)) with hLdef
  set R : ℝ → ℝ := fun y => Gamma (y + 1) / Gamma (y + 1 / 2) with hRdef
  have hL {y : ℝ} (hy : 0 ≤ y) : 0 < L y := by positivity
  -- The step `y ↦ y + 1` multiplies `R y` by `(y + 1)/(y + 1/2)`.
  have hR {y : ℝ} (hy : 0 ≤ y) : R (y + 1) = R y * ((y + 1) / (y + 1 / 2)) := by
    simp only [hRdef]
    rw [Gamma_add_one (s := y + 1) (by positivity), show y + 1 + 1 / 2 = y + 1 / 2 + 1 by ring,
      Gamma_add_one (s := y + 1 / 2) (by positivity)]
    have := Gamma_pos_of_pos (show 0 < y + 1 / 2 by positivity)
    field_simp
  -- So `R y ^ 2 / L y` decreases under unit steps, since
  -- `(y + 1) ^ 2 * L y ≤ (y + 1/2) ^ 2 * L (y + 1)`.
  have hstep : ∀ y, x ≤ y → R (y + 1) ^ 2 / L (y + 1) ≤ R y ^ 2 / L y := by
    intro y hxy
    have hy : 0 ≤ y := hx.trans hxy
    rw [hR hy, div_le_div_iff₀ (hL (by linarith)) (hL hy), mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simp only [hLdef]
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  -- By Gautschi's inequality `y < R y ^ 2 < y + 1`, so `|R y ^ 2 / L y - 1| ≤ 1 / y`.
  have hlim : Tendsto (fun y => R y ^ 2 / L y) atTop (𝓝 1) := by
    have hbound : ∀ᶠ y in atTop, ‖R y ^ 2 / L y - 1‖ ≤ y⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with y hy
      obtain ⟨h₁, h₂⟩ := gautschi hy.le (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have hsq {z : ℝ} (hz : 0 ≤ z) : (z ^ (1 - 1 / 2 : ℝ)) ^ 2 = z := by
        rw [← rpow_natCast, ← rpow_mul hz]
        norm_num
      have hlo : y < R y ^ 2 := by
        simpa only [hsq hy.le] using pow_lt_pow_left₀ h₁ (rpow_nonneg hy.le _) two_ne_zero
      have hhi : R y ^ 2 < y + 1 := by
        simpa only [hsq (show (0 : ℝ) ≤ y + 1 by positivity)] using
          pow_lt_pow_left₀ h₂ (by positivity) two_ne_zero
      have hLy := hL hy.le
      have h64 : 0 < 1 / (64 * (y + 1)) := by positivity
      have h64' : 1 / (64 * (y + 1)) < 3 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have habs : |R y ^ 2 - L y| ≤ 1 := abs_le.2 ⟨by simp only [hLdef]; linarith,
        by simp only [hLdef]; linarith⟩
      have hLlo : y ≤ L y := by simp only [hLdef]; linarith
      rw [Real.norm_eq_abs, div_sub_one hLy.ne', abs_div, abs_of_pos hLy,
        div_le_iff₀ hLy, inv_mul_eq_div, le_div_iff₀ hy]
      nlinarith [abs_nonneg (R y ^ 2 - L y)]
    exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' hbound tendsto_inv_atTop_zero)
  have h := TauCeti.le_of_add_one_le_of_tendsto hstep hlim
  rwa [le_div_iff₀ (hL hx), one_mul] at h

end Real
