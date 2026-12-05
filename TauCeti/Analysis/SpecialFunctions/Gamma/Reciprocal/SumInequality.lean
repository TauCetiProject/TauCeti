/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.SpecialValues
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Bounds
import TauCeti.NumberTheory.Harmonic.Remainder

/-!
# The reciprocal Gamma function at `x` and `1/x`

For `x > 0` the reciprocal Gamma function satisfies `Γ(x)⁻² + Γ(1/x)⁻² ≤ 2` and hence
`1/Γ(x) + 1/Γ(1/x) ≤ 2`, with equality at `x = 1` (DLMF 5.6.2, 5.6.3).

The squared form is symmetric under `x ↦ 1/x`, so it suffices to take `x ≥ 1`. For `x ≥ 2`
both terms are at most `1`, since `Γ` increases on `[2, ∞)` and decreases on `(0, 1]`. For
`x = 1 + t` with `0 ≤ t < 1` write `1/x = 1 - r`. Taylor bounds for `log Γ` at `1`,
`log Γ(1 + t) ≥ -γ t + ζ(2) t² / 2 - 4 t³ / 9` and `log Γ(1 - r) ≥ γ r + ζ(2) r² / 2`, follow
from the monotonicity and a Lipschitz bound of `ψ′`. The bound
`exp X + exp Y ≤ 2 exp ((X + Y) / 2 + (X - Y)² / 8)` then reduces the claim to a polynomial
inequality in `t`, using `1/2 < γ < 0.57722` and bounds for `π`.

## Main results

* `Real.deriv_digamma_one_sub_deriv_digamma_one_add_le`:
  `ψ′(1) - ψ′(1 + s) ≤ (1 + π² / 6) s` for `s ≥ 0`.
* `Real.log_Gamma_one_add_ge`: `-γ t + π² t² / 12 - 4 t³ / 9 ≤ log Γ(1 + t)` for `t ≥ 0`.
* `Real.log_Gamma_one_sub_ge`: `γ r + π² r² / 12 ≤ log Γ(1 - r)` for `0 ≤ r < 1`.
* `Real.inv_Gamma_sq_add_inv_Gamma_inv_sq_le_two`: `(1/Γ(x))² + (1/Γ(1/x))² ≤ 2` for `x > 0`.
* `Real.inv_Gamma_add_inv_Gamma_inv_le_two`: `1/Γ(x) + 1/Γ(1/x) ≤ 2` for `x > 0`.

## References

* [NIST DLMF, equations 5.6.2 and 5.6.3](https://dlmf.nist.gov/5.6).
* W. Gautschi, *Some mean value inequalities for the gamma function*, SIAM J. Math. Anal. 5
  (1974), 282–292.

Adapted from `DLMF/Gamma/Inequalities.lean` in
[lean-DLMF](https://github.com/bjbraams/lean-DLMF).
-/

public section

open Set
open scoped Real

namespace Real

/-- A Lipschitz bound for `ψ′` to the right of `1`: `ψ′(1) - ψ′(1 + s) ≤ (1 + π² / 6) s` for
`s ≥ 0`. -/
theorem deriv_digamma_one_sub_deriv_digamma_one_add_le {s : ℝ} (hs : 0 ≤ s) :
    deriv digamma 1 - deriv digamma (1 + s) ≤ (1 + π ^ 2 / 6) * s := by
  have hreg {z : ℝ} (hz : 0 < z) : ∀ m : ℕ, z ≠ -(m : ℝ) := fun m h ↦ by
    linarith [m.cast_nonneg (α := ℝ)]
  have hζ := hasSum_deriv_digamma (hreg one_pos)
  rw [deriv_digamma_one] at hζ
  have hg : HasSum (fun n : ℕ ↦ s * (1 / ((1 : ℝ) + n) ^ 2 + if n = 0 then 1 else 0))
      ((1 + π ^ 2 / 6) * s) := by
    rw [mul_comm, add_comm 1]
    exact (hζ.add (hasSum_ite_eq 0 (1 : ℝ))).mul_left s
  refine hasSum_le (fun n ↦ ?_) ((hasSum_deriv_digamma (hreg one_pos)).sub
    (hasSum_deriv_digamma (hreg (by linarith)))) hg
  -- With `a = 1 + n`: `a⁻² - (a + s)⁻² = s (2a + s) / (a² (a + s)²) ≤ 2 s / a³`.
  have ha : (1 : ℝ) ≤ 1 + n := by linarith [n.cast_nonneg (α := ℝ)]
  have key : 1 / ((1 : ℝ) + n) ^ 2 - 1 / (1 + s + n) ^ 2 ≤ 2 * s / (1 + n) ^ 3 := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have h0 : 0 ≤ s * (1 + n) ^ 2 * (s * (1 + n) + 2 * s ^ 2 + 3 * s * (1 + n)) := by positivity
    nlinarith
  refine key.trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
    linarith
  · have h2 : (2 : ℝ) ≤ 1 + n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    simp only [hn.ne', ite_false, add_zero]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    nlinarith [mul_nonneg hs (sq_nonneg ((1 : ℝ) + n))]

/-- Third-order Taylor lower bound for `log Γ` to the right of `1`:
`-γ t + π² t² / 12 - 4 t³ / 9 ≤ log Γ(1 + t)` for `t ≥ 0`. -/
theorem log_Gamma_one_add_ge {t : ℝ} (ht : 0 ≤ t) :
    -eulerMascheroniConstant * t + π ^ 2 / 6 * t ^ 2 / 2 - 4 / 9 * t ^ 3 ≤
      log (Gamma (1 + t)) := by
  have hreg {s : ℝ} (hs : 0 ≤ s) : ∀ m : ℕ, 1 + s ≠ -(m : ℝ) := fun m h ↦ by
    linarith [m.cast_nonneg (α := ℝ)]
  -- `g` is the derivative of the difference `h` of both sides; `g' ≥ 0` by the Lipschitz bound.
  set g : ℝ → ℝ := fun s ↦ digamma (1 + s) + eulerMascheroniConstant - π ^ 2 / 6 * s +
    4 / 3 * s ^ 2
  have hgd (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt g (deriv digamma (1 + s) - π ^ 2 / 6 + 8 / 3 * s) s := by
    have h1 := (differentiableAt_digamma (hreg hs)).hasDerivAt.comp_const_add 1 s
    have h2 := ((h1.add_const eulerMascheroniConstant).sub
      ((hasDerivAt_id s).const_mul (π ^ 2 / 6))).add (((hasDerivAt_id s).pow 2).const_mul (4 / 3))
    exact h2.congr_deriv (by simp; ring)
  have hgmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs ↦ (hgd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hgd s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have := deriv_digamma_one_sub_deriv_digamma_one_add_le (le_of_lt hs)
    rw [deriv_digamma_one] at this
    have hπ : π ^ 2 / 6 ≤ 5 / 3 := by nlinarith [pi_lt_d2, pi_pos]
    nlinarith [mul_le_mul_of_nonneg_right hπ (le_of_lt hs)]
  have hg0 : g 0 = 0 := by simp [g, digamma_one]
  set h : ℝ → ℝ := fun s ↦ log (Gamma (1 + s)) -
    (-eulerMascheroniConstant * s + π ^ 2 / 6 * s ^ 2 / 2 - 4 / 9 * s ^ 3)
  have hhd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt h (g s) s := by
    have h1 := (hasDerivAt_log_Gamma (hreg hs)).comp_const_add 1 s
    have h2 := h1.sub ((((hasDerivAt_id s).const_mul (-eulerMascheroniConstant)).add
      (((hasDerivAt_id s).pow 2).const_mul (π ^ 2 / 6) |>.div_const 2)).sub
      (((hasDerivAt_id s).pow 3).const_mul (4 / 9)))
    exact h2.congr_deriv (by simp [g]; ring)
  have hhmono : MonotoneOn h (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs ↦ (hhd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hhd s (interior_subset hs)).hasDerivWithinAt)
      fun s hs ↦ hg0 ▸ hgmono (mem_Ici.2 le_rfl) (interior_subset hs) (interior_subset hs)
  have := hhmono (mem_Ici.2 le_rfl) ht ht
  simpa [h] using this

/-- Second-order Taylor lower bound for `log Γ` to the left of `1`:
`γ r + π² r² / 12 ≤ log Γ(1 - r)` for `0 ≤ r < 1`. -/
theorem log_Gamma_one_sub_ge {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    eulerMascheroniConstant * r + π ^ 2 / 6 * r ^ 2 / 2 ≤ log (Gamma (1 - r)) := by
  have hreg {s : ℝ} (hs : s < 1) : ∀ m : ℕ, 1 - s ≠ -(m : ℝ) := fun m h ↦ by
    linarith [m.cast_nonneg (α := ℝ)]
  -- `k₁` is the derivative of the difference `k` of both sides; `k₁' ≥ 0` as `ψ′` decreases.
  set k₁ : ℝ → ℝ := fun s ↦ -digamma (1 - s) - eulerMascheroniConstant - π ^ 2 / 6 * s
  have hk₁d (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      HasDerivAt k₁ (deriv digamma (1 - s) - π ^ 2 / 6) s := by
    have h1 := (differentiableAt_digamma (hreg hs.2)).hasDerivAt.comp_const_sub 1 s
    have h2 := (h1.neg.sub_const eulerMascheroniConstant).sub
      ((hasDerivAt_id s).const_mul (π ^ 2 / 6))
    exact h2.congr_deriv (by simp)
  have hk₁mono : MonotoneOn k₁ (Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (fun s hs ↦ (hk₁d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hk₁d s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ ?_
    rw [interior_Ico] at hs
    have := antitoneOn_deriv_digamma (mem_Ioi.2 (by linarith [hs.2])) (mem_Ioi.2 one_pos)
      (by linarith [hs.1] : 1 - s ≤ 1)
    rw [deriv_digamma_one] at this
    linarith
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hk₁0 : k₁ 0 = 0 := by simp [k₁, digamma_one]
  set k : ℝ → ℝ := fun s ↦ log (Gamma (1 - s)) -
    (eulerMascheroniConstant * s + π ^ 2 / 6 * s ^ 2 / 2)
  have hkd (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : HasDerivAt k (k₁ s) s := by
    have h1 := (hasDerivAt_log_Gamma (hreg hs.2)).comp_const_sub 1 s
    have h2 := h1.sub (((hasDerivAt_id s).const_mul eulerMascheroniConstant).add
      (((hasDerivAt_id s).pow 2).const_mul (π ^ 2 / 6) |>.div_const 2))
    exact h2.congr_deriv (by simp [k₁]; ring)
  have hkmono : MonotoneOn k (Ico 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (fun s hs ↦ (hkd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hkd s (interior_subset hs)).hasDerivWithinAt)
      fun s hs ↦ hk₁0 ▸ hk₁mono h0 (interior_subset hs) (interior_subset hs).1
  have := hkmono h0 ⟨hr0, hr1⟩ hr0
  simpa [k] using this

/-- The polynomial inequality behind `inv_Gamma_sq_add_inv_Gamma_inv_sq_le_two` for `1 ≤ x ≤ 2`, in
the variable `t = x - 1`. -/
private theorem poly_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (eulerMascheroniConstant * ((1 + t) ^ 2 + (1 + t)) - π ^ 2 / 6 * t ^ 2 * (2 + t) / 2 +
      4 / 9 * t ^ 2 * (1 + t) ^ 2) ^ 2 ≤
      2 * (-eulerMascheroniConstant * (1 + t) + π ^ 2 / 6 * ((1 + t) ^ 2 + 1) / 2 -
        4 / 9 * t * (1 + t) ^ 2) * (1 + t) ^ 2 := by
  have hg0 : 1 / 2 ≤ eulerMascheroniConstant := one_half_lt_eulerMascheroniConstant.le
  have hg1 : eulerMascheroniConstant ≤ 3 / 5 := by
    linarith [TauCeti.eulerMascheroniConstant_lt_d5]
  have hZ0 : 1643 / 1000 ≤ π ^ 2 / 6 := by nlinarith [pi_gt_d2, pi_pos]
  have hZ1 : π ^ 2 / 6 ≤ 1654 / 1000 := by nlinarith [pi_lt_d2, pi_pos]
  generalize eulerMascheroniConstant = g at *
  generalize π ^ 2 / 6 = Z at *
  -- Replace `g` and `Z` by the worst rational bounds, then compare powers of `t ∈ [0, 1]`.
  set e' := 3 / 5 * ((1 + t) ^ 2 + (1 + t)) - 1643 / 1000 * t ^ 2 * (2 + t) / 2 +
    4 / 9 * t ^ 2 * (1 + t) ^ 2
  set f' := -(3 / 5) * (1 + t) + 1643 / 1000 * ((1 + t) ^ 2 + 1) / 2 - 4 / 9 * t * (1 + t) ^ 2
  have ht2 : 0 ≤ t ^ 2 * (2 + t) := by positivity
  have he0 : 0 ≤ g * ((1 + t) ^ 2 + (1 + t)) - Z * t ^ 2 * (2 + t) / 2 +
      4 / 9 * t ^ 2 * (1 + t) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hZ1 ht2
    have := mul_le_mul_of_nonneg_right hg0 (by positivity : (0 : ℝ) ≤ (1 + t) ^ 2 + (1 + t))
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1),
      mul_nonneg (mul_nonneg ht0 ht0) (sub_nonneg.2 ht1)]
  have hee : g * ((1 + t) ^ 2 + (1 + t)) - Z * t ^ 2 * (2 + t) / 2 +
      4 / 9 * t ^ 2 * (1 + t) ^ 2 ≤ e' := by
    have := mul_le_mul_of_nonneg_right hg1 (by positivity : (0 : ℝ) ≤ (1 + t) ^ 2 + (1 + t))
    have := mul_le_mul_of_nonneg_right hZ0 ht2
    simp only [e']
    nlinarith
  have hff : f' ≤ -g * (1 + t) + Z * ((1 + t) ^ 2 + 1) / 2 - 4 / 9 * t * (1 + t) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hg1 (by positivity : (0 : ℝ) ≤ 1 + t)
    have := mul_le_mul_of_nonneg_right hZ0 (by positivity : (0 : ℝ) ≤ (1 + t) ^ 2 + 1)
    simp only [f']
    nlinarith
  have hpoly : e' ^ 2 ≤ 2 * f' * (1 + t) ^ 2 := by
    have h1 : t ^ 2 ≤ t := by nlinarith
    have h2 : t ^ 3 ≤ t ^ 2 := by nlinarith
    have h3 : t ^ 4 ≤ t ^ 3 := by nlinarith
    have h5 : t ^ 5 ≤ t ^ 4 := by nlinarith
    have h6 : 0 ≤ t ^ 6 := by positivity
    have h7 : t ^ 7 ≤ t ^ 4 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
    have h8 : t ^ 8 ≤ t ^ 4 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
    simp only [e', f']
    nlinarith
  calc _ ≤ e' ^ 2 := pow_le_pow_left₀ he0 hee 2
    _ ≤ 2 * f' * (1 + t) ^ 2 := hpoly
    _ ≤ _ := by gcongr

/-- The Taylor lower bounds `P` for `log Γ(1 + t)` and `M` for `log Γ(1 - r)`, `r = t / (1 + t)`,
satisfy `(M - P)² ≤ 2 (M + P)` for `0 ≤ t ≤ 1`. -/
private theorem sq_sub_le_two_mul_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (eulerMascheroniConstant * (t / (1 + t)) + π ^ 2 / 6 * (t / (1 + t)) ^ 2 / 2 -
      (-eulerMascheroniConstant * t + π ^ 2 / 6 * t ^ 2 / 2 - 4 / 9 * t ^ 3)) ^ 2 ≤
      2 * (eulerMascheroniConstant * (t / (1 + t)) + π ^ 2 / 6 * (t / (1 + t)) ^ 2 / 2 +
        (-eulerMascheroniConstant * t + π ^ 2 / 6 * t ^ 2 / 2 - 4 / 9 * t ^ 3)) := by
  have hp := mul_le_mul_of_nonneg_left (poly_le ht0 ht1) (sq_nonneg t)
  -- Both sides carry the factor `t² / (1 + t)⁴`.
  rw [← div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (1 + t) ^ 4)] at hp
  convert hp using 1 <;> field_simp <;> ring

/-- For `x > 0`, `(1 / Γ(x))² + (1 / Γ(1 / x))² ≤ 2`, with equality at `x = 1` (DLMF 5.6.3). -/
theorem inv_Gamma_sq_add_inv_Gamma_inv_sq_le_two {x : ℝ} (hx : 0 < x) :
    (1 / Gamma x) ^ 2 + (1 / Gamma x⁻¹) ^ 2 ≤ 2 := by
  wlog h1 : 1 ≤ x generalizing x
  · have := this (inv_pos.2 hx) ((one_le_inv₀ hx).2 (le_of_lt (not_le.1 h1)))
    rwa [inv_inv, add_comm] at this
  have hsq {G : ℝ} (hG : 1 ≤ G) : (1 / G) ^ 2 ≤ 1 := by
    rw [div_pow, one_pow]
    exact div_le_one_of_le₀ (one_le_pow₀ hG) (by positivity)
  rcases lt_or_ge x 2 with h2 | h2
  · obtain ⟨t, rfl⟩ : ∃ t, x = 1 + t := ⟨x - 1, by ring⟩
    have ht0 : 0 ≤ t := by linarith
    have hinv : (1 + t)⁻¹ = 1 - t / (1 + t) := by field_simp; ring
    have hP := log_Gamma_one_add_ge ht0
    have hM := log_Gamma_one_sub_ge (r := t / (1 + t)) (by positivity)
      (by rw [div_lt_one (by linarith)]; linarith)
    rw [← hinv] at hM
    have hkey := sq_sub_le_two_mul_add ht0 (by linarith)
    -- `(1 / G)² = exp (-2 log G)` for `G > 0`.
    have he {G : ℝ} (hG : 0 < G) : (1 / G) ^ 2 = exp (-2 * log G) := by
      rw [neg_mul, exp_neg, mul_comm, exp_mul, exp_log hG, one_div, inv_pow]
      norm_cast
    rw [he (Gamma_pos_of_pos hx), he (Gamma_pos_of_pos (inv_pos.2 hx))]
    refine (add_le_add (exp_le_exp.2 (by linarith : -2 * log (Gamma (1 + t)) ≤
      -2 * (-eulerMascheroniConstant * t + π ^ 2 / 6 * t ^ 2 / 2 - 4 / 9 * t ^ 3)))
      (exp_le_exp.2 (by linarith : -2 * log (Gamma (1 + t)⁻¹) ≤ -2 *
        (eulerMascheroniConstant * (t / (1 + t)) + π ^ 2 / 6 * (t / (1 + t)) ^ 2 / 2)))).trans
      ((exp_add_exp_le_two_mul_exp _ _).trans ?_)
    calc _ ≤ 2 * exp 0 := by gcongr; nlinarith
      _ = 2 := by simp
  · have hG : 1 ≤ Gamma x := by
      simpa [Gamma_two] using Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 h2) h2
    have hxi : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have hG' : 1 ≤ Gamma x⁻¹ := by
      simpa [Gamma_one] using
        Gamma_strictAntiOn_Ioc.antitoneOn ⟨inv_pos.2 hx, hxi⟩ ⟨one_pos, le_rfl⟩ hxi
    linarith [hsq hG, hsq hG']

/-- For `x > 0`, `1 / Γ(x) + 1 / Γ(1 / x) ≤ 2`, with equality at `x = 1` (DLMF 5.6.2). -/
theorem inv_Gamma_add_inv_Gamma_inv_le_two {x : ℝ} (hx : 0 < x) :
    1 / Gamma x + 1 / Gamma x⁻¹ ≤ 2 := by
  nlinarith [inv_Gamma_sq_add_inv_Gamma_inv_sq_le_two hx,
    sq_nonneg (1 / Gamma x - 1 / Gamma x⁻¹), sq_nonneg (1 / Gamma x + 1 / Gamma x⁻¹ - 2)]

end Real
