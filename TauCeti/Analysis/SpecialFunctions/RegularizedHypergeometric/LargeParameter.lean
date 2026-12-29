/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Bornology.BoundedOperation

/-!
# `₀F₁` for a large lower parameter

For fixed complex `c` and `w`, the regularized function
`₀F₁(; c + n; w) = ∑ₖ wᵏ / (k! Γ(c + n + k))` (`Complex.regularizedHGFun 0 {c + n} w`)
satisfies `Γ(c + n) ₀F₁(; c + n; w) → 1` as the natural number `n` tends to infinity: the lower
parameter eventually has real part at least `1`, the terms after the first are then bounded by
`‖w‖ᵏ / k!` and tend to `0`, and Tannery's theorem applies. No restriction on `c` is needed.
Consequently `₀F₁(; c + n; w)` is eventually nonzero and the ratio
`₀F₁(; c + n + 1; w) / ₀F₁(; c + n; w)` tends to `0`. Through
`J_ν(z) = (z / 2)^ν ₀F₁(; ν + 1; -z² / 4)` this is the behaviour of the Bessel functions for large
order.

## Main results

* `Complex.norm_Gamma_mul_regularizedHGFun_zero_singleton_le`:
  `|Γ(s) ₀F₁(; s; w)| ≤ e^{|w|}` for `Re s ≥ 1`.
* `Complex.tendsto_Gamma_mul_regularizedHGFun_zero_singleton_add_natCast`:
  `Γ(c + n) ₀F₁(; c + n; w) → 1`.
* `Complex.eventually_regularizedHGFun_zero_singleton_add_natCast_ne_zero`:
  `₀F₁(; c + n; w)` is eventually nonzero.
* `Complex.tendsto_regularizedHGFun_zero_singleton_add_natCast_add_one_div`:
  `₀F₁(; c + n + 1; w) / ₀F₁(; c + n; w) → 0`.

## References

* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §13.3.

The argument follows `tendsto_Gamma_mul_regularized0F1` of B. Braams, `lean-DLMF`, file
`DLMF/Bessel/LargeOrder.lean` (<https://github.com/bjbraams/lean-DLMF>), there for a real
parameter tending to infinity, and the structure of
`Complex.tendsto_Gamma_mul_regularizedHGFun_nhds_exp_div_two`.
-/

public section

open Filter
open scoped Nat Topology

namespace Complex

/-- The lower parameter `c + n` eventually has real part at least `1`. -/
private theorem eventually_one_le_re_add_natCast (c : ℂ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (c + n).re := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 - c.re))]
    with n hn
  simp only [add_re, natCast_re]
  linarith

/-- The consecutive coefficients of `Γ(s) ₀F₁(; s; ·)`. Where `Γ(s)` is the junk value `0` both
sides vanish. -/
private theorem Gamma_mul_regularizedHGFunCoeff_zero_singleton_succ (s : ℂ) (k : ℕ) :
    Gamma s * regularizedHGFunCoeff 0 {s} (k + 1) =
      Gamma s * regularizedHGFunCoeff 0 {s} k / ((s + k) * (k + 1)) := by
  rcases eq_or_ne (Gamma s) 0 with hG0 | hG0
  · simp [hG0]
  -- Since `s` is not a pole, neither is `s + k`.
  have hG : Gamma (s + k) ≠ 0 := Gamma_ne_zero fun m h => hG0 <|
    (Gamma_eq_zero_iff s).2 ⟨m + k, by push_cast; linear_combination h⟩
  have hsk : s + k ≠ 0 := fun h => hG (by rw [h, Gamma_zero])
  rw [regularizedHGFunCoeff_add_one (a := 0) (b := {s})
    (by simpa [eq_neg_iff_add_eq_zero] using hsk)]
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton,
    Multiset.prod_singleton]
  ring

/-- The coefficients of `Γ(s) ₀F₁(; s; ·)` are bounded by `1 / k!` when `Re s ≥ 1`. -/
private theorem norm_Gamma_mul_regularizedHGFunCoeff_zero_singleton_le {s : ℂ} (hs : 1 ≤ s.re)
    (k : ℕ) : ‖Gamma s * regularizedHGFunCoeff 0 {s} k‖ ≤ (k ! : ℝ)⁻¹ := by
  induction k with
  | zero => simp [Gamma_ne_zero_of_re_pos (by linarith : 0 < s.re)]
  | succ k ih =>
    have h1 : 1 ≤ ‖s + k‖ := by
      refine le_trans ?_ (re_le_norm _)
      simp only [add_re, natCast_re]
      linarith [k.cast_nonneg (α := ℝ)]
    have h2 : ‖(k : ℂ) + 1‖ = k + 1 := by exact_mod_cast norm_natCast (k + 1)
    rw [Gamma_mul_regularizedHGFunCoeff_zero_singleton_succ s k]
    rw [norm_div, norm_mul (s + k)]
    rw [h2, Nat.factorial_succ, Nat.cast_mul, mul_inv, Nat.cast_add_one]
    calc _ ≤ ‖Gamma s * regularizedHGFunCoeff 0 {s} k‖ / (1 * ((k : ℝ) + 1)) := by gcongr
      _ ≤ (k ! : ℝ)⁻¹ / (1 * ((k : ℝ) + 1)) := by gcongr
      _ = _ := by ring

/-- For `Re s ≥ 1`, `|Γ(s) ₀F₁(; s; w)| ≤ e^{|w|}`. -/
theorem norm_Gamma_mul_regularizedHGFun_zero_singleton_le {s : ℂ} (hs : 1 ≤ s.re) (w : ℂ) :
    ‖Gamma s * regularizedHGFun 0 {s} w‖ ≤ Real.exp ‖w‖ := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp ‖w‖
  rw [← Real.exp_eq_exp_ℝ] at hexp
  refine ((hasSum_regularizedHGFun (a := 0) (b := {s}) (by simp) w).mul_left
    (Gamma s)).norm_le_of_bounded hexp fun k => ?_
  rw [← mul_assoc, norm_mul, norm_pow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    (norm_Gamma_mul_regularizedHGFunCoeff_zero_singleton_le hs k) (by positivity)

/-- For fixed `k`, the `k`-th coefficient of `Γ(c + n) ₀F₁(; c + n; ·)` tends to `1` for `k = 0`
and to `0` otherwise. -/
private theorem tendsto_Gamma_mul_regularizedHGFunCoeff_zero_singleton_add_natCast (c : ℂ)
    (k : ℕ) :
    Tendsto (fun n : ℕ => Gamma (c + n) * regularizedHGFunCoeff 0 {c + n} k) atTop
      (𝓝 (if k = 0 then 1 else 0)) := by
  induction k with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_one_le_re_add_natCast c] with n hn
    simp [Gamma_ne_zero_of_re_pos (by linarith : 0 < (c + n).re)]
  | succ k ih =>
    have hinv : Tendsto (fun n : ℕ => ((c + n + k) * (k + 1))⁻¹) atTop (𝓝 0) := by
      refine (tendsto_inv₀_cobounded.comp ((tendsto_mul_right_cobounded
        (Nat.cast_add_one_ne_zero k)).comp ((tendsto_const_add_cobounded (c + k)).comp
          tendsto_natCast_atTop_cobounded))).congr fun n => ?_
      simp only [Function.comp_apply]
      ring
    have hlim := ih.mul hinv
    rw [mul_zero] at hlim
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    refine hlim.congr fun n => ?_
    rw [Gamma_mul_regularizedHGFunCoeff_zero_singleton_succ _ k, div_eq_mul_inv]

/-- For fixed `c` and `w`, `Γ(c + n) ₀F₁(; c + n; w) → 1` as the natural number `n` tends to
infinity. -/
theorem tendsto_Gamma_mul_regularizedHGFun_zero_singleton_add_natCast (c w : ℂ) :
    Tendsto (fun n : ℕ => Gamma (c + n) * regularizedHGFun 0 {c + n} w) atTop (𝓝 1) := by
  have hlim := tendsto_tsum_of_dominated_convergence
    (f := fun (n k : ℕ) => (Gamma (c + n) * regularizedHGFunCoeff 0 {c + n} k) * w ^ k)
    (g := fun k => (if k = 0 then 1 else 0 : ℂ) * w ^ k)
    (Real.summable_pow_div_factorial ‖w‖)
    (fun k => (tendsto_Gamma_mul_regularizedHGFunCoeff_zero_singleton_add_natCast c k).mul_const
      (w ^ k)) ?_
  · rw [tsum_eq_single 0 fun k hk => by simp [hk]] at hlim
    simp only [↓reduceIte, pow_zero, mul_one] at hlim
    refine hlim.congr fun n => ?_
    simpa only [mul_assoc] using ((hasSum_regularizedHGFun (a := 0) (b := {c + n}) (by simp)
      w).mul_left (Gamma (c + n))).tsum_eq
  · filter_upwards [eventually_one_le_re_add_natCast c] with n hn k
    rw [norm_mul, norm_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_Gamma_mul_regularizedHGFunCoeff_zero_singleton_le hn k) (by positivity)

/-- For fixed `c` and `w`, `₀F₁(; c + n; w)` is nonzero for all large natural numbers `n`. -/
theorem eventually_regularizedHGFun_zero_singleton_add_natCast_ne_zero (c w : ℂ) :
    ∀ᶠ n : ℕ in atTop, regularizedHGFun 0 {c + n} w ≠ 0 :=
  ((tendsto_Gamma_mul_regularizedHGFun_zero_singleton_add_natCast c w).eventually_ne
    one_ne_zero).mono fun _ hn => right_ne_zero_of_mul hn

/-- For fixed `c` and `w`, `₀F₁(; c + n + 1; w) / ₀F₁(; c + n; w) → 0` as the natural number `n`
tends to infinity. -/
theorem tendsto_regularizedHGFun_zero_singleton_add_natCast_add_one_div (c w : ℂ) :
    Tendsto (fun n : ℕ => regularizedHGFun 0 {c + n + 1} w / regularizedHGFun 0 {c + n} w)
      atTop (𝓝 0) := by
  have hG := tendsto_Gamma_mul_regularizedHGFun_zero_singleton_add_natCast c w
  have hG1 : Tendsto (fun n : ℕ => Gamma (c + n + 1) * regularizedHGFun 0 {c + n + 1} w) atTop
      (𝓝 1) :=
    (hG.comp (tendsto_add_atTop_nat 1)).congr fun n => by
      simp only [Function.comp_apply, Nat.cast_add_one, add_assoc]
  have hinv : Tendsto (fun n : ℕ => (c + n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv₀_cobounded.comp ((tendsto_const_add_cobounded c).comp
      tendsto_natCast_atTop_cobounded)
  have hlim := (hG1.div hG one_ne_zero).mul hinv
  rw [div_one, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_one_le_re_add_natCast c] with n hn
  have hs : c + n ≠ 0 := fun h => by
    rw [h, zero_re] at hn
    linarith
  have hG0 : Gamma (c + n) ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  simp only [Pi.div_apply]
  rw [Gamma_add_one _ hs]
  rcases eq_or_ne (regularizedHGFun 0 {c + n} w) 0 with h0 | h0
  · simp [h0]
  · field_simp

end Complex
