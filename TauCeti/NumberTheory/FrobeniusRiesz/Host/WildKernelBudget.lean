/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Log.NatCastAdd
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Absorbing the conductor term in a dyadic host window

A window estimate for a total of twisted Tate–Shafarevich lengths has two contributions:
a fixed power of the conductor times the twist cutoff, and a stretched exponential. On a
window starting beyond the auxiliary-prime search scale, the two log prime sizes are small
enough to absorb the conductor term even as the dyadic layer varies across the window.

The estimates follow the conductor comparison for Levent Alpöge's `UpperTheory.Top.VWin`
in [`ExistsPageN.lean`][window]. They do not prove the cohomological window estimate.

[window]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/CharacterBoxes/ExistsPageN.lean
-/

public section

open Filter Real Set

namespace TauCeti

private theorem log_lcm_two_pow_mul_le {x α κ : ℝ} {f n q d t : ℕ}
    (hN : Nat.lcm (2 ^ (n + 2)) f * q * d * t ≠ 0)
    (hn : (2 : ℝ) ^ n ≤ x ^ α) (ht : (t : ℝ) ≤ x ^ κ) :
    log ((Nat.lcm (2 ^ (n + 2)) f : ℝ) * q * d * t) ≤
      (α + κ) * log x + 2 * log 2 + log f + (log q + log d) := by
  obtain ⟨hL, hq, hd, ht₀⟩ : Nat.lcm (2 ^ (n + 2)) f ≠ 0 ∧ q ≠ 0 ∧ d ≠ 0 ∧ t ≠ 0 := by
    simpa only [mul_ne_zero_iff, and_assoc] using hN
  have hlog {a r : ℝ} (ha : 0 < a) (har : a ≤ x ^ r) : log a ≤ log x * r := by
    rw [← log_exp (log x * r)]
    exact log_le_log ha (har.trans ((le_abs_self _).trans (abs_rpow_le_exp_log_mul x r)))
  have hn' := hlog (pow_pos (by norm_num : (0 : ℝ) < 2) n) hn
  have ht' := hlog (by exact_mod_cast Nat.pos_of_ne_zero ht₀) ht
  rw [log_pow] at hn'
  have hlcm := log_natCast_lcm_le (2 ^ (n + 2)) f
  push_cast at hlcm
  rw [log_pow, Nat.cast_add, Nat.cast_ofNat] at hlcm
  rw [log_mul (by exact_mod_cast mul_ne_zero (mul_ne_zero hL hq) hd) (by exact_mod_cast ht₀),
    log_mul (by exact_mod_cast mul_ne_zero hL hq) (by exact_mod_cast hd),
    log_mul (by exact_mod_cast hL) (by exact_mod_cast hq)]
  linarith only [hn', ht', hlcm]

/-- Eventually `(lcm (2 ^ (n + 2)) f * q * d * t) ^ C + exp (x ^ (ε / 2)) ≤ exp (x ^ ε)`. This is
the arithmetic budget for the dyadic host of base conductor `f` at layer `n`, with
auxiliary primes `q,d` and twist cutoff `t`. The cutoff in `x` depends only on the fixed
base conductor and exponents, not on the layer, twist cutoff or auxiliary primes.
The comparison needs only the indicated bounds on their sizes, not primality or coprimality. -/
theorem eventually_lcm_mul_rpow_add_exp_le_exp_rpow {ε : ℝ} (hε : 0 < ε) (f : ℕ)
    (α κ C : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ {n t q d : ℕ}, (2 : ℝ) ^ n ≤ x ^ α → (t : ℝ) ≤ x ^ κ →
      log q + log d ≤ x ^ (ε / 4) →
      ((Nat.lcm (2 ^ (n + 2)) f : ℝ) * q * d * t) ^ C + exp (x ^ (ε / 2)) ≤
        exp (x ^ ε) := by
  let K := max C 0
  let B := |α + κ| + |2 * log 2 + log (f : ℝ)| + 1
  have he := eventually_mul_log_pow_le_rpow B 1 (show 0 < ε / 4 by positivity)
  have hpow := eventually_const_mul_rpow_le_rpow (show ε / 4 < ε / 2 by linarith) (2 * K)
  have habsorb := eventually_rpow_mul_log_add_exp_le_exp_rpow hε
    (show ε / 2 < ε by linarith) 0 2 1 0
  filter_upwards [eventually_ge_atTop (exp 1), he, hpow, habsorb] with x hx hlog hpow hfinal
  simp only [pow_one] at hlog
  simp only [rpow_zero, zero_mul, zero_add, one_mul] at hfinal
  have hx₀ : 0 < x := (exp_pos _).trans_le hx
  have hlogx : 1 ≤ log x := (le_log_iff_exp_le hx₀).mpr hx
  intro n t q d hn ht hqd
  calc
    _ ≤ 2 * exp (x ^ (ε / 2)) := by
      suffices h : ((Nat.lcm (2 ^ (n + 2)) f : ℝ) * q * d * t) ^ C ≤ exp (x ^ (ε / 2)) by
        linarith
      by_cases hN : Nat.lcm (2 ^ (n + 2)) f * q * d * t = 0
      · have hz : (Nat.lcm (2 ^ (n + 2)) f : ℝ) * q * d * t = 0 := by exact_mod_cast hN
        rw [hz]
        exact (zero_rpow_le_one C).trans (one_le_exp (by positivity))
      · have hN₁ : (1 : ℝ) ≤ (Nat.lcm (2 ^ (n + 2)) f : ℝ) * q * d * t := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
        have hs := log_lcm_two_pow_mul_le hN hn ht
        have hblog : (α + κ) * log x + 2 * log 2 + log f ≤ B * log x := by
          calc
            _ ≤ |α + κ| * log x + |2 * log 2 + log f| * log x := by
              linarith only [mul_le_mul_of_nonneg_right (le_abs_self (α + κ))
                  (zero_le_one.trans hlogx), le_abs_self (2 * log 2 + log (f : ℝ)),
                le_mul_of_one_le_right (abs_nonneg (2 * log 2 + log (f : ℝ))) hlogx]
            _ ≤ _ := by dsimp only [B]; nlinarith only [hlogx]
        refine (rpow_le_rpow_of_exponent_le hN₁ (le_max_left C 0)).trans ?_
        rw [rpow_def_of_pos (zero_lt_one.trans_le hN₁)]
        apply exp_le_exp.mpr
        calc
          _ ≤ (2 * x ^ (ε / 4)) * K :=
            mul_le_mul_of_nonneg_right (by linarith only [hs, hqd, hblog, hlog]) (le_max_right C 0)
          _ ≤ _ := by linarith only [hpow]
    _ ≤ _ := hfinal

/-- Arithmetic inputs for tightening an estimate on a dyadic host window.

The stronger log-size bound at the search scale `X ^ (1 / J)` implies the weaker bound at
which the window estimate with exponent `ε / 2` is applied. On every scale above the search
scale, the natural twist cutoff is at least two and the conductor term fits into the remaining
exponential budget, simultaneously for every eligible layer. In particular these conclusions
apply on the full selected window without moving its left endpoint. -/
theorem eventually_forall_ge_rpow_lcm_mul_floor_rpow_add_exp_le_exp_rpow {ε κ J : ℝ} (hε : 0 < ε)
    (hκ : 0 < κ) (hJ : 0 < J) (f : ℕ) (α C : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ {q d : ℕ},
      let Y₀ := X ^ (1 / J)
      log q + log d ≤ Y₀ ^ (ε / 4) →
      log q + log d ≤ X ^ (ε / (2 * J)) ∧
        ∀ x ≥ Y₀, 2 ≤ ⌊x ^ κ⌋₊ ∧ ∀ n : ℕ, (2 : ℝ) ^ n ≤ x ^ α →
          ((Nat.lcm (2 ^ (n + 2)) f : ℝ) * q * d * ⌊x ^ κ⌋₊) ^ C + exp (x ^ (ε / 2)) ≤
            exp (x ^ ε) := by
  obtain ⟨x₀, hx₀⟩ := ((eventually_lcm_mul_rpow_add_exp_le_exp_rpow hε f α κ C).and
    ((tendsto_rpow_atTop hκ).eventually_ge_atTop (2 : ℝ))).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (one_div_pos.mpr hJ)).eventually_ge_atTop x₀] with X hX hX₀
  intro q d Y₀ hprimes
  refine ⟨?_, fun x hx ↦ ?_⟩
  · calc
      _ ≤ Y₀ ^ (ε / 4) := hprimes
      _ = X ^ ((1 / J) * (ε / 4)) := (rpow_mul (zero_le_one.trans hX) _ _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le hX (by
        rw [div_mul_eq_mul_div, one_mul, div_div]
        gcongr; linarith)
  · obtain ⟨hbudget, ht⟩ := hx₀ x (hX₀.trans hx)
    refine ⟨Nat.le_floor (by exact_mod_cast ht), fun n hn ↦ ?_⟩
    have ht' : (⌊x ^ κ⌋₊ : ℝ) ≤ x ^ κ := Nat.floor_le (by linarith)
    exact hbudget hn ht' (hprimes.trans
      (rpow_le_rpow (rpow_nonneg (zero_le_one.trans hX) _) hx (by positivity)))

end TauCeti
