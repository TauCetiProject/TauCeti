/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
public import TauCeti.NumberTheory.Chebyshev.ResidueClass
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Increment

/-!
# Prime windows from progression estimates

A uniform Siegel–Walfisz estimate for the von Mangoldt sum supplies primes in every reduced
class in windows of any fixed positive logarithmic width, even as the modulus grows like a
power of the logarithm of the left endpoint. Subtract the two endpoint estimates and remove
the higher prime powers using the unrestricted Chebyshev bound. The prime-counting form of
Siegel–Walfisz also gives these windows directly, with an error bounded by a constant times
`x / (φ(q) * (log x)^2)` for `q ≤ (log x)^A`
(`Chebyshev.eventually_exists_prime_log_mem_Ioc_of_primeCountAP_error`).

For the classical progression estimate, see Montgomery–Vaughan,
*Multiplicative Number Theory I*, Corollary 11.19. The transfer from the von Mangoldt sum
uses an error bound with one more logarithmic power of saving than the modulus exponent.
-/

public section

open Filter Real Set
open TauCeti.Real (logIntegral le_logIntegral_sub_logIntegral)
open scoped Topology Chebyshev

namespace Chebyshev

/-- Higher prime powers cost at most `exp u / u^k` in each progression up to `exp u`, for all
large `u`. The threshold depends only on `k`, not on the progression. -/
theorem eventually_psiAP_sub_thetaAP_exp_le (k : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ (q : ℕ) (a : ZMod q),
      psiAP q a (exp u) - thetaAP q a (exp u) ≤ exp u / u ^ k := by
  have ho := (isBigO_psi_sub_theta_sqrt.comp_tendsto tendsto_exp_atTop).mul_isLittleO
    (isLittleO_pow_exp_pos_mul_atTop k (by norm_num : 0 < (1 : ℝ) / 2))
  filter_upwards [eventually_gt_atTop (0 : ℝ), ho.bound zero_lt_one] with u hu h
  simp only [Function.comp_apply, Pi.sub_apply, one_mul] at h
  rw [← exp_half, one_div_mul_eq_div, ← exp_add, add_halves, norm_of_nonneg (exp_pos _).le] at h
  intro q a
  exact (psiAP_sub_thetaAP_le q a (exp u)).trans
    ((le_div_iff₀ (pow_pos hu _)).mpr ((le_abs_self _).trans h))

/-- A uniform progression estimate for `ψ` with a saving of `A + 1` logarithmic powers implies
prime existence in every window `(U, U + W]` of logarithms, for all `W` at least a fixed
positive width. The threshold for `U` is independent of `q ≤ U^A` and of its reduced class. -/
theorem eventually_exists_prime_log_mem_Ioc_of_psiAP_error (A : ℕ) {w C : ℝ} (hw : 0 < w)
    (hψ : ∀ᶠ x : ℝ in atTop, ∀ (q : ℕ) (a : (ZMod q)ˣ), q ≠ 0 → (q : ℝ) ≤ log x ^ A →
      |psiAP q a x - x / q.totient| ≤ C * x / log x ^ (A + 1)) :
    ∀ᶠ U : ℝ in atTop, ∀ (q : ℕ) (a : (ZMod q)ˣ), q ≠ 0 → (q : ℝ) ≤ U ^ A →
      ∀ W ≥ w, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧ log (p : ℝ) ∈ Ioc U (U + W) := by
  have hgap : 0 < 1 - exp (-w) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hw))
  have hshift : Tendsto (fun U : ℝ ↦ U + w) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hleft := tendsto_exp_atTop.eventually hψ
  have hright := (tendsto_exp_atTop.comp hshift).eventually hψ
  have hpp := hshift.eventually (eventually_psiAP_sub_thetaAP_exp_le (A + 1))
  filter_upwards [hleft, hright, hpp, eventually_gt_atTop (0 : ℝ),
    eventually_gt_atTop ((2 * |C| + 1) / (1 - exp (-w)))] with U hL hR hP hU hlarge
  intro q a hq hsmall W hW
  simp only [Function.comp_apply, log_exp] at hL hR
  -- On the common scale `exp (U + w) / U ^ (A + 1)`, the two endpoint errors cost `|C|`
  -- each, and higher prime powers at the right endpoint cost `1`. The main-term gap covers
  -- all three since `q.totient ≤ U ^ A` and `U * (1 - exp (-w)) > 2 * |C| + 1`.
  have hpow : U ^ (A + 1) ≤ (U + w) ^ (A + 1) := by gcongr; linarith
  have hsmall' : (q : ℝ) ≤ (U + w) ^ A := hsmall.trans (by gcongr; linarith)
  have hx : exp U ≤ exp (U + w) := exp_le_exp.mpr (by linarith)
  have hC : C * exp U ≤ |C| * exp (U + w) :=
    mul_le_mul (le_abs_self _) hx (exp_pos _).le (abs_nonneg _)
  have h₁ := (hL q a hq hsmall).trans (div_le_div_of_nonneg_right hC (by positivity))
  have h₂ := (hR q a hq hsmall').trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (exp_pos _).le) (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow))
  have h₃ := (hP q a).trans (div_le_div_of_nonneg_left (exp_pos _).le (by positivity) hpow)
  have htot : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)
  have hmain : exp (U + w) * (1 - exp (-w)) / U ^ A ≤
      exp (U + w) / q.totient - exp U / q.totient := by
    rw [← sub_div, mul_sub, mul_one, ← exp_add, add_neg_cancel_right]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hx) htot
      ((by exact_mod_cast Nat.totient_le q : (q.totient : ℝ) ≤ q).trans hsmall)
  have hpay : (2 * |C| + 1) * exp (U + w) / U ^ (A + 1) <
      exp (U + w) * (1 - exp (-w)) / U ^ A := by
    calc
      _ = ((2 * |C| + 1) / U) * (exp (U + w) / U ^ A) := by rw [pow_succ]; ring
      _ < (1 - exp (-w)) * (exp (U + w) / U ^ A) :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀ hU).mpr (by linarith [(div_lt_iff₀ hgap).mp hlarge]))
          (by positivity)
      _ = _ := by ring
  have herr : (|C| * exp (U + w) / U ^ (A + 1)) * 2 + exp (U + w) / U ^ (A + 1) =
      (2 * |C| + 1) * exp (U + w) / U ^ (A + 1) := by ring
  have hθ : thetaAP q a (exp U) < thetaAP q a (exp (U + w)) := by
    linarith only [h₁, h₂, h₃, hmain, hpay, herr,
      thetaAP_le_psiAP q a (exp U),
      le_abs_self (psiAP q a (exp U) - exp U / q.totient),
      neg_abs_le (psiAP q a (exp (U + w)) - exp (U + w) / q.totient)]
  obtain ⟨p, hp, hpa, hpL, hpR⟩ := exists_prime_of_thetaAP_lt hθ
  have hppos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  exact ⟨p, hp, hpa, (lt_log_iff_exp_lt hppos).mpr hpL,
    (log_le_iff_le_exp hppos).mpr (hpR.trans (exp_le_exp.mpr (by linarith)))⟩

/-- A uniform progression estimate for the prime count with error at most a constant times
`x / (φ(q) * (log x)^2)` implies a prime in every logarithmic window `(U, U + W]` of width
`W ≥ w > 0` for large `U`, for every reduced class modulo any nonzero `q ≤ U^A`. -/
theorem eventually_exists_prime_log_mem_Ioc_of_primeCountAP_error (A : ℕ) {w C : ℝ} (hw : 0 < w)
    (hπ : ∀ᶠ x : ℝ in atTop, ∀ (q : ℕ) (a : (ZMod q)ˣ), q ≠ 0 → (q : ℝ) ≤ log x ^ A →
      |(primeCountAP q a x : ℝ) - logIntegral x / q.totient| ≤ C * x / (q.totient * log x ^ 2)) :
    ∀ᶠ U : ℝ in atTop, ∀ (q : ℕ) (a : (ZMod q)ˣ), q ≠ 0 → (q : ℝ) ≤ U ^ A →
      ∀ W ≥ w, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧ log (p : ℝ) ∈ Ioc U (U + W) := by
  have hwexp : 0 < 1 - exp (-w) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hw))
  have hshift : Tendsto (fun U : ℝ ↦ U + w) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [tendsto_exp_atTop.eventually hπ, (tendsto_exp_atTop.comp hshift).eventually hπ,
    eventually_ge_atTop w, eventually_gt_atTop (4 * |C| / (1 - exp (-w)))]
    with U hL hR hUw hlarge
  intro q a hq hsmall W hW
  simp only [Function.comp_apply, log_exp] at hL hR
  have hU := hw.trans_le hUw
  have hx : exp U ≤ exp (U + w) := exp_le_exp.mpr (by linarith)
  have ha : 1 < exp U := one_lt_exp_iff.mpr hU
  have htot : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)
  have hsmall' : (q : ℝ) ≤ (U + w) ^ A := hsmall.trans (by gcongr; linarith)
  have hden : q.totient * U ^ 2 ≤ q.totient * (U + w) ^ 2 := by gcongr; linarith
  have hleft := (hL q a hq hsmall).trans (div_le_div_of_nonneg_right
    (mul_le_mul (le_abs_self C) hx (exp_pos _).le (abs_nonneg _)) (by positivity))
  have hright := (hR q a hq hsmall').trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (exp_pos _).le) (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden))
  have hLi := le_logIntegral_sub_logIntegral ha (ha.trans_le hx)
  rw [log_exp] at hLi
  -- The factor `1 - exp (-w)` expresses the endpoint gap on the scale of the right endpoint.
  have hmain : (1 - exp (-w)) / 2 * (exp (U + w) / (q.totient * U)) ≤
      logIntegral (exp (U + w)) / q.totient - logIntegral (exp U) / q.totient := by
    have hgap : exp (U + w) * (1 - exp (-w)) = exp (U + w) - exp U := by
      rw [mul_sub, mul_one, ← exp_add, add_neg_cancel_right]
    rw [← sub_div]
    refine le_trans ?_ (div_le_div_of_nonneg_right hLi htot.le)
    calc _ = (exp (U + w) - exp U) / ((2 * U) * q.totient) := by
          rw [← hgap]
          field_simp
      _ ≤ _ := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hx) (by positivity) (by gcongr; linarith)
  have herr : 2 * (|C| * exp (U + w) / (q.totient * U ^ 2)) <
      (1 - exp (-w)) / 2 * (exp (U + w) / (q.totient * U)) := by
    calc 2 * (|C| * exp (U + w) / (q.totient * U ^ 2)) =
        (2 * |C| / U) * (exp (U + w) / (q.totient * U)) := by field
      _ < _ := mul_lt_mul_of_pos_right
        ((div_lt_iff₀ hU).mpr (by linarith [(div_lt_iff₀ hwexp).mp hlarge])) (by positivity)
  have hcount : (primeCountAP q a (exp U) : ℝ) < primeCountAP q a (exp (U + w)) := by
    linarith only [hmain, herr, (le_abs_self _).trans hleft, (neg_abs_le _).trans'
      (neg_le_neg hright)]
  obtain ⟨p, hp, hpa, hpL, hpR⟩ := primeCountAP_lt_iff_exists_prime.mp (Nat.cast_lt.mp hcount)
  have hppos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  exact ⟨p, hp, hpa, (lt_log_iff_exp_lt hppos).mpr hpL,
    ((log_le_iff_le_exp hppos).mpr hpR).trans (add_le_add_right hW U)⟩

end Chebyshev
