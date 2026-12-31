/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# Powers as Neumann series of Bessel functions

A *Neumann series* is a series of Bessel functions whose orders increase by integers. This file
proves Neumann's expansions of a power,

```text
(z/2)^λ = ∑ₖ (λ + 2k) Γ(λ + k)/k! J_{λ+2k}(z)
(z/2)^λ = ∑ₖ (−1)ᵏ (λ + 2k) Γ(λ + k)/k! I_{λ+2k}(z)
```

with principal powers, for `λ ≠ 0, −1, −2, …` and every complex `z` (DLMF 10.23.15 and 10.44.4).
They follow from regularized expansions of `(z/2)^λ / Γ(λ)`, in which `Γ(λ + k)` is replaced by the
Pochhammer symbol `(λ)ₖ` and which hold for all complex `λ`.

The regularized expansions are cases of the identity
`1 / Γ(λ) = ∑ₖ (λ + 2k) (λ)ₖ/k! (−u)ᵏ 𝐅(λ + 2k + 1, u)`, free of branches, where `𝐅(b, ·)` is the
regularized `₀F₁`. The double series behind it converges absolutely, and the
coefficients of `uⁿ`, `n ≥ 1`, are telescoping sums that vanish.

## Main results

* `Complex.hasSum_regularizedHGFun_neumann_power`: the identity free of branches.
* `Complex.hasSum_besselJ_neumann_power_div_Gamma`,
  `Complex.hasSum_besselI_neumann_power_div_Gamma`: the regularized expansions, for all `λ` and `z`.
* `Complex.hasSum_besselJ_neumann_power`, `Complex.hasSum_besselI_neumann_power`: the expansions of
  `(z/2)^λ` for `λ ≠ 0, −1, −2, …`.

The expansion in `J` is `hasSum_besselJ_neumann_power` in `DLMF/Bessel/NeumannSeries.lean` of
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), stated there for `z ≠ 0`. The
proof here uses the same telescoping sum, with Pochhammer symbols for the quotients of Gamma
functions, and is written for the Tau Ceti API, with AI assistance (Claude).

## References

* NIST *Digital Library of Mathematical Functions*, 10.23.15, <https://dlmf.nist.gov/10.23>, and
  10.44.4, <https://dlmf.nist.gov/10.44>.
* G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University Press,
  1944, §5.2.
-/

public section

open Finset
open scoped Nat

namespace Complex

/-- For `K ≤ n`, the sum of the first `K` terms in the coefficient of `uⁿ`, times `n`, in closed
form. -/
private theorem sum_range_neumannPowerCoeff (l : ℂ) {n K : ℕ} (hK : K ≤ n) :
    n * ∑ k ∈ range K, (-1) ^ k * ((l + 2 * k) * (ascPochhammer ℂ k).eval l / k !) *
        (((n - k)! : ℂ)⁻¹ * (Gamma (l + n + k + 1))⁻¹) =
      (-1) ^ (K + 1) * K * (ascPochhammer ℂ K).eval l / K ! *
        (((n - K)! : ℂ)⁻¹ * (Gamma (l + n + K))⁻¹) := by
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hK
    have hΓ : (Gamma (l + (K + 1 + r : ℕ) + K))⁻¹ =
        (l + (K + 1 + r : ℕ) + K) * (Gamma (l + (K + 1 + r : ℕ) + K + 1))⁻¹ := by
      simpa only [one_div] using one_div_Gamma_eq_self_mul_one_div_Gamma_add_one _
    rw [sum_range_succ, mul_add, ih (by omega)]
    rw [hΓ, show K + 1 + r - K = r + 1 by omega, Nat.add_sub_cancel_left]
    simp only [ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]
    have harg : l + (K + 1 + r : ℕ) + ((K + 1 : ℕ) : ℂ) =
        l + (K + 1 + r : ℕ) + K + 1 := by rw [Nat.cast_succ, ← add_assoc]
    rw [harg]
    have h1 : (K ! : ℂ) ≠ 0 := by exact_mod_cast K.factorial_ne_zero
    have h2 : (r ! : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    have h3 : (K : ℂ) + 1 ≠ 0 := by exact_mod_cast K.succ_ne_zero
    have h4 : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast r.succ_ne_zero
    push_cast
    field_simp
    ring

/-- The coefficient of `uⁿ` in `∑ₖ (λ + 2k) (λ)ₖ/k! (−u)ᵏ 𝐅(λ + 2k + 1, u)` is `1 / Γ(λ)` for
`n = 0` and `0` for `n ≥ 1`. -/
private theorem sum_antidiagonal_neumannPowerCoeff (l : ℂ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, (-1) ^ p.1 * ((l + 2 * p.1) * (ascPochhammer ℂ p.1).eval l / p.1 !) *
        regularizedHGFunCoeff 0 {l + 2 * p.1 + 1} p.2 = if n = 0 then (Gamma l)⁻¹ else 0 := by
  have hstep (s : ℂ) : (Gamma s)⁻¹ = s * (Gamma (s + 1))⁻¹ := by
    simpa only [one_div] using one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hstep l]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [ite_eq_right hn, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm : ∀ k ∈ range (n + 1), (-1) ^ k * ((l + 2 * k) * (ascPochhammer ℂ k).eval l / k !) *
      regularizedHGFunCoeff 0 {l + 2 * k + 1} (n - k) =
      (-1) ^ k * ((l + 2 * k) * (ascPochhammer ℂ k).eval l / k !) *
        (((n - k)! : ℂ)⁻¹ * (Gamma (l + n + k + 1))⁻¹) := by
    intro k hk
    rw [regularizedHGFunCoeff_zero_singleton, mul_inv, Nat.cast_sub (mem_range_succ_iff.1 hk),
      show l + 2 * k + 1 + (n - k) = l + n + k + 1 by ring]
  rw [sum_congr rfl hterm]
  apply (mul_right_inj' hn0).mp
  rw [mul_zero, sum_range_succ, mul_add, sum_range_neumannPowerCoeff l le_rfl]
  apply eq_neg_iff_add_eq_zero.mp
  rw [hstep (l + n + n), pow_succ]
  ring

/-- The double series of `∑ₖ (λ + 2k) (λ)ₖ/k! (−u)ᵏ 𝐅(λ + 2k + 1, u)` converges. -/
private theorem summable_neumannPower (l u : ℂ) :
    Summable fun p : ℕ × ℕ ↦ (l + 2 * p.1) * (ascPochhammer ℂ p.1).eval l / p.1 ! * (-u) ^ p.1 *
      (regularizedHGFunCoeff 0 {l + 2 * p.1 + 1} p.2 * u ^ p.2) := by
  obtain ⟨A, hA, hP⟩ := exists_norm_ascPochhammer_eval_le l one_lt_two
  obtain ⟨C, hC, hΓ⟩ := exists_norm_inv_Gamma_add_natCast_le (l + 1) one_lt_two
  refine .of_norm_bounded (((Real.summable_pow_div_factorial (16 * ‖u‖)).mul_of_nonneg
    (Real.summable_pow_div_factorial (2 * ‖u‖)) (fun _ ↦ by positivity)
    fun _ ↦ by positivity).mul_left ((‖l‖ + 2) * A * C)) fun ⟨k, m⟩ ↦ ?_
  have h1 : ‖l + 2 * k‖ ≤ (‖l‖ + 2) * 2 ^ k := by
    have hk : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    calc ‖l + 2 * k‖ ≤ ‖l‖ + 2 * k := by simpa using norm_add_le l (2 * (k : ℂ))
      _ ≤ (‖l‖ + 2) * (k + 1) := by nlinarith [norm_nonneg l, Nat.cast_nonneg (α := ℝ) k]
      _ ≤ _ := by gcongr
  have h2 : ‖(Gamma (l + 2 * k + 1 + m))⁻¹‖ ≤ C * 2 ^ (2 * k + m) / k ! := by
    have h := hΓ (2 * k + m)
    rw [show l + 1 + ((2 * k + m : ℕ) : ℂ) = l + 2 * k + 1 + m by push_cast; ring] at h
    refine h.trans ?_
    gcongr
    omega
  calc _ = ‖l + 2 * k‖ * ‖(ascPochhammer ℂ k).eval l‖ / k ! * ‖u‖ ^ k *
        ((m ! : ℝ)⁻¹ * ‖(Gamma (l + 2 * k + 1 + m))⁻¹‖ * ‖u‖ ^ m) := by
        simp [mul_comm]
    _ ≤ (‖l‖ + 2) * 2 ^ k * (A * 2 ^ k * k !) / k ! * ‖u‖ ^ k *
        ((m ! : ℝ)⁻¹ * (C * 2 ^ (2 * k + m) / k !) * ‖u‖ ^ m) := by
        gcongr
        exact hP k
    _ = _ := by
      have h16 : (16 : ℝ) ^ k = 2 ^ k * 2 ^ k * 2 ^ (2 * k) := by
        rw [← mul_pow, pow_mul, ← mul_pow]
        norm_num
      rw [mul_pow, mul_pow, h16, pow_add]
      field_simp

/-- **Neumann's expansion of a power**, free of branches: for all complex `λ` and `u`,
`1 / Γ(λ) = ∑ₖ (λ + 2k) (λ)ₖ/k! (−u)ᵏ 𝐅(λ + 2k + 1, u)`, where `𝐅(b, ·)` is the regularized
`₀F₁`. -/
theorem hasSum_regularizedHGFun_neumann_power (l u : ℂ) :
    HasSum (fun k : ℕ ↦ (l + 2 * k) * (ascPochhammer ℂ k).eval l / k ! * (-u) ^ k *
        regularizedHGFun 0 {l + 2 * k + 1} u) (Gamma l)⁻¹ := by
  have hsum := summable_neumannPower l u
  have hcoeff (n : ℕ) : ∑ p ∈ antidiagonal n, (l + 2 * p.1) * (ascPochhammer ℂ p.1).eval l / p.1 ! *
      (-u) ^ p.1 * (regularizedHGFunCoeff 0 {l + 2 * p.1 + 1} p.2 * u ^ p.2) =
      if n = 0 then (Gamma l)⁻¹ else 0 := by
    trans u ^ n * if n = 0 then (Gamma l)⁻¹ else 0
    · rw [← sum_antidiagonal_neumannPowerCoeff, mul_sum]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [← mem_antidiagonal.1 hp, neg_pow, pow_add]
      ring
    · rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
  have hdiag := hsum.hasSum.sum_antidiagonal
  simp only [hcoeff] at hdiag
  have hrow := hsum.hasSum.prod_fiberwise fun k ↦
    (hasSum_regularizedHGFun (a := 0) (b := {l + 2 * (k : ℂ) + 1}) (by simp) u).mul_left
      ((l + 2 * k) * (ascPochhammer ℂ k).eval l / k ! * (-u) ^ k)
  rwa [hdiag.unique (hasSum_ite_eq 0 _)] at hrow

/-- The common form of the expansions in `J` (`s = 1`) and `I` (`s = -1`). -/
private theorem hasSum_cpow_mul_regularizedHGFun_neumann_power (s l z : ℂ) :
    HasSum (fun k : ℕ ↦ s ^ k * ((l + 2 * k) * (ascPochhammer ℂ k).eval l / k !) *
        ((z / 2) ^ (l + 2 * k) * regularizedHGFun 0 {l + 2 * k + 1} (-(s * (z / 2) ^ 2))))
      ((z / 2) ^ l / Gamma l) := by
  rcases eq_or_ne z 0 with rfl | hz
  · -- At `z = 0` all terms and the sum vanish: `0 ^ (l + 2 k)` is `0` unless `l + 2 k = 0`.
    have h (k : ℕ) : s ^ k * ((l + 2 * k) * (ascPochhammer ℂ k).eval l / k !) *
        ((0 / 2) ^ (l + 2 * k) * regularizedHGFun 0 {l + 2 * k + 1} (-(s * (0 / 2) ^ 2))) = 0 := by
      rcases eq_or_ne (l + 2 * k) 0 with h | h <;> simp [h]
    have h0 : ((0 : ℂ) / 2) ^ l / Gamma l = 0 := by
      rcases eq_or_ne l 0 with rfl | hl
      · simp
      · simp [hl]
    simpa only [h, h0] using hasSum_zero
  · have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
    rw [div_eq_mul_inv _ (Gamma l)]
    refine ((hasSum_regularizedHGFun_neumann_power l (-(s * (z / 2) ^ 2))).mul_left
      ((z / 2) ^ l)).congr_fun fun k ↦ ?_
    rw [cpow_add _ _ hz2, neg_neg, mul_pow, ← pow_mul,
      show (z / 2) ^ (2 * (k : ℂ)) = (z / 2) ^ (2 * k) by exact_mod_cast cpow_natCast _ (2 * k)]
    ring

/-- **Neumann's expansion of a power** in Bessel functions, regularized: for all complex `λ`
and `z`, `(z/2)^λ / Γ(λ) = ∑ₖ (λ + 2k) (λ)ₖ/k! J_{λ+2k}(z)`, with the principal power. For
`λ = 0, −1, −2, …` the left side is `0`. -/
theorem hasSum_besselJ_neumann_power_div_Gamma (l z : ℂ) :
    HasSum (fun k : ℕ ↦ (l + 2 * k) * (ascPochhammer ℂ k).eval l / k ! * besselJ (l + 2 * k) z)
      ((z / 2) ^ l / Gamma l) := by
  simpa only [one_pow, one_mul, besselJ_def] using
    hasSum_cpow_mul_regularizedHGFun_neumann_power 1 l z

/-- **Neumann's expansion of a power** in modified Bessel functions, regularized: for all
complex `λ` and `z`, `(z/2)^λ / Γ(λ) = ∑ₖ (−1)ᵏ (λ + 2k) (λ)ₖ/k! I_{λ+2k}(z)`, with the principal
power. -/
theorem hasSum_besselI_neumann_power_div_Gamma (l z : ℂ) :
    HasSum (fun k : ℕ ↦ (-1) ^ k * ((l + 2 * k) * (ascPochhammer ℂ k).eval l / k !) *
        besselI (l + 2 * k) z) ((z / 2) ^ l / Gamma l) := by
  simpa only [neg_one_mul, neg_neg, besselI_def] using
    hasSum_cpow_mul_regularizedHGFun_neumann_power (-1) l z

/-- **Neumann's expansion of a power** in Bessel functions (DLMF 10.23.15): for
`λ ≠ 0, −1, −2, …` and every complex `z`, `(z/2)^λ = ∑ₖ (λ + 2k) Γ(λ + k)/k! J_{λ+2k}(z)`, with the
principal power. -/
theorem hasSum_besselJ_neumann_power {l : ℂ} (hl : ∀ m : ℕ, l ≠ -m) (z : ℂ) :
    HasSum (fun k : ℕ ↦ (l + 2 * k) * Gamma (l + k) / k ! * besselJ (l + 2 * k) z)
      ((z / 2) ^ l) := by
  convert (hasSum_besselJ_neumann_power_div_Gamma l z).mul_left (Gamma l) using 1
  · funext k
    rw [Gamma_add_natCast_eq_ascPochhammer_eval_mul hl]
    ring
  · rw [mul_div_cancel₀ _ (Gamma_ne_zero hl)]

/-- **Neumann's expansion of a power** in modified Bessel functions (DLMF 10.44.4):
for `λ ≠ 0, −1, −2, …` and every complex `z`,
`(z/2)^λ = ∑ₖ (−1)ᵏ (λ + 2k) Γ(λ + k)/k! I_{λ+2k}(z)`, with the principal power. -/
theorem hasSum_besselI_neumann_power {l : ℂ} (hl : ∀ m : ℕ, l ≠ -m) (z : ℂ) :
    HasSum (fun k : ℕ ↦ (-1) ^ k * ((l + 2 * k) * Gamma (l + k) / k !) * besselI (l + 2 * k) z)
      ((z / 2) ^ l) := by
  convert (hasSum_besselI_neumann_power_div_Gamma l z).mul_left (Gamma l) using 1
  · funext k
    rw [Gamma_add_natCast_eq_ascPochhammer_eval_mul hl]
    ring
  · rw [mul_div_cancel₀ _ (Gamma_ne_zero hl)]

end Complex
