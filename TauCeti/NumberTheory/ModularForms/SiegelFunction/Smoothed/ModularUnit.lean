/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Order
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Smoothed.Basic
import TauCeti.Algebra.Ring.Int.Parity
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Data.Int.Cast.Divisibility
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Normalized.Basic
import TauCeti.LinearAlgebra.Matrix.RationalVector

/-!
# Smoothed Siegel units on `X(N)` and their orders at the cusps

For `c` prime to `6`, Kato's smoothed Siegel unit `c-g_r(τ) = c-θ(τ, r₁ τ + r₂)` transforms under
`SL(2, ℤ)` with no root of unity: `c-g_r(γ τ) = c-g_{r γ}(τ)`, with the row vector `r` multiplied
on the right by `γ`. Indeed `c-g_r` is `±g_r^{c²} / g_{c r}`, each Siegel function picks up the
same twelfth root of unity `ε`, and `ε^{c² - 1} = 1` because `24 ∣ c² - 1`.

For a numerator `a ∈ ℤ²` with `c a ∉ N ℤ²`, the family `(a, c a)` with exponents `(c², -1)`
satisfies the Kubert–Lang conditions of level `N` as soon as `12 ∣ gcd(12, N) (c² - 1)`, so
`c-g_{a/N}` is a modular unit on `X(N)`. Its order at the cusp `γ ∞`, measured in the cusp
parameter `q^{1/N}`, is `N` times the smoothed Bernoulli exponent
`c² B₂({(a γ / N)₁})/2 - B₂({(c a γ / N)₁})/2`. For example, at level `4`, `a = (2, 0)` and
`c = 5`, the order at `∞` is `4 (25 · (-1/24) - (-1/24)) = -4`.

## Main results

* `TauCeti.ModularForm.smoothedTheta_smul`: for `c` prime to `6`,
  `c-θ(γ τ, r₁ γ τ + r₂) = c-θ(τ, (r γ)₁ τ + (r γ)₂)`.
* `TauCeti.ModularForm.smoothedTheta_neg_one_div`: for odd `c`, `c-θ(-1/τ, z/τ) = c-θ(τ, z)`.
* `TauCeti.ModularForm.smoothedTheta_pow_sq_mul_smoothedTheta`: for odd `c` and `d`,
  `c-θ(τ, z)^{d²} d-θ(τ, c z) = d-θ(τ, z)^{c²} c-θ(τ, d z)`, and
  `TauCeti.ModularForm.smoothedSiegelUnit_pow_sq_mul_smoothedSiegelUnit`, the same identity for
  the units `c-g_{a/N}` on `X(N)`.
* `TauCeti.ModularForm.tendsto_log_norm_smoothedTheta_smul_div_log_norm_q`: the logarithmic
  `q`-order of `c-g_r` at the cusp `γ ∞` is `c² B₂({(r γ)₁})/2 - B₂({c (r γ)₁})/2`, for every
  real `r` with `c r ∉ ℤ²`.
* `TauCeti.ModularForm.tendsto_log_norm_smoothedTheta_div_log_norm_q`: the case `γ = 1`; the
  logarithmic `q`-order of `c-g_{α,β}` at `i∞` is `c² B₂({α})/2 - B₂({c α})/2`, with
  `B₂(x) = x² - x + 1/6`. For example `α = 1/2`, `c = 5` gives `25 · (-1/24) - (-1/24) = -1`.
* `TauCeti.ModularForm.isSiegelUnitData_smoothing_iff`: the Kubert–Lang conditions for the family
  `(a, c a)` with exponents `(c², -1)`.
* `TauCeti.ModularForm.twelve_dvd_gcd_mul_sq_sub_one_of_coprime`: the last of these conditions
  holds for every `c` prime to `6`.
* `TauCeti.ModularForm.twelve_dvd_gcd_mul_sq_sub_one_of_mul`: for `c` prime to `A`, this condition
  at level `A N` implies it at level `N`.
* `TauCeti.ModularForm.smoothedSiegelUnit`: the smoothed Siegel unit `c-g_{a/N}` as a meromorphic
  function on `X(N)`, with value `c-θ(τ, a₁ τ / N + a₂ / N)` at the orbit of `τ`
  (`TauCeti.ModularForm.smoothedSiegelUnit_ofQuotient_mk`).
* `TauCeti.ModularForm.smoothedSiegelUnit_eq_of_intCast_eq`: `c-g_{a/N}` depends only on `a`
  modulo `N`.
* `TauCeti.ModularForm.unop_modularFunctionAction_smoothedSiegelUnit`: for `c` prime to `6`,
  `γ ∈ SL(2, ℤ)` sends `c-g_{a/N}` to `c-g_{a γ/N}`.
* `TauCeti.ModularForm.compactifiedQuotientComap_smoothedSiegelUnit`: for `M ∣ N` with
  `12 ∣ gcd(12, M) (c² - 1)`, the pullback of `c-g_{a/M}` to `X(N)` is `c-g_{(N/M) a/N}`.
* `TauCeti.ModularForm.order_smoothedSiegelUnit_ofCusp`: the order of `c-g_{a/N}` at the cusp
  `γ ∞` of `X(N)`.

## References

* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), 117–290: §1.3 (the auxiliary identity of the theta functions), §1.4
  (the smoothed Siegel units `c-g_{α,β}` as units on `Y(N)`), §1.6 (their transformation under the
  full-level action) and §1.9 (their `q`-expansions).
* D. S. Kubert, S. Lang, *Modular Units*, Chapter 2, §1, and Chapter 3, §5.
-/

public noncomputable section

open Complex Filter Matrix MulOpposite UpperHalfPlane
open Subgroup.CompactifiedQuotient TauCeti.RiemannSurface
open scoped Real Topology MatrixGroups

namespace TauCeti.ModularForm

/-- **The transformation of the smoothed Siegel units under `SL(2, ℤ)`.** For `c` prime to `6`,
`γ ∈ SL(2, ℤ)` and every `r ∈ ℝ²`, `c-g_r(γ τ) = c-g_{r γ}(τ)`, with the row vector `r`
multiplied on the right by `γ`: unlike the Siegel functions themselves, the smoothed units
transform with no root of unity. -/
theorem smoothedTheta_smul {c : ℕ} (hc : c.Coprime 6) (γ : SL(2, ℤ)) (r : Fin 2 → ℝ) (τ : ℍ) :
    smoothedTheta c ↑(γ • τ) (r 0 * ↑(γ • τ) + r 1) =
      smoothedTheta c τ ((r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0 * τ +
        (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 1) := by
  obtain ⟨ε, hε, htrans⟩ := exists_siegelFunction_smul_eq_mul γ
  have hε₀ : ε ≠ 0 := by rintro rfl; norm_num at hε
  -- The twelfth root of unity `ε` cancels: `ε^{c²} = ε` because `24 ∣ c² - 1`.
  have hεc : ε ^ (c ^ 2) = ε := by
    obtain ⟨k, hk⟩ :=
      Int.twentyFour_dvd_sq_sub_one_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hc)
    have h24 : ε ^ (24 * k) = 1 := by
      rw [_root_.zpow_mul, show (24 : ℤ) = ((12 * 2 : ℕ) : ℤ) by norm_num, zpow_natCast,
        pow_mul, hε, one_pow, _root_.one_zpow]
    rw [← zpow_natCast, Nat.cast_pow, show (c : ℤ) ^ 2 = 24 * k + 1 by linarith,
      zpow_add₀ hε₀, h24, one_mul, zpow_one]
  rw [smoothedTheta_eq_siegelFunction, smoothedTheta_eq_siegelFunction, htrans, htrans,
    smul_vecMul, mul_pow, hεc, mul_left_comm, mul_div_mul_left _ _ hε₀]

/-- **The smoothed theta function under `τ ↦ -1/τ`.** For odd `c` and `τ` in the upper half-plane,
`c-θ(-1/τ, z/τ) = c-θ(τ, z)`: `c-θ` is invariant under `(τ, z) ↦ (-1/τ, z/τ)`, that is, under
scaling the lattice `ℤ τ + ℤ` and `z` by `τ⁻¹`. Through
`TauCeti.smoothedTheta_eq_normalizedJacobiTheta` this is Jacobi's imaginary transformation of `Θ`,
whose multiplier `-i` enters as `(-i)^{c² - 1} = 1` because `4 ∣ c² - 1`; for even `c` it is `i`.
Unlike `TauCeti.ModularForm.smoothedTheta_smul`, this needs only `c` odd, not prime to `6`. -/
theorem smoothedTheta_neg_one_div {c : ℕ} (hc : Odd c) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    smoothedTheta c (-1 / τ) (z / τ) = smoothedTheta c τ z := by
  have hI : (-I) ^ (c ^ 2) = -I := by
    obtain ⟨m, rfl⟩ := hc
    rw [show (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 by ring, pow_succ, pow_mul,
      show (-I) ^ 4 = 1 by rw [neg_pow, I_pow_four]; norm_num, one_pow, one_mul]
  have he : cexp (π * I * z ^ 2 / τ) ^ (c ^ 2) = cexp (π * I * (c * z) ^ 2 / τ) := by
    rw [← exp_natCast_mul]
    push_cast
    ring_nf
  rw [smoothedTheta_eq_normalizedJacobiTheta c (im_neg_one_div_pos hτ),
    smoothedTheta_eq_normalizedJacobiTheta c hτ, ← mul_div_assoc]
  simp only [normalizedJacobiTheta_neg_one_div, mul_pow (-I * _), mul_pow (-I), hI, he]
  field_simp

/-- **The auxiliary identity of the smoothed theta functions** (Kato, §1.3). For odd `c` and `d`
and `τ` in the upper half-plane, `c-θ(τ, z)^{d²} d-θ(τ, c z) = d-θ(τ, z)^{c²} c-θ(τ, d z)`: both
sides are functions of `z` with divisor `c² d² [0] - E[c d]`. The identity has no root of unity. It
also holds at the poles, where both sides are `0`. For even `c` or `d` it can fail by a sign, for
example for `c = 2` and `d = 3`. -/
theorem smoothedTheta_pow_sq_mul_smoothedTheta {c d : ℕ} (hc : Odd c) (hd : Odd d) {τ : ℂ}
    (hτ : 0 < τ.im) (z : ℂ) :
    smoothedTheta c τ z ^ (d ^ 2) * smoothedTheta d τ (c * z) =
      smoothedTheta d τ z ^ (c ^ 2) * smoothedTheta c τ (d * z) := by
  have hc₂ : Odd (c ^ 2) := hc.pow
  have hd₂ : Odd (d ^ 2) := hd.pow
  -- If `m z` is a lattice point, then so is every multiple of it.
  have hzero {m : ℕ} (n : ℕ) (h : normalizedJacobiTheta τ (m * z) = 0) :
      normalizedJacobiTheta τ (n * (m * z)) = 0 := by
    obtain ⟨k, l, hkl⟩ := (normalizedJacobiTheta_eq_zero_iff hτ).mp h
    exact (normalizedJacobiTheta_eq_zero_iff hτ).mpr ⟨n * k, n * l, by rw [hkl]; push_cast; ring⟩
  have hsign : ((-1 : ℂ) ^ (c.choose 2 + c ^ 2 + 1)) ^ (d ^ 2) * (-1) ^ (d.choose 2 + d ^ 2 + 1) =
      ((-1) ^ (d.choose 2 + d ^ 2 + 1)) ^ (c ^ 2) * (-1) ^ (c.choose 2 + c ^ 2 + 1) := by
    rw [pow_right_comm, hd₂.neg_one_pow, pow_right_comm, hc₂.neg_one_pow, mul_comm]
  simp only [smoothedTheta_eq_normalizedJacobiTheta _ hτ]
  rw [mul_left_comm (d : ℂ) (c : ℂ) z]
  by_cases h₁ : normalizedJacobiTheta τ (c * z) = 0
  · simp [h₁, mul_left_comm (c : ℂ) (d : ℂ) z, hzero d h₁, hd.pos.ne']
  by_cases h₂ : normalizedJacobiTheta τ (d * z) = 0
  · simp [h₂, hzero c h₂, hc.pos.ne']
  -- Otherwise the theta values at `c z` and `d z` cancel.
  have hcancel {e f x y w : ℂ} (m n : ℕ) (hy : y ≠ 0) :
      (e * x ^ m / y) ^ n * (f * y ^ n / w) = e ^ n * f * (x ^ (m * n) / w) := by
    have := pow_ne_zero n hy
    rw [div_pow, mul_pow, ← pow_mul]
    field_simp
  rw [hcancel _ _ h₁, hcancel _ _ h₂, hsign, mul_comm (d ^ 2)]

/-- **The order of a smoothed Siegel unit at the cusp `γ ∞`.** For `c r ∉ ℤ²`, the logarithmic
`q`-order of `c-g_r(γ τ)` is the smoothed Bernoulli exponent
`c² B₂({(r γ)₁})/2 - B₂({c (r γ)₁})/2`, with `{·}` the fractional part:
`log ‖c-g_r(γ τ)‖ / log ‖e^{2π i τ}‖` tends to it as `Im τ → ∞`. -/
theorem tendsto_log_norm_smoothedTheta_smul_div_log_norm_q {c : ℕ} {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, (c : ℝ) • r ≠ fun i ↦ (s i : ℝ)) (γ : SL(2, ℤ)) :
    Tendsto (fun τ : ℍ ↦ Real.log ‖smoothedTheta c ↑(γ • τ) (r 0 * ↑(γ • τ) + r 1)‖ /
      Real.log ‖cexp (2 * π * I * (τ : ℂ))‖) atImInfty
      (𝓝 (c ^ 2 * bernoulliFun 2
          (Int.fract ((r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) / 2 -
        bernoulliFun 2
          (Int.fract (c * (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) /
            2)) := by
  have hr₀ : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ) := fun s h ↦
    hr (c • s) (by rw [h]; ext i; simp)
  have h := ((tendsto_log_norm_siegelFunction_smul_div_log_norm_q hr₀ γ).const_mul
    ((c : ℝ) ^ 2)).sub (tendsto_log_norm_siegelFunction_smul_div_log_norm_q hr γ)
  rw [smul_vecMul, Pi.smul_apply, smul_eq_mul, ← mul_div_assoc] at h
  refine h.congr fun τ ↦ ?_
  have hg := norm_ne_zero_iff.mpr (siegelFunction_ne_zero hr₀ (γ • τ).im_pos)
  have hg' := norm_ne_zero_iff.mpr (siegelFunction_ne_zero hr (γ • τ).im_pos)
  rw [smoothedTheta_eq_siegelFunction]
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [Real.log_div (pow_ne_zero _ hg) hg', Real.log_pow, sub_div, mul_div_assoc]
  push_cast
  ring

/-- **The order at `i∞` of a smoothed Siegel unit.** For `c r ∉ ℤ²`, the logarithmic `q`-order of
`c-g_r(τ) = c-θ(τ, r₁ τ + r₂)` is the smoothed Bernoulli exponent
`c² B₂({r₁})/2 - B₂({c r₁})/2`, with `{·}` the fractional part:
`log ‖c-g_r(τ)‖ / log ‖e^{2π i τ}‖` tends to it as `Im τ → ∞`. -/
theorem tendsto_log_norm_smoothedTheta_div_log_norm_q {c : ℕ} {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, (c : ℝ) • r ≠ fun i ↦ (s i : ℝ)) :
    Tendsto (fun τ : ℍ ↦ Real.log ‖smoothedTheta c τ (r 0 * τ + r 1)‖ /
      Real.log ‖cexp (2 * π * I * (τ : ℂ))‖) atImInfty
      (𝓝 (c ^ 2 * bernoulliFun 2 (Int.fract (r 0)) / 2 -
        bernoulliFun 2 (Int.fract (c * r 0)) / 2)) := by
  simpa using tendsto_log_norm_smoothedTheta_smul_div_log_norm_q hr 1

/-! ### The smoothed Siegel unit as a modular unit on `X(N)` -/

variable {N : ℕ} {c : ℕ} {a : Fin 2 → ℤ}

/-- **The Kubert–Lang conditions for a smoothed Siegel unit.** The family `(a, c a)` with
exponents `(c², -1)` satisfies the Kubert–Lang conditions of level `N` exactly when `c a ∉ N ℤ²`
and `12 ∣ gcd(12, N) (c² - 1)`. The quadratic conditions hold identically, since
`c² aᵢ aⱼ - (c aᵢ) (c aⱼ) = 0`; the last condition holds for every `c` prime to `6`
(`TauCeti.ModularForm.twelve_dvd_gcd_mul_sq_sub_one_of_coprime`). -/
theorem isSiegelUnitData_smoothing_iff :
    IsSiegelUnitData N Finset.univ ![a, (c : ℤ) • a] ![(c : ℤ) ^ 2, -1] ↔
      (¬ ∀ j, (N : ℤ) ∣ c * a j) ∧ (12 : ℤ) ∣ Nat.gcd 12 N * ((c : ℤ) ^ 2 - 1) := by
  constructor
  · intro h
    refine ⟨fun hN ↦ h.not_dvd 1 (Finset.mem_univ _) fun j ↦ by simpa using hN j, ?_⟩
    simpa [Fin.sum_univ_two, sub_eq_add_neg] using h.twelve_dvd
  · rintro ⟨ha, h12⟩
    refine ⟨fun i _ hN ↦ ha fun j ↦ ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases i
      · exact Dvd.dvd.mul_left (by simpa using hN j) _
      · simpa using hN j
    all_goals simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
    · exact ⟨0, by ring⟩
    · exact ⟨0, by ring⟩
    · exact ⟨0, by ring⟩
    · simpa [sub_eq_add_neg] using h12

variable (N) in
/-- For `c` prime to `6`, `12 ∣ gcd(12, N) (c² - 1)`, the last Kubert–Lang condition of
`TauCeti.ModularForm.isSiegelUnitData_smoothing_iff`, holds at every level `N`, since
`24 ∣ c² - 1`. -/
theorem twelve_dvd_gcd_mul_sq_sub_one_of_coprime (hc : c.Coprime 6) :
    (12 : ℤ) ∣ Nat.gcd 12 N * ((c : ℤ) ^ 2 - 1) :=
  (dvd_trans (by norm_num) (Int.twentyFour_dvd_sq_sub_one_of_isCoprime
    (Nat.isCoprime_iff_coprime.mpr hc))).mul_left _

/-- For `c` prime to `A`, the last Kubert–Lang condition `12 ∣ gcd(12, A N) (c² - 1)` at level
`A N` implies it at level `N`. -/
theorem twelve_dvd_gcd_mul_sq_sub_one_of_mul {A : ℕ} (hcA : c.Coprime A)
    (h : (12 : ℤ) ∣ Nat.gcd 12 (A * N) * ((c : ℤ) ^ 2 - 1)) :
    (12 : ℤ) ∣ Nat.gcd 12 N * ((c : ℤ) ^ 2 - 1) := by
  -- Since `gcd(12, A N) ∣ A gcd(12, N)`, the factors `4` and `3` of `12` pass to level `N` when
  -- they are prime to `A`; otherwise `c² - 1` supplies them.
  have hAN : (Nat.gcd 12 (A * N) : ℤ) * ((c : ℤ) ^ 2 - 1) ∣
      A * (Nat.gcd 12 N * ((c : ℤ) ^ 2 - 1)) := by
    rw [← mul_assoc]
    refine mul_dvd_mul_right ?_ _
    have : Nat.gcd 12 (A * N) ∣ A * Nat.gcd 12 N :=
      (gcd_mul_dvd_mul_gcd 12 A N).trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right 12 A) _)
    exact_mod_cast this
  have h4 : (4 : ℤ) ∣ Nat.gcd 12 N * ((c : ℤ) ^ 2 - 1) := by
    by_cases h2 : 2 ∣ A
    · -- `c` is odd, so `8 ∣ c² - 1`.
      have hc : Odd (c : ℤ) := by
        exact_mod_cast Nat.coprime_two_right.mp (hcA.coprime_dvd_right h2)
      exact dvd_mul_of_dvd_right
        (dvd_trans (by norm_num : (4 : ℤ) ∣ 8) (Int.eight_dvd_sq_sub_one_of_odd hc)) _
    · have h4A : IsCoprime (4 : ℤ) A := Nat.isCoprime_iff_coprime.mpr
        (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2))
      exact h4A.dvd_of_dvd_mul_left ((dvd_trans (by norm_num) h).trans hAN)
  have h3 : (3 : ℤ) ∣ Nat.gcd 12 N * ((c : ℤ) ^ 2 - 1) := by
    by_cases h3A : 3 ∣ A
    · -- `3 ∤ c`, so `3 ∣ c² - 1` by Fermat's little theorem.
      have := Int.prime_dvd_pow_sub_one Nat.prime_three
        (Nat.isCoprime_iff_coprime.mpr (hcA.coprime_dvd_right h3A))
      exact dvd_mul_of_dvd_right (by exact_mod_cast this) _
    · have h3A' : IsCoprime (3 : ℤ) A :=
        Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3A)
      exact h3A'.dvd_of_dvd_mul_left ((dvd_trans (by norm_num) h).trans hAN)
  have h43 : IsCoprime (4 : ℤ) 3 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
  simpa using h43.mul_dvd h4 h3

variable (N c a) in
/-- **Kato's smoothed Siegel unit** `c-g_{a/N}` as a meromorphic function on `X(N)`: the Siegel
modular unit `±g_{a/N}^{c²} / g_{c a/N}`, with the sign `(-1)^{c(c-1)/2 + c² + 1}` that makes its
value at the orbit of `τ` exactly `c-θ(τ, a₁ τ / N + a₂ / N)`
(`TauCeti.ModularForm.smoothedSiegelUnit_ofQuotient_mk`). When `c a ∈ N ℤ²` or
`12 ∤ gcd(12, N) (c² - 1)` it is `0` (`TauCeti.ModularForm.isSiegelUnitData_smoothing_iff`). -/
def smoothedSiegelUnit [NeZero N] :
    MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
  algebraMap ℂ _ ((-1) ^ (c.choose 2 + c ^ 2 + 1)) *
    siegelMeromorphicFunction N Finset.univ ![a, (c : ℤ) • a] ![(c : ℤ) ^ 2, -1]

variable [NeZero N]

/-- The defining formula of the smoothed Siegel unit. -/
theorem smoothedSiegelUnit_def :
    smoothedSiegelUnit N c a = algebraMap ℂ _ ((-1) ^ (c.choose 2 + c ^ 2 + 1)) *
      siegelMeromorphicFunction N Finset.univ ![a, (c : ℤ) • a] ![(c : ℤ) ^ 2, -1] :=
  (rfl)

/-- **The value of the smoothed Siegel unit** at the orbit of `τ` is
`c-g_{a/N}(τ) = c-θ(τ, a₁ τ / N + a₂ / N)`. -/
@[simp]
theorem smoothedSiegelUnit_ofQuotient_mk (ha : ¬ ∀ j, (N : ℤ) ∣ c * a j)
    (h12 : (12 : ℤ) ∣ Nat.gcd 12 N * ((c : ℤ) ^ 2 - 1)) (τ : ℍ) :
    smoothedSiegelUnit N c a (ofQuotient (Quotient.mk _ τ)) =
      (smoothedTheta c τ (a 0 / N * τ + a 1 / N) : ℂ) := by
  have h := isSiegelUnitData_smoothing_iff.mpr ⟨ha, h12⟩
  rw [smoothedSiegelUnit_def, MeromorphicFunction.mul_apply_of_eq_coe
    (congrFun (MeromorphicFunction.coe_algebraMap _) _)
    (siegelMeromorphicFunction_ofQuotient_mk h τ)]
  have hr := smoothedTheta_eq_siegelFunction c (fun j ↦ (a j : ℝ) / N) τ
  push_cast at hr
  rw [hr]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, _root_.zpow_neg, zpow_one]
  have hca : (fun j ↦ (((c : ℤ) * a j : ℤ) : ℝ) / N) = (c : ℝ) • fun j ↦ (a j : ℝ) / N := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hca, ← Nat.cast_pow, zpow_natCast, mul_div_assoc, div_eq_mul_inv]

/-- The finite part of the smoothed Siegel unit at the orbit of `τ` is
`c-g_{a/N}(τ) = c-θ(τ, a₁ τ / N + a₂ / N)`. -/
@[simp]
theorem finitePart_smoothedSiegelUnit_ofQuotient_mk (ha : ¬ ∀ j, (N : ℤ) ∣ c * a j)
    (h12 : (12 : ℤ) ∣ Nat.gcd 12 N * ((c : ℤ) ^ 2 - 1)) (τ : ℍ) :
    (smoothedSiegelUnit N c a).finitePart (ofQuotient (Quotient.mk _ τ)) =
      smoothedTheta c τ (a 0 / N * τ + a 1 / N) :=
  MeromorphicFunction.finitePart_of_eq_coe (smoothedSiegelUnit_ofQuotient_mk ha h12 τ)

/-- **The smoothed Siegel units have no zeros on the upper half-plane**: `c-g_{a/N}(τ) ≠ 0` when
`c a ∉ N ℤ²`. -/
theorem smoothedTheta_intCast_div_ne_zero (ha : ¬ ∀ j, (N : ℤ) ∣ c * a j) (τ : ℍ) :
    smoothedTheta c τ (a 0 / N * τ + a 1 / N) ≠ 0 := by
  have ha₀ : ¬ ∀ j, (N : ℤ) ∣ a j := fun h ↦ ha fun j ↦ (h j).mul_left _
  have hca : (c : ℝ) • (fun j ↦ (a j : ℝ) / N) = fun j ↦ ((c * a j : ℤ) : ℝ) / N := by
    ext j
    simp [mul_div_assoc]
  have h := smoothedTheta_eq_siegelFunction c (fun j ↦ (a j : ℝ) / N) τ
  push_cast at h
  rw [h, hca]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ (siegelFunction_ne_zero (Int.fun_cast_div_natCast_ne_fun_cast ha₀) τ.im_pos)))
    (siegelFunction_ne_zero (Int.fun_cast_div_natCast_ne_fun_cast ha) τ.im_pos)

/-- The smoothed Siegel unit is not zero exactly when `c a ∉ N ℤ²` and
`12 ∣ gcd(12, N) (c² - 1)`. -/
theorem smoothedSiegelUnit_ne_zero_iff :
    smoothedSiegelUnit N c a ≠ 0 ↔
      (¬ ∀ j, (N : ℤ) ∣ c * a j) ∧ (12 : ℤ) ∣ Nat.gcd 12 N * ((c : ℤ) ^ 2 - 1) := by
  rw [smoothedSiegelUnit_def, mul_ne_zero_iff, siegelMeromorphicFunction_ne_zero_iff,
    isSiegelUnitData_smoothing_iff, and_iff_right]
  exact (map_ne_zero _).mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- The smoothed Siegel unit is `0` when `c a ∈ N ℤ²`. -/
theorem smoothedSiegelUnit_eq_zero_of_forall_dvd (ha : ∀ j, (N : ℤ) ∣ c * a j) :
    smoothedSiegelUnit N c a = 0 :=
  not_ne_iff.mp fun h ↦ (smoothedSiegelUnit_ne_zero_iff.mp h).1 ha

/-- The smoothed Siegel unit is `0` when `12 ∤ gcd(12, N) (c² - 1)`. -/
theorem smoothedSiegelUnit_eq_zero_of_not_twelve_dvd
    (h12 : ¬ (12 : ℤ) ∣ Nat.gcd 12 N * ((c : ℤ) ^ 2 - 1)) : smoothedSiegelUnit N c a = 0 :=
  not_ne_iff.mp fun h ↦ h12 (smoothedSiegelUnit_ne_zero_iff.mp h).2

/-- For `c` prime to `6`, the smoothed Siegel unit is not zero as soon as `c a ∉ N ℤ²`. -/
theorem smoothedSiegelUnit_ne_zero (hc : c.Coprime 6) (ha : ¬ ∀ j, (N : ℤ) ∣ c * a j) :
    smoothedSiegelUnit N c a ≠ 0 :=
  smoothedSiegelUnit_ne_zero_iff.mpr ⟨ha, twelve_dvd_gcd_mul_sq_sub_one_of_coprime N hc⟩

/-- **The smoothed Siegel unit depends only on its numerator modulo `N`**: if `a ≡ b` modulo `N`,
then `c-g_{a/N} = c-g_{b/N}`, for every `c` and with no root of unity. -/
theorem smoothedSiegelUnit_eq_of_intCast_eq {b : Fin 2 → ℤ}
    (hab : ∀ j, (a j : ZMod N) = b j) : smoothedSiegelUnit N c a = smoothedSiegelUnit N c b := by
  have hiff : (∀ j, (N : ℤ) ∣ c * a j) ↔ ∀ j, (N : ℤ) ∣ c * b j := by
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, hab]
  by_cases ha : ∀ j, (N : ℤ) ∣ c * a j
  · rw [smoothedSiegelUnit_eq_zero_of_forall_dvd ha,
      smoothedSiegelUnit_eq_zero_of_forall_dvd (hiff.mp ha)]
  by_cases h12 : (12 : ℤ) ∣ Nat.gcd 12 N * ((c : ℤ) ^ 2 - 1)
  · refine meromorphicFunction_ext fun τ ↦ ?_
    rw [smoothedSiegelUnit_ofQuotient_mk ha h12,
      smoothedSiegelUnit_ofQuotient_mk (mt hiff.mpr ha) h12]
    choose m hm using fun j ↦ (ZMod.intCast_eq_intCast_iff_dvd_sub (b j) (a j) N).mp (hab j).symm
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hj (j : Fin 2) : (a j / N : ℂ) = b j / N + m j := by
      rw [div_add' _ _ _ hN, ← sub_add_cancel (a j) (b j), hm j]
      push_cast
      ring
    rw [show (a 0 / N * τ + a 1 / N : ℂ) = b 0 / N * τ + b 1 / N + m 0 * τ + m 1 by
      rw [hj 0, hj 1]; ring, smoothedTheta_add_intCast_mul_add_intCast c τ.im_pos]
  · rw [smoothedSiegelUnit_eq_zero_of_not_twelve_dvd h12,
      smoothedSiegelUnit_eq_zero_of_not_twelve_dvd h12]

/-- **The auxiliary identity of the smoothed Siegel units** on `X(N)`. For odd `c` and `d`,
`c-g_{a/N}^{d²} d-g_{c a/N} = d-g_{a/N}^{c²} c-g_{d a/N}`. This relates the smoothed units for
different auxiliary integers, and includes the cases where a unit has the junk value `0`. -/
theorem smoothedSiegelUnit_pow_sq_mul_smoothedSiegelUnit {d : ℕ} (hc : Odd c) (hd : Odd d) :
    smoothedSiegelUnit N c a ^ (d ^ 2) * smoothedSiegelUnit N d (c • a) =
      smoothedSiegelUnit N d a ^ (c ^ 2) * smoothedSiegelUnit N c (d • a) := by
  have hc₀ : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.pos.ne'
  have hd₀ : d ^ 2 ≠ 0 := pow_ne_zero 2 hd.pos.ne'
  by_cases hc12 : (12 : ℤ) ∣ Nat.gcd 12 N * ((c : ℤ) ^ 2 - 1); swap
  · simp only [smoothedSiegelUnit_eq_zero_of_not_twelve_dvd hc12, zero_pow hd₀, zero_mul,
      mul_zero]
  by_cases hd12 : (12 : ℤ) ∣ Nat.gcd 12 N * ((d : ℤ) ^ 2 - 1); swap
  · simp only [smoothedSiegelUnit_eq_zero_of_not_twelve_dvd hd12, zero_pow hc₀, zero_mul,
      mul_zero]
  have hcomm (j : Fin 2) : (d : ℤ) * (c • a) j = c * (d • a) j := by
    simp only [Pi.smul_apply, nsmul_eq_mul, mul_left_comm]
  by_cases h : ∀ j, (N : ℤ) ∣ d * (c • a) j
  · -- Both second factors vanish, since `d (c a) = c (d a)`.
    rw [smoothedSiegelUnit_eq_zero_of_forall_dvd h,
      smoothedSiegelUnit_eq_zero_of_forall_dvd (a := d • a) (by simpa only [← hcomm] using h),
      mul_zero, mul_zero]
  have h' : ¬ ∀ j, (N : ℤ) ∣ c * (d • a) j := by simpa only [← hcomm] using h
  have hca : ¬ ∀ j, (N : ℤ) ∣ c * a j := fun hN ↦
    h fun j ↦ by simpa using (hN j).mul_left (d : ℤ)
  have hda : ¬ ∀ j, (N : ℤ) ∣ d * a j := fun hN ↦
    h' fun j ↦ by simpa using (hN j).mul_left (c : ℤ)
  refine meromorphicFunction_ext fun τ ↦ ?_
  rw [MeromorphicFunction.mul_apply_of_eq_coe
      (MeromorphicFunction.pow_apply_of_eq_coe (smoothedSiegelUnit_ofQuotient_mk hca hc12 τ) _)
      (smoothedSiegelUnit_ofQuotient_mk h hd12 τ),
    MeromorphicFunction.mul_apply_of_eq_coe
      (MeromorphicFunction.pow_apply_of_eq_coe (smoothedSiegelUnit_ofQuotient_mk hda hd12 τ) _)
      (smoothedSiegelUnit_ofQuotient_mk h' hc12 τ)]
  have hmul (k : ℕ) : ((k • a) 0 : ℤ) / N * (τ : ℂ) + ((k • a) 1 : ℤ) / N =
      k * (a 0 / N * τ + a 1 / N) := by
    simp only [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  rw [hmul c, hmul d, smoothedTheta_pow_sq_mul_smoothedTheta hc hd τ.im_pos]

/-- `c (k a) ∈ M k ℤ²` exactly when `c a ∈ M ℤ²`, for `k ≠ 0`: the nondegeneracy condition of
`TauCeti.ModularForm.smoothedSiegelUnit_ne_zero_iff` does not change when the level and the
numerator are both multiplied by `k`. -/
theorem forall_natCast_mul_dvd_mul_nsmul_iff {M k : ℕ} (hk : k ≠ 0) :
    (∀ j, ((M * k : ℕ) : ℤ) ∣ c * (k • a) j) ↔ ∀ j, (M : ℤ) ∣ c * a j := by
  refine forall_congr' fun j ↦ ?_
  rw [Pi.smul_apply, nsmul_eq_mul, mul_left_comm, Nat.cast_mul, mul_comm (M : ℤ)]
  exact mul_dvd_mul_iff_left (by exact_mod_cast hk)

/-- **Smoothed Siegel units under the level maps.** For `M ∣ N` with
`12 ∣ gcd(12, M) (c² - 1)`, the pullback along `X(N) → X(M)` of `c-g_{a/M}` is the unit
`c-g_{(N / M) a/N}` of level `N`; this is the case of
`TauCeti.ModularForm.compactifiedQuotientComap_siegelMeromorphicFunction` for the family
`(a, c a)` with exponents `(c², -1)`. The hypothesis cannot be dropped: for `c = 3`, `M = 2`,
`N = 6` and `a = (1, 0)` the unit of level `2` is `0` but that of level `6` is not. -/
theorem compactifiedQuotientComap_smoothedSiegelUnit {M : ℕ} [NeZero M] (hMN : M ∣ N)
    (h12 : (12 : ℤ) ∣ Nat.gcd 12 M * ((c : ℤ) ^ 2 - 1)) :
    Subgroup.compactifiedQuotientComap
        (Subgroup.map_mono (CongruenceSubgroup.Gamma_le_Gamma_of_dvd hMN))
        (smoothedSiegelUnit M c a) =
      smoothedSiegelUnit N c ((N / M : ℕ) • a) := by
  by_cases ha : ∀ j, (M : ℤ) ∣ c * a j
  · -- Both units are `0`, since `c a ∈ M ℤ²` exactly when `c (k a) ∈ M k ℤ²`.
    obtain ⟨k, rfl⟩ := hMN
    have hk : k ≠ 0 := right_ne_zero_of_mul (NeZero.ne (M * k))
    rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero (NeZero.ne M)),
      smoothedSiegelUnit_eq_zero_of_forall_dvd ha, map_zero,
      smoothedSiegelUnit_eq_zero_of_forall_dvd
        ((forall_natCast_mul_dvd_mul_nsmul_iff hk).mpr ha)]
  rw [smoothedSiegelUnit_def, smoothedSiegelUnit_def, map_mul, AlgHom.commutes,
    compactifiedQuotientComap_siegelMeromorphicFunction hMN
      (isSiegelUnitData_smoothing_iff.mpr ⟨ha, h12⟩)]
  congr 2
  ext i : 1
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, natCast_zsmul, smul_comm (c : ℤ)]

/-- **`SL(2, ℤ)` permutes the smoothed Siegel units.** For `c` prime to `6`, the action of
`γ ∈ SL(2, ℤ)` on the function field of `X(N)` sends `c-g_{a/N}` to `c-g_{a γ/N}`, with the row
vector `a` multiplied on the right by `γ`, and with no root of unity. -/
theorem unop_modularFunctionAction_smoothedSiegelUnit (hc : c.Coprime 6) (γ : SL(2, ℤ)) :
    unop (modularFunctionAction N γ) (smoothedSiegelUnit N c a) =
      smoothedSiegelUnit N c (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) := by
  have hdata : (fun i ↦ ![a, (c : ℤ) • a] i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) =
      ![a ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ), (c : ℤ) • (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ))] := by
    ext i : 1
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_vecMul]
  have hiff := isSiegelUnitData_vecMul_iff (N := N) (s := Finset.univ) (a := ![a, (c : ℤ) • a])
    (m := ![(c : ℤ) ^ 2, -1]) γ
  rw [hdata] at hiff
  by_cases h : IsSiegelUnitData N Finset.univ ![a, (c : ℤ) • a] ![(c : ℤ) ^ 2, -1]
  · obtain ⟨ha, h12⟩ := isSiegelUnitData_smoothing_iff.mp h
    obtain ⟨hγa, -⟩ := isSiegelUnitData_smoothing_iff.mp (hiff.mpr h)
    refine meromorphicFunction_ext fun τ ↦ ?_
    rw [modularFunctionAction_apply_ofQuotient, smoothedSiegelUnit_ofQuotient_mk ha h12,
      smoothedSiegelUnit_ofQuotient_mk hγa h12]
    have hτ := smoothedTheta_smul hc γ (fun j ↦ (a j : ℝ) / N) τ
    rw [vecMul_div_eq_intCast_vecMul_div] at hτ
    push_cast at hτ
    rw [hτ]
  · rw [smoothedSiegelUnit_def, smoothedSiegelUnit_def, siegelMeromorphicFunction_of_not h,
      siegelMeromorphicFunction_of_not (mt hiff.mp h), mul_zero, map_zero]

/-- **The order of a smoothed Siegel unit at a cusp** of `X(N)`. When `c a ∉ N ℤ²` and
`12 ∣ gcd(12, N) (c² - 1)`, the order of `c-g_{a/N}` at the cusp represented by `γ ∞`, in the cusp
parameter `q^{1/N}`, is `N` times the smoothed Bernoulli exponent:
`N (c² B₂({(a γ)₁ / N})/2 - B₂({c (a γ)₁ / N})/2)`. The order is finite because the unit is
nonzero; `untop₀` lets the formula be expressed as a real equality. -/
theorem order_smoothedSiegelUnit_ofCusp (ha : ¬ ∀ j, (N : ℤ) ∣ c * a j)
    (h12 : (12 : ℤ) ∣ Nat.gcd 12 N * ((c : ℤ) ^ 2 - 1)) (γ : SL(2, ℤ)) :
    ((MeromorphicFunction.order
      (ofCusp ((CongruenceSubgroup.Gamma N).cuspOrbitOfSL2Z γ))
      (smoothedSiegelUnit N c a)).untop₀ : ℝ) =
      N * (c ^ 2 * bernoulliFun 2
          (Int.fract (((a ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 : ℝ) / N)) / 2 -
        bernoulliFun 2
          (Int.fract (c * ((a ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 : ℝ) / N)) / 2) := by
  have h := isSiegelUnitData_smoothing_iff.mpr ⟨ha, h12⟩
  rw [smoothedSiegelUnit_def, AddValuation.map_mul, MeromorphicFunction.order_algebraMap
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), zero_add,
    order_siegelMeromorphicFunction_ofCusp h γ, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    vecMul_div_eq_intCast_vecMul_div, smul_vecMul]
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

end TauCeti.ModularForm
