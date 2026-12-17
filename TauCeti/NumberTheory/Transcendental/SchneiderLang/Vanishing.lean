/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.Transcendental.Baker.MDeriv
public import TauCeti.NumberTheory.Transcendental.SchneiderLang.Auxiliary
import TauCeti.Analysis.Complex.ExpPolynomial.Growth
import TauCeti.Analysis.Complex.ExpPolynomial.LinearIndependence
import TauCeti.Analysis.Complex.ExpPolynomial.TaylorCoeff
import TauCeti.NumberTheory.Transcendental.AuxiliaryFunction
import TauCeti.NumberTheory.Transcendental.Baker.TaylorCoeff
import TauCeti.NumberTheory.Transcendental.SchneiderLang.Liouville

/-!
# The Schneider–Lang auxiliary function and its first vanishing

The transcendence criterion of Schneider and Lang on `ℂ^d₀ × (ℂˣ)^d₁` is proved by an auxiliary
function `F(z) = ∑_λ p_λ z ^ {τ_λ} exp ((t_λ x) · z)` with integer coefficients, built from
exponential monomials whose exponents `τ_λ` live on the first `d₀` coordinates and are at most
`T₀`, and whose frequency multipliers `t_λ` are at most `T₁`. This file carries out steps 3 and 4
of Waldschmidt's direct proof: the construction of `F` and its first vanishing.

Fix a constant `c₁ ≥ 1` for Liouville's estimate (4.14). Under Waldschmidt's conditions (4.15)
and (4.17) on the integer parameters `T₀, T₁, S₀, S₁` and the real `E ≥ e`, the small-value
construction (`TauCeti.exists_ne_zero_int_norm_sum_le`) on the polydiscs of radii `c₂ S₁` and
`c₂ S₁ E` gives integers `p_λ`, not all zero, with `|p_λ| ≤ e ^ N`, such that
`|F| ≤ e ^ (-U)` on the polydisc of radius `c₂ S₁`, where `U = c₃ L ^ (1 / n) log E` and
`N = U / (2 c₁)`. The linear independence of exponential monomials makes `F` nonzero. At a grid
point `s y = ∑ⱼ sⱼ yⱼ` with all `sⱼ < S₁`, Cauchy's inequality
(`TauCeti.Baker.norm_mDeriv_le`) bounds `|D^σ F(s y)|` by `S₀ ^ ‖σ‖ e ^ (-U)` when every
`σ_v < S₀`. Liouville's estimate bounds a nonzero value from below, and (4.17) makes the two
incompatible, so `D^σ F(s y) = 0`
(`TauCeti.SchneiderLang.exists_ne_zero_int_mDeriv_eq_zero`). Condition (4.18) bounds the
coefficient budget `N` by `(S₀ S₁ / (2 n)) log E'` for every `E' ≥ E`, the form in which the
extrapolation step uses it.

The construction is stated for any finite family of exponential monomials with distinct
exponent–multiplier pairs, of total degree at most `d₀ T₀`, with multipliers at most `T₁` and at
most `(T₀ + 1) ^ d₀ (T₁ + 1) ^ d₁` members, given a Liouville constant for that family. The two
budgets `T₀` and `T₁` stay independent. For the family of the criterion, indexed by
`(Fin d₀ → Fin (T₀ + 1)) × (Fin d₁ → Fin (T₁ + 1))`, and for `T₁ ≥ 2`, the constant is supplied by
`TauCeti.SchneiderLang.exists_le_log_norm_mDeriv_auxiliaryExponent`, a specialization of
`TauCeti.SchneiderLang.exists_le_log_norm_mDeriv`.

## Main results

* `TauCeti.SchneiderLang.exists_ne_zero_int_mDeriv_eq_zero`: the auxiliary function, its
  smallness and its vanishing on the grid (Waldschmidt, §4.6, steps 3 and 4).
* `TauCeti.SchneiderLang.exists_le_log_norm_mDeriv_auxiliaryExponent`: Liouville's
  estimate (4.14) for the auxiliary family with independent budgets `T₀` and `T₁`.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, §4.6, pp. 136–139.
-/

public section

open Finset Metric
open TauCeti.Baker

namespace TauCeti.SchneiderLang

/-! ### The numerical consequences of the parameter conditions -/

/-- The choice `c₃ = c₄ ^ (1 / n) 6 ^ (-1 - 1 / n)` gives `c₃ ^ n 6 ^ (n + 1) = c₄`. -/
private theorem rpow_inv_mul_rpow_pow_mul_pow {n : ℕ} (hn : n ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    (c ^ (n⁻¹ : ℝ) * 6 ^ (-1 - (n⁻¹ : ℝ))) ^ n * 6 ^ (n + 1) = c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [mul_pow, Real.rpow_inv_natCast_pow hc hn, ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_natCast (6 : ℝ) (n + 1), mul_assoc, ← Real.rpow_add (by norm_num)]
  have : (-1 - (n⁻¹ : ℝ)) * n + ((n + 1 : ℕ) : ℝ) = 0 := by
    push_cast
    field_simp
    ring
  rw [this, Real.rpow_zero, mul_one]

/-- If `c₃ ^ n 6 ^ (n + 1) = c₄`, `c₄ c₁ = 1 / 2` and `L ≥ 6 ^ (2n + 2) n ^ (2n) c₁`, then
`c₃ L ^ (1 / n) ≥ 6`. -/
private theorem six_le_mul_rpow_inv {n : ℕ} (hn : n ≠ 0) {c₁ c₃ c₄ L : ℝ} (hc₃ : 0 ≤ c₃)
    (hc₃n : c₃ ^ n * 6 ^ (n + 1) = c₄) (hc₄c₁ : c₄ * c₁ = 1 / 2)
    (hL : 6 ^ (2 * n + 2) * n ^ (2 * n) * c₁ ≤ L) :
    6 ≤ c₃ * L ^ (n⁻¹ : ℝ) := by
  have hc₄ : 0 ≤ c₄ := hc₃n ▸ by positivity
  have hc₁ : 0 < c₁ := pos_of_mul_pos_right (by rw [hc₄c₁]; norm_num) hc₄
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * n) :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
  have e1 : (c₃ * L ^ (n⁻¹ : ℝ)) ^ n * 6 ^ (n + 1) = c₄ * L := by
    rw [mul_pow, Real.rpow_inv_natCast_pow hL0 hn, ← hc₃n]
    ring
  have e2 : c₄ * (6 ^ (2 * n + 2) * n ^ (2 * n) * c₁) ≤ c₄ * L :=
    mul_le_mul_of_nonneg_left hL hc₄
  have e3 : c₄ * (6 ^ (2 * n + 2) * n ^ (2 * n) * c₁) =
      6 ^ n * 6 ^ (n + 1) * (3 * (n : ℝ) ^ (2 * n)) := by
    rw [show 2 * n + 2 = n + (n + 1) + 1 by ring, pow_add, pow_add]
    linear_combination (6 ^ n * 6 ^ (n + 1) * 6 * (n : ℝ) ^ (2 * n)) * hc₄c₁
  have hpow : (6 : ℝ) ^ n * 6 ^ (n + 1) ≤ (c₃ * L ^ (n⁻¹ : ℝ)) ^ n * 6 ^ (n + 1) := by
    rw [e1]
    calc (6 : ℝ) ^ n * 6 ^ (n + 1) = 6 ^ n * 6 ^ (n + 1) * 1 := (mul_one _).symm
      _ ≤ 6 ^ n * 6 ^ (n + 1) * (3 * (n : ℝ) ^ (2 * n)) := by gcongr; linarith
      _ ≤ c₄ * L := e3 ▸ e2
  exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) hn).1
    (le_of_mul_le_mul_right hpow (by positivity))

/-- The counting condition of the small-value construction: with `U = c₃ L ^ (1 / n) λ`,
`N = c₄ U`, `c₃ ^ n 6 ^ (n + 1) = c₄` and `c₄ ≤ 1`, one has
`(2 (N + U + U)) ^ (n + 1) ≤ L N λ ^ n`. -/
private theorem two_mul_add_add_pow_le {n : ℕ} {c₃ c₄ L lE U N : ℝ}
    (hc₄1 : c₄ ≤ 1) (hc₃n : c₃ ^ n * 6 ^ (n + 1) = c₄) (hL0 : 0 ≤ L) (hU0 : 0 ≤ U)
    (hU : U = c₃ * L ^ (n⁻¹ : ℝ) * lE) (hN : N = c₄ * U) (hc₄0 : 0 ≤ c₄) :
    (2 * (N + U + U)) ^ (n + 1) ≤ L * N * lE ^ n := by
  -- For `n = 0` the choice of `c₃` would give `c₄ = 6 > 1`.
  have hn : n ≠ 0 := by
    rintro rfl
    norm_num at hc₃n
    linarith
  have hUn : U ^ n = c₃ ^ n * L * lE ^ n := by
    rw [hU, mul_pow, mul_pow, Real.rpow_inv_natCast_pow hL0 hn]
  calc (2 * (N + U + U)) ^ (n + 1) = (2 * (2 + c₄)) ^ (n + 1) * (U ^ n * U) := by
        rw [hN, show 2 * (c₄ * U + U + U) = 2 * (2 + c₄) * U by ring, mul_pow, pow_succ U]
    _ ≤ 6 ^ (n + 1) * (U ^ n * U) := by gcongr; linarith
    _ = L * N * lE ^ n := by rw [hUn, hN, ← hc₃n]; ring

/-- The growth exponent of the auxiliary family on the polydisc of radius `R = c₂ X` is at most
`c₆ (T₀ log X + T₁ X)`, where `c₆ = c₂ (d₀ + d₁ + A)`, as soon as `c₂ ≥ 2` and
`log X ≥ 1 + log 2`. -/
private theorem growth_exponent_le {d₀ d₁ T₀ T₁ : ℕ} {c₂ A X : ℝ} (hc₂ : 2 ≤ c₂) (hA : 0 ≤ A)
    (hX0 : 0 < X) (hX : 1 + Real.log 2 ≤ Real.log X) :
    d₀ * T₀ * Real.log (2 * (c₂ * X)) + (d₁ * T₁ + T₁ * A * (c₂ * X)) ≤
      c₂ * (d₀ + d₁ + A) * (T₀ * Real.log X + T₁ * X) := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hlX0 : 0 ≤ Real.log X := by linarith
  have hc₂X : 1 ≤ c₂ * X := by
    have : 2 ≤ X := by
      by_contra! h
      have := Real.log_le_log hX0 h.le
      linarith
    nlinarith
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_mul (by positivity) hX0.ne']
  have ha : Real.log 2 + (Real.log c₂ + Real.log X) ≤ c₂ * Real.log X := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < c₂ by linarith)
    have h2 : (c₂ - 1) * (1 + Real.log 2) ≤ (c₂ - 1) * Real.log X :=
      mul_le_mul_of_nonneg_left hX (by linarith)
    have h3 : Real.log 2 ≤ (c₂ - 1) * Real.log 2 := le_mul_of_one_le_left hlog2 (by linarith)
    linarith
  have k1 : (d₀ * T₀ : ℝ) * (Real.log 2 + (Real.log c₂ + Real.log X)) ≤
      d₀ * T₀ * (c₂ * Real.log X) := mul_le_mul_of_nonneg_left ha (by positivity)
  have k2 : (d₁ * T₁ : ℝ) * 1 ≤ d₁ * T₁ * (c₂ * X) :=
    mul_le_mul_of_nonneg_left hc₂X (by positivity)
  have k3 : 0 ≤ c₂ * d₀ * T₁ * X + c₂ * d₁ * T₀ * Real.log X + c₂ * A * T₀ * Real.log X := by
    have : 0 ≤ c₂ := by linarith
    positivity
  linarith

/-- **The growth budget.** Under `L ≤ (T₀ + 1) ^ d₀ (T₁ + 1) ^ d₁`, the sum over the `L` terms of
the auxiliary family of their bounds on the polydisc of radius `R = c₂ X` is at most `exp U`
whenever `c₆ (T₀ log X + T₁ X) ≤ U`, with `c₆ = c₂ (d₀ + d₁ + A)`. -/
private theorem mul_pow_mul_exp_le_exp {d₀ d₁ T₀ T₁ : ℕ} {L c₂ A X U : ℝ}
    (hL : L ≤ ((T₀ + 1 : ℕ) : ℝ) ^ d₀ * ((T₁ + 1 : ℕ) : ℝ) ^ d₁) (hc₂ : 2 ≤ c₂) (hA : 0 ≤ A)
    (hX0 : 0 < X) (hX : 1 + Real.log 2 ≤ Real.log X)
    (h : c₂ * (d₀ + d₁ + A) * (T₀ * Real.log X + T₁ * X) ≤ U) :
    L * ((c₂ * X) ^ (d₀ * T₀) * Real.exp (T₁ * A * (c₂ * X))) ≤ Real.exp U := by
  have hcardR : L ≤ ((2 : ℝ) ^ T₀) ^ d₀ * Real.exp T₁ ^ d₁ := by
    refine hL.trans ?_
    push_cast
    gcongr
    · exact_mod_cast Nat.lt_two_pow_self
    · linarith [Real.add_one_le_exp (T₁ : ℝ)]
  have e1 : Real.exp (d₀ * T₀ * Real.log (2 * (c₂ * X))) = (2 * (c₂ * X)) ^ (d₀ * T₀) := by
    rw [show (d₀ * T₀ * Real.log (2 * (c₂ * X)) : ℝ) =
      ((d₀ * T₀ : ℕ) : ℝ) * Real.log (2 * (c₂ * X)) by push_cast; ring,
      Real.exp_natCast_mul, Real.exp_log (by positivity)]
  have e2 : Real.exp (d₁ * T₁) = Real.exp T₁ ^ d₁ := Real.exp_natCast_mul _ _
  calc L * ((c₂ * X) ^ (d₀ * T₀) * Real.exp (T₁ * A * (c₂ * X))) ≤
      ((2 : ℝ) ^ T₀) ^ d₀ * Real.exp T₁ ^ d₁ *
        ((c₂ * X) ^ (d₀ * T₀) * Real.exp (T₁ * A * (c₂ * X))) :=
        mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = Real.exp (d₀ * T₀ * Real.log (2 * (c₂ * X)) + (d₁ * T₁ + T₁ * A * (c₂ * X))) := by
        rw [Real.exp_add, Real.exp_add, e1, e2, mul_pow, ← pow_mul, mul_comm T₀ d₀]
        ring
    _ ≤ Real.exp U := Real.exp_le_exp.2 ((growth_exponent_le hc₂ hA hX0 hX).trans h)

/-- **The term bounds.** On the polydisc of radius `R = c₂ S₁ E`, each exponential monomial of
the family is bounded by `R ^ (d₀ T₀) exp (T₁ (∑ ‖x‖) R)`, and under `(4.15)` the sum of these
bounds over the family is at most `exp U`. -/
private theorem norm_le_and_sum_le_exp {n d₀ d₁ : ℕ} {Λ : Type*} [Fintype Λ]
    {τ : Λ → Fin n → ℕ} {t : Λ → Fin d₁ → ℕ} {x : Fin d₁ → Fin n → ℂ} {T₀ T₁ S₁ : ℕ}
    (hτ : ∀ a, ∑ v, τ a v ≤ d₀ * T₀) (ht : ∀ a i, t a i ≤ T₁)
    (hcard : Fintype.card Λ ≤ (T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁) (hS₁ : 2 ≤ S₁) {c₂ E U : ℝ}
    (hc₂ : 2 ≤ c₂) (hE : Real.exp 1 ≤ E)
    (h415 : c₂ * (d₀ + d₁ + ∑ i, ∑ v, ‖x i v‖) * (T₀ * Real.log (S₁ * E) + T₁ * (S₁ * E)) ≤ U)
    {R : NNReal} (hR : (R : ℝ) = c₂ * (S₁ * E)) :
    (∀ a, ∀ z ∈ ball (0 : Fin n → ℂ) R,
      ‖(∏ v, z v ^ τ a v) * Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v)‖ ≤
        (R : ℝ) ^ (d₀ * T₀) * Real.exp (T₁ * (∑ i, ∑ v, ‖x i v‖) * R)) ∧
      ∑ _a : Λ, (R : ℝ) ^ (d₀ * T₀) * Real.exp (T₁ * (∑ i, ∑ v, ‖x i v‖) * R) ≤
        Real.exp U := by
  have hS₁R : (2 : ℝ) ≤ S₁ := by exact_mod_cast hS₁
  have hR1 : 1 ≤ (R : ℝ) := by
    rw [hR]
    have : (4 : ℝ) ≤ c₂ * S₁ := by nlinarith
    nlinarith [(Real.one_le_exp zero_le_one).trans hE]
  have hX : 1 + Real.log 2 ≤ Real.log (S₁ * E) := by
    have h := Real.log_le_log (by positivity)
      (mul_le_mul hS₁R hE (Real.exp_pos 1).le (by linarith))
    rwa [Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp, add_comm] at h
  refine ⟨fun a z hz ↦ norm_prod_pow_mul_cexp_le_pow_mul_exp (hτ a)
    (sum_norm_sum_natCast_mul_le x (ht a)) hR1 (mem_ball_zero_iff.1 hz).le, ?_⟩
  rw [sum_const, card_univ, nsmul_eq_mul, hR]
  have hE0 : 0 < E := (Real.exp_pos 1).trans_le hE
  exact mul_pow_mul_exp_le_exp (by exact_mod_cast hcard) hc₂ (by positivity) (by positivity)
    hX h415

/-- The terms of the upper bound for a derivative of order `k ≤ n S₀` on the grid are absorbed by
the matching terms of the left side of `(4.17)`, with the factor `c₁ (n + 1 + log (n + 1))`. -/
private theorem add_mul_le_mul_mul {n T₀ T₁ S₀ S₁ k : ℕ} {c₁ E : ℝ} (hk : k ≤ n * S₀)
    (hS₀ : 1 ≤ S₀) (hS₁ : 1 ≤ S₁) (hT₁ : 1 ≤ T₁) (hE : Real.exp 1 ≤ E) (hc₁ : 1 ≤ c₁) :
    k * Real.log S₀ + c₁ * (k * Real.log T₁ + T₀ * Real.log (S₁ + k) + T₁ * S₁) ≤
      c₁ * (n + 1 + Real.log (n + 1)) *
        (S₀ * Real.log (S₀ * T₁) + T₀ * Real.log (S₀ * S₁ * E) + T₁ * S₁ * E) := by
  have hS₀R : (1 : ℝ) ≤ S₀ := by exact_mod_cast hS₀
  have hS₁R : (1 : ℝ) ≤ S₁ := by exact_mod_cast hS₁
  have hkR : (k : ℝ) ≤ n * S₀ := by exact_mod_cast hk
  have hE0 : 0 < E := (Real.exp_pos 1).trans_le hE
  have hE1 : 1 ≤ E := (Real.one_le_exp zero_le_one).trans hE
  have hlE : 1 ≤ Real.log E := (Real.le_log_iff_exp_le hE0).2 hE
  have hlS₀ : 0 ≤ Real.log S₀ := Real.log_nonneg hS₀R
  have hlT₁ : 0 ≤ Real.log T₁ := Real.log_nonneg (by exact_mod_cast hT₁)
  have hln : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
  have hlS₀S₁ : 0 ≤ Real.log (S₀ * S₁) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hS₀R hS₁R)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hE0.ne']
  -- `log (S₁ + k) ≤ log (n + 1) + log (S₀ S₁)`, since `S₁ + k ≤ (n + 1) S₀ S₁`.
  have hlog3 : Real.log (S₁ + k) ≤ Real.log (n + 1) + Real.log (S₀ * S₁) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have t1 : (k : ℝ) * Real.log S₀ + c₁ * (k * Real.log T₁) ≤
      c₁ * (n + 1 + Real.log (n + 1)) * (S₀ * (Real.log S₀ + Real.log T₁)) := by
    have e1 : (k : ℝ) * Real.log S₀ ≤ c₁ * (n * S₀ * Real.log S₀) :=
      (mul_le_mul_of_nonneg_right hkR hlS₀).trans (le_mul_of_one_le_left (by positivity) hc₁)
    have e2 : c₁ * (k * Real.log T₁) ≤ c₁ * (n * S₀ * Real.log T₁) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkR hlT₁) (by linarith)
    have e3 : (n : ℝ) * (S₀ * (Real.log S₀ + Real.log T₁)) ≤
        (n + 1 + Real.log (n + 1)) * (S₀ * (Real.log S₀ + Real.log T₁)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  have t2 : T₀ * Real.log (S₁ + k) ≤
      (n + 1 + Real.log (n + 1)) * (T₀ * (Real.log (S₀ * S₁) + Real.log E)) := by
    have : Real.log (S₁ + k) ≤ (n + 1 + Real.log (n + 1)) * (Real.log (S₀ * S₁) + Real.log E) := by
      nlinarith
    nlinarith [T₀.cast_nonneg (α := ℝ)]
  have t3 : (T₁ : ℝ) * S₁ ≤ (n + 1 + Real.log (n + 1)) * (T₁ * S₁ * E) :=
    (le_mul_of_one_le_right (by positivity) hE1).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  nlinarith

/-- The final comparison of the first vanishing: an upper bound `log |D^σ F(s y)| ≤ k log S₀ - U`
and Liouville's lower bound are incompatible with `(4.17)`, for `k = ‖σ‖ ≤ n S₀`. -/
private theorem false_of_le_sub {n T₀ T₁ S₀ S₁ k : ℕ} {c₁ c₃ c₇ ℓ E U N : ℝ} (hk : k ≤ n * S₀)
    (hS₀ : 1 ≤ S₀) (hS₁ : 1 ≤ S₁) (hT₁ : 1 ≤ T₁) (hE : Real.exp 1 ≤ E) (hc₁ : 1 ≤ c₁)
    (hc₃ : 0 < c₃) (hc₇ : 2 * c₁ / c₃ * (n + 1 + Real.log (n + 1)) ≤ c₇)
    (h417 : c₇ * (S₀ * Real.log (S₀ * T₁) + T₀ * Real.log (S₀ * S₁ * E) + T₁ * S₁ * E) <
      ℓ * Real.log E)
    (hU : U = c₃ * ℓ * Real.log E) (hN : c₁ * N = U / 2)
    (h : -c₁ * (N + k * Real.log T₁ + T₀ * Real.log (S₁ + k) + T₁ * S₁) ≤
      k * Real.log S₀ - U) : False := by
  have hE0 : 0 < E := (Real.exp_pos 1).trans_le hE
  have hQ0 : 0 ≤ S₀ * Real.log (S₀ * T₁) + T₀ * Real.log (S₀ * S₁ * E) + T₁ * S₁ * E := by
    have : (1 : ℝ) ≤ S₀ * S₁ * E := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hS₀) (by exact_mod_cast hS₁))
      ((Real.one_le_exp zero_le_one).trans hE)
    have : (1 : ℝ) ≤ S₀ * T₁ :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hS₀) (by exact_mod_cast hT₁)
    have := Real.log_nonneg this
    have := Real.log_nonneg ‹(1 : ℝ) ≤ S₀ * S₁ * E›
    positivity
  -- `U / 2 ≤ c₁ K Q` by the absorption, while `(4.17)` gives `2 c₁ K Q < c₃ ℓ log E = U`.
  have habs := add_mul_le_mul_mul (E := E) hk hS₀ hS₁ hT₁ hE hc₁ (T₀ := T₀)
  have hQ1 := (mul_le_mul_of_nonneg_right hc₇ hQ0).trans_lt h417
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hc₃] at hQ1
  rw [hU] at hN
  nlinarith

/-! ### The three steps -/

/-- **The construction.** With `U = c₃ L ^ (1 / n) log E`, `N = c₄ U` and the growth condition
`c₆ (T₀ log (S₁ E) + T₁ S₁ E) ≤ U`, the small-value construction on the polydiscs of radii
`c₂ S₁` and `c₂ S₁ E` gives integers `p_λ`, not all zero, with `|p_λ| ≤ e ^ N` and
`|F_p| ≤ e ^ (-U)` on the closed polydisc of radius `c₂ S₁`. -/
private theorem exists_ne_zero_int_norm_le_exp_neg {n d₀ d₁ : ℕ} {Λ : Type*}
    [Fintype Λ] {τ : Λ → Fin n → ℕ} {t : Λ → Fin d₁ → ℕ} {x : Fin d₁ → Fin n → ℂ}
    {T₀ T₁ S₁ : ℕ} (hτ : ∀ a, ∑ v, τ a v ≤ d₀ * T₀) (ht : ∀ a i, t a i ≤ T₁)
    (hcard : Fintype.card Λ ≤ (T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁) (hS₁ : 2 ≤ S₁)
    {c₂ c₃ c₄ E U N : ℝ} (hc₂ : 2 ≤ c₂) (hc₄1 : c₄ ≤ 1)
    (hc₃n : c₃ ^ n * 6 ^ (n + 1) = c₄) (h6 : 6 ≤ c₃ * (Fintype.card Λ : ℝ) ^ (n⁻¹ : ℝ))
    (hE : Real.exp 1 ≤ E)
    (h415 : c₂ * (d₀ + d₁ + ∑ i, ∑ v, ‖x i v‖) * (T₀ * Real.log (S₁ * E) + T₁ * (S₁ * E)) ≤ U)
    (hU : U = c₃ * (Fintype.card Λ : ℝ) ^ (n⁻¹ : ℝ) * Real.log E) (hN : N = c₄ * U) :
    ∃ p : Λ → ℤ, p ≠ 0 ∧ (∀ a, |(p a : ℝ)| ≤ Real.exp N) ∧
      ∀ z : Fin n → ℂ, ‖z‖ ≤ c₂ * S₁ → ‖∑ a, (p a : ℂ) * ((∏ v, z v ^ τ a v) *
        Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))‖ ≤ Real.exp (-U) := by
  -- For `n = 0` the choice of `c₃` would give `c₄ = 6 > 1`.
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
    subst h
    norm_num at hc₃n
    linarith
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hL0 : (0 : ℝ) ≤ Fintype.card Λ := Nat.cast_nonneg _
  have hc₃0 : 0 < c₃ :=
    pos_of_mul_pos_left ((by norm_num : (0 : ℝ) < 6).trans_le h6) (Real.rpow_nonneg hL0 _)
  have hc₄0 : 0 ≤ c₄ := hc₃n ▸ by positivity
  have hE0 : 0 < E := (Real.exp_pos 1).trans_le hE
  have hlE : 1 ≤ Real.log E := (Real.le_log_iff_exp_le hE0).2 hE
  have hU6 : 6 * Real.log E ≤ U := by
    rw [hU]
    exact mul_le_mul_of_nonneg_right h6 (by linarith)
  have hN0 : 0 ≤ N := by rw [hN]; exact mul_nonneg hc₄0 (by linarith)
  -- The radii `r = c₂ S₁` and `R = c₂ S₁ E`.
  obtain ⟨R, hR⟩ : ∃ R : NNReal, (R : ℝ) = c₂ * (S₁ * E) :=
    ⟨⟨c₂ * (S₁ * E), by positivity⟩, rfl⟩
  have hRr : (R : ℝ) / (c₂ * S₁) = E := by rw [hR]; field_simp
  -- The terms of the family and their growth on the polydisc of radius `R`.
  have hφ (a : Λ) : ∃ q : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ,
      HasFPowerSeriesOnBall (fun z : Fin n → ℂ ↦ (∏ v, z v ^ τ a v) *
        Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v)) q 0 R := by
    simpa only [sum_singleton, one_mul] using
      exists_hasFPowerSeriesOnBall_sum_mul_prod_pow_mul_cexp {a} (fun _ ↦ 1) τ
        (fun a v ↦ ∑ i, (t a i : ℂ) * x i v) 0 (r := R) (by rw [← NNReal.coe_pos, hR]; positivity)
  choose P hP using hφ
  obtain ⟨hM, hMU⟩ := norm_le_and_sum_le_exp hτ ht hcard hS₁ hc₂ hE h415 hR
  -- The small-value construction with `r = c₂ S₁`, `R / r = E` and `V = U`.
  obtain ⟨p, hp0, hpN, hsmall⟩ := exists_ne_zero_int_norm_sum_le hP hM hMU (N := N) (V := U)
    (r := c₂ * S₁) (by linarith) (hRr ▸ hE)
    (by
      rw [hRr]
      calc E = Real.exp (Real.log E) := (Real.exp_log hE0).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith))
    (by
      rw [Fintype.card_fin, hRr]
      exact two_mul_add_add_pow_le hc₄1 hc₃n hL0 (by linarith) hU hN hc₄0)
  exact ⟨p, hp0, hpN, fun z hz ↦ hsmall z (mem_closedBall_zero_iff.2 hz)⟩

/-- **Vanishing on the grid.** Let `f` be entire with `|f| ≤ e ^ (-U)` on the closed polydisc of
radius `c₂ S₁ ≥ (∑ⱼ ‖yⱼ‖ + 2) S₁`, and let `σ, s ∈ ℕⁿ` with every `σ_v < S₀` and every `sⱼ < S₁`.
If Liouville's lower bound holds for a nonzero `D^σ f(s y)`, then (4.17) forces
`D^σ f(s y) = 0`. -/
private theorem mDeriv_eq_zero_of_norm_le_exp_neg {n : ℕ} (hn : 0 < n)
    {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) {y : Fin n → Fin n → ℂ} {T₀ T₁ S₀ S₁ : ℕ}
    {c₁ c₂ c₃ c₇ ℓ E U N : ℝ} (hT₁ : 1 ≤ T₁) (hc₁ : 1 ≤ c₁) (hc₂ : ∑ j, ‖y j‖ + 2 ≤ c₂)
    (hc₃ : 0 < c₃) (hc₇ : 2 * c₁ / c₃ * (n + 1 + Real.log (n + 1)) ≤ c₇) (hE : Real.exp 1 ≤ E)
    (h417 : c₇ * (S₀ * Real.log (S₀ * T₁) + T₀ * Real.log (S₀ * S₁ * E) + T₁ * S₁ * E) <
      ℓ * Real.log E)
    (hU : U = c₃ * ℓ * Real.log E) (hN : c₁ * N = U / 2)
    (hsmall : ∀ z : Fin n → ℂ, ‖z‖ ≤ c₂ * S₁ → ‖f z‖ ≤ Real.exp (-U))
    {σ s : Fin n → ℕ} (hσ : ∀ v, σ v < S₀) (hs : ∀ j, s j < S₁)
    (hlow : mDeriv σ f (∑ j, (s j : ℂ) • y j) ≠ 0 →
      -c₁ * (N + (∑ v, σ v) * Real.log T₁ + T₀ * Real.log (S₁ + ∑ v, σ v) + T₁ * S₁) ≤
        Real.log ‖mDeriv σ f (∑ j, (s j : ℂ) • y j)‖) :
    mDeriv σ f (∑ j, (s j : ℂ) • y j) = 0 := by
  by_contra hne
  have hS₀ : 1 ≤ S₀ := (Nat.zero_le _).trans_lt (hσ ⟨0, hn⟩)
  have hS₁ : 1 ≤ S₁ := (Nat.zero_le _).trans_lt (hs ⟨0, hn⟩)
  -- The polydisc of radius `1` about `s y` lies in the polydisc of radius `c₂ S₁`.
  have hζ : ‖∑ j, (s j : ℂ) • y j‖ + 1 ≤ c₂ * S₁ := by
    have : ‖∑ j, (s j : ℂ) • y j‖ ≤ S₁ * ∑ j, ‖y j‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ ↦ ?_
      rw [norm_smul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hs j).le) (norm_nonneg _)
    have hS₁R : (1 : ℝ) ≤ S₁ := by exact_mod_cast hS₁
    nlinarith [mul_le_mul_of_nonneg_right hc₂ (by linarith : (0 : ℝ) ≤ S₁)]
  -- Cauchy's inequality with `σ! ≤ S₀ ^ ‖σ‖`.
  have hup := norm_mDeriv_le hf one_pos (M := Real.exp (-U)) (fun z hz ↦ hsmall z
    ((norm_le_norm_add_norm_sub' z (∑ j, (s j : ℂ) • y j)).trans
      (by rw [mem_ball, dist_eq_norm] at hz; linarith))) σ
  rw [inv_one, one_pow, mul_one] at hup
  have hfac : (∏ i, ((σ i).factorial : ℝ)) ≤ (S₀ : ℝ) ^ (∑ i, σ i) := by
    have : ∏ i, (σ i).factorial ≤ ∏ i, S₀ ^ σ i :=
      prod_le_prod fun i _ ↦ (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (hσ i).le _)
    rw [prod_pow_eq_pow_sum] at this
    exact_mod_cast this
  have hS₀0 : (S₀ : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hS₀)
  have hlog : Real.log ‖mDeriv σ f (∑ j, (s j : ℂ) • y j)‖ ≤
      ((∑ v, σ v : ℕ) : ℝ) * Real.log S₀ - U := by
    calc Real.log ‖mDeriv σ f (∑ j, (s j : ℂ) • y j)‖ ≤
        Real.log ((S₀ : ℝ) ^ (∑ i, σ i) * Real.exp (-U)) :=
          Real.log_le_log (norm_pos_iff.2 hne)
            (hup.trans (mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le))
      _ = _ := by
          rw [Real.log_mul (pow_ne_zero _ hS₀0) (Real.exp_pos _).ne', Real.log_pow,
            Real.log_exp]
          ring
  -- Liouville's lower bound contradicts `(4.17)`.
  have hk : ∑ v, σ v ≤ n * S₀ := by
    simpa using Finset.sum_le_card_nsmul univ σ S₀ fun v _ ↦ (hσ v).le
  exact false_of_le_sub hk hS₀ hS₁ hT₁ hE hc₁ hc₃ hc₇ h417 hU hN ((hlow hne).trans hlog)

/-- The dimension is positive: in `ℂ⁰` there are no `ℚ`-linearly independent vectors, so a family
of exponential monomials with distinct exponent–multiplier pairs has at most one member, while
`L ≥ 6 ^ (2n + 2) n ^ (2n) c₁ ≥ 36` when `n = 0`. -/
private theorem pos_of_linearIndependent {n d₁ : ℕ} {Λ : Type*} [Fintype Λ]
    {τ : Λ → Fin n → ℕ} {t : Λ → Fin d₁ → ℕ} (hτt : Function.Injective fun a ↦ (τ a, t a))
    {x : Fin d₁ → Fin n → ℂ} (hx : LinearIndependent ℚ x) {c₁ : ℝ} (hc₁ : 1 ≤ c₁)
    (hL : 6 ^ (2 * n + 2) * n ^ (2 * n) * c₁ ≤ Fintype.card Λ) : 0 < n := by
  refine Nat.pos_of_ne_zero fun hn ↦ ?_
  subst hn
  have : IsEmpty (Fin d₁) := ⟨fun i ↦ hx.ne_zero i (Subsingleton.elim _ _)⟩
  have : Subsingleton Λ := ⟨fun a b ↦ hτt (Subsingleton.elim _ _)⟩
  have h1 : (Fintype.card Λ : ℝ) ≤ 1 := by
    exact_mod_cast Fintype.card_le_one_iff_subsingleton.2 this
  norm_num at hL
  linarith

/-! ### The auxiliary function and its first vanishing -/

/-- **The auxiliary function of the Schneider–Lang criterion and its first vanishing**
(Waldschmidt, §4.6, steps 3 and 4). Let `F_p(z) = ∑_λ p_λ z ^ {τ_λ} exp ((t_λ x) · z)` for
`p : Λ → ℤ`, where `t_λ x = ∑ᵢ t_{λ,i} xᵢ`, the `xᵢ ∈ ℂⁿ` are `ℚ`-linearly independent, the pairs
`(τ_λ, t_λ)` are pairwise distinct, every `τ_λ` has total degree at most `d₀ T₀`, every `t_{λ,i}`
is at most `T₁ ≥ 1`, and `L = card Λ ≤ (T₀ + 1) ^ d₀ (T₁ + 1) ^ d₁`. Fix `c₁ ≥ 1` for which
Liouville's estimate (4.14) holds for this family at coefficient budget `N` and grid points
`s y = ∑ⱼ sⱼ yⱼ` with all `sⱼ < S₁` (for the family of the criterion and `T₁ ≥ 2` this is
`TauCeti.SchneiderLang.exists_le_log_norm_mDeriv_auxiliaryExponent`). Put `c₄ = 1 / (2 c₁)`,
`c₃ = c₄ ^ (1 / n) 6 ^ (-1 - 1 / n)`, take `c₂ ≥ ∑ⱼ ‖yⱼ‖ + 2` (sup norms),
`c₇ ≥ (2 c₁ / c₃) (n + 1 + log (n + 1))` and `c₈ ≥ 2 n c₃`, and let `S₁ ≥ 2`, `E ≥ e` and
`L ≥ 6 ^ (2n + 2) n ^ (2n) c₁` satisfy Waldschmidt's conditions

* (4.15) `T₀ log (S₁ E) + T₁ S₁ E ≤ c₅ L ^ (1 / n) log E`, with `c₅ = c₃ / c₆` and
  `c₆ = c₂ (d₀ + d₁ + ∑ᵢ ∑_v ‖x_{i,v}‖)`,
* (4.17) `c₇ (S₀ log (S₀ T₁) + T₀ log (S₀ S₁ E) + T₁ S₁ E) < L ^ (1 / n) log E`,
* (4.18) `c₈ L ^ (1 / n) ≤ S₀ S₁`.

With `U = c₃ L ^ (1 / n) log E` and `N = c₄ U` there are integers `p_λ`, not all zero, with
`|p_λ| ≤ e ^ N`, such that `F_p` is not identically zero, `|F_p| ≤ e ^ (-U)` on the closed
polydisc of radius `c₂ S₁`, and `D^σ F_p(s y) = 0` for all `σ, s ∈ ℕⁿ` with every `σ_v < S₀` and
every `sⱼ < S₁`. Moreover `N ≤ (S₀ S₁ / (2 n)) log E'` for every `E' ≥ E`. -/
theorem exists_ne_zero_int_mDeriv_eq_zero {n d₀ d₁ : ℕ} {Λ : Type*} [Fintype Λ]
    {τ : Λ → Fin n → ℕ} {t : Λ → Fin d₁ → ℕ} (hτt : Function.Injective fun a ↦ (τ a, t a))
    {x : Fin d₁ → Fin n → ℂ} (hx : LinearIndependent ℚ x) (y : Fin n → Fin n → ℂ)
    {T₀ T₁ S₀ S₁ : ℕ} (hτ : ∀ a, ∑ v, τ a v ≤ d₀ * T₀) (ht : ∀ a i, t a i ≤ T₁)
    (hcard : Fintype.card Λ ≤ (T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁) (hT₁ : 1 ≤ T₁) (hS₁ : 2 ≤ S₁)
    {c₁ c₂ c₃ c₄ c₇ c₈ E U N : ℝ} (hc₁ : 1 ≤ c₁) (hc₂ : ∑ j, ‖y j‖ + 2 ≤ c₂)
    (hc₄ : c₄ = 1 / (2 * c₁)) (hc₃ : c₃ = c₄ ^ (n⁻¹ : ℝ) * 6 ^ (-1 - (n⁻¹ : ℝ)))
    (hc₇ : 2 * c₁ / c₃ * (n + 1 + Real.log (n + 1)) ≤ c₇) (hc₈ : 2 * n * c₃ ≤ c₈)
    (hE : Real.exp 1 ≤ E) (hL : 6 ^ (2 * n + 2) * n ^ (2 * n) * c₁ ≤ Fintype.card Λ)
    (h415 : T₀ * Real.log (S₁ * E) + T₁ * S₁ * E ≤
      c₃ / (c₂ * (d₀ + d₁ + ∑ i, ∑ v, ‖x i v‖)) * (Fintype.card Λ : ℝ) ^ (n⁻¹ : ℝ) *
        Real.log E)
    (h417 : c₇ * (S₀ * Real.log (S₀ * T₁) + T₀ * Real.log (S₀ * S₁ * E) + T₁ * S₁ * E) <
      (Fintype.card Λ : ℝ) ^ (n⁻¹ : ℝ) * Real.log E)
    (h418 : c₈ * (Fintype.card Λ : ℝ) ^ (n⁻¹ : ℝ) ≤ S₀ * S₁)
    (hU : U = c₃ * (Fintype.card Λ : ℝ) ^ (n⁻¹ : ℝ) * Real.log E) (hN : N = c₄ * U)
    (hLiouville : ∀ (p : Λ → ℤ) (σ s : Fin n → ℕ), (∀ a, |(p a : ℝ)| ≤ Real.exp N) →
      (∀ j, s j < S₁) →
      mDeriv σ (fun z ↦ ∑ a, (p a : ℂ) * ((∏ v, z v ^ τ a v) *
        Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))) (∑ j, (s j : ℂ) • y j) ≠ 0 →
      -c₁ * (N + (∑ v, σ v) * Real.log T₁ + T₀ * Real.log (S₁ + ∑ v, σ v) + T₁ * S₁) ≤
        Real.log ‖mDeriv σ (fun z ↦ ∑ a, (p a : ℂ) * ((∏ v, z v ^ τ a v) *
          Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))) (∑ j, (s j : ℂ) • y j)‖) :
    ∃ p : Λ → ℤ, p ≠ 0 ∧ (∀ a, |(p a : ℝ)| ≤ Real.exp N) ∧
      (fun z : Fin n → ℂ ↦ ∑ a, (p a : ℂ) * ((∏ v, z v ^ τ a v) *
        Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))) ≠ 0 ∧
      (∀ z : Fin n → ℂ, ‖z‖ ≤ c₂ * S₁ → ‖∑ a, (p a : ℂ) * ((∏ v, z v ^ τ a v) *
        Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))‖ ≤ Real.exp (-U)) ∧
      (∀ σ s : Fin n → ℕ, (∀ v, σ v < S₀) → (∀ j, s j < S₁) →
        mDeriv σ (fun z ↦ ∑ a, (p a : ℂ) * ((∏ v, z v ^ τ a v) *
          Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))) (∑ j, (s j : ℂ) • y j) = 0) ∧
      ∀ E' : ℝ, E ≤ E' → N ≤ S₀ * S₁ / (2 * n) * Real.log E' := by
  have hn : 0 < n := pos_of_linearIndependent hτt hx hc₁ hL
  have hn0 : n ≠ 0 := hn.ne'
  -- The constants: `c₄ c₁ = 1 / 2`, `c₃ ^ n 6 ^ (n + 1) = c₄` and `c₃ L ^ (1 / n) ≥ 6`.
  have hc₄0 : 0 < c₄ := by rw [hc₄]; positivity
  have hc₄c₁ : c₄ * c₁ = 1 / 2 := by rw [hc₄]; field_simp
  have hc₄1 : c₄ ≤ 1 / 2 := by
    rw [hc₄, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have hc₃0 : 0 < c₃ := by rw [hc₃]; positivity
  have hc₃n : c₃ ^ n * 6 ^ (n + 1) = c₄ := hc₃ ▸ rpow_inv_mul_rpow_pow_mul_pow hn0 hc₄0.le
  have hL0 : (0 : ℝ) ≤ Fintype.card Λ := Nat.cast_nonneg _
  have h6 := six_le_mul_rpow_inv hn0 hc₃0.le hc₃n hc₄c₁ hL
  have hE0 : 0 < E := (Real.exp_pos 1).trans_le hE
  have hlE : 1 ≤ Real.log E := (Real.le_log_iff_exp_le hE0).2 hE
  have hc₂2 : 2 ≤ c₂ := by linarith [show 0 ≤ ∑ j, ‖y j‖ by positivity]
  -- `(4.15)` in the form `c₆ (T₀ log (S₁ E) + T₁ S₁ E) ≤ U`.
  have h415' : c₂ * (d₀ + d₁ + ∑ i, ∑ v, ‖x i v‖) * (T₀ * Real.log (S₁ * E) + T₁ * (S₁ * E)) ≤
      U := by
    have hc₆ : 0 ≤ c₂ * (d₀ + d₁ + ∑ i, ∑ v, ‖x i v‖) := by positivity
    rcases hc₆.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, hU]
      exact mul_nonneg (by linarith) (by linarith)
    · rw [hU, ← le_div_iff₀' h0]
      calc (T₀ : ℝ) * Real.log (S₁ * E) + T₁ * (S₁ * E) =
          T₀ * Real.log (S₁ * E) + T₁ * S₁ * E := by ring
        _ ≤ _ := h415
        _ = _ := by ring
  have hNc : c₁ * N = U / 2 := by
    rw [hN, ← mul_assoc, mul_comm c₁ c₄, hc₄c₁]
    ring
  obtain ⟨p, hp0, hpN, hsmall⟩ := exists_ne_zero_int_norm_le_exp_neg hτ ht hcard hS₁ hc₂2
    (by linarith) hc₃n h6 hE h415' hU hN
  refine ⟨p, hp0, hpN, sum_mul_prod_pow_mul_cexp_ne_zero hτt hx
    (p := fun a ↦ (p a : ℂ)) fun h ↦ hp0 (funext fun a ↦ by simpa using congrFun h a), hsmall,
    fun σ s hσ hs ↦ mDeriv_eq_zero_of_norm_le_exp_neg hn (by fun_prop) hT₁ hc₁ hc₂ hc₃0 hc₇ hE
      h417 hU hNc hsmall hσ hs (hLiouville p σ s hpN hs), fun E' hE' ↦ ?_⟩
  -- The coefficient budget against every `E' ≥ E`, from `(4.18)`.
  have hℓ : c₃ * (Fintype.card Λ : ℝ) ^ (n⁻¹ : ℝ) ≤ S₀ * S₁ / (2 * n) := by
    rw [le_div_iff₀ (by positivity)]
    calc c₃ * (Fintype.card Λ : ℝ) ^ (n⁻¹ : ℝ) * (2 * n) =
        2 * n * c₃ * (Fintype.card Λ : ℝ) ^ (n⁻¹ : ℝ) := by ring
      _ ≤ c₈ * (Fintype.card Λ : ℝ) ^ (n⁻¹ : ℝ) :=
        mul_le_mul_of_nonneg_right hc₈ (Real.rpow_nonneg hL0 _)
      _ ≤ S₀ * S₁ := h418
  calc N = c₄ * (c₃ * (Fintype.card Λ : ℝ) ^ (n⁻¹ : ℝ) * Real.log E) := by rw [hN, hU]
    _ ≤ 1 * (c₃ * (Fintype.card Λ : ℝ) ^ (n⁻¹ : ℝ) * Real.log E) := by
        gcongr
        linarith
    _ ≤ S₀ * S₁ / (2 * n) * Real.log E' := by
        rw [one_mul]
        exact mul_le_mul hℓ (Real.log_le_log hE0 hE') (by linarith) (by positivity)

/-! ### Liouville's estimate for the family with two budgets -/

/-- **Waldschmidt's Liouville estimate (4.14) for the auxiliary family with two budgets.** The
family consists of the exponential monomials `z ^ τ exp ((t x) · z)` whose exponents `τ`, at most
`T₀`, live on the first `d₀` coordinates, and whose frequency multipliers `t` are at most `T₁`.
Suppose that the coordinates of the `xᵢ`, the numbers `exp (xᵢ · yⱼ)` and the first `d₀`
coordinates of the `yⱼ` are the images of elements of a number field under `φ`. Then one
constant `c₁ ≥ 1` works for all `T₀`, all `T₁ ≥ 2`, all `S₁`, all integer coefficient vectors
bounded by `exp N`, all derivative orders `σ` and all grid points `s` with `sⱼ < S₁`: a nonzero
`D^σ F(s y)` satisfies `log |D^σ F(s y)| ≥ -c₁ (N + ‖σ‖ log T₁ + T₀ log (S₁ + ‖σ‖) + T₁ S₁)`. -/
theorem exists_le_log_norm_mDeriv_auxiliaryExponent {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) {n d₀ d₁ : ℕ} (h : d₀ ≤ n) {x : Fin d₁ → Fin n → ℂ}
    {xK : Fin d₁ → Fin n → K} (hx : ∀ i v, φ (xK i v) = x i v) {y : Fin n → Fin n → ℂ}
    {yK : Fin n → Fin n → K}
    (hy : ∀ j (k : Fin d₀), φ (yK j (Fin.castLE h k)) = y j (Fin.castLE h k))
    {αK : Fin d₁ → Fin n → K} (hα : ∀ i j, φ (αK i j) = Complex.exp (∑ v, x i v * y j v)) :
    ∃ c₁ : ℝ, 1 ≤ c₁ ∧ ∀ (T₀ T₁ S₁ : ℕ) (p : (Fin d₀ → Fin (T₀ + 1)) × (Fin d₁ → Fin (T₁ + 1)) → ℤ)
      (N : ℝ) (σ s : Fin n → ℕ), 2 ≤ T₁ → (∀ a, |(p a : ℝ)| ≤ Real.exp N) → (∀ j, s j < S₁) →
      mDeriv σ (fun z ↦ ∑ a, (p a : ℂ) * ((∏ v, z v ^ auxiliaryExponent h a.1 v) *
        Complex.exp (∑ v, (∑ i, ((a.2 i : ℕ) : ℂ) * x i v) * z v))) (∑ j, (s j : ℂ) • y j) ≠ 0 →
      -c₁ * (N + (∑ v, σ v) * Real.log T₁ + T₀ * Real.log (S₁ + ∑ v, σ v) + T₁ * S₁) ≤
        Real.log ‖mDeriv σ (fun z ↦ ∑ a, (p a : ℂ) * ((∏ v, z v ^ auxiliaryExponent h a.1 v) *
          Complex.exp (∑ v, (∑ i, ((a.2 i : ℕ) : ℂ) * x i v) * z v))) (∑ j, (s j : ℂ) • y j)‖ := by
  obtain ⟨c₁, hc₁, hc⟩ := exists_le_log_norm_mDeriv φ hx yK hα
  refine ⟨c₁, hc₁, fun T₀ T₁ S₁ p N σ s hT₁ hp hs h0 ↦ ?_⟩
  have hyK (a : (Fin d₀ → Fin (T₀ + 1)) × (Fin d₁ → Fin (T₁ + 1))) (v : Fin n)
      (hv : auxiliaryExponent h a.1 v ≠ 0) (j : Fin n) : φ (yK j v) = y j v := by
    -- The exponents vanish outside the first `d₀` coordinates.
    have hv' : (v : ℕ) < d₀ := by
      by_contra! hle
      exact hv (auxiliaryExponent_eq_zero_of_le h a.1 hle)
    have hcast : Fin.castLE h ⟨v, hv'⟩ = v := Fin.ext rfl
    rw [← hcast]
    exact hy j _
  have hτ (a : (Fin d₀ → Fin (T₀ + 1)) × (Fin d₁ → Fin (T₁ + 1))) (v : Fin n) :
      auxiliaryExponent h a.1 v ≤ T₀ := by
    rw [auxiliaryExponent_apply]
    split_ifs
    · exact Nat.lt_succ_iff.1 (a.1 _).isLt
    · exact Nat.zero_le _
  have hcard : Fintype.card ((Fin d₀ → Fin (T₀ + 1)) × (Fin d₁ → Fin (T₁ + 1))) ≤
      (T₀ + 1) ^ n * (T₁ + 1) ^ d₁ := by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right T₀.succ_pos h)
  have key := hc _ (fun a ↦ auxiliaryExponent h a.1) (fun a i ↦ a.2 i) p T₀ T₁ S₁ N σ s hyK hτ
    (fun a i ↦ Nat.lt_succ_iff.1 (a.2 i).isLt) hcard hT₁ hp hs
  exact key h0

end TauCeti.SchneiderLang
