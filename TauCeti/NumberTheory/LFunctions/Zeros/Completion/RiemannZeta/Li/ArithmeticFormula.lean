/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannXi
public import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Coefficients
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.SpecialValues
import TauCeti.NumberTheory.LSeries.RiemannZeta.Growth
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne

/-!
# The arithmetic evaluation of Li's derivative formula

Li's derivative formula expresses the Li coefficient `λₙ`, `n ≥ 1`, as
`(1/(n - 1)!) dⁿ/dsⁿ [s^(n-1) log ξ(s)]` at `s = 1`, with Riemann's `ξ`
(`TauCeti.LFunctions.riemannXi`). This file evaluates that derivative in quantities that do not
mention the zeros of `ζ`: Euler's constant `γ`, `log 4π`, the values `ζ(2), …, ζ(n)`, and the
coefficients `η_j` of `-ζ'/ζ(1 + t) = 1/t + ∑ η_j t^j` (`TauCeti.zetaLogDerivCoeff`):

  `(1/(n - 1)!) dⁿ/dsⁿ [s^(n-1) log ξ(s)]_{s = 1}`
  `  = 1 - (n/2)(γ + log 4π) + ∑_{j=2}^{n} (-1)^j C(n, j)(1 - 2^(-j)) ζ(j)`
  `    - ∑_{j=1}^{n} C(n, j) η_{j-1}`.

Combined with Li's derivative formula (`TauCeti.LFunctions.liCoeff_eq_iteratedDeriv`) this is the
Bombieri–Lagarias arithmetic formula for `λₙ` (`TauCeti.LFunctions.liCoeff_eq_arithmetic`).

Near `1`, `ξ(s) = ½ s Γℝ(s) ζ₁(s)` with `ζ₁ = riemannZeta₁ = (s - 1) ζ(s)`, so
`ξ'/ξ = 1/s + Γℝ'/Γℝ + ζ₁'/ζ₁`. The Taylor coefficients at `1` of the three terms are `(-1)^m`,
the polygamma values `ψ⁽ᵐ⁾(1/2)/(m! 2^(m+1)) = (-1)^(m+1)(1 - 2^(-(m+1))) ζ(m + 1)` for `m ≥ 1`
(and `-½(γ + log 4π)` for `m = 0`), and `-η_m`. Leibniz's rule turns the derivative of
`s^(n-1) log ξ(s)` into `∑_{k=1}^{n} C(n, k) c_{k-1}`, where `c_m` is the coefficient of
`(s - 1)^m` in `ξ'/ξ`, and the alternating sum `∑_{k=1}^{n} (-1)^(k-1) C(n, k) = 1` collects the
contribution of `1/s`.

## Main results

* `TauCeti.LFunctions.logDeriv_riemannXi`: `ξ'/ξ(s) = 1/s + Γℝ'/Γℝ(s) + ζ₁'/ζ₁(s)` wherever `ξ`
  and `Γℝ` do not vanish.
* `TauCeti.LFunctions.logDeriv_riemannXi_one`: `ξ'/ξ(1) = 1 + γ/2 - ½ log 4π`.
* `TauCeti.LFunctions.iteratedDeriv_logDeriv_riemannXi_one`: for `m ≥ 1`,
  `(ξ'/ξ)⁽ᵐ⁾(1) = m! ((-1)^m + (-1)^(m+1)(1 - 2^(-(m+1))) ζ(m + 1) - η_m)`.
* `TauCeti.LFunctions.iteratedDeriv_pow_mul_log_riemannXi_one_div_factorial_eq_sum`: Leibniz's
  rule, `(1/N!) dᴺ⁺¹/dsᴺ⁺¹ [s^N log ξ(s)]_{s = 1} = ∑_{k=0}^{N} C(N + 1, k + 1) (ξ'/ξ)⁽ᵏ⁾(1)/k!`.
* `TauCeti.LFunctions.iteratedDeriv_pow_mul_log_riemannXi_one_div_factorial`: the closed form above.

## References

* J. C. Lagarias, *Li coefficients for automorphic L-functions*, Ann. Inst. Fourier 57 (2007),
  arXiv:math/0404394, Lemma 4.2, (4.6), (4.8) and (4.11).
* E. Bombieri and J. C. Lagarias, *Complements to Li's criterion for the Riemann hypothesis*,
  J. Number Theory 77 (1999), Theorem 2.
-/

public section

open Complex Filter Finset Topology
open scoped Nat Real

namespace TauCeti.LFunctions

/-- The logarithmic derivative of `ξ` splits along `ξ(s) = ½ s Γℝ(s) ζ₁(s)`:
`ξ'/ξ(s) = 1/s + Γℝ'/Γℝ(s) + ζ₁'/ζ₁(s)` wherever `ξ(s) ≠ 0` and `Γℝ(s) ≠ 0`, including at `s = 1`,
where `ζ₁ = riemannZeta₁` is the entire function `(s - 1) ζ(s)`. -/
theorem logDeriv_riemannXi {s : ℂ} (hξ : riemannXi s ≠ 0) (hΓ : Gammaℝ s ≠ 0) :
    logDeriv riemannXi s = s⁻¹ + logDeriv Gammaℝ s + logDeriv riemannZeta₁ s := by
  have hξ' : zetaEntireCompletion s ≠ 0 := by
    rw [← two_mul_riemannXi]
    exact mul_ne_zero two_ne_zero hξ
  have hfun : riemannXi = fun z ↦ zetaEntireCompletion z * (1 / 2) := by
    funext z
    rw [← two_mul_riemannXi]
    ring
  rw [hfun, logDeriv_mul_const _ _ (by norm_num),
    logDeriv_zetaEntireCompletion_eq_add_logDeriv_Gammaℝ hξ' (Gammaℝ_add_two_ne_zero hΓ),
    logDeriv_Gammaℝ_add_two hΓ, DirichletCharacter.LFunctionTrivChar₁_one_eq_riemannZeta₁]
  ring

/-- The value `ξ'/ξ(1) = 1 + γ/2 - ½ log 4π`. -/
theorem logDeriv_riemannXi_one :
    logDeriv riemannXi 1 =
      1 + (Real.eulerMascheroniConstant : ℂ) / 2 - (Real.log (4 * π) : ℂ) / 2 := by
  rw [logDeriv_riemannXi (by simp) (by simp [Gammaℝ_one]), logDeriv_apply, logDeriv_apply,
    hasDerivAt_Gammaℝ_one.deriv, Gammaℝ_one, riemannZeta₁_one, deriv_riemannZeta₁_one,
    ofReal_log (by positivity)]
  push_cast
  ring

/-- The splitting of `ξ'/ξ` holds on a neighbourhood of `1`. -/
private theorem logDeriv_riemannXi_eventuallyEq :
    logDeriv riemannXi =ᶠ[𝓝 1] fun s ↦ s⁻¹ + logDeriv Gammaℝ s + logDeriv riemannZeta₁ s := by
  have hΓ : Gammaℝ 1 ≠ 0 := by simp [Gammaℝ_one]
  filter_upwards [differentiable_riemannXi.continuous.continuousAt.eventually_ne
      (by simp : riemannXi 1 ≠ 0),
    (analyticAt_Gammaℝ_of_ne_zero hΓ).continuousAt.eventually_ne hΓ] with s hξ hΓs
  exact logDeriv_riemannXi hξ hΓs

/-- The higher derivatives of `ξ'/ξ` at `1`: for `m ≥ 1`,
`(ξ'/ξ)⁽ᵐ⁾(1) = m! ((-1)^m + (-1)^(m+1)(1 - 2^(-(m+1))) ζ(m + 1) - η_m)`, with
`η_m = TauCeti.zetaLogDerivCoeff m`. -/
theorem iteratedDeriv_logDeriv_riemannXi_one {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv m (logDeriv riemannXi) 1 =
      m ! * ((-1) ^ m + (-1) ^ (m + 1) * (1 - 1 / 2 ^ (m + 1)) * riemannZeta (m + 1) -
        zetaLogDerivCoeff m) := by
  have hinv : ContDiffAt ℂ m (fun s : ℂ ↦ s⁻¹) 1 := contDiffAt_inv ℂ one_ne_zero
  have hΓ : ContDiffAt ℂ m (logDeriv Gammaℝ) 1 :=
    (analyticAt_logDeriv_Gammaℝ (by simp [Gammaℝ_one])).contDiffAt
  have hζ : ContDiffAt ℂ m (logDeriv riemannZeta₁) 1 :=
    ((differentiable_riemannZeta₁.analyticAt 1).logDeriv (by simp)).contDiffAt
  rw [logDeriv_riemannXi_eventuallyEq.iteratedDeriv_eq, iteratedDeriv_fun_add (hinv.add hΓ) hζ,
    iteratedDeriv_fun_add hinv hΓ, iteratedDeriv_logDeriv_Gammaℝ hm (by simp [Gammaℝ_one]),
    TauCeti.iteratedDeriv_logDeriv_riemannZeta₁_one, iteratedDeriv_eq_iterate]
  simp only [iter_deriv_inv, one_zpow, mul_one]
  rw [polygamma_apply_one_half hm]
  field_simp
  ring

/-- The `k + 1`-th derivative of `log ξ` at `1` is the `k`-th derivative of `ξ'/ξ` there. -/
private theorem iteratedDeriv_succ_log_riemannXi_one (k : ℕ) :
    iteratedDeriv (k + 1) (fun s ↦ log (riemannXi s)) 1 =
      iteratedDeriv k (logDeriv riemannXi) 1 := by
  rw [iteratedDeriv_succ']
  refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
  have h1 : riemannXi 1 ∈ slitPlane := by simp [mem_slitPlane_iff]
  filter_upwards [differentiable_riemannXi.continuous.continuousAt.preimage_mem_nhds
    (isOpen_slitPlane.mem_nhds h1)] with s hs
  rw [((differentiable_riemannXi s).hasDerivAt.clog hs).deriv, logDeriv_apply]

/-- **Leibniz's rule at `s = 1`.** `(1/N!) dᴺ⁺¹/dsᴺ⁺¹ [s^N log ξ(s)]` at `s = 1` is
`∑_{k=0}^{N} C(N + 1, k + 1) (ξ'/ξ)⁽ᵏ⁾(1)/k!`. -/
theorem iteratedDeriv_pow_mul_log_riemannXi_one_div_factorial_eq_sum (N : ℕ) :
    iteratedDeriv (N + 1) (fun s ↦ s ^ N * log (riemannXi s)) 1 / (N ! : ℂ) =
      ∑ k ∈ range (N + 1), ((N + 1).choose (k + 1) / k ! : ℂ) *
        iteratedDeriv k (logDeriv riemannXi) 1 := by
  have hlog : ContDiffAt ℂ (N + 1) (fun s ↦ log (riemannXi s)) 1 :=
    ((differentiable_riemannXi.analyticAt 1).clog (by simp [mem_slitPlane_iff])).contDiffAt
  have hL := TauCeti.inv_factorial_smul_iteratedDeriv_succ_pow_smul N hlog
  simp only [smul_eq_mul, one_pow, mul_one, iteratedDeriv_succ_log_riemannXi_one] at hL
  rw [div_eq_inv_mul, hL]

/-- The terms `k ≥ 1` of Leibniz's rule: `C(N + 1, k + 2) (ξ'/ξ)⁽ᵏ⁺¹⁾(1)/(k + 1)!` in terms of
`ζ(k + 2)` and `η_{k+1}`. -/
private theorem choose_div_factorial_mul_iteratedDeriv_logDeriv_riemannXi_one (N k : ℕ) :
    ((N + 1).choose (k + 1 + 1) : ℂ) / ((k + 1)! : ℂ) *
      iteratedDeriv (k + 1) (logDeriv riemannXi) 1 =
        (N + 1).choose (k + 2) * (-1) ^ (k + 1) +
          (-1) ^ (k + 2) * ((N + 1).choose (k + 2) : ℂ) * (1 - 1 / 2 ^ (k + 2)) *
            riemannZeta ((k + 2 : ℕ) : ℂ) -
          (N + 1).choose (k + 1 + 1) * zetaLogDerivCoeff (k + 1) := by
  have hk : ((k + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  -- align the argument of `ζ` with the statement's `k + 2`
  have hk2 : ((k + 1 : ℕ) : ℂ) + 1 = ((k + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [iteratedDeriv_logDeriv_riemannXi_one (by omega), hk2]
  field_simp

/-- The alternating binomial sum `∑_{k=2}^{N+1} (-1)^(k-1) C(N + 1, k) = -N`, which collects the
contribution of `1/s` to Leibniz's rule. -/
private theorem sum_range_choose_add_two_mul_neg_one_pow (N : ℕ) :
    ∑ k ∈ range N, ((N + 1).choose (k + 2) : ℂ) * (-1) ^ (k + 1) = -N := by
  have h := congrArg (Int.cast : ℤ → ℂ)
    (Int.alternating_sum_range_choose_of_ne (n := N + 1) (Nat.succ_ne_zero N))
  push_cast at h
  rw [sum_range_succ', sum_range_succ'] at h
  simp only [zero_add, Nat.choose_zero_right, Nat.choose_one_right] at h
  have hneg : ∑ k ∈ range N, ((N + 1).choose (k + 2) : ℂ) * (-1) ^ (k + 1) =
      -∑ k ∈ range N, (-1) ^ (k + 1 + 1) * ((N + 1).choose (k + 1 + 1) : ℂ) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hneg]
  push_cast at h
  linear_combination -h

/-- **The arithmetic evaluation of Li's derivative formula** (Bombieri–Lagarias): for `n ≥ 1`,
`(1/(n - 1)!) dⁿ/dsⁿ [s^(n-1) log ξ(s)]` at `s = 1` equals
`1 - (n/2)(γ + log 4π) + ∑_{j=2}^{n} (-1)^j C(n, j)(1 - 2^(-j)) ζ(j) - ∑_{j=1}^{n} C(n, j) η_{j-1}`,
with `η_j = TauCeti.zetaLogDerivCoeff j`. At `n = 0` the right side is `1` while the left side
is `log ξ(1) = -log 2`. -/
theorem iteratedDeriv_pow_mul_log_riemannXi_one_div_factorial {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (fun s ↦ s ^ (n - 1) * log (riemannXi s)) 1 / ((n - 1)! : ℂ) =
      1 - (n : ℂ) / 2 * ((Real.eulerMascheroniConstant + Real.log (4 * π) : ℝ) : ℂ) +
        ∑ j ∈ Icc 2 n, (-1) ^ j * (n.choose j : ℂ) * (1 - 1 / 2 ^ j) * riemannZeta j -
        ∑ j ∈ range n, (n.choose (j + 1) : ℂ) * zetaLogDerivCoeff j := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have halt := sum_range_choose_add_two_mul_neg_one_pow N
  have hIcc : ∑ j ∈ Icc 2 (N + 1), (-1) ^ j * ((N + 1).choose j : ℂ) * (1 - 1 / 2 ^ j) *
      riemannZeta j = ∑ k ∈ range N, (-1) ^ (k + 2) * ((N + 1).choose (k + 2) : ℂ) *
        (1 - 1 / 2 ^ (k + 2)) * riemannZeta ((k + 2 : ℕ) : ℂ) := by
    have hN : N + 1 + 1 - 2 = N := by omega
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [hN, add_comm 2]
  -- the Leibniz sum: the term `k = 0` carries `ξ'/ξ(1)`, the others `ζ(k + 2)` and `η_{k+1}`
  have hsum : ∑ k ∈ range (N + 1), ((N + 1).choose (k + 1) / k ! : ℂ) *
      iteratedDeriv k (logDeriv riemannXi) 1 =
        ∑ k ∈ range N, ((N + 1).choose (k + 2) : ℂ) * (-1) ^ (k + 1) +
          ∑ k ∈ range N, (-1) ^ (k + 2) * ((N + 1).choose (k + 2) : ℂ) *
            (1 - 1 / 2 ^ (k + 2)) * riemannZeta ((k + 2 : ℕ) : ℂ) -
          ∑ k ∈ range N, ((N + 1).choose (k + 2) : ℂ) * zetaLogDerivCoeff (k + 1) +
          (N + 1) * logDeriv riemannXi 1 := by
    rw [sum_range_succ', ← sum_add_distrib, ← sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun k _ ↦
        choose_div_factorial_mul_iteratedDeriv_logDeriv_riemannXi_one N k
    · simp
  -- the `η`-sum: its term `j = 0` is `-(N + 1) γ`
  have hη : ∑ j ∈ range (N + 1), ((N + 1).choose (j + 1) : ℂ) * zetaLogDerivCoeff j =
      ∑ k ∈ range N, ((N + 1).choose (k + 2) : ℂ) * zetaLogDerivCoeff (k + 1) -
        (N + 1) * (Real.eulerMascheroniConstant : ℂ) := by
    rw [sum_range_succ']
    simp only [zero_add, zetaLogDerivCoeff_zero, Nat.choose_one_right]
    push_cast
    ring
  -- Leibniz's rule: the left side is `∑_{k ≤ N} C(N + 1, k + 1) (ξ'/ξ)⁽ᵏ⁾(1)/k!`
  rw [Nat.add_sub_cancel, iteratedDeriv_pow_mul_log_riemannXi_one_div_factorial_eq_sum, hsum, hη,
    hIcc, logDeriv_riemannXi_one]
  push_cast
  linear_combination halt

end TauCeti.LFunctions
