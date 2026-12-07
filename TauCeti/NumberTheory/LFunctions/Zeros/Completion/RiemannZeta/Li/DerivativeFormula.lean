/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Li.ArithmeticFormula
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Li.Coefficients
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.Complex.Hadamard.OrderOne
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Hadamard

/-!
# Li's derivative formula and the arithmetic formula for Li's coefficients

Li's coefficient `λₙ = liCoeff n`, a sum over the nontrivial zeros of `ζ`, is a derivative of
`log ξ` at `s = 1`, with Riemann's `ξ` (`TauCeti.LFunctions.riemannXi`): for `n ≥ 1`,

  `λₙ = (1/(n - 1)!) dⁿ/dsⁿ [s^(n-1) log ξ(s)]_{s = 1}`.

Evaluating that derivative arithmetically gives the Bombieri–Lagarias formula, which expresses
`λₙ` through Euler's constant `γ`, `log 4π`, the values `ζ(2), …, ζ(n)` and the coefficients `η_j`
of `-ζ'/ζ(1 + t) = 1/t + ∑ η_j t^j` (`TauCeti.zetaLogDerivCoeff`), without mentioning the zeros:

  `λₙ = 1 - (n/2)(γ + log 4π) + ∑_{j=2}^{n} (-1)^j C(n, j)(1 - 2^(-j)) ζ(j)`
  `    - ∑_{j=1}^{n} C(n, j) η_{j-1}`.

The proof of the derivative formula reads the derivatives of `ξ'/ξ` at `1` off the Hadamard
product of `ξ`. For `k ≥ 1` the partial-fraction expansion differentiates termwise to
`(ξ'/ξ)⁽ᵏ⁾(1) = ∑_ρ m_ρ (-1)^k k!/(1 - ρ)^(k+1)`, an absolutely convergent sum. For `k = 0` only
the real part has a constant-free expansion, `Re ξ'/ξ(1) = ∑_ρ m_ρ Re (1/(1 - ρ))`. Leibniz's rule
writes the derivative as `∑_{k=0}^{n-1} C(n, k + 1) (ξ'/ξ)⁽ᵏ⁾(1)/k!`, and for each zero the
binomial theorem collects `∑_{k=0}^{n-1} C(n, k + 1) (-1)^k/(1 - ρ)^(k+1)` into
`1 - (ρ/(ρ - 1))^n`. So the real part of the derivative is
`∑_ρ m_ρ Re (1 - (ρ/(ρ - 1))^n) = λₙ`, while its imaginary part vanishes because `ξ'/ξ` is real
on the real axis.

## Main results

* `TauCeti.LFunctions.liCoeff_eq_iteratedDeriv`: Li's derivative formula.
* `TauCeti.LFunctions.liCoeff_eq_arithmetic`: the Bombieri–Lagarias arithmetic formula.

## References

* X.-J. Li, *The positivity of a sequence of numbers and the Riemann hypothesis*, J. Number Theory
  65 (1997), 325–333.
* J. C. Lagarias, *Li coefficients for automorphic L-functions*, Ann. Inst. Fourier 57 (2007),
  arXiv:math/0404394, (1.1)–(1.3) and Lemma 4.2.
* E. Bombieri and J. C. Lagarias, *Complements to Li's criterion for the Riemann hypothesis*,
  J. Number Theory 77 (1999), Theorem 2.
-/

public section

open Complex Finset
open scoped Nat Real

namespace TauCeti.LFunctions

/-- `ξ` and `zetaEntireCompletion = 2ξ` have the same logarithmic derivative. -/
private theorem logDeriv_riemannXi_eq_logDeriv_zetaEntireCompletion :
    logDeriv riemannXi = logDeriv zetaEntireCompletion := by
  have hfun : riemannXi = fun z ↦ zetaEntireCompletion z * (1 / 2) := by
    funext z
    rw [← two_mul_riemannXi]
    ring
  funext s
  rw [hfun, logDeriv_mul_const _ _ (by norm_num)]

/-- For `k ≥ 1`, `(ξ'/ξ)⁽ᵏ⁾(1) = ∑_ρ m_ρ (-1)^k k!/(1 - ρ)^(k+1)`, summed over the zeros. -/
private theorem hasSum_iteratedDeriv_logDeriv_riemannXi_one {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun ρ : (MeromorphicOn.divisor zetaEntireCompletion Set.univ).support ↦
        ((MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ).toNat : ℂ) *
          ((-1) ^ k * k ! / (1 - ρ) ^ (k + 1)))
      (iteratedDeriv k (logDeriv riemannXi) 1) := by
  rw [logDeriv_riemannXi_eq_logDeriv_zetaEntireCompletion]
  exact orderLE_zetaEntireCompletion.hasSum_iteratedDeriv_logDeriv
    differentiable_zetaEntireCompletion (by simp [zetaEntireCompletion_zero]) hk
    (by simp [zetaEntireCompletion_one])

/-- `Re ξ'/ξ(1) = ∑_ρ m_ρ Re (1/(1 - ρ))`, summed over the zeros. -/
private theorem hasSum_re_logDeriv_riemannXi_one :
    HasSum (fun ρ : (MeromorphicOn.divisor zetaEntireCompletion Set.univ).support ↦
        ((MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ).toNat : ℝ) *
          (1 / (1 - (ρ : ℂ))).re)
      (logDeriv riemannXi 1).re := by
  rw [logDeriv_riemannXi_eq_logDeriv_zetaEntireCompletion,
    re_logDeriv_zetaEntireCompletion_eq_tsum (by simp [zetaEntireCompletion_one])]
  refine (orderLE_zetaEntireCompletion.summable_divisor_toNat_mul_re_one_div_sub
    differentiable_zetaEntireCompletion (by norm_num) (B := 1) (fun ρ hρ ↦ ?_) 1).hasSum
  have h := re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ
  exact abs_le.mpr ⟨by linarith [h.1], h.2.le⟩

/-- The derivatives of `ξ'/ξ` at `1` are real, since `ξ'/ξ` is real on the real axis. -/
private theorem im_iteratedDeriv_logDeriv_riemannXi_one (k : ℕ) :
    (iteratedDeriv k (logDeriv riemannXi) 1).im = 0 := by
  have hξ : ∀ x : ℝ, riemannXi x ≠ 0 := fun x hx ↦
    zetaEntireCompletion_ofReal_ne_zero x (by rw [← two_mul_riemannXi, hx, mul_zero])
  have h := DifferentiableOn.iteratedDeriv_ofReal (U := {z | riemannXi z ≠ 0}) (s := Set.univ)
    (g := fun x : ℝ ↦ (logDeriv riemannXi x).re)
    (fun z hz ↦ ((differentiable_riemannXi.analyticAt z).logDeriv hz).differentiableAt
      |>.differentiableWithinAt)
    (isOpen_ne_fun differentiable_riemannXi.continuous continuous_const) isOpen_univ
    (fun x _ ↦ hξ x)
    (fun x _ ↦ Complex.ext (by simp)
      (by simp [logDeriv_riemannXi_eq_logDeriv_zetaEntireCompletion]))
    k (Set.mem_univ 1)
  rw [ofReal_one] at h
  rw [h, ofReal_im]

/-- For each zero `ρ ≠ 1`, the binomial theorem collects the zero's contributions to Leibniz's
rule: `1 - (ρ/(ρ - 1))^(N+1)` is
`(N + 1)/(1 - ρ) + ∑_{k < N} C(N + 1, k + 2)/(k + 1)! · (-1)^(k+1) (k + 1)!/(1 - ρ)^(k+2)`. -/
private theorem one_sub_div_sub_one_pow_eq (N : ℕ) {ρ : ℂ} (hρ : ρ ≠ 1) :
    1 - (ρ / (ρ - 1)) ^ (N + 1) =
      (N + 1) * (1 / (1 - ρ)) + ∑ k ∈ range N, ((N + 1).choose (k + 1 + 1) / (k + 1)! : ℂ) *
        ((-1) ^ (k + 1) * (k + 1)! / (1 - ρ) ^ (k + 1 + 1)) := by
  have h1 : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  set u : ℂ := 1 / (1 - ρ)
  have hρu : ρ / (ρ - 1) = -u + 1 := by
    simp only [u]
    field_simp [sub_ne_zero.mpr hρ]
    ring
  have hterm : ∀ k ∈ range N, ((N + 1).choose (k + 1 + 1) / (k + 1)! : ℂ) *
      ((-1) ^ (k + 1) * (k + 1)! / (1 - ρ) ^ (k + 1 + 1)) =
        -((-u) ^ (k + 1 + 1) * 1 ^ (N + 1 - (k + 1 + 1)) * (N + 1).choose (k + 1 + 1)) := by
    intro k _
    have hk : ((k + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
    simp only [u, one_pow, mul_one, neg_pow (1 / (1 - ρ)), one_div_pow]
    field_simp
    ring
  rw [hρu, add_pow, sum_range_succ', sum_range_succ', sum_congr rfl hterm, sum_neg_distrib]
  simp only [zero_add, Nat.choose_zero_right, Nat.choose_one_right]
  push_cast
  ring

/-- The real parts of the zero contributions: summed over the zeros, they give the real part of
the Leibniz sum `∑_{k=0}^{N} C(N + 1, k + 1) (ξ'/ξ)⁽ᵏ⁾(1)/k!`. -/
private theorem hasSum_re_one_sub_div_sub_one_pow (N : ℕ) :
    HasSum (fun ρ : (MeromorphicOn.divisor zetaEntireCompletion Set.univ).support ↦
        ((MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ).toNat : ℝ) *
          (1 - ((ρ : ℂ) / (ρ - 1)) ^ (N + 1)).re)
      (∑ k ∈ range (N + 1), ((N + 1).choose (k + 1) / k ! : ℂ) *
        iteratedDeriv k (logDeriv riemannXi) 1).re := by
  -- the terms `k ≥ 1` sum absolutely, the term `k = 0` only in real part
  have H1 := hasSum_re <| hasSum_sum fun k (_ : k ∈ range N) ↦
    (hasSum_iteratedDeriv_logDeriv_riemannXi_one (k := k + 1) (by omega)).mul_left
      ((N + 1).choose (k + 1 + 1) / (k + 1)! : ℂ)
  have H := H1.add (hasSum_re_logDeriv_riemannXi_one.mul_left ((N : ℝ) + 1))
  rw [sum_range_succ']
  convert H using 1
  · funext ρ
    -- `1` is not a zero, as `ξ(1) = 1/2`
    have hρ : (ρ : ℂ) ≠ 1 := fun h ↦ ρ.property
      ((differentiable_zetaEntireCompletion.analyticAt _).divisor_apply_eq_zero
        (by simp [h, zetaEntireCompletion_one]))
    rw [one_sub_div_sub_one_pow_eq N hρ]
    simp only [mul_left_comm _ ((MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ).toNat : ℂ),
      ← mul_sum]
    simp [mul_re]
    ring
  · simp [re_sum, mul_re]

/-- **Li's derivative formula.** For `n ≥ 1`, the `n`-th Li coefficient is
`λₙ = (1/(n - 1)!) dⁿ/dsⁿ [s^(n-1) log ξ(s)]` at `s = 1`, with `log` the principal branch
(`ξ(1) = 1/2`). At `n = 0` the formula fails: `λ₀ = 0`, while the right side is
`log ξ(1) = -log 2`. -/
theorem liCoeff_eq_iteratedDeriv {n : ℕ} (hn : 1 ≤ n) :
    (liCoeff n : ℂ) =
      iteratedDeriv n (fun s ↦ s ^ (n - 1) * log (riemannXi s)) 1 / ((n - 1)! : ℂ) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, iteratedDeriv_pow_mul_log_riemannXi_one_div_factorial_eq_sum]
  have hsupp : Function.support (fun ρ : ℂ ↦
      ((MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ).toNat : ℝ) *
        (1 - (ρ / (ρ - 1)) ^ (N + 1)).re) ⊆
          (MeromorphicOn.divisor zetaEntireCompletion Set.univ).support := fun ρ hρ h0 ↦
    hρ (by simp [h0])
  refine Complex.ext ?_ ?_
  -- the real part is the sum over the zeros defining `λ_{N+1}`
  · rw [ofReal_re, liCoeff_eq_tsum, ← (hasSum_re_one_sub_div_sub_one_pow N).tsum_eq]
    simp only [zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion]
    exact (tsum_subtype_eq_of_support_subset hsupp).symm
  -- the imaginary part vanishes, since the derivatives of `ξ'/ξ` at `1` are real
  simp [im_sum, mul_im, im_iteratedDeriv_logDeriv_riemannXi_one]

/-- **The Bombieri–Lagarias arithmetic formula** for Li's coefficients: for `n ≥ 1`,
`λₙ = 1 - (n/2)(γ + log 4π) + ∑_{j=2}^{n} (-1)^j C(n, j)(1 - 2^(-j)) ζ(j)
- ∑_{j=1}^{n} C(n, j) η_{j-1}`, with `η_j = TauCeti.zetaLogDerivCoeff j`. The hypothesis `n ≥ 1`
is needed: at `n = 0` the left side is `0` and the right side is `1`. -/
theorem liCoeff_eq_arithmetic {n : ℕ} (hn : 1 ≤ n) :
    (liCoeff n : ℂ) =
      1 - (n : ℂ) / 2 * ((Real.eulerMascheroniConstant + Real.log (4 * π) : ℝ) : ℂ) +
        ∑ j ∈ Icc 2 n, (-1) ^ j * (n.choose j : ℂ) * (1 - 1 / 2 ^ j) * riemannZeta j -
        ∑ j ∈ range n, (n.choose (j + 1) : ℂ) * zetaLogDerivCoeff j :=
  (liCoeff_eq_iteratedDeriv hn).trans (iteratedDeriv_pow_mul_log_riemannXi_one_div_factorial hn)

end TauCeti.LFunctions
