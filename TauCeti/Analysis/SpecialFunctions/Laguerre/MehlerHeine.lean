/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.SpecialFunctions.MehlerHeineCoeff
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The Mehler–Heine limit of the Laguerre polynomials

For every complex parameter `α`, the rescaled Laguerre polynomials converge locally uniformly on
`ℂ` to a regularized hypergeometric function:

`n^{-α} Lₙ^{(α)}(z / n) → ₀F₁(; α + 1; -z) = ∑ₖ (-z)ᵏ / (k! Γ(α + 1 + k))`,

with the principal branch of `n^{-α}` (Ismail, Theorem 4.8.5, (4.8.9), where `J_ν(2√2)` is a
misprint for `J_α(2√z)`). Here `₀F₁` is the regularized function, with `1 / Γ(α + 1 + k)` in place
of `1 / (Γ(α + 1) (α + 1)ₖ)`: the limit is Mathlib's `Complex.regularizedHGFun 0 {α + 1}` at
`-z`, the function written `z^{-α/2} J_α(2√z)` in the classical statement. It needs no case split
at the negative integers `α`, where `1 / Γ` vanishes.

## Main results

* `Polynomial.tendstoLocallyUniformly_laguerre_mehlerHeine`: the Mehler–Heine limit
  `n^{-α} Lₙ^{(α)}(z / n) → ₀F₁(; α + 1; -z)`, locally uniformly on `ℂ`.

## Implementation notes

Write `n^{-α} Lₙ^{(α)}(z / n) = ∑ₖ aₙ,ₖ zᵏ`. From the explicit sum
`Lₙ^{(α)}(x) = ∑ₖ (-1)ᵏ (α + k + 1)_{n-k} / ((n - k)! k!) xᵏ`, `aₙ,ₖ = (-1)ᵏ / k! · cₙ,ₖ` for
`k ≤ n` and `aₙ,ₖ = 0` above, where `cₙ,ₖ = TauCeti.mehlerHeineCoeff α n k` is the coefficient
shared with the Jacobi Mehler–Heine limit. Its limit `1 / Γ(α + k + 1)`
(`TauCeti.tendsto_mehlerHeineCoeff`) and its eventual bound `B` uniform in `k ≤ n`
(`TauCeti.exists_eventually_norm_mehlerHeineCoeff_le`) give `aₙ,ₖ → (-1)ᵏ / (k! Γ(α + k + 1))`
and `‖aₙ,ₖ‖ ≤ B / k!` for large `n`, and Tannery's theorem for power series
(`TauCeti.tendstoLocallyUniformly_tsum_mul_pow_of_dominated`) finishes. This is the
dominated-convergence proof of Andrews–Askey–Roy and of Ismail.

## References

* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Encyclopedia
  of Mathematics and its Applications 98, Cambridge University Press, 2005, Theorem 4.8.5,
  (4.8.9), p. 117.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Encyclopedia of Mathematics and its
  Applications 71, Cambridge University Press, 1999, Theorem 4.11.6, p. 220 (the Jacobi case of
  the same argument).
-/

public section

open Filter Topology Finset
open scoped Nat

namespace Polynomial

/-- The coefficient of `zᵏ` in `n^{-α} Lₙ^{(α)}(z / n)`: `(-1)ᵏ / k!` times the shared
Mehler–Heine coefficient `TauCeti.mehlerHeineCoeff α n k` for `k ≤ n`, and `0` above. -/
private noncomputable def laguerreMehlerHeineCoeff (α : ℂ) (n k : ℕ) : ℂ :=
  if k ≤ n then (-1) ^ k / (k ! : ℂ) * TauCeti.mehlerHeineCoeff α n k else 0

/-- `n^{-α} Lₙ^{(α)}(z / n)` is the power series with coefficients
`laguerreMehlerHeineCoeff α n`. -/
private theorem cpow_neg_mul_eval_laguerre_eq_tsum (α : ℂ) (n : ℕ) (z : ℂ) :
    (n : ℂ) ^ (-α) * (laguerre α n).eval (z / n) =
      ∑' k, laguerreMehlerHeineCoeff α n k * z ^ k := by
  have hdeg : (laguerre α n).natDegree < n + 1 := Nat.lt_succ_of_le (natDegree_laguerre_le α n)
  rw [eval_eq_sum_range' hdeg, mul_sum, tsum_eq_sum (s := range (n + 1)) fun k hk ↦ ?_]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    simp only [laguerreMehlerHeineCoeff, hkn, ↓reduceIte, TauCeti.mehlerHeineCoeff_def,
      coeff_laguerre_of_le_eq_algebraMap_mul_eval α hkn, div_pow, map_div₀, map_one, map_mul,
      map_natCast]
    ring
  · have hkn : ¬k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    simp only [laguerreMehlerHeineCoeff, hkn, ↓reduceIte, zero_mul]

/-- The Mehler–Heine limit `₀F₁(; α + 1; -z)` as a power series in `z`. -/
private theorem regularizedHGFun_neg_eq_tsum (α z : ℂ) :
    Complex.regularizedHGFun 0 {α + 1} (-z) =
      ∑' k, (-1) ^ k * Complex.regularizedHGFunCoeff 0 {α + 1} k * z ^ k := by
  rw [Complex.regularizedHGFun_eq_tsum]
  exact tsum_congr fun k ↦ by rw [neg_pow]; ring

/-- For fixed `k`, the coefficients `laguerreMehlerHeineCoeff α n k` tend to
`(-1)ᵏ / (k! Γ(α + 1 + k))`, the coefficient of `zᵏ` in `₀F₁(; α + 1; -z)`. -/
private theorem tendsto_laguerreMehlerHeineCoeff (α : ℂ) (k : ℕ) :
    Tendsto (fun n ↦ laguerreMehlerHeineCoeff α n k) atTop
      (𝓝 ((-1) ^ k * Complex.regularizedHGFunCoeff 0 {α + 1} k)) := by
  have hlim : (-1) ^ k * Complex.regularizedHGFunCoeff 0 {α + 1} k =
      (-1) ^ k / (k ! : ℂ) * (Complex.Gamma (α + k + 1))⁻¹ := by
    rw [Complex.regularizedHGFunCoeff_zero_singleton, add_right_comm α 1 (k : ℂ), mul_inv]
    ring
  rw [hlim]
  refine ((TauCeti.tendsto_mehlerHeineCoeff α k).const_mul _).congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  simp only [laguerreMehlerHeineCoeff, hn, ↓reduceIte]

/-- For large `n`, the coefficients `laguerreMehlerHeineCoeff α n k` are bounded by `B / k!`
uniformly in `k`. -/
private theorem exists_eventually_norm_laguerreMehlerHeineCoeff_le (α : ℂ) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ k, ‖laguerreMehlerHeineCoeff α n k‖ ≤ B / k ! := by
  obtain ⟨B, hB⟩ := TauCeti.exists_eventually_norm_mehlerHeineCoeff_le α
  refine ⟨B, hB.mono fun n hn k ↦ ?_⟩
  by_cases hk : k ≤ n
  · simp only [laguerreMehlerHeineCoeff, hk, ↓reduceIte]
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
      one_div_mul_eq_div]
    gcongr
    exact hn k hk
  · simp only [laguerreMehlerHeineCoeff, hk, ↓reduceIte, norm_zero]
    exact div_nonneg ((norm_nonneg _).trans (hn 0 n.zero_le)) (Nat.cast_nonneg _)

/-- **The Mehler–Heine limit of the Laguerre polynomials.** For every complex `α`,
`n^{-α} Lₙ^{(α)}(z / n) → ₀F₁(; α + 1; -z)` locally uniformly on `ℂ`, where
`₀F₁(; α + 1; -z) = ∑ₖ (-z)ᵏ / (k! Γ(α + 1 + k))` is the regularized hypergeometric function,
equal to `z^{-α/2} J_α(2√z)` where the Bessel function is defined (Ismail, Theorem 4.8.5,
(4.8.9)). -/
theorem tendstoLocallyUniformly_laguerre_mehlerHeine (α : ℂ) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (z : ℂ) ↦ (n : ℂ) ^ (-α) * (laguerre α n).eval (z / n))
      (fun z ↦ Complex.regularizedHGFun 0 {α + 1} (-z)) atTop := by
  obtain ⟨D, hD⟩ := exists_eventually_norm_laguerreMehlerHeineCoeff_le α
  simp_rw [cpow_neg_mul_eval_laguerre_eq_tsum, regularizedHGFun_neg_eq_tsum]
  refine TauCeti.tendstoLocallyUniformly_tsum_mul_pow_of_dominated
    (tendsto_laguerreMehlerHeineCoeff α) hD fun R ↦ ?_
  simpa [div_mul_eq_mul_div, mul_div_assoc] using (Real.summable_pow_div_factorial R).mul_left D

end Polynomial
