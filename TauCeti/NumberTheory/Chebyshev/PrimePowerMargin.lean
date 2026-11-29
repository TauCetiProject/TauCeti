/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.Chebyshev.PsiSubTheta

/-!
# Prime powers do not erase the character-sum margin

Put `ε = 0.002811`. For real `k ≥ 2 · 10 ^ 10` the von Mangoldt mass

`M = (ψ(k) - θ(k)) - (ψ(k / 2) - θ(k / 2))`

of the proper prime powers in `(k / 2, k]` is smaller than `((1 - 3 ε) / 8 - 0.1239) k`.
Consequently, for coefficients `b` of norm at most `1` at these prime powers, a lower bound
`‖P‖ ≥ (1 - 3 ε) k / 8` for the sum `P = ∑_{k / 2 < p ≤ k} (log p) b(p)` over primes gives the
lower bound `‖V‖ > 0.1239 k` for the sum `V = ∑_{k / 2 < n ≤ k} Λ(n) b(n)` over all integers:
`‖V - P‖ ≤ M` by `Chebyshev.norm_sum_Ioc_vonMangoldt_smul_sub_le`, and `M` is bounded through the
explicit estimate `Chebyshev.psi_sub_theta_lt_mul_of_two_mul_ten_pow_le` for `ψ - θ`.

This is the step of Bennett and Siksek's argument that passes from a character sum over primes,
weighted by `log p`, to the same sum weighted by the von Mangoldt function.

## Main results

* `Chebyshev.psi_sub_theta_sub_psi_sub_theta_half_lt`: the bound for `M`.
* `Chebyshev.lt_norm_sum_Ioc_vonMangoldt_smul_of_le_norm_sum_filter_prime`: the implication
  `‖P‖ ≥ (1 - 3 ε) k / 8 → ‖V‖ > 0.1239 k`, for coefficients in a real normed space.

## References

* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, §6, end of Case I, pp. 369–370.
-/

public section

open Finset Real
open scoped Chebyshev ArithmeticFunction.vonMangoldt

namespace Chebyshev

/-- **The prime-power mass of `(k / 2, k]`** (Bennett and Siksek, §6, end of Case I,
pp. 369–370). For `k ≥ 2 · 10 ^ 10`, the von Mangoldt mass
`M = (ψ(k) - θ(k)) - (ψ(k / 2) - θ(k / 2))` of the proper prime powers in `(k / 2, k]` is less than
`((1 - 3 ε) / 8 - 0.1239) k` with `ε = 0.002811`; the constant is `367 / 8000000`. -/
theorem psi_sub_theta_sub_psi_sub_theta_half_lt {k : ℝ} (hk : 2 * 10 ^ 10 ≤ k) :
    ψ k - θ k - (ψ (k / 2) - θ (k / 2)) < ((1 - 3 * 0.002811) / 8 - 0.1239) * k := by
  have h := psi_sub_theta_lt_mul_of_two_mul_ten_pow_le hk
  have hc : ((1 - 3 * 0.002811) / 8 - 0.1239 : ℝ) = 367 / 8000000 := by norm_num
  rw [hc]
  linarith [theta_le_psi (k / 2)]

/-- **Prime powers do not erase the character-sum margin** (Bennett and Siksek, §6, end of Case I,
pp. 369–370). Let `k ≥ 2 · 10 ^ 10` and let `b` have norm at most `1` at the proper prime powers
`k / 2 < n ≤ k`. If the sum `P` of `(log p) b(p)` over the primes `k / 2 < p ≤ k` has
`‖P‖ ≥ (1 - 3 ε) k / 8` with `ε = 0.002811`, then the sum `V` of `Λ(n) b(n)` over the integers
`k / 2 < n ≤ k` has `‖V‖ > 0.1239 k`. -/
theorem lt_norm_sum_Ioc_vonMangoldt_smul_of_le_norm_sum_filter_prime {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {b : ℕ → E} {k : ℝ}
    (hk : 2 * 10 ^ 10 ≤ k)
    (hb : ∀ n ∈ Ioc ⌊k / 2⌋₊ ⌊k⌋₊, ¬n.Prime → IsPrimePow n → ‖b n‖ ≤ 1)
    (hP : (1 - 3 * 0.002811) * k / 8 ≤
      ‖∑ p ∈ (Ioc ⌊k / 2⌋₊ ⌊k⌋₊).filter Nat.Prime, log p • b p‖) :
    0.1239 * k < ‖∑ n ∈ Ioc ⌊k / 2⌋₊ ⌊k⌋₊, Λ n • b n‖ := by
  have hk0 : (0 : ℝ) ≤ k := le_trans (by positivity) hk
  have h1 := norm_sum_Ioc_vonMangoldt_smul_sub_le (half_le_self hk0) hb
  have h2 := psi_sub_theta_sub_psi_sub_theta_half_lt hk
  have h3 := norm_sub_norm_le
    (∑ p ∈ (Ioc ⌊k / 2⌋₊ ⌊k⌋₊).filter Nat.Prime, log p • b p)
    (∑ n ∈ Ioc ⌊k / 2⌋₊ ⌊k⌋₊, Λ n • b n)
  rw [norm_sub_rev] at h3
  linarith

/-- The margin statement for complex coefficients of modulus at most `1` on all of `(k / 2, k]`,
with the weights written as products. -/
example {b : ℕ → ℂ} {k : ℝ} (hk : 2 * 10 ^ 10 ≤ k) (hb : ∀ n ∈ Ioc ⌊k / 2⌋₊ ⌊k⌋₊, ‖b n‖ ≤ 1)
    (hP : (1 - 3 * 0.002811) * k / 8 ≤
      ‖∑ p ∈ (Ioc ⌊k / 2⌋₊ ⌊k⌋₊).filter Nat.Prime, b p * (log p : ℂ)‖) :
    0.1239 * k < ‖∑ n ∈ Ioc ⌊k / 2⌋₊ ⌊k⌋₊, b n * (Λ n : ℂ)‖ := by
  have h := lt_norm_sum_Ioc_vonMangoldt_smul_of_le_norm_sum_filter_prime hk
    (fun n hn _ _ ↦ hb n hn)
    (by simpa only [Complex.real_smul, mul_comm (Complex.ofReal _)] using hP)
  simpa only [Complex.real_smul, mul_comm (Complex.ofReal _)] using h

end Chebyshev
