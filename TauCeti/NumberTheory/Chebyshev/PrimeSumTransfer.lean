/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev

/-!
# Passing asymptotics between von Mangoldt sums and prime sums

Two Chebyshev transfers for complex coefficients, each moving an asymptotic `A x + o(x)` along a
difference that is `o(x)` by Mathlib's Chebyshev estimates:

* the proper prime powers `p ^ k`, `k ≥ 2`, up to `x` carry von Mangoldt weight
  `ψ(x) - θ(x) = o(x)` (`Chebyshev.isLittleO_psi_sub_theta_id`), so coefficients dominated by
  `C Λ(n)` have the same asymptotic over all `n ≤ x` and over the primes `p ≤ x`;
* `π(x) log x - θ(x) = o(x)` (`Chebyshev.isLittleO_primeCounting_mul_log_sub_theta`), so for
  coefficients bounded at the primes the weight `log p` may be replaced by `log x`.

## Main results

* `TauCeti.tendsto_sum_primesLE_div_of_tendsto_sum_Icc_div`: for coefficients dominated by
  `C Λ(n)`, an asymptotic `A x + o(x)` for the partial sums passes to the sums over the primes.
* `TauCeti.tendsto_sum_primesLE_mul_log_div_of_tendsto_sum_primesLE_log_mul_div`: for bounded
  coefficients at the primes, `∑_{p ≤ x} log p · a p = A x + o(x)` gives
  `∑_{p ≤ x} a p = A x / log x + o(x / log x)`.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, §24.2.
-/

public section

open Filter Finset Chebyshev
open scoped Topology Chebyshev ArithmeticFunction.vonMangoldt

namespace TauCeti

/-- **Removing the proper prime powers.** If `‖f n‖ ≤ C Λ(n)` and the partial sums of `f` are
`A x + o(x)`, then so are its partial sums over the primes: the proper prime powers up to `x`
contribute at most `C (ψ(x) - θ(x)) = o(x)`. -/
theorem tendsto_sum_primesLE_div_of_tendsto_sum_Icc_div {f : ℕ → ℂ} {C : ℝ} {A : ℂ}
    (hf : ∀ n, ‖f n‖ ≤ C * Λ n)
    (h : Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, f n) / x) atTop (𝓝 A)) :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) / x) atTop (𝓝 A) := by
  have hnp : Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊ with ¬ n.Prime, f n) / x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (mul_zero C ▸ (isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero).const_mul C)
    filter_upwards [eventually_gt_atTop 0] with x hx
    -- the sum over `Icc 1 ⌊x⌋₊` of the non-primes is the sum defining `ψ(x) - θ(x)`
    have hψθ : C * ((ψ - θ) x / id x) = (∑ n ∈ Icc 1 ⌊x⌋₊ with ¬ n.Prime, C * Λ n) / x := by
      rw [Pi.sub_apply, psi_sub_theta_eq_sum_not_prime, ← Finset.Icc_add_one_left_eq_Ioc]
      simp [← mul_div_assoc, mul_sum]
    rw [hψθ, norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le]
    gcongr
    exact (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ hf n)
  have hfilter (N : ℕ) : {n ∈ Icc 1 N | n.Prime} = Nat.primesLE N := by
    ext n
    simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.one_lt.le, h.1⟩, h.2⟩⟩
  refine (sub_zero A ▸ h.sub hnp).congr fun x ↦ ?_
  rw [← sub_div, ← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime, add_sub_cancel_right,
    hfilter]

/-- **Replacing `log p` by `log x`.** If `‖a p‖ ≤ C` at the primes and
`∑_{p ≤ x} log p · a p = A x + o(x)`, then `∑_{p ≤ x} a p = A x / log x + o(x / log x)`: the
difference `∑_{p ≤ x} a p (log x - log p)` is at most `C (π(x) log x - θ(x)) = o(x)`. -/
theorem tendsto_sum_primesLE_mul_log_div_of_tendsto_sum_primesLE_log_mul_div {a : ℕ → ℂ} {C : ℝ}
    {A : ℂ} (ha : ∀ p, p.Prime → ‖a p‖ ≤ C)
    (h : Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log p : ℂ) * a p) / x) atTop
      (𝓝 A)) :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, a p) * (Real.log x : ℂ) / x) atTop (𝓝 A) := by
  have hlog : Tendsto (fun x : ℝ ↦ ((∑ p ∈ Nat.primesLE ⌊x⌋₊, a p) * (Real.log x : ℂ) -
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log p : ℂ) * a p) / x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (mul_zero C ▸ (isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero).const_mul C)
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hle (p : ℕ) (hp : p ∈ Nat.primesLE ⌊x⌋₊) : Real.log p ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos)
        ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le (by linarith)))
    -- `π(x) log x - θ(x)` is the sum of the gaps `log x - log p` over the primes `p ≤ x`
    have hπθ : C * ((Nat.primeCounting ⌊x⌋₊ * Real.log x - θ x) / id x) =
        C * (#(Nat.primesLE ⌊x⌋₊) * Real.log x - ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p) / x := by
      rw [← Nat.primesLE_card_eq_primeCounting, theta_eq_sum_primesLE, id, mul_div_assoc]
    rw [hπθ, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    gcongr
    calc ‖(∑ p ∈ Nat.primesLE ⌊x⌋₊, a p) * (Real.log x : ℂ) -
          ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log p : ℂ) * a p‖
        = ‖∑ p ∈ Nat.primesLE ⌊x⌋₊, a p * ((Real.log x - Real.log p : ℝ) : ℂ)‖ := by
          rw [sum_mul, ← sum_sub_distrib]
          congr 1
          refine sum_congr rfl fun p _ ↦ ?_
          push_cast
          ring
      _ ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, C * (Real.log x - Real.log p) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun p hp ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hle p hp))]
          exact mul_le_mul_of_nonneg_right (ha p (Nat.prime_of_mem_primesLE hp))
            (sub_nonneg.mpr (hle p hp))
      _ = C * (#(Nat.primesLE ⌊x⌋₊) * Real.log x - ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p) := by
          rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  refine (add_zero A ▸ h.add hlog).congr fun x ↦ ?_
  rw [← add_div, add_sub_cancel]

end TauCeti
