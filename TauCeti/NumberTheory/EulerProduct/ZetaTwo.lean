/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# The Euler product of `ζ(2)` over the reals

Euler's product formula for `ζ(2) = ∑ n⁻² = π² / 6` (`hasSum_zeta_two`) gives
`∏ₚ (1 - 1/p²) = 6/π²`, the product over all primes. This is the probability that an integer is
squarefree, or that two integers are coprime, and it is the shape of the Euler products of local
densities that are `1 - 1/p²` at almost every prime.

Mathlib states the Euler product of the Riemann zeta function over `ℂ`
(`riemannZeta_eulerProduct_hasProd`). The real form here is obtained directly from the
completely multiplicative function `n ↦ 1/n²` on `ℝ`.

## Main results

* `TauCeti.hasProd_one_sub_one_div_prime_sq`: the product over the primes of `1 - 1/p²` is
  `6/π²`.
* `TauCeti.tprod_one_sub_one_div_prime_sq`: the same as an equality of `tprod`.
* `TauCeti.six_div_pi_sq_lt_prod_one_sub_one_div_prime_sq`: every finite partial product exceeds
  `6/π²`.
-/

public section

open Real

namespace TauCeti

/-- **Euler's product for `1/ζ(2)`.** The product over all primes of `1 - 1/p²` converges to
`6/π²`. -/
theorem hasProd_one_sub_one_div_prime_sq :
    HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℝ) ^ 2) (6 / π ^ 2) := by
  -- The completely multiplicative function `n ↦ 1/n²`, which vanishes at `0`.
  let f : ℕ →*₀ ℝ :=
    { toFun n := 1 / (n : ℝ) ^ 2
      map_zero' := by simp
      map_one' := by simp
      map_mul' m n := by push_cast; ring }
  have hf (n : ℕ) : f n = 1 / (n : ℝ) ^ 2 := (rfl)
  have hsum : Summable (‖f ·‖) := by
    simpa [hf, abs_of_nonneg] using hasSum_zeta_two.summable
  have H := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum
  rw [funext hf, hasSum_zeta_two.tsum_eq] at H
  simpa [hf] using H.inv₀ (by positivity)

/-- **Euler's product for `1/ζ(2)`.** The product over all primes of `1 - 1/p²` is `6/π²`. -/
theorem tprod_one_sub_one_div_prime_sq :
    ∏' p : Nat.Primes, (1 - 1 / (p : ℝ) ^ 2) = 6 / π ^ 2 :=
  hasProd_one_sub_one_div_prime_sq.tprod_eq

/-- **The finite products of `1 - 1/p²` exceed `6/π²`.** The product over any finite set of primes
is strictly larger than the product over all primes, since every factor lies strictly between `0`
and `1`. -/
theorem six_div_pi_sq_lt_prod_one_sub_one_div_prime_sq {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) : 6 / π ^ 2 < ∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2) := by
  have hfac (p : Nat.Primes) : 0 < 1 - 1 / (p : ℝ) ^ 2 ∧ 1 - 1 / (p : ℝ) ^ 2 < 1 := by
    have hp : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
    have h : 1 / (p : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ hp two_ne_zero)
    exact ⟨sub_pos.mpr h, sub_lt_self _ (by positivity)⟩
  set f : Nat.Primes → ℝ := fun p ↦ 1 - 1 / (p : ℝ) ^ 2
  have hanti : Antitone fun t : Finset Nat.Primes ↦ ∏ p ∈ t, f p := fun t u htu ↦
    Finset.prod_le_prod_of_subset_of_le_one₀ htu (fun p _ ↦ (hfac p).1.le)
      fun p _ _ ↦ (hfac p).2.le
  -- some prime `q` lies outside `s`, and the full product is at most the one over `insert q s`
  let t : Finset Nat.Primes := s.subtype Nat.Prime
  have ht : ∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2) = ∏ p ∈ t, f p :=
    (Finset.prod_subtype_of_mem (fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ 2) hs).symm
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset t
  have hlim := hasProd_one_sub_one_div_prime_sq
  rw [HasProd, SummationFilter.unconditional_filter] at hlim
  calc 6 / π ^ 2 ≤ ∏ p ∈ insert q t, f p := hanti.le_of_tendsto hlim _
    _ < ∏ p ∈ t, f p := by
        rw [Finset.prod_insert hq]
        exact mul_lt_of_lt_one_left (Finset.prod_pos fun p _ ↦ (hfac p).1) (hfac q).2
    _ = _ := ht.symm

end TauCeti
