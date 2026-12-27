/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# The principal logarithm of `1 - ζ` for a root of unity `ζ`

For a complex root of unity `ζ ≠ 1`, the principal logarithm of `1 - ζ` has real part
`log ‖1 - ζ‖` and, writing `ζ = exp (2 π i x)`, imaginary part `π (⟨x⟩ - 1/2)`, where `⟨x⟩` is the
fractional part. This file records both parts in the form in which they enter weighted sums
`∑_{r < m} r Log (1 - ζ ^ r)`, such as the exponent of the Dedekind phase.

## Main results

* `Complex.arg_one_sub_exp_two_pi_mul_I`: `arg (1 - exp (2 π i x)) = π (⟨x⟩ - 1/2)` when `x` is not
  an integer.
* `IsPrimitiveRoot.sum_mul_log_norm_one_sub_pow`: for a primitive `m`-th root of unity `ζ`,
  `∑_{r < m} r log ‖1 - ζ ^ r‖ = (m / 2) log m`.
-/

public section

open Finset
open scoped Real

namespace Complex

/-- For a real number `x` that is not an integer, the argument of `1 - exp (2 π i x)` is
`π (⟨x⟩ - 1/2)`, where `⟨x⟩ = Int.fract x` is the fractional part of `x`. This is
`Complex.arg_one_sub_exp_mul_I` at the angle `2 π ⟨x⟩ ∈ (0, 2π)`. -/
theorem arg_one_sub_exp_two_pi_mul_I {x : ℝ} (hx : Int.fract x ≠ 0) :
    arg (1 - exp (2 * π * I * x)) = π * (Int.fract x - 1 / 2) := by
  have hexp : exp (2 * π * I * x) = exp ((2 * π * Int.fract x : ℝ) * I) := by
    have h : 2 * π * I * x = (2 * π * Int.fract x : ℝ) * I + (⌊x⌋ : ℂ) * (2 * π * I) := by
      rw [Int.fract]
      push_cast
      ring
    rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hpos : 0 < Int.fract x := (Int.fract_nonneg x).lt_of_ne (Ne.symm hx)
  have hlt := Int.fract_lt_one x
  rw [hexp, arg_one_sub_exp_mul_I ⟨mul_pos Real.two_pi_pos hpos, by nlinarith [Real.pi_pos]⟩]
  ring

end Complex

/-- For a primitive `m`-th root of unity `ζ`, `∑_{r < m} r log ‖1 - ζ ^ r‖ = (m / 2) log m`.
The substitution `r ↦ m - r` preserves `‖1 - ζ ^ r‖`, so twice the sum is
`m ∑_{0 < r < m} log ‖1 - ζ ^ r‖ = m log m`, by `IsPrimitiveRoot.prod_one_sub_pow_eq_order`. -/
theorem IsPrimitiveRoot.sum_mul_log_norm_one_sub_pow {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) :
    ∑ r ∈ range m, r * Real.log ‖1 - ζ ^ r‖ = m * Real.log m / 2 := by
  rcases m with _ | n
  · simp
  set L : ℕ → ℝ := fun k ↦ Real.log ‖1 - ζ ^ (k + 1)‖ with hL
  -- The reflection `k ↦ n - 1 - k` of the shifted index preserves `L`.
  have hsymm (k : ℕ) (hk : k ∈ range n) : L (n - 1 - k) = L k := by
    have hk := mem_range.1 hk
    have hmul : ζ ^ (k + 1) * ζ ^ (n - 1 - k + 1) = 1 := by
      rw [← pow_add, show k + 1 + (n - 1 - k + 1) = n + 1 by omega, hζ.pow_eq_one]
    have hnorm : ‖ζ ^ (k + 1)‖ = 1 := by
      rw [norm_pow, hζ.norm'_eq_one (Nat.succ_ne_zero n), one_pow]
    simp only [hL]
    congr 1
    calc ‖1 - ζ ^ (n - 1 - k + 1)‖ = ‖ζ ^ (k + 1)‖ * ‖1 - ζ ^ (n - 1 - k + 1)‖ := by
          rw [hnorm, one_mul]
      _ = ‖1 - ζ ^ (k + 1)‖ := by rw [← norm_mul, mul_sub, mul_one, hmul, norm_sub_rev]
  have hprod : ∑ k ∈ range n, L k = Real.log (n + 1) := by
    have hne (k : ℕ) (hk : k ∈ range n) : ‖1 - ζ ^ (k + 1)‖ ≠ 0 := by
      rw [norm_ne_zero_iff, sub_ne_zero]
      exact (hζ.pow_ne_one_of_pos_of_lt k.succ_ne_zero (by simpa using hk)).symm
    rw [hL, ← Real.log_prod hne, ← norm_prod, hζ.prod_one_sub_pow_eq_order]
    norm_cast
  rw [sum_range_succ', Nat.cast_zero, zero_mul, add_zero]
  have hrefl := sum_range_reflect (fun k ↦ ((k + 1 : ℕ) : ℝ) * L k) n
  have htwo : ∑ k ∈ range n, ((k + 1 : ℕ) : ℝ) * L k +
      ∑ k ∈ range n, ((n - 1 - k + 1 : ℕ) : ℝ) * L (n - 1 - k) =
        (n + 1) * ∑ k ∈ range n, L k := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' := mem_range.1 hk
    rw [hsymm k hk, ← add_mul]
    congr 1
    exact_mod_cast (show k + 1 + (n - 1 - k + 1) = n + 1 by omega)
  rw [hrefl, hprod] at htwo
  simp only [hL] at htwo ⊢
  push_cast at htwo ⊢
  linarith
