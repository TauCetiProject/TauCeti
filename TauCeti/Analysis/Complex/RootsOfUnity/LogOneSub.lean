/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Algebra.Ring.CyclicDilog.Basic
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Distribution
import TauCeti.RingTheory.RootsOfUnity.Averaging

/-!
# Weighted sums of logarithms of `1 - ζ ^ r w` for a root of unity `ζ`

For a primitive `m`-th root of unity `ζ` and `w ^ m ≠ 1`, the weighted sum
`∑_{r < m} r Log (1 - ζ ^ r w)` of principal logarithms is a logarithm of the cyclic dilogarithm
`D_ζ(w) = ∏_{r < m} (1 - ζ ^ r w) ^ r` (`TauCeti.cyclicDilog`). This file records how the sum
changes if `w` is multiplied by a power of `ζ`.

For a complex root of unity `ζ ≠ 1`, the principal logarithm of `1 - ζ` has real part
`log ‖1 - ζ‖`. This file also records the weighted sum `∑_{r < m} r log ‖1 - ζ ^ r‖` over the powers
of a primitive `m`-th root of unity, the real part of the weighted sum `∑_{r < m} r Log (1 - ζ ^ r)`
that enters the exponent of the Dedekind phase.

## Main results

* `IsPrimitiveRoot.sum_mul_log_norm_one_sub_pow`: for a primitive `m`-th root of unity `ζ`,
  `∑_{r < m} r log ‖1 - ζ ^ r‖ = (m / 2) log m`.
* `IsPrimitiveRoot.sum_mul_log_one_sub_pow_mul_mul`,
  `IsPrimitiveRoot.sum_mul_log_one_sub_pow_mul_pow_mul`: the change of
  `∑_{r < m} r Log (1 - ζ ^ r w)` if `w` is replaced by `ζ w` or by `ζ ^ k w`.

## Implementation notes

The sum of the real parts is `log ‖D_ζ(1)‖` for the cyclic dilogarithm
`D_ζ(1) = ∏_{r < m} (1 - ζ ^ r) ^ r` (`TauCeti.cyclicDilog`), and `‖D_ζ(1)‖ ^ 2 = m ^ m` by
`TauCeti.cyclicDilog_one_sq`.
-/

public section

open Finset

/-- For a primitive `m`-th root of unity `ζ`, `∑_{r < m} r log ‖1 - ζ ^ r‖ = (m / 2) log m`. -/
theorem IsPrimitiveRoot.sum_mul_log_norm_one_sub_pow {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) :
    ∑ r ∈ range m, r * Real.log ‖1 - ζ ^ r‖ = m * Real.log m / 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  set D := TauCeti.cyclicDilog m ζ 1
  have hD : D = ∏ r ∈ range m, (1 - ζ ^ r) ^ r := by
    simp [D, TauCeti.cyclicDilog_eq_prod]
  have hD0 : ∏ r ∈ range m, (1 - ζ ^ r) ^ r ≠ 0 := hD ▸ TauCeti.cyclicDilog_one_ne_zero hζ
  have hne : ∀ r ∈ range m, ‖(1 - ζ ^ r) ^ r‖ ≠ 0 := fun r hr ↦
    norm_ne_zero_iff.2 (prod_ne_zero_iff.1 hD0 r hr)
  -- The weighted sum is `log ‖D_ζ(1)‖`.
  have hlog : ∑ r ∈ range m, r * Real.log ‖1 - ζ ^ r‖ = Real.log ‖D‖ := by
    simp_rw [← Real.log_pow, ← norm_pow]
    rw [← Real.log_prod hne, ← norm_prod, hD]
  -- `‖D_ζ(1)‖ ^ 2 = m ^ m`.
  have hsq : ‖D‖ ^ 2 = (m : ℝ) ^ m := by
    rw [← norm_pow, TauCeti.cyclicDilog_one_sq hζ]
    simp [hζ.norm'_eq_one hm]
  have h := congrArg Real.log hsq
  rw [Real.log_pow, Real.log_pow] at h
  rw [hlog]
  push_cast at h
  linarith

/-- **Cyclic root shift of the logarithm of the cyclic dilogarithm.** Replacing `w` by `ζ w` in
`∑_{r < m} r Log (1 - ζ ^ r w)` adds `m Log (1 - w) - Log (1 - w ^ m)`. This is the logarithmic form
of `IsPrimitiveRoot.one_sub_pow_mul_cyclicDilog_mul`, for principal logarithms. -/
theorem IsPrimitiveRoot.sum_mul_log_one_sub_pow_mul_mul {ζ w : ℂ} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hw : w ^ m ≠ 1) :
    ∑ r ∈ range m, r * Complex.log (1 - ζ ^ r * (ζ * w)) =
      ∑ r ∈ range m, r * Complex.log (1 - ζ ^ r * w) + m * Complex.log (1 - w) -
        Complex.log (1 - w ^ m) := by
  have hD := TauCeti.sum_range_succ_nsmul_pow_succ_of_pow_eq_one hζ.pow_eq_one
    fun z ↦ Complex.log (1 - z * w)
  simp only [succ_nsmul, sum_add_distrib, nsmul_eq_mul, one_mul,
    TauCeti.sum_range_pow_succ_of_pow_eq_one hζ.pow_eq_one fun z ↦ Complex.log (1 - z * w)] at hD
  have hrot (r : ℕ) : ζ ^ r * (ζ * w) = ζ ^ (r + 1) * w := by ring
  rw [hζ.log_one_sub_pow hw]
  simpa only [hrot] using eq_sub_of_add_eq hD

/-- **Iterated cyclic root shift of the logarithm of the cyclic dilogarithm.** Replacing `w` by
`ζ ^ k w` in `∑_{r < m} r Log (1 - ζ ^ r w)` adds
`m ∑_{j < k} Log (1 - ζ ^ j w) - k Log (1 - w ^ m)`. -/
theorem IsPrimitiveRoot.sum_mul_log_one_sub_pow_mul_pow_mul {ζ w : ℂ} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hw : w ^ m ≠ 1) (k : ℕ) :
    ∑ r ∈ range m, r * Complex.log (1 - ζ ^ r * (ζ ^ k * w)) =
      ∑ r ∈ range m, r * Complex.log (1 - ζ ^ r * w) +
        m * ∑ j ∈ range k, Complex.log (1 - ζ ^ j * w) - k * Complex.log (1 - w ^ m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hwk : (ζ ^ k * w) ^ m = w ^ m := by
      rw [mul_pow, pow_right_comm, hζ.pow_eq_one, one_pow, one_mul]
    rw [pow_succ', mul_assoc, hζ.sum_mul_log_one_sub_pow_mul_mul (hwk ▸ hw), ih, hwk,
      sum_range_succ]
    push_cast
    ring
