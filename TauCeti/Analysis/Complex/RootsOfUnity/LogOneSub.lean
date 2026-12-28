/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Algebra.Ring.CyclicDilog.Basic

/-!
# The real part of the logarithm of `1 - ζ` for a root of unity `ζ`

For a complex root of unity `ζ ≠ 1`, the principal logarithm of `1 - ζ` has real part
`log ‖1 - ζ‖`. This file records the weighted sum `∑_{r < m} r log ‖1 - ζ ^ r‖` over the powers
of a primitive `m`-th root of unity, the real part of the weighted sum `∑_{r < m} r Log (1 - ζ ^ r)`
that enters the exponent of the Dedekind phase.

## Main results

* `IsPrimitiveRoot.sum_mul_log_norm_one_sub_pow`: for a primitive `m`-th root of unity `ζ`,
  `∑_{r < m} r log ‖1 - ζ ^ r‖ = (m / 2) log m`.

## Implementation notes

The sum is `log ‖D_ζ(1)‖` for the cyclic dilogarithm `D_ζ(1) = ∏_{r < m} (1 - ζ ^ r) ^ r`
(`TauCeti.cyclicDilog`), and `‖D_ζ(1)‖ ^ 2 = m ^ m` by `TauCeti.cyclicDilog_one_sq`.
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
