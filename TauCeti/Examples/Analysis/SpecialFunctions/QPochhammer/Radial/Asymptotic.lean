/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.ClosedDisc
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Radial.Asymptotic

/-!
# The radial asymptotics of the q-Pochhammer product at `x = -1`

At `n = 1` and `x = -1` the theorem
`IsPrimitiveRoot.tendsto_tprod_one_sub_mul_pow_zpow_neg` says that
`(∏_{k ≥ 0} (1 + exp (-ε) ^ k))⁻¹ exp (π ^ 2 / (12 ε))` tends to `1 / √2` as `ε → 0⁺`, since
`Li₂(-1) = -π ^ 2 / 12`. The limit would be `√2` if the half power `(1 - x ^ n) ^ (-n / 2)` had the
opposite sign in its exponent.
-/

open Filter TauCeti TauCeti.Polylog
open scoped Topology

example : Tendsto (fun ε : ℝ ↦
    (∏' k : ℕ, (1 + (Real.exp (-ε) : ℂ) ^ k))⁻¹ * Complex.exp (Real.pi ^ 2 / (12 * ε)))
    (𝓝[>] 0) (𝓝 (1 / √2 : ℝ)) := by
  have h := (IsPrimitiveRoot.one (M := ℂ)).tendsto_tprod_one_sub_mul_pow_zpow_neg (x := -1)
    (by norm_num [Complex.mem_slitPlane_iff])
  have hval : cyclicDilog 1 (1 : ℂ) (-1) * (1 - (-1) ^ 1) ^ (-((1 : ℕ) / 2) : ℂ) =
      (1 / √2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg zero_le_two, Complex.ofReal_cpow zero_le_two]
    norm_num [cyclicDilog_eq_prod]
  rw [hval] at h
  refine h.congr fun ε ↦ ?_
  rw [pow_one, polylog_two_neg_one, div_eq_mul_inv, ← Complex.exp_neg]
  congr 1
  · simp
  · congr 1
    rw [neg_div, neg_neg, div_div]
