/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.Hankel

/-!
# The uniform bound `x^{1/2} |J_ν(x)| ≤ A` on the positive axis

For a complex order `ν` with `Re ν ≥ -1/2` the function `x ↦ x^{1/2} J_ν(x)` is bounded on
`(0, ∞)`. Near the origin `J_ν(x) = x^ν E_ν(x²)` with `E_ν` entire
(`Complex.besselJ_eq_cpow_mul_besselJEntire`), so `|J_ν(x)| ≤ C x^{Re ν}` on every bounded
interval `[0, T]`, and `x^{1/2 + Re ν}` stays bounded there because `1/2 + Re ν ≥ 0`. For large
`x`, `J_ν = (H⁽¹⁾_ν + H⁽²⁾_ν)/2`, and Hankel's expansions with no terms give
`H⁽¹⁾_ν(x), H⁽²⁾_ν(x) = O(x^{-1/2})`.

The hypothesis `Re ν ≥ -1/2` is needed: for `Re ν < -1/2` and `ν` not a negative integer,
`x^{1/2} |J_ν(x)|` grows like `x^{1/2 + Re ν}` as `x → 0⁺`.

## Main results

* `ContinuousAt.besselJ`: `J_ν ∘ g` is continuous where `g` is continuous with values in the slit
  plane.
* `Complex.exists_norm_besselJ_ofReal_le_mul_rpow`: `|J_ν(x)| ≤ C x^{Re ν}` on `[0, T]`.
* `Complex.exists_sqrt_mul_norm_besselJ_le`: `x^{1/2} |J_ν(x)| ≤ A` for all `x > 0`, when
  `Re ν ≥ -1/2`.

## References

* I. N. Sneddon, *The Use of Integral Transforms*, McGraw-Hill, 1972, (5-2-8), p. 301 (for real
  `ν`).
* B. Braams, `lean-SFIT`, file `SFIT/Hankel/Basic/Bessel.lean` (`exists_sqrt_mul_norm_besselJ_le`),
  <https://github.com/bjbraams/lean-SFIT>: the splitting of the positive axis is adapted from there,
  with the large-argument bound now taken from Hankel's expansions.
-/

public section

open Asymptotics Filter Set
open scoped Real

/-- If `g` is continuous at `x` and `g x` lies in the slit plane, then `y ↦ J_ν(g y)` is
continuous at `x`. -/
theorem ContinuousAt.besselJ {X : Type*} [TopologicalSpace X] {g : X → ℂ} {x : X}
    (hg : ContinuousAt g x) (ν : ℂ) (hx : g x ∈ Complex.slitPlane) :
    ContinuousAt (fun y ↦ Complex.besselJ ν (g y)) x :=
  (Complex.analyticAt_besselJ ν hx).continuousAt.comp hg

namespace Complex

/-- **Small-argument bound**: on every bounded interval `[0, T]` there is `C ≥ 0` with
`‖J_ν(x)‖ ≤ C x^{Re ν}`, for every complex order `ν` (with the real power `0 ^ 0 = 1`). -/
theorem exists_norm_besselJ_ofReal_le_mul_rpow (ν : ℂ) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ T → ‖besselJ ν x‖ ≤ C * x ^ ν.re := by
  have hcont : Continuous fun x : ℝ ↦ besselJEntire ν ((x : ℂ) ^ 2) :=
    (differentiable_besselJEntire ν).continuous.comp (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx hxT ↦ ?_⟩
  have hpow : ‖(x : ℂ) ^ ν‖ ≤ x ^ ν.re := (norm_cpow_le _ _).trans_eq <| by
    rw [arg_ofReal_of_nonneg hx, zero_mul, Real.exp_zero, div_one, norm_real,
      Real.norm_of_nonneg hx]
  rw [besselJ_eq_cpow_mul_besselJEntire, norm_mul, mul_comm (max C 0)]
  exact mul_le_mul hpow ((hC x ⟨hx, hxT⟩).trans (le_max_left _ _)) (norm_nonneg _)
    (Real.rpow_nonneg hx _)

/-- **The kernel bound of the Hankel transform**: for a complex order `ν` with `Re ν ≥ -1/2`
there is `A ≥ 0` with `√x ‖J_ν(x)‖ ≤ A` for every `x > 0`. For `Re ν < -1/2` and `ν` not a
negative integer no such bound holds, since `J_ν(x)` is of the exact order `x^{Re ν}` as
`x → 0⁺`. -/
theorem exists_sqrt_mul_norm_besselJ_le {ν : ℂ} (hν : -1 / 2 ≤ ν.re) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 < x → √x * ‖besselJ ν x‖ ≤ A := by
  -- Hankel's expansions with no terms: `H⁽¹⁾_ν(x) + H⁽²⁾_ν(x) = O(x^{-1/2})`
  have hO : (fun x : ℝ ↦ hankelH1 ν x + hankelH2 ν x) =O[atTop] fun x ↦ x ^ (-(1 / 2) : ℝ) := by
    simpa only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, Nat.cast_zero,
      neg_zero, zero_sub] using
      (isBigO_hankelH1_ofReal_sub_sum ν 0).add (isBigO_hankelH2_ofReal_sub_sum ν 0)
  obtain ⟨c, hc0, hc⟩ := hO.exists_pos
  obtain ⟨T, hT⟩ := eventually_atTop.1 hc.bound
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselJ_ofReal_le_mul_rpow ν T
  refine ⟨max (C * T ^ (ν.re + 1 / 2)) (c / 2),
    le_max_of_le_right (by positivity), fun x hx ↦ ?_⟩
  rw [Real.sqrt_eq_rpow]
  rcases le_or_gt x T with hxT | hxT
  · refine le_max_of_le_left ?_
    calc x ^ (1 / 2 : ℝ) * ‖besselJ ν x‖ ≤ x ^ (1 / 2 : ℝ) * (C * x ^ ν.re) := by
          gcongr
          exact hC x hx.le hxT
      _ = C * x ^ (ν.re + 1 / 2) := by rw [Real.rpow_add hx]; ring
      _ ≤ C * T ^ (ν.re + 1 / 2) := by
          gcongr
          linarith
  · refine le_max_of_le_right ?_
    have hb := hT x hxT.le
    rw [hankelH1_add_hankelH2, norm_mul, Real.norm_of_nonneg
      (Real.rpow_nonneg hx.le _), Complex.norm_ofNat] at hb
    calc x ^ (1 / 2 : ℝ) * ‖besselJ ν x‖ ≤ x ^ (1 / 2 : ℝ) * (c / 2 * x ^ (-(1 / 2) : ℝ)) := by
          gcongr
          linarith
      _ = c / 2 := by
          rw [mul_left_comm, ← Real.rpow_add hx]
          norm_num

end Complex
