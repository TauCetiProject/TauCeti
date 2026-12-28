/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Bulk
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator

/-!
# Primitives of Hermite functions in the bulk

The Hermite function `ψₖ` has size `k^(-1/4)` on the bulk `|x| ≤ c √(2k + 1)`, `c < 1`, an interval
of length of order `k^(1/2)`, but it oscillates there with frequency of order `k^(1/2)`, so that
its primitive has size `k^(-3/4)` only. The proof integrates the Hermite equation
`ψₖ'' = -q ψₖ`, `q(x) = 2k + 1 - x²`, by parts once: `∫₀ˣ ψₖ + ψₖ'(x) / q(x)` has derivative
`2 x ψₖ'(x) / q(x)²`, which the uniform bound of `ψₖ'`
(`TauCeti.exists_eventually_forall_sqrt_mul_hermiteFunction_sq_add_le`) controls.

## Main results

* `TauCeti.exists_eventually_forall_abs_integral_hermiteFunction_le`: for `c < 1` there is `C`
  with `|∫₀ˣ ψₖ| ≤ C (2k + 1)^(1/4) / (2k + 1)` for `|x| ≤ c √(2k + 1)` and `k` large.
-/

public section

open Real Filter Topology Set

namespace TauCeti

/-- The function `∫₀ˣ ψₖ + ψₖ'(x) / (2k + 1 - x²)` has derivative `2 x ψₖ'(x) / (2k + 1 - x²)²`:
the Hermite equation `ψₖ'' = -(2k + 1 - x²) ψₖ` cancels `ψₖ`. -/
private theorem hasDerivAt_integral_hermiteFunction_add {k : ℕ} {x : ℝ}
    (hx : 2 * (k : ℝ) + 1 - x ^ 2 ≠ 0) :
    HasDerivAt (fun x ↦ (∫ y in (0)..x, hermiteFunction k y) +
        deriv (hermiteFunction k) x / (2 * k + 1 - x ^ 2))
      (2 * x * deriv (hermiteFunction k) x / (2 * k + 1 - x ^ 2) ^ 2) x := by
  have hc := (contDiff_hermiteFunction k).continuous
  have hq : HasDerivAt (fun y : ℝ ↦ 2 * (k : ℝ) + 1 - y ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub (2 * (k : ℝ) + 1)
  refine ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add
      ((hasDerivAt_deriv_hermiteFunction k x).div hq hx)).congr_deriv ?_
  field_simp
  ring

/-- **The primitive of a Hermite function in the bulk.** For `c < 1` there is a constant `C` such
that `(2k + 1) |∫₀ˣ ψₖ| ≤ C (2k + 1)^(1/4)` for all `|x| ≤ c √(2k + 1)`, for all large `k`. -/
theorem exists_eventually_forall_abs_integral_hermiteFunction_le {c : ℝ} (hc : c < 1) :
    ∃ C, ∀ᶠ k : ℕ in atTop, ∀ x, |x| ≤ c * √(2 * k + 1) →
      (2 * k + 1) * |∫ y in (0)..x, hermiteFunction k y| ≤ C * √√(2 * k + 1) := by
  obtain ⟨C, hC⟩ := exists_eventually_forall_sqrt_mul_hermiteFunction_sq_add_le hc
  refine ⟨√C * (2 / (1 - c ^ 2) + 2 * c ^ 2 / (1 - c ^ 2) ^ 2), ?_⟩
  filter_upwards [hC] with k hk x hx
  set s : ℝ := 2 * k + 1 with hs
  have hs0 : 0 < s := by positivity
  have hs2 : √s ^ 2 = s := sq_sqrt hs0.le
  have hsq : 0 < √s := sqrt_pos.2 hs0
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hx) hsq
  have hv : 0 < 1 - c ^ 2 := by nlinarith
  -- on the bulk, `ψₖ'` is at most `B = √C s^(1/4)` and `q` is at least `(1 - c²) s`
  have hB {y : ℝ} (hy : |y| ≤ c * √s) : |deriv (hermiteFunction k) y| ≤ √C * √√s := by
    have h : deriv (hermiteFunction k) y ^ 2 / √s ≤ C :=
      (le_add_of_nonneg_left (by positivity)).trans (hk y hy)
    rw [← sqrt_mul' _ hsq.le]
    exact abs_le_sqrt ((div_le_iff₀ hsq).1 h)
  have hq {y : ℝ} (hy : |y| ≤ c * √s) : (1 - c ^ 2) * s ≤ s - y ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs, mul_pow, hs2] at h
    linarith
  have hq0 {y : ℝ} (hy : |y| ≤ c * √s) : 0 < s - y ^ 2 := (mul_pos hv hs0).trans_le (hq hy)
  have h0 : |(0 : ℝ)| ≤ c * √s := by simpa using mul_nonneg hc0 hsq.le
  have hquot {y : ℝ} (hy : |y| ≤ c * √s) :
      |deriv (hermiteFunction k) y / (s - y ^ 2)| ≤ √C * √√s / ((1 - c ^ 2) * s) := by
    rw [abs_div, abs_of_pos (hq0 hy)]
    exact div_le_div₀ (by positivity) (hB hy) (mul_pos hv hs0) (hq hy)
  have hJ := (convex_Icc (-(c * √s)) (c * √s)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 2 * (c * √s) * (√C * √√s) / ((1 - c ^ 2) * s) ^ 2)
    (fun y hy ↦ (hasDerivAt_integral_hermiteFunction_add (k := k)
      (hq0 (abs_le.2 hy)).ne').hasDerivWithinAt) (fun y hy ↦ ?_) (abs_le.1 h0) (abs_le.1 hx)
  swap
  · have hy' := abs_le.2 hy
    rw [norm_div, norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_two, abs_of_pos (hq0 hy')]
    exact div_le_div₀ (by positivity) (by gcongr; exact hB hy') (by positivity)
      (pow_le_pow_left₀ (by positivity) (hq hy') 2)
  simp only [intervalIntegral.integral_same, zero_add, sub_zero, Real.norm_eq_abs, ← hs] at hJ
  set I := ∫ y in (0)..x, hermiteFunction k y
  have hI : |I| ≤ 2 * (c * √s) * (√C * √√s) / ((1 - c ^ 2) * s) ^ 2 * (c * √s) +
      √C * √√s / ((1 - c ^ 2) * s) + √C * √√s / ((1 - c ^ 2) * s) := by
    have hJ' := hJ.trans (mul_le_mul_of_nonneg_left hx (by positivity))
    have h1 := abs_le.1 hJ'
    have h2 := abs_le.1 (hquot hx)
    have h3 := abs_le.1 (hquot h0)
    exact abs_le.2 ⟨by linarith [h1.1, h2.2, h3.1], by linarith [h1.2, h2.1, h3.2]⟩
  refine (mul_le_mul_of_nonneg_left hI hs0.le).trans_eq ?_
  rw [show 2 * (c * √s) * (√C * √√s) / ((1 - c ^ 2) * s) ^ 2 * (c * √s) =
    2 * c ^ 2 * √s ^ 2 * (√C * √√s) / ((1 - c ^ 2) * s) ^ 2 by ring, hs2]
  field_simp
  ring

end TauCeti
