/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Complex.Log.UnitCircle

/-!
# The Fourier series of the first periodic Bernoulli function

* `TauCeti.tendsto_sum_Icc_sin_div_neg_bernoulliFun_one_fract` identifies the limit of
  the ordered sine sums as `-B₁({x})` off the integers.
* `TauCeti.inv_intCast_eq_integral_bernoulliFun_one_mul_exp` identifies the Fourier coefficients
  of `B₁`: `m⁻¹ = 2πi ∫₀¹ B₁(α) e^{2πimα} dα` for every integer `m`, including `m = 0`, where both
  sides vanish.
-/

public section

open scoped Topology Real

namespace TauCeti

/-- Away from integer arguments, the ordered partial sums of `sin(2πnx)/(nπ)` converge to
the negative of the first periodic Bernoulli function. -/
theorem tendsto_sum_Icc_sin_div_neg_bernoulliFun_one_fract {x : ℝ}
    (hx : x ∉ Set.range (Int.cast : ℤ → ℝ)) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
      Real.sin (n * (2 * Real.pi * x)) / (n * Real.pi))
      Filter.atTop (𝓝 (-bernoulliFun 1 (Int.fract x))) := by
  have hf : 0 < Int.fract x :=
    (Int.fract_nonneg x).lt_of_ne (Int.fract_ne_zero_iff.mpr hx).symm
  have hθ : 2 * Real.pi * Int.fract x ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨by positivity, mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one x)⟩
  have hsin (n : ℕ) : Real.sin ((n : ℝ) * (2 * Real.pi * x)) =
      Real.sin (n * (2 * Real.pi * Int.fract x)) := by
    conv_lhs => rw [← Int.fract_add_floor x]
    have hphase : (n : ℝ) * (2 * Real.pi * (Int.fract x + ↑⌊x⌋)) =
        n * (2 * Real.pi * Int.fract x) + (↑((n : ℤ) * ⌊x⌋) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [hphase, Real.sin_add_int_mul_two_pi]
  have h := (Real.tendsto_sum_Icc_sin_mul_div hθ).div_const Real.pi
  have hlimit : (Real.pi - 2 * Real.pi * Int.fract x) / 2 / Real.pi =
      -bernoulliFun 1 (Int.fract x) := by
    rw [bernoulliFun_one]
    field_simp [Real.pi_ne_zero]
    ring
  refine (h.congr fun N ↦ ?_).trans_eq (congrArg nhds hlimit)
  simp only [Finset.sum_div, div_div, hsin]

/-- The reciprocal of an integer is `2πi` times the Fourier coefficient of the first Bernoulli
function against `e^{2πimα}`, with the convention `0⁻¹ = 0`. -/
theorem inv_intCast_eq_integral_bernoulliFun_one_mul_exp (m : ℤ) :
    (m : ℂ)⁻¹ = 2 * π * Complex.I *
      ∫ α in (0 : ℝ)..1, (bernoulliFun 1 α : ℂ) * Complex.exp (2 * π * Complex.I * m * α) := by
  have h := bernoulliFourierCoeff_eq one_ne_zero (-m)
  rw [bernoulliFourierCoeff, AddCircle.fourierCoeffOn_eq_integral] at h
  simp only [neg_neg, AddCircle.fourier_coe_apply, sub_zero, div_one, one_smul, smul_eq_mul,
    Nat.factorial_one, Nat.cast_one, pow_one, Int.cast_neg, Complex.ofReal_one] at h
  simp_rw [mul_comm (bernoulliFun 1 _ : ℂ), h]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · field_simp

end TauCeti
