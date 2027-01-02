/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Orthonormal translates of a square-integrable function

By Plancherel's theorem, the inner product of two translates of functions `f, g ∈ L²` is the
integral of `⟪𝓕 f, 𝓕 g⟫` against a character. Hence the integer translates of `f ∈ L²(ℝ)` are
orthonormal exactly when `∫ exp(2πinξ) ‖𝓕 f ξ‖² dξ` is `1` for `n = 0` and `0` for every other
integer `n`. This is how orthonormality of the translates of a scaling function is checked.

## Main statements

* `MeasureTheory.Lp.inner_translateLp_translateLp`: the inner product of two translates.
* `MeasureTheory.Lp.orthonormal_translateLp_intCast_iff`: the integer translates of `f ∈ L²(ℝ)` are
  orthonormal if and only if `‖𝓕 f‖²` has the Fourier integrals `δ_{n,0}` at the integers.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its
  Applications 32, North-Holland, 2003, §2.6.
-/

public section

open Real
open scoped FourierTransform RealInnerProductSpace InnerProductSpace

namespace MeasureTheory.Lp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- The inner product in `L²` of the translates `f(· + a)` and `g(· + b)` is the integral of
`⟪𝓕 f, 𝓕 g⟫` against the character of frequency `b - a`. -/
theorem inner_translateLp_translateLp (a b : E) (f g : Lp F 2 (volume : Measure E)) :
    ⟪volume.translateLp 2 a f, volume.translateLp 2 b g⟫_ℂ =
      ∫ ξ, (𝐞 ⟪b - a, ξ⟫ : ℂ) * ⟪𝓕 f ξ, 𝓕 g ξ⟫_ℂ := by
  rw [← inner_fourier_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourier_translateLp a f, coeFn_fourier_translateLp b g] with ξ hf hg
  rw [hf, hg, inner_smul_left, inner_smul_right, ← mul_assoc, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_sub_left,
    neg_add_eq_sub]

/-- The integer translates `f(· - k)` of `f ∈ L²(ℝ)` are orthonormal if and only if
`∫ exp(2πinξ) ‖𝓕 f ξ‖² dξ` is `1` for `n = 0` and `0` for every other integer `n`. -/
theorem orthonormal_translateLp_intCast_iff (f : Lp F 2 (volume : Measure ℝ)) :
    Orthonormal ℂ (fun k : ℤ ↦ volume.translateLp 2 (-(k : ℝ)) f) ↔
      ∀ n : ℤ, ∫ ξ, (𝐞 (n * ξ) : ℂ) * (‖𝓕 f ξ‖ ^ 2 : ℝ) = if n = 0 then 1 else 0 := by
  have key (k l : ℤ) : ⟪volume.translateLp 2 (-(k : ℝ)) f, volume.translateLp 2 (-(l : ℝ)) f⟫_ℂ =
      ∫ ξ, (𝐞 ((k - l : ℤ) * ξ) : ℂ) * (‖𝓕 f ξ‖ ^ 2 : ℝ) := by
    rw [inner_translateLp_translateLp]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have h : ⟪-(l : ℝ) - -(k : ℝ), ξ⟫ = (k - l : ℤ) * ξ := by
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    simp only [inner_self_eq_norm_sq_to_K, h]
    norm_cast
  classical
  rw [orthonormal_iff_ite]
  simp_rw [key]
  refine ⟨fun h n ↦ by simpa using h n 0, fun h k l ↦ ?_⟩
  rw [h (k - l)]
  simp only [sub_eq_zero]

end MeasureTheory.Lp
