/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.UniformOn
public import TauCeti.Analysis.Fourier.BooleanCube.Walsh
public import TauCeti.MeasureTheory.Group.Convolution.Power
import Mathlib.MeasureTheory.Group.IntegralConvolution
import TauCeti.Analysis.Fourier.BooleanCube.Plancherel
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Fourier analysis of measures on the Boolean cube

The *Fourier coefficient* of a measure `ν` on the Boolean cube `ι → ZMod 2` at a set `S` of
coordinates is the integral `∫ x, walsh S x ∂ν` of the Walsh character of `S`. Walsh characters are
multiplicative, so convolution of measures multiplies the coefficients, and the `t`-th convolution
power raises them to the power `t`. By Parseval's identity, the squared `ℓ²` distance of a
probability measure to the uniform law is the sum of its squared coefficients at the nonempty sets,
and by the Cauchy–Schwarz inequality this sum bounds the squared total variation distance. This is
the upper bound lemma of Diaconis and Shahshahani with the characters of the cube made explicit; for
a general finite group see `MeasureTheory.Measure.four_mul_sq_tvDist_div_two_le_re_plancherelSum`.

## Main results

* `TauCeti.integral_walsh_conv`, `TauCeti.integral_walsh_convolutionPower`: the coefficients of a
  convolution and of a convolution power.
* `TauCeti.integral_walsh_uniformOn_univ`: the coefficients of the uniform law.
* `TauCeti.card_mul_sum_sq_sub_inv_card_eq_sum_sq_integral_walsh`: **Plancherel's identity**
  `2 ^ n * ∑ x, (ν {x} - 2 ^ (-n)) ^ 2 = ∑ S ≠ ∅, (∫ x, walsh S x ∂ν) ^ 2`.
* `TauCeti.four_mul_sq_tvDist_div_two_le_sum_sq_integral_walsh`: the **upper bound lemma** on the
  cube.

## References

* P. Diaconis, *Group representations in probability and statistics*, IMS Lecture Notes 11
  (1988), Chapter 3.
* L. Saloff-Coste, *Random walks on finite groups*, in H. Kesten (ed.), *Probability on discrete
  structures*, Encyclopaedia Math. Sci. 110, Springer, 2004, pp. 263–346.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace TauCeti

variable {ι : Type*}

section Finite

variable [Finite ι]

/-- Convolution of measures on the Boolean cube multiplies their Fourier coefficients. -/
theorem integral_walsh_conv (μ ν : Measure (ι → ZMod 2)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S : Finset ι) :
    ∫ x, walsh S x ∂(μ ∗ ν) = (∫ x, walsh S x ∂μ) * ∫ x, walsh S x ∂ν := by
  rw [integral_conv .of_finite]
  simp only [walsh_add, integral_const_mul, integral_mul_const]

/-- The Fourier coefficients of a convolution power on the Boolean cube are the powers of the
Fourier coefficients. -/
theorem integral_walsh_convolutionPower (μ : Measure (ι → ZMod 2)) [IsFiniteMeasure μ]
    (S : Finset ι) (t : ℕ) :
    ∫ x, walsh S x ∂(μ.convolutionPower t) = (∫ x, walsh S x ∂μ) ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Measure.convolutionPower_succ, integral_walsh_conv, ih, pow_succ]

/-- The Fourier coefficients of the uniform law on the Boolean cube vanish at the nonempty sets of
coordinates. -/
theorem integral_walsh_uniformOn_univ [DecidableEq ι] (S : Finset ι) :
    ∫ x, walsh S x ∂(uniformOn (Set.univ : Set (ι → ZMod 2))) = if S = ∅ then 1 else 0 := by
  have := Fintype.ofFinite ι
  rw [Probability.integral_uniformOn_univ_eq_expect, expect_walsh]

end Finite

variable [Fintype ι]

/-- **Plancherel's identity** on the Boolean cube: the cardinality of the cube times the squared
`ℓ²` distance from a probability measure to the uniform law is the sum of its squared Fourier
coefficients at the nonempty sets of coordinates. -/
theorem card_mul_sum_sq_sub_inv_card_eq_sum_sq_integral_walsh [DecidableEq ι]
    (ν : Measure (ι → ZMod 2)) [IsProbabilityMeasure ν] :
    (Fintype.card (ι → ZMod 2) : ℝ) *
        ∑ x, (ν.real {x} - (Fintype.card (ι → ZMod 2) : ℝ)⁻¹) ^ 2 =
      ∑ S : Finset ι with S.Nonempty, (∫ x, walsh S x ∂ν) ^ 2 := by
  have hN : (Fintype.card (ι → ZMod 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hmean : 𝔼 x, ν.real {x} = (Fintype.card (ι → ZMod 2) : ℝ)⁻¹ := by
    simp [Fintype.expect_eq_sum_div_card]
  have hcoeff (S : Finset ι) : walshCoeff (fun x ↦ ν.real {x}) S =
      (Fintype.card (ι → ZMod 2) : ℝ)⁻¹ * ∫ x, walsh S x ∂ν := by
    rw [walshCoeff_eq_inv_card_smul_sum, integral_fintype .of_finite, smul_eq_mul]
    simp only [smul_eq_mul, mul_comm]
  have h := variance_eq_sum_sq_walshCoeff fun x : ι → ZMod 2 ↦ ν.real {x}
  simp only [variance_def, hmean, hcoeff, mul_pow, ← mul_sum] at h
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff hN] at h
  rw [h]
  field_simp

/-- **The upper bound lemma** on the Boolean cube: four times the squared total variation distance,
normalized to lie in `[0, 1]`, from a probability measure to the uniform law is at most the sum of
its squared Fourier coefficients at the nonempty sets of coordinates. -/
theorem four_mul_sq_tvDist_div_two_le_sum_sq_integral_walsh (ν : Measure (ι → ZMod 2))
    [IsProbabilityMeasure ν] :
    4 * (tvDist ν (uniformOn Set.univ) / 2) ^ 2 ≤
      ∑ S : Finset ι with S.Nonempty, (∫ x, walsh S x ∂ν) ^ 2 := by
  classical
  have h := tvDist_sq_le_card_mul_sum_sq ν (uniformOn Set.univ)
  simp only [Probability.uniformOn_univ_real_singleton] at h
  rw [← card_mul_sum_sq_sub_inv_card_eq_sum_sq_integral_walsh]
  linarith

end TauCeti
