/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import TauCeti.Analysis.Fourier.BooleanCube.Walsh
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Analysis.Fourier.BooleanCube.Plancherel
import TauCeti.MeasureTheory.Integral.AddChar
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.MeasureTheory.Measure.TotalVariation.Variance
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Fourier analysis of measures on the Boolean cube

The *Fourier coefficient* of a measure `ν` on the Boolean cube `ι → ZMod 2` at a set `S` of
coordinates is the integral `∫ x, walsh S x ∂ν` of the Walsh character of `S`. Walsh characters are
multiplicative, so convolution of measures multiplies the coefficients, and the `t`-th convolution
power raises them to the power `t`. By Parseval's identity, the cardinality of the cube times the
squared `ℓ²` distance of a probability measure to the uniform law is the sum of its squared
coefficients at the nonempty sets, and by the Cauchy–Schwarz inequality this sum bounds four times
the squared total variation distance, normalized to lie in `[0, 1]`. This is the upper bound lemma
of Diaconis and Shahshahani with the characters of the cube made explicit; for a general finite
group see `MeasureTheory.Measure.four_mul_sq_tvDist_div_two_le_re_plancherelSum`.

## Main results

* `TauCeti.integral_walsh_conv`, `TauCeti.integral_walsh_convolutionPower`: the coefficients of a
  convolution and of a convolution power.
* `TauCeti.integral_walsh_uniformOn_univ`: the coefficients of the uniform law.
* `TauCeti.card_mul_sum_sq_sub_inv_card_eq_sum_sq_integral_walsh`: **Plancherel's identity**
  `N * ∑ x, (ν {x} - N⁻¹) ^ 2 = ∑ S ≠ ∅, (∫ x, walsh S x ∂ν) ^ 2`, where
  `N = Fintype.card (ι → ZMod 2)`.
* `TauCeti.four_mul_sq_tvDist_div_two_le_sum_sq_integral_walsh`: the **upper bound lemma** on the
  cube.
* `TauCeti.four_mul_sq_tvDist_div_two_le_sum_choose_mul_sq`: the upper bound lemma for a measure
  whose coefficient at `S` depends only on the cardinality of `S`.
* `TauCeti.variance_sum_walsh_singleton_le`: the sum of the coordinate signs has variance at
  most the number of coordinates if no two of them are positively correlated.
* `TauCeti.one_sub_eight_div_le_tvDist_uniformOn_div_two`: a lower bound for the distance to the
  uniform law, from the mean `m` of the coordinate signs and Chebyshev's inequality.

## References

* P. Diaconis, *Group representations in probability and statistics*, IMS Lecture Notes 11
  (1988), Chapter 3.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Propositions 7.9 and 7.14, for the lower
  bound.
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
@[simp]
theorem integral_walsh_conv (μ ν : Measure (ι → ZMod 2)) (S : Finset ι) :
    ∫ x, walsh S x ∂(μ ∗ ν) = (∫ x, walsh S x ∂μ) * ∫ x, walsh S x ∂ν := by
  simpa only [coe_walshAddChar] using
    AddChar.integral_conv (ψ := walshAddChar S) .of_discrete μ ν

/-- The Fourier coefficients of a convolution power on the Boolean cube are the powers of the
Fourier coefficients. -/
@[simp]
theorem integral_walsh_convolutionPower (μ : Measure (ι → ZMod 2)) (S : Finset ι) (t : ℕ) :
    ∫ x, walsh S x ∂(μ.convolutionPower t) = (∫ x, walsh S x ∂μ) ^ t := by
  simpa only [coe_walshAddChar] using
    AddChar.integral_convolutionPower (ψ := walshAddChar S) .of_discrete μ t

/-- The Fourier coefficients of the uniform law on the Boolean cube vanish at the nonempty sets of
coordinates. -/
@[simp]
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

/-- If no two different coordinate signs are positively correlated under a probability measure on
the Boolean cube, then the sum of the signs has variance at most the number of coordinates. -/
theorem variance_sum_walsh_singleton_le [DecidableEq ι] (ν : Measure (ι → ZMod 2))
    [IsProbabilityMeasure ν]
    (h : ∀ i j, i ≠ j → ∫ x, walsh {i, j} x ∂ν ≤ (∫ x, walsh {i} x ∂ν) * ∫ x, walsh {j} x ∂ν) :
    Var[fun x ↦ ∑ i, walsh {i} x; ν] ≤ Fintype.card ι := by
  have hcov (i j : ι) : cov[walsh {i}, walsh {j}; ν] ≤ if i = j then 1 else 0 := by
    rw [covariance_eq_sub .of_discrete .of_discrete]
    simp only [Pi.mul_apply]
    rcases eq_or_ne i j with rfl | hij
    · simpa using mul_self_nonneg (∫ x, walsh {i} x ∂ν)
    · have hS : symmDiff ({i} : Finset ι) {j} = {i, j} := by
        rw [symmDiff_eq_union (disjoint_singleton.2 hij), singleton_union]
      simpa [walsh_mul_walsh, hS, hij] using h i j hij
  calc Var[fun x ↦ ∑ i, walsh {i} x; ν] = ∑ i, ∑ j, cov[walsh {i}, walsh {j}; ν] := by
        rw [← variance_sum fun _ ↦ .of_discrete, sum_fn]
    _ ≤ ∑ i : ι, ∑ j, if i = j then 1 else 0 := by gcongr; exact hcov _ _
    _ = Fintype.card ι := by simp

/-- **The upper bound lemma for exchangeable coefficients.** If the Fourier coefficient of a
probability measure on the Boolean cube at a nonempty set `S` depends only on the cardinality of
`S`, then the sum in the upper bound lemma is a sum over the cardinalities, weighted by the
binomial coefficients. -/
theorem four_mul_sq_tvDist_div_two_le_sum_choose_mul_sq (ν : Measure (ι → ZMod 2))
    [IsProbabilityMeasure ν] {f : ℕ → ℝ}
    (h : ∀ S : Finset ι, S.Nonempty → ∫ x, walsh S x ∂ν = f #S) :
    4 * (tvDist ν (uniformOn Set.univ) / 2) ^ 2 ≤
      ∑ k ∈ Icc 1 (Fintype.card ι), (Fintype.card ι).choose k * f k ^ 2 := by
  refine (four_mul_sq_tvDist_div_two_le_sum_sq_integral_walsh ν).trans_eq ?_
  rw [sum_congr rfl fun S hS ↦ by rw [h S (mem_filter.1 hS).2]]
  -- A sum over the nonempty sets is a sum over all sets with the term at `∅` replaced by `0`.
  have hsum := sum_powerset_apply_card (fun k ↦ if 0 < k then f k ^ 2 else 0)
    (x := (univ : Finset ι))
  rw [powerset_univ, card_univ, sum_range_eq_add_Ico _ (Nat.succ_pos _)] at hsum
  simp only [sum_filter, ← card_pos, hsum, lt_self_iff_false, ite_false, smul_zero, zero_add,
    nsmul_eq_mul, Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc]
  exact sum_congr rfl fun k hk ↦ by
    rw [ite_eq_left (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hk).1))]

/-- **A lower bound for the distance to the uniform law through the coordinate signs.** If every
coordinate sign has the same mean `m ≠ 0` under a probability measure on the Boolean cube, and no
two of them are positively correlated, then the total variation distance to the uniform law,
normalized to lie in `[0, 1]`, is at least `1 - 8 / (n m ^ 2)`, where `n` is the number of
coordinates. -/
theorem one_sub_eight_div_le_tvDist_uniformOn_div_two [DecidableEq ι] [Nonempty ι]
    (ν : Measure (ι → ZMod 2)) [IsProbabilityMeasure ν] {m : ℝ} (hm : m ≠ 0)
    (h₁ : ∀ i, ∫ x, walsh {i} x ∂ν = m)
    (h₂ : ∀ i j, i ≠ j → ∫ x, walsh {i, j} x ∂ν ≤ m ^ 2) :
    1 - 8 / (Fintype.card ι * m ^ 2) ≤ tvDist ν (uniformOn Set.univ) / 2 := by
  set U : Measure (ι → ZMod 2) := uniformOn Set.univ
  have hU₁ (i : ι) : ∫ x, walsh {i} x ∂U = 0 := by simp [U]
  -- The mean of the sum of the signs under `ν` and under the uniform law.
  have hmean (ρ : Measure (ι → ZMod 2)) [IsProbabilityMeasure ρ] {a : ℝ}
      (h : ∀ i, ∫ x, walsh {i} x ∂ρ = a) : ∫ x, ∑ i, walsh {i} x ∂ρ = Fintype.card ι * a := by
    rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
    simp [h]
  -- The variances are at most the number of coordinates.
  have hνV := variance_sum_walsh_singleton_le ν fun i j hij ↦ by
    rw [h₁, h₁, ← sq]
    exact h₂ i j hij
  have hUV := variance_sum_walsh_singleton_le U fun i j _ ↦ by simp [U]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have key := one_sub_four_mul_variance_add_div_sq_le_tvDist_div_two (μ := ν) (ν := U)
    (f := fun x ↦ ∑ i, walsh {i} x) .of_discrete .of_discrete
    (by rw [hmean ν h₁, hmean U hU₁, mul_zero]; exact mul_ne_zero hn hm)
  rw [hmean ν h₁, hmean U hU₁, mul_zero, sub_zero] at key
  refine le_trans (sub_le_sub_left ?_ 1) key
  calc 4 * (Var[fun x ↦ ∑ i, walsh {i} x; ν] + Var[fun x ↦ ∑ i, walsh {i} x; U]) /
        (Fintype.card ι * m) ^ 2
      ≤ 4 * (Fintype.card ι + Fintype.card ι) / (Fintype.card ι * m) ^ 2 := by gcongr
    _ = 8 / (Fintype.card ι * m ^ 2) := by
      field_simp
      ring

end TauCeti
