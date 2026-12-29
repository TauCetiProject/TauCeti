/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.CrossingTime

import TauCeti.MeasureTheory.Group.Convolution.Translation
import TauCeti.Probability.Distributions.Geometric.ConvolutionPower
import TauCeti.Probability.GaltonWatson.Process

/-!
# The crossing times of the level graphs of the Sierpiński gasket: worked values

Worked values for the crossing time `τ_n` of the level-`n` graph of the Sierpiński gasket by the
walk started at `p₀`, from its description as generation `n` of a Galton–Watson process
(`TauCeti.SierpinskiGasket.map_crossingTime`).

* *One generation.* `c` individuals have `2 c + k` children with probability
  `C(c + k - 1, k) (1/4)^c (3/4)^k`, a negative binomial law shifted by `2 c`
  (`gwKernel_crossingLaw_real_singleton`), and never fewer than `2 c`.
* *Level one.* `τ₁` has the law `ν` of `2 + G`, for `G` geometric (`map_crossingTime_one`).
* *The least crossing time.* `τ_n ≥ 2 ^ n`, the graph distance from `p₀` to `{p₁, p₂}`
  (`ae_two_pow_le_crossingTime`).
* *Probabilities.* `ℙ(τ₂ = 4) = 1/64`, `ℙ(τ₂ = 5) = 3/128`, `ℙ(τ₂ = 6) = 15/512` and
  `ℙ(τ₃ = 8) = 1/16384`.
* *Mean and variance.* `(1, 0)`, `(5, 12)`, `(25, 360)` and `(125, 9300)` for `n = 0, 1, 2, 3`. If
  the number of level-one crossings that make up `τ₂` were always equal to its mean `5`, the
  variance would be `60` and not `360` (`variance_gwKernel_crossingLaw_five`).

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, §2, Proposition 2.17.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.SierpinskiGasket TauCeti.Probability

namespace TauCeti.Examples.SierpinskiGasketCrossingTime

/-! ### One generation -/

/-- The children of `c` individuals are `2 c` in number plus a negative binomial number. -/
private theorem gwKernel_crossingLaw (c : ℕ) :
    crossingLaw.gwKernel c = (negativeBinomialMeasure c (1 / 4)).map (2 * c + ·) := by
  have h4 : (⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval) ≠ 0 := by
    simp [← Subtype.coe_ne_coe]
  rw [Measure.gwKernel_apply, crossingLaw_def]
  simp_rw [Nat.add_comm _ 2]
  rw [Measure.convolutionPower_map_add, geometricMeasure_convolutionPower h4, smul_eq_mul,
    Nat.mul_comm]

/-- `c` individuals have `2 c + k` children with probability `C(c + k - 1, k) (1/4)^c (3/4)^k`. -/
theorem gwKernel_crossingLaw_real_singleton (c k : ℕ) :
    (crossingLaw.gwKernel c).real {2 * c + k} =
      ((c + k - 1).choose k : ℝ) * (1 / 4) ^ c * (3 / 4) ^ k := by
  have hpre : (2 * c + ·) ⁻¹' ({2 * c + k} : Set ℕ) = {k} := by ext; simp
  rw [gwKernel_crossingLaw, map_measureReal_apply (measurable_of_countable _)
    (measurableSet_singleton _), hpre,
    negativeBinomialMeasure_real_singleton_natCast (by norm_num) (by norm_num)]
  norm_num

/-- `c` individuals have at least `2 c` children. -/
theorem ae_two_mul_le_gwKernel_crossingLaw (c : ℕ) :
    ∀ᵐ t ∂crossingLaw.gwKernel c, 2 * c ≤ t := by
  rw [gwKernel_crossingLaw, ae_map_iff (measurable_of_countable _).aemeasurable .of_discrete]
  exact .of_forall fun k ↦ Nat.le_add_right _ k

/-- Generation `n + 1` by its parents: the number of individuals of generation `n` that have `t`
children in all is at most `t / 2`. -/
private theorem gwKernel_pow_succ_real_singleton (n t : ℕ) :
    ((crossingLaw.gwKernel ^ (n + 1)) 1).real {t} =
      ∑ c ∈ Finset.range (t / 2 + 1),
        ((crossingLaw.gwKernel ^ n) 1).real {c} * (crossingLaw.gwKernel c).real {t} := by
  have hzero (c : ℕ) (hc : c ∉ Finset.range (t / 2 + 1)) :
      (crossingLaw.gwKernel c) {t} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 (ae_two_mul_le_gwKernel_crossingLaw c))
    simp only [Finset.mem_range, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hc hx ⊢
    omega
  rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, measureReal_def,
    Kernel.comp_apply' _ _ _ (measurableSet_singleton t), lintegral_countable',
    tsum_eq_sum (s := Finset.range (t / 2 + 1)) fun c hc ↦ by rw [hzero c hc, zero_mul],
    ENNReal.toReal_sum fun c _ ↦ by finiteness]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [ENNReal.toReal_mul, mul_comm]; rfl

/-! ### The least crossing time -/

/-- Generation `n` has at least `2 ^ n` individuals. -/
theorem ae_two_pow_le_gwKernel_pow_crossingLaw (n : ℕ) :
    ∀ᵐ t ∂(crossingLaw.gwKernel ^ n) 1, 2 ^ n ≤ t := by
  induction n with
  | zero => simp [Kernel.one_def, Kernel.id_apply, ae_dirac_eq]
  | succ n ih =>
    rw [Nat.add_comm n 1, Kernel.pow_add, pow_one]
    refine Kernel.ae_comp_of_ae_ae .of_discrete ?_
    filter_upwards [ih] with c hc
    filter_upwards [ae_two_mul_le_gwKernel_crossingLaw c] with t ht
    rw [Nat.add_comm, pow_succ']
    omega

/-- The walk on the level-`n` graph needs at least `2 ^ n` steps to go from `p₀` to `p₁` or
`p₂`. -/
theorem ae_two_pow_le_crossingTime (n : ℕ) :
    ∀ᵐ ω ∂walkLaw n (cornerVertex n 0), 2 ^ n ≤ (crossingTime n ω).untopD 0 :=
  ((hasLaw_untopD_crossingTime n).ae_iff (measurable_of_countable _)).2
    (ae_two_pow_le_gwKernel_pow_crossingLaw n)

/-! ### Probabilities -/

/-- `τ₁` has the law `ν` of `2 + G`, for `G` geometric with success probability `1/4`. -/
theorem map_crossingTime_one :
    (walkLaw 1 (cornerVertex 1 0)).map (crossingTime 1) =
      crossingLaw.map (Nat.cast : ℕ → WithTop ℕ) := by
  rw [map_crossingTime, pow_one, Measure.gwKernel_one]

/-- The probability that the crossing takes `t` steps is the mass of `t` in generation `n`. -/
theorem walkLaw_real_crossingTime_eq (n t : ℕ) :
    (walkLaw n (cornerVertex n 0)).real {ω | crossingTime n ω = t} =
      ((crossingLaw.gwKernel ^ n) 1).real {t} := by
  have hpre : (Nat.cast : ℕ → WithTop ℕ) ⁻¹' {(t : WithTop ℕ)} = {t} := by ext; simp
  rw [← hpre, ← map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _),
    ← map_crossingTime, map_measureReal_apply (measurable_crossingTime n)
      (measurableSet_singleton _)]
  rfl

/-- `ℙ(τ₂ = 4) = 1/64`, `ℙ(τ₂ = 5) = 3/128` and `ℙ(τ₂ = 6) = 15/512`. -/
theorem walkLaw_two_real_crossingTime_values :
    (walkLaw 2 (cornerVertex 2 0)).real {ω | crossingTime 2 ω = (4 : ℕ)} = 1 / 64 ∧
      (walkLaw 2 (cornerVertex 2 0)).real {ω | crossingTime 2 ω = (5 : ℕ)} = 3 / 128 ∧
      (walkLaw 2 (cornerVertex 2 0)).real {ω | crossingTime 2 ω = (6 : ℕ)} = 15 / 512 := by
  have h0 : crossingLaw.real {0} = 0 := by simp [measureReal_def]
  have h1 : crossingLaw.real {1} = 0 := by simp [measureReal_def]
  have h2 := crossingLaw_real_singleton_add_two 0
  have h3 := crossingLaw_real_singleton_add_two 1
  have k4 := gwKernel_crossingLaw_real_singleton 2 0
  have k5 := gwKernel_crossingLaw_real_singleton 2 1
  have k6 := gwKernel_crossingLaw_real_singleton 2 2
  have l6 := gwKernel_crossingLaw_real_singleton 3 0
  norm_num [Nat.choose] at h2 h3 k4 k5 k6 l6
  simp only [walkLaw_real_crossingTime_eq, gwKernel_pow_succ_real_singleton 1, pow_one,
    Measure.gwKernel_one]
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, k4, k5, k6, l6]

/-- `ℙ(τ₃ = 8) = 1/16384`: the crossing of the level-three graph in the least number of steps. -/
theorem walkLaw_three_real_crossingTime_eq_eight :
    (walkLaw 3 (cornerVertex 3 0)).real {ω | crossingTime 3 ω = (8 : ℕ)} = 1 / 16384 := by
  have hlt (c : ℕ) (hc : c < 4) : ((crossingLaw.gwKernel ^ 2) 1).real {c} = 0 := by
    refine (measureReal_eq_zero_iff).2 (measure_mono_null (fun x hx ↦ ?_)
      (ae_iff.1 (ae_two_pow_le_gwKernel_pow_crossingLaw 2)))
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq] at hx ⊢
    omega
  have h4 := walkLaw_two_real_crossingTime_values.1
  rw [walkLaw_real_crossingTime_eq] at h4
  have k8 := gwKernel_crossingLaw_real_singleton 4 0
  norm_num at k8
  rw [walkLaw_real_crossingTime_eq, gwKernel_pow_succ_real_singleton 2]
  norm_num [Finset.sum_range_succ, hlt, h4, k8]

/-! ### Mean and variance -/

/-- The means of the crossing times of levels `0` to `3` are `1`, `5`, `25` and `125`. -/
theorem integral_crossingTime_values :
    (fun n : Fin 4 ↦
      ∫ ω, (((crossingTime n ω).untopD 0 : ℕ) : ℝ) ∂walkLaw n (cornerVertex n 0)) =
      ![1, 5, 25, 125] := by
  ext n
  rw [integral_crossingTime]
  fin_cases n <;> norm_num

/-- The variances of the crossing times of levels `0` to `3` are `0`, `12`, `360` and `9300`. -/
theorem variance_crossingTime_values :
    (fun n : Fin 4 ↦
      Var[fun ω ↦ (((crossingTime n ω).untopD 0 : ℕ) : ℝ); walkLaw n (cornerVertex n 0)]) =
      ![0, 12, 360, 9300] := by
  ext n
  rw [variance_crossingTime]
  fin_cases n <;> norm_num

/-- A fixed number of `5` level-one crossings has variance `60`, not the variance `360` of `τ₂`: the
number of level-one crossings that make up `τ₂` is random. -/
theorem variance_gwKernel_crossingLaw_five :
    Var[fun k : ℕ ↦ (k : ℝ); crossingLaw.gwKernel 5] = 60 := by
  rw [Measure.variance_gwKernel_apply (memLp_crossingLaw 2), variance_crossingLaw]
  norm_num

end TauCeti.Examples.SierpinskiGasketCrossingTime
