/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Integral.Hardy
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Hardy's integral inequalities for derivatives

Hardy's inequalities with power weights (`TauCeti.hardy_rpow_weight_le` and
`TauCeti.hardy_tail_rpow_weight_le`, for `p ≥ 1` and a real `ε`)

* `∫₀^∞ (∫₀ˣ f)^p x^(p(ε - 1)) dx ≤ (1 - 1/p - ε)^(-p) ∫₀^∞ f^p x^(εp) dx` if `ε < 1 - 1/p`,
* `∫₀^∞ (∫ₓ^∞ f)^p x^(p(ε - 1)) dx ≤ (ε - 1 + 1/p)^(-p) ∫₀^∞ f^p x^(εp) dx` if `ε > 1 - 1/p`,

give, at `ε = 0` and `ε = 1` and applied to the derivative of a function, the inequalities

* `∫₀^∞ (‖F(x)‖/x)^p dx ≤ (p/(p - 1))^p ∫₀^∞ ‖F'‖^p` for `p > 1` and `F` absolutely continuous on
  every compact subinterval of `(0, ∞)` with `F(x) → 0` as `x → 0⁺`;
* `∫₀^∞ ‖G‖^p ≤ p^p ∫₀^∞ ‖x G'‖^p` for `p ≥ 1` and `G` absolutely continuous on every compact
  subinterval of `(0, ∞)` with `G(x) → 0` as `x → ∞`,

for functions valued in a finite-dimensional real normed space.

## Main results

* `TauCeti.hardy_deriv_le`: Hardy's inequality for a function vanishing at `0⁺` and its derivative.
* `TauCeti.hardy_deriv_tail_le`: the companion inequality for a function vanishing at `∞`.

## Method

The fundamental theorem of calculus for absolutely continuous functions gives
`‖F(x)‖ ≤ ∫₀ˣ ‖F'‖` and `‖G(x)‖ ≤ ∫ₓ^∞ ‖G'‖` in the limit
(`TauCeti.eNorm_le_lintegral_Ioc_deriv_of_tendsto_nhdsGT` and
`TauCeti.eNorm_le_lintegral_Ici_deriv_of_tendsto_atTop`), and the weighted inequalities with
`ε = 0` and `ε = 1` conclude.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorems 327, 328 and 330, pp. 240–246.
* A. A. Balinsky, W. D. Evans and R. T. Lewis, *The Analysis and Geometry of Hardy's Inequality*,
  Universitext, Springer, 2015, Theorem 1.2.1, p. 3, and Corollary 1.2.2, p. 5.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Hardy's inequality for a function vanishing at `0⁺`** (Balinsky–Evans–Lewis,
Corollary 1.2.2, (1.2.4); Hardy–Littlewood–Pólya, Theorem 327): for `p > 1` and `F` absolutely
continuous on every compact subinterval of `(0, ∞)` with `F(x) → 0` as `x → 0⁺`,
`∫₀^∞ (‖F(x)‖ / x)^p dx ≤ (p / (p - 1))^p ∫₀^∞ ‖F'(x)‖^p dx`. -/
theorem hardy_deriv_le {p : ℝ} (hp : 1 < p) {F : ℝ → E}
    (hF : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval F a b)
    (hF0 : Tendsto F (𝓝[>] 0) (𝓝 0)) :
    ∫⁻ x in Ioi 0, (‖F x‖ₑ / ENNReal.ofReal x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ioi 0, ‖deriv F x‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h := hardy_rpow_weight_le hp.le (ε := 0) (by linarith [inv_lt_one_of_one_lt₀ hp])
    (f := fun t ↦ ‖deriv F t‖ₑ) (aestronglyMeasurable_deriv F _).eNorm
  have hc : (1 - p⁻¹ - 0) ^ (-p) = (p / (p - 1)) ^ p := by
    rw [sub_zero, (Real.HolderConjugate.conjExponent hp).one_sub_inv, Real.rpow_neg_eq_inv_rpow,
      inv_inv, Real.conjExponent]
  simp only [hc, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, mul_one, zero_sub, mul_neg] at h
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_) h
  rw [← ENNReal.ofReal_rpow_of_pos hx, ENNReal.rpow_neg, ENNReal.div_rpow_of_nonneg _ _ hp0.le,
    div_eq_mul_inv]
  gcongr
  exact eNorm_le_lintegral_Ioc_deriv_of_tendsto_nhdsGT hx (fun a ha ↦ hF a x ha.1 ha.2.le) hF0

/-- **Hardy's inequality for a function vanishing at `∞`** (Balinsky–Evans–Lewis,
Corollary 1.2.2, (1.2.5); Hardy–Littlewood–Pólya, Theorem 328): for `p ≥ 1` and `G` absolutely
continuous on every compact subinterval of `(0, ∞)` with `G(x) → 0` as `x → ∞`,
`∫₀^∞ ‖G(x)‖^p dx ≤ p^p ∫₀^∞ ‖x G'(x)‖^p dx`. -/
theorem hardy_deriv_tail_le {p : ℝ} (hp : 1 ≤ p) {G : ℝ → E}
    (hG : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval G a b)
    (hG0 : Tendsto G atTop (𝓝 0)) :
    ∫⁻ x in Ioi 0, ‖G x‖ₑ ^ p ≤ ENNReal.ofReal (p ^ p) * ∫⁻ x in Ioi 0, ‖x • deriv G x‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h := hardy_tail_rpow_weight_le hp (ε := 1) (by linarith [inv_pos.2 hp0])
    (f := fun t ↦ ‖deriv G t‖ₑ) (aestronglyMeasurable_deriv G _).eNorm
  simp only [sub_self, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one, one_mul,
    zero_add, Real.rpow_neg_eq_inv_rpow, inv_inv] at h
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_) (h.trans_eq ?_)
  · gcongr
    exact eNorm_le_lintegral_Ici_deriv_of_tendsto_atTop (fun b hb ↦ hG x b hx hb) hG0
  · congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [eNorm_smul, Real.eNorm_of_nonneg hx.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg hx.le hp0.le, mul_comm]

end Deriv

end TauCeti
