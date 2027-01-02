/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Dilation
public import TauCeti.MeasureTheory.Function.L2Space.HalfLineTranslate
import Mathlib.Analysis.SpecialFunctions.PolynomialExp

/-!
# Hermite functions on a half-line

The Hermite functions `φₖ` dilated by `c` decay superexponentially and satisfy the ladder
relation `φₖ' = rₖ φₖ₋₁ - rₖ₊₁ φₖ₊₁` with `rₖ = c √(k / 2)`. Their translates `t ↦ φₖ(· + t)` in
`L²(0, ∞)`, their tail integrals and their cumulative integrals satisfy the same relation. Hence the
sum over `k < n` of the products of the curves of two such families is an integral of products of
the last two curves, provided that one of the families decays superexponentially and the other is
bounded at `∞` (`ContinuousLinearMap.sum_apply_eq_smul_integral_Ioi_of_ladder`).

## Main results

* `TauCeti.superexponentialDecay_dilatedHermiteFunction`: the Hermite functions decay
  superexponentially.
* `TauCeti.hasDerivAt_tailTranslate_dilatedHermiteFunction`,
  `TauCeti.hasDerivAt_integral_Ioi_dilatedHermiteFunction`,
  `TauCeti.hasDerivAt_integral_Iic_dilatedHermiteFunction`: the ladder relation of the translates,
  of the tail integrals and of the cumulative integrals of the Hermite functions.
* `TauCeti.integral_Iic_sum_dilatedHermiteFunction_mul_dilatedHermiteDerivMatrix`: the cumulative
  integrals of the combinations of `φ₀, …, φₙ₋₁` given by the matrix of the derivative.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Set
open scoped Topology

namespace TauCeti

/-! ### Decay of the Hermite functions -/

/-- The Hermite functions decay superexponentially. -/
theorem superexponentialDecay_hermiteFunction (n : ℕ) :
    SuperexponentialDecay (hermiteFunction n) := by
  refine .intro (continuous_hermiteFunction n) fun k ↦ ?_
  have hP (x : ℝ) : aeval (x * √2) (hermite n) =
      (((hermite n).map (algebraMap ℤ ℝ)).comp (X * C √2)).eval x := by
    rw [eval_comp, eval_mul, eval_X, eval_C, eval_map_algebraMap]
  -- The polynomial factor is `O(eˣ)` and the Gaussian factor is `O(e^{-(k + 1)x})`.
  have h1 : (fun x : ℝ ↦ aeval (x * √2) (hermite n)) =O[atTop] Real.exp := by
    refine (isLittleO_of_tendsto (fun x hx ↦ (Real.exp_ne_zero x hx).elim) ?_).isBigO
    simpa only [hP] using Polynomial.tendsto_div_exp_atTop _
  have h2 : (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) =O[atTop] fun x ↦ Real.exp (-((k + 1) * x)) := by
    refine .of_bound (Real.exp ((k + 1) ^ 2 / 2)) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [sq_nonneg (x - (k + 1))])
  refine ((h1.mul h2).const_mul_left (√((n.factorial : ℝ) * √Real.pi))⁻¹).congr (fun x ↦ ?_)
    fun x ↦ ?_
  · exact ((hermiteFunction_def n x).trans (div_eq_inv_mul _ _)).symm
  · rw [← Real.exp_add]
    ring_nf

variable (c : ℝ)

/-- The dilated Hermite functions decay superexponentially. -/
theorem superexponentialDecay_dilatedHermiteFunction (k : ℕ) :
    SuperexponentialDecay (dilatedHermiteFunction c k) := by
  rw [funext (dilatedHermiteFunction_def c k)]
  rcases le_or_gt c 0 with hc | hc
  · simpa [Real.sqrt_eq_zero_of_nonpos hc] using
      (superexponentialDecay_hermiteFunction k).const_smul (0 : ℝ)
  · exact ((superexponentialDecay_hermiteFunction k).comp_const_mul hc).const_smul √c

/-- The derivatives of the dilated Hermite functions decay superexponentially. -/
theorem superexponentialDecay_deriv_dilatedHermiteFunction (k : ℕ) :
    SuperexponentialDecay (deriv (dilatedHermiteFunction c k)) := by
  have h (a : ℝ) (j : ℕ) : SuperexponentialDecay fun x ↦ a * dilatedHermiteFunction c j x :=
    (superexponentialDecay_dilatedHermiteFunction c j).const_smul a
  rw [funext (deriv_dilatedHermiteFunction c k)]
  exact (h _ _).sub (h _ _)

/-! ### Curves with the ladder relation of the Hermite functions -/

/-- The ladder relation of the translates `t ↦ φₖ(· + t)` in `L²(0, ∞)`. -/
theorem hasDerivAt_tailTranslate_dilatedHermiteFunction (k : ℕ) (t : ℝ) :
    HasDerivAt (tailTranslate (dilatedHermiteFunction c k))
      ((c * √((k : ℝ) / 2)) • tailTranslate (dilatedHermiteFunction c (k - 1)) t -
        (c * √(((k + 1 : ℕ) : ℝ) / 2)) • tailTranslate (dilatedHermiteFunction c (k + 1)) t) t := by
  have h := superexponentialDecay_dilatedHermiteFunction c
  have h' (a : ℝ) (j : ℕ) : SuperexponentialDecay fun x ↦ a * dilatedHermiteFunction c j x :=
    (h j).const_smul a
  have hm (a : ℝ) (j : ℕ) := ((h' a j).comp_add_const t).memLp 0 two_ne_zero
  refine ((h k).hasDerivAt_tailTranslate ((h' (c * √((k : ℝ) / 2)) (k - 1)).sub
    (h' (c * √(((k + 1 : ℕ) : ℝ) / 2)) (k + 1))) (fun x ↦ ?_) t).congr_deriv ?_
  · simpa using hasDerivAt_dilatedHermiteFunction c k x
  · rw [(hm _ _).tailTranslate_sub (hm _ _), tailTranslate_const_mul, tailTranslate_const_mul]

/-- The ladder relation of the tail integrals `t ↦ ∫ₜ^∞ φₖ`. -/
theorem hasDerivAt_integral_Ioi_dilatedHermiteFunction (k : ℕ) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in Ioi t, dilatedHermiteFunction c k x)
      ((c * √((k : ℝ) / 2)) • (∫ x in Ioi t, dilatedHermiteFunction c (k - 1) x) -
        (c * √(((k + 1 : ℕ) : ℝ) / 2)) • ∫ x in Ioi t, dilatedHermiteFunction c (k + 1) x) t := by
  have hi (j : ℕ) := (integrable_dilatedHermiteFunction c j)
  refine ((superexponentialDecay_dilatedHermiteFunction c k).hasDerivAt_integral_Ioi
    t).congr_deriv ?_
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t) (fun x _ ↦
      hasDerivAt_dilatedHermiteFunction c k x) (((hi _).const_mul _).sub ((hi _).const_mul
      _)).integrableOn (superexponentialDecay_dilatedHermiteFunction c k).tendsto_zero
  rw [integral_sub ((hi _).const_mul _).integrableOn ((hi _).const_mul _).integrableOn,
    integral_const_mul, integral_const_mul, zero_sub] at h
  simpa using h.symm

/-- The cumulative integral of a Hermite function, in terms of its tail integral. -/
theorem integral_Iic_dilatedHermiteFunction (t : ℝ) (k : ℕ) :
    ∫ x in Iic t, dilatedHermiteFunction c k x =
      (∫ x, dilatedHermiteFunction c k x) - ∫ x in Ioi t, dilatedHermiteFunction c k x :=
  compl_Ioi (a := t) ▸ setIntegral_compl measurableSet_Ioi (integrable_dilatedHermiteFunction c k)

/-- The ladder relation of the cumulative integrals `t ↦ ∫_{-∞}^t φₖ`. -/
theorem hasDerivAt_integral_Iic_dilatedHermiteFunction (k : ℕ) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in Iic t, dilatedHermiteFunction c k x)
      ((c * √((k : ℝ) / 2)) • (∫ x in Iic t, dilatedHermiteFunction c (k - 1) x) -
        (c * √(((k + 1 : ℕ) : ℝ) / 2)) • ∫ x in Iic t, dilatedHermiteFunction c (k + 1) x) t := by
  simp only [integral_Iic_dilatedHermiteFunction]
  refine ((hasDerivAt_integral_Ioi_dilatedHermiteFunction c k t).const_sub _).congr_deriv ?_
  simp only [smul_eq_mul]
  linear_combination -mul_integral_dilatedHermiteFunction_pred c k

/-- The cumulative integral up to `t` of the combination of `φ₀, …, φₙ₋₁` with the coefficients in
column `k` of the matrix of the derivative is `φₖ(t)`, plus `c √(n / 2) ∫_{-∞}^t φₙ` if
`k = n - 1`. -/
theorem integral_Iic_sum_dilatedHermiteFunction_mul_dilatedHermiteDerivMatrix {n : ℕ} (k : Fin n)
    (t : ℝ) : ∫ x in Iic t, ∑ j : Fin n, dilatedHermiteFunction c j x *
        dilatedHermiteDerivMatrix c n j k =
      dilatedHermiteFunction c k t + (if (k : ℕ) + 1 = n then c * √(n / 2) else 0) *
        ∫ x in Iic t, dilatedHermiteFunction c n x := by
  have hd := integrable_deriv_dilatedHermiteFunction c k
  have hφ (x : ℝ) := (hasDerivAt_dilatedHermiteFunction c k x).differentiableAt.hasDerivAt
  simp_rw [sum_dilatedHermiteFunction_mul_dilatedHermiteDerivMatrix]
  rw [integral_add hd.restrict ((integrable_dilatedHermiteFunction c _).const_mul _).restrict,
    integral_const_mul, integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ ↦ hφ x) hd.integrableOn
      (tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := t) (fun x _ ↦ hφ x) hd.integrableOn
        (integrable_dilatedHermiteFunction c k).integrableOn), sub_zero]

end TauCeti
