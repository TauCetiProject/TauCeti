/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Density

/-!
# Weak derivatives of `x`, `|x|` and `x²` on intervals

The weak derivative on an interval is defined by testing, `∫ u φ' = -∫ u' φ` for every smooth `φ`
compactly supported in the interval (`TauCeti.HasWeakLineDerivOn`), and a class of `W^{1,p}(a, b)`
has a continuous representative on `[a, b]` (`TauCeti.W1p.intervalRepresentativeL`) whose values
at `a` and `b` are its endpoint values (`TauCeti.W1p.intervalTraceL`). This file computes these
objects for three elementary functions, and shows what each computation does and does not say.

* **The coordinate `x` on `(0, 1)`.** Its weak derivative is `1`
  (`TauCeti.Examples.IntervalWeakDerivative.hasWeakLineDerivOn_id`), that is, testing gives
  `∫ x φ' = -∫ φ`
  (`TauCeti.Examples.IntervalWeakDerivative.integral_lineDeriv_mul_id_eq`), and the gradient of
  its class is `1` (`TauCeti.W1p.gradient_intervalCoord`). The representative of its class is `x`
  itself (`TauCeti.W1p.intervalRepresentativeL_intervalCoord`) and the endpoint values are `0`
  and `1` (`TauCeti.W1p.intervalTraceL_intervalCoord`), so the class is not in the kernel of the
  endpoint map and hence not in `W^{1,p}_0(0, 1)`, for any `1 ≤ p ≤ ∞`
  (`TauCeti.Examples.UnitIntervalLeftEndpoint.intervalCoord_notMem_w1p0Submodule`).
* **The absolute value `|x|` on `(-1, 1)`.** It lies in `W^{1,p}(-1, 1)` for every `1 ≤ p ≤ ∞`
  (`TauCeti.W1p.exists_value_gradient_ae_eq_abs_sub`), and every class with value `|x|` has the sign
  of `x` as weak derivative (`TauCeti.Examples.IntervalWeakDerivative.gradient_ae_eq_sign`), a
  bounded function. Its continuous representative is `|x|`
  (`TauCeti.Examples.IntervalWeakDerivative.intervalRepresentativeL_eq_abs`), absolutely continuous
  (`TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL`), but no function
  continuous on `(-1, 1)` and differentiable at `0` represents the class
  (`TauCeti.Examples.IntervalWeakDerivative.not_differentiableAt_zero_of_value_ae_eq`); in
  particular no `C¹` function does
  (`TauCeti.Examples.IntervalWeakDerivative.not_exists_contDiff_value_ae_eq`): the identification
  of a Sobolev class with its absolutely continuous representative does not produce classical
  differentiability.
* **The square `x²` on `(0, 1)`.** Its weak derivative is `2x`
  (`TauCeti.Examples.IntervalWeakDerivative.hasWeakLineDerivOn_sq`), that is, testing gives
  `∫ x² φ' = -∫ 2x φ`
  (`TauCeti.Examples.IntervalWeakDerivative.integral_lineDeriv_mul_sq_eq`), and every class with
  value `x²` has weak derivative `2x`
  (`TauCeti.Examples.IntervalWeakDerivative.gradient_ae_eq_two_mul`). The candidate `0` fails the
  test: for every nonzero `φ ≥ 0` the left side `∫ x² φ'` is negative
  (`TauCeti.Examples.IntervalWeakDerivative.integral_lineDeriv_mul_sq_neg`), while the candidate
  gives `-∫ 0 · φ = 0`; such `φ` exist with support in `(1/2, 1)`
  (`TauCeti.Examples.IntervalWeakDerivative.exists_testFunction_integral_lineDeriv_mul_sq_ne_zero`).
  So `0` is not a weak derivative of `x²`
  (`TauCeti.Examples.IntervalWeakDerivative.not_hasWeakLineDerivOn_sq_zero`).

## References

* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., AMS, 2017, Section 7.1 and Theorem 7.13.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Section 8.2.
-/

public section

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped ENNReal Distributions

namespace TauCeti.Examples.IntervalWeakDerivative

open W1p

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The coordinate `x` on `(0, 1)` -/

/-- `1` is a weak derivative of `x` on `(0, 1)`. -/
theorem hasWeakLineDerivOn_id :
    HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (fun x : ℝ ↦ x) (fun _ ↦ (1 : ℝ)) 1 :=
  hasWeakLineDerivOn_of_hasLineDerivAt (continuous_id.locallyIntegrable.locallyIntegrableOn _)
    (locallyIntegrableOn_const 1) fun x _ ↦ by
      simpa using (hasDerivAt_id' x).hasFDerivAt.hasLineDerivAt (1 : ℝ)

/-- The weak derivative of `x` on `(0, 1)` is `1`: `∫ x φ' = -∫ φ` for every test function `φ`
supported in `(0, 1)`. -/
theorem integral_lineDeriv_mul_id_eq (φ : 𝓓((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * x = -∫ x, (φ : ℝ → ℝ) x := by
  simpa using hasWeakLineDerivOn_id.integral_lineDeriv_smul_eq_neg_integral_smul φ

/-! ### The absolute value `|x|` on `(-1, 1)` -/

/-- The weak derivative of `|x|` on `(-1, 1)` is the sign of `x`: every class of `W^{1,p}(-1, 1)`
with value `|x|` has the gradient `1` on `(0, 1)` and `-1` on `(-1, 0]`, almost everywhere. -/
theorem gradient_ae_eq_sign {u : W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ p}
    (hu : value u =ᵐ[volume.restrict (Ioo (-1) 1)] fun x ↦ |x|) :
    gradient u =ᵐ[volume.restrict (Ioo (-1) 1)] fun x ↦ if 0 < x then 1 else -1 := by
  obtain ⟨v, hv, hvg⟩ := exists_value_gradient_ae_eq_abs_sub (p := p) (-1) 1 0
  obtain rfl : u = v := W1p.ext_value (Lp.ext (hu.trans (by simpa using hv.symm)))
  exact hvg

/-- The continuous representative on `[-1, 1]` of a class with value `|x|` is `|x|`. -/
theorem intervalRepresentativeL_eq_abs {u : W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ p}
    (hu : value u =ᵐ[volume.restrict (Ioo (-1) 1)] fun x ↦ |x|) (t : Icc (-1 : ℝ) 1) :
    intervalRepresentativeL (by norm_num) u t = |(t : ℝ)| :=
  intervalRepresentativeL_apply_of_value_ae_eq _ continuous_abs.continuousOn hu t

/-- No function differentiable at `0` and continuous on `(-1, 1)` represents a class of
`W^{1,p}(-1, 1)` with value `|x|`. This applies to every extension to `ℝ` of its continuous
representative `TauCeti.W1p.intervalRepresentativeL`, which is `|x|` on `[-1, 1]`, such as
`fun t ↦ intervalRepresentativeL _ u (projIcc (-1) 1 _ t)`, and to every `C¹` function
(`TauCeti.Examples.IntervalWeakDerivative.not_exists_contDiff_value_ae_eq`). -/
theorem not_differentiableAt_zero_of_value_ae_eq
    {u : W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ p}
    (hu : value u =ᵐ[volume.restrict (Ioo (-1) 1)] fun x ↦ |x|) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo (-1) 1)) (hfu : value u =ᵐ[volume.restrict (Ioo (-1) 1)] f) :
    ¬ DifferentiableAt ℝ f 0 := by
  have h : EqOn f (fun x ↦ |x|) (Ioo (-1) 1) :=
    Measure.eqOn_open_of_ae_eq (hfu.symm.trans hu) isOpen_Ioo hf continuous_abs.continuousOn
  rw [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos)
    h).differentiableAt_iff]
  exact not_differentiableAt_abs_zero

/-- No `C¹` function represents a class of `W^{1,p}(-1, 1)` with value `|x|`. -/
theorem not_exists_contDiff_value_ae_eq {u : W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ p}
    (hu : value u =ᵐ[volume.restrict (Ioo (-1) 1)] fun x ↦ |x|) :
    ¬ ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ value u =ᵐ[volume.restrict (Ioo (-1) 1)] f := by
  rintro ⟨f, hf, hfu⟩
  exact not_differentiableAt_zero_of_value_ae_eq hu hf.continuous.continuousOn hfu
    (hf.differentiable one_ne_zero 0)

/-! ### The square `x²` on `(0, 1)` -/

/-- `2x` is a weak derivative of `x²` on `(0, 1)`. -/
theorem hasWeakLineDerivOn_sq :
    HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) 1 :=
  hasWeakLineDerivOn_of_hasLineDerivAt ((continuous_pow 2).locallyIntegrable.locallyIntegrableOn _)
    ((continuous_const.mul continuous_id).locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ by
      simpa using (hasDerivAt_pow 2 x).hasFDerivAt.hasLineDerivAt (1 : ℝ)

/-- The weak derivative of `x²` on `(0, 1)` is `2x`: `∫ x² φ' = -∫ 2x φ` for every test function
`φ` supported in `(0, 1)`. -/
theorem integral_lineDeriv_mul_sq_eq (φ : 𝓓((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * x ^ 2 = -∫ x, (φ : ℝ → ℝ) x * (2 * x) := by
  simpa using hasWeakLineDerivOn_sq.integral_lineDeriv_smul_eq_neg_integral_smul φ

/-- Every class of `W^{1,p}(0, 1)` with value `x²` has weak derivative `2x`. -/
theorem gradient_ae_eq_two_mul {u : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ p}
    (hu : value u =ᵐ[volume.restrict (Ioo 0 1)] fun x ↦ x ^ 2) :
    gradient u =ᵐ[volume.restrict (Ioo 0 1)] fun x ↦ 2 * x := by
  have h := ((hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)).congr_ae hu
  simpa using h.ae_eq hasWeakLineDerivOn_sq

/-- Against a nonzero test function `φ ≥ 0` supported in `(0, 1)`, the pairing `∫ x² φ'` is
negative, since it equals `-∫ 2x φ`. So the candidate weak derivative `0`, for which the right
side of the defining identity is `-∫ 0 · φ = 0`, fails the test. -/
theorem integral_lineDeriv_mul_sq_neg (φ : 𝓓((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ), ℝ))
    (hφ : ∀ x, 0 ≤ (φ : ℝ → ℝ) x) {x₀ : ℝ} (hx₀ : (φ : ℝ → ℝ) x₀ ≠ 0) :
    ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * x ^ 2 < 0 := by
  -- Outside `(0, 1)` the test function vanishes, so `φ x * (2 * x) ≥ 0` everywhere.
  have hpos : ∀ x, (φ : ℝ → ℝ) x ≠ 0 → 0 < x := fun x hx ↦
    (φ.tsupport_subset (subset_tsupport _ hx)).1
  have hnonneg : 0 ≤ fun x ↦ (φ : ℝ → ℝ) x * (2 * x) := fun x ↦ by
    by_cases hx : (φ : ℝ → ℝ) x = 0
    · simp [hx]
    · exact mul_nonneg (hφ x) (by linarith [hpos x hx])
  have hc : Continuous fun x ↦ (φ : ℝ → ℝ) x * (2 * x) :=
    φ.continuous.mul (continuous_const.mul continuous_id)
  have hint : 0 < ∫ x, (φ : ℝ → ℝ) x * (2 * x) :=
    hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero φ.hasCompactSupport.mul_right hnonneg
      (x := x₀) (mul_ne_zero hx₀ (by linarith [hpos x₀ hx₀]))
  rw [integral_lineDeriv_mul_sq_eq]
  linarith

/-- A test function `φ ≥ 0` supported in `(1/2, 1)` against which the candidate weak derivative
`0` of `x²` fails: `∫ x² φ' ≠ 0`, while the candidate gives `-∫ 0 · φ = 0`. -/
theorem exists_testFunction_integral_lineDeriv_mul_sq_ne_zero :
    ∃ φ : 𝓓((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      (∀ x, 0 ≤ (φ : ℝ → ℝ) x) ∧ tsupport (φ : ℝ → ℝ) ⊆ Ioo (1 / 2) 1 ∧
      ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * x ^ 2 ≠ 0 := by
  -- A bump function centred at `3/4` with support `[5/8, 7/8]`.
  let b : ContDiffBump (3 / 4 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  have hsupp : tsupport ⇑b ⊆ Ioo (1 / 2) 1 := by
    rw [b.tsupport_eq, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by norm_num) (by norm_num)
  let φ : 𝓓((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ), ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport,
      hsupp.trans (Ioo_subset_Ioo_left (by norm_num))⟩
  have hφ : (φ : ℝ → ℝ) = b := TestFunction.coe_mk
  have hφnonneg : ∀ x, 0 ≤ (φ : ℝ → ℝ) x := fun x ↦ by simp [hφ, b.nonneg]
  refine ⟨φ, hφnonneg, hφ ▸ hsupp, ?_⟩
  have h := integral_lineDeriv_mul_sq_neg φ hφnonneg (x₀ := 3 / 4)
    (by simp [hφ, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)])
  exact h.ne

/-- `0` is not a weak derivative of `x²` on `(0, 1)`. -/
theorem not_hasWeakLineDerivOn_sq_zero :
    ¬ HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (fun x : ℝ ↦ x ^ 2) (fun _ ↦ 0) 1 := by
  intro h
  obtain ⟨φ, -, -, hφ⟩ := exists_testFunction_integral_lineDeriv_mul_sq_ne_zero
  exact hφ (by simpa using h.integral_lineDeriv_smul_eq_neg_integral_smul φ)

end TauCeti.Examples.IntervalWeakDerivative
