/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DivFunction.KullbackLeibler
public import TauCeti.InformationTheory.DivFunction.TotalVariation
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Worked examples: divergence functions

These examples check the conventions of `TauCeti.DivFunction` on the functions of two classical
divergences.

* For total variation, `TauCeti.tvDivFun` has the value `1 / 2` at `1 / 2`.
* For the Kullback–Leibler divergence, the function `x * log x`, without the correction `1 - x` of
  `TauCeti.klDivFun`, gives a different divergence function: it is negative on `(0, 1)`, and it is
  truncated to `0` there.
* For a σ-finite measure `μ`, the lower integral of the Kullback–Leibler function along a density
  `dμ/dν` is finite if and only if the real function is integrable along the density.
* This fails for `(x - 1) ^ 2 / x`, which tends to `∞` at `0` while Lean's division by zero gives it
  the value `0` there: a condition is needed where the density vanishes, even if `μ ≪ ν`.
-/

public section

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.DivFunctionExamples

/-! ### Total variation -/

example : tvDivFun (ENNReal.ofReal (1 / 2)) = ENNReal.ofReal (1 / 2) := by
  rw [tvDivFun_apply ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by norm_num)]
  norm_num [abs_of_pos]

/-! ### The Kullback–Leibler divergence -/

/-- Without the correction `1 - x`, the function `x * log x` is negative on `(0, 1)`, and its
divergence function vanishes there. It is not the Kullback–Leibler function. At the points `x ≤ 0`,
`ENNReal.ofReal x` is `0`, so that no lower bound on `x` is needed. -/
example {x : ℝ} (hx1 : x < 1) :
    DivFunction.ofReal (fun x ↦ x * Real.log x)
        (Real.convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)) (by simp)
        (ENNReal.ofReal x) = 0 ∧
      klDivFun (ENNReal.ofReal x) ≠ 0 := by
  constructor
  · have h : (ENNReal.ofReal x).toReal ≤ 1 := by
      rw [ENNReal.toReal_ofReal']
      exact max_le hx1.le zero_le_one
    rw [DivFunction.ofReal_apply_of_continuousWithinAt
      Real.continuous_mul_log.continuousWithinAt ENNReal.ofReal_ne_top, ENNReal.ofReal_eq_zero]
    exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
      (Real.log_nonpos ENNReal.toReal_nonneg h)
  · rw [Ne, klDivFun_eq_zero_iff, ENNReal.ofReal_eq_one]
    exact hx1.ne

/-- The Kullback–Leibler function is continuous at `0`, so that for `μ` σ-finite no condition is
needed on the zeros of the density `dμ/dν`. -/
example {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [SigmaFinite μ] :
    ∫⁻ x, klDivFun (μ.rnDeriv ν x) ∂ν ≠ ∞ ↔
      Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν := by
  rw [klDivFun_def]
  exact DivFunction.lintegral_ofReal_ne_top_iff_integrable
    (ae_of_all _ fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg)
    (μ.measurable_rnDeriv ν).aemeasurable (μ.rnDeriv_ne_top ν)
    (ae_of_all _ fun _ _ ↦ continuous_klFun.continuousWithinAt)

/-- For a function which need not be continuous at `0`, it suffices that the density `dμ/dν` is
positive `ν`-almost everywhere. This holds when `μ` and `ν` are σ-finite and `ν ≪ μ`. -/
example {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν]
    (hνμ : ν ≪ μ) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Ioi 0) φ) (h1 : φ 1 = 0)
    (h0 : ∀ x, 0 < x → 0 ≤ φ x) :
    ∫⁻ x, DivFunction.ofReal φ hφ h1 (μ.rnDeriv ν x) ∂ν ≠ ∞ ↔
      Integrable (fun x ↦ φ (μ.rnDeriv ν x).toReal) ν := by
  have hpos := Measure.rnDeriv_pos' hνμ
  refine DivFunction.lintegral_ofReal_ne_top_iff_integrable ?_
    (μ.measurable_rnDeriv ν).aemeasurable (μ.rnDeriv_ne_top ν)
    (hpos.mono fun _ hx h ↦ absurd h hx.ne')
  filter_upwards [hpos, μ.rnDeriv_ne_top ν] with x hx hx'
    using h0 _ (ENNReal.toReal_pos hx.ne' hx')

/-! ### The condition at the zeros of the density -/

theorem convexOn_sub_one_sq_div : ConvexOn ℝ (Ioi 0) fun x : ℝ ↦ (x - 1) ^ 2 / x := by
  refine (((convexOn_zpow (-1)).add (convexOn_id (convex_Ioi 0))).add_const (-2)).congr
    fun x (hx : 0 < x) ↦ ?_
  simp only [Pi.add_apply, id, zpow_neg_one]
  field_simp
  ring

/-- The density of the zero measure is `0`. Since `(x - 1) ^ 2 / x` tends to `∞` at `0`, the lower
integral of its divergence function along the density is `∞`, but the real function is `0` along the
density, hence integrable. -/
example {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] :
    ∫⁻ x, DivFunction.ofReal _ convexOn_sub_one_sq_div (by simp)
        ((0 : Measure X).rnDeriv ν x) ∂ν = ∞ ∧
      Integrable (fun x ↦ (((0 : Measure X).rnDeriv ν x).toReal - 1) ^ 2 /
        ((0 : Measure X).rnDeriv ν x).toReal) ν := by
  have h : Tendsto (fun x : ℝ ↦ (x - 1) ^ 2 / x) (𝓝[>] 0) atTop := by
    have hc : Tendsto (fun x : ℝ ↦ (x - 1) ^ 2) (𝓝[>] 0) (𝓝 1) :=
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - 1) ^ 2).tendsto' 0 1 (by norm_num)).mono_left
        nhdsWithin_le_nhds
    exact hc.pos_mul_atTop one_pos tendsto_inv_nhdsGT_zero
  have hν := Measure.rnDeriv_zero ν
  constructor
  · rw [lintegral_congr_ae (g := fun _ ↦ ∞) (hν.mono fun x hx ↦ ?_)]
    · simp
    · simp only [hx, Pi.zero_apply]
      exact DivFunction.ofReal_apply_zero_of_tendsto_atTop h
  · refine (integrable_zero X ℝ ν).congr (hν.mono fun x hx ↦ ?_)
    simp [hx]

end TauCeti.DivFunctionExamples
