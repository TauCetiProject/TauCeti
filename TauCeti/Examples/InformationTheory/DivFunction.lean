/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import TauCeti.InformationTheory.DivFunction.OfReal
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Worked examples: divergence functions

These examples check the conventions of `TauCeti.DivFunction` on the functions of two classical
divergences.

* For total variation, `|1 - x|` has the value `1` at `0`, `1 / 2` at `1 / 2` and `∞` at `∞`.
* For the Kullback–Leibler divergence, `x * log x + 1 - x` has the value `1` at `0` and `∞` at `∞`,
  and `1` is its only zero. The function `x * log x` gives a different divergence function: it is
  negative on `(0, 1)`, and it is truncated to `0` there.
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

theorem convexOn_abs_one_sub : ConvexOn ℝ (Ioi 0) fun x : ℝ ↦ |1 - x| := by
  simpa [Real.dist_eq, abs_sub_comm] using convexOn_dist (1 : ℝ) (convex_Ioi 0)

/-- The divergence function of total variation, `x ↦ |1 - x|`. -/
private noncomputable def absFun : DivFunction :=
  DivFunction.ofReal (fun x ↦ |1 - x|) convexOn_abs_one_sub (by simp)

example : absFun 0 = 1 := by
  have h : ContinuousWithinAt (fun x : ℝ ↦ |1 - x|) (Ioi 0) 0 := by fun_prop
  simp [absFun, DivFunction.ofReal_apply_zero_of_continuousWithinAt h]

example : absFun (ENNReal.ofReal (1 / 2)) = ENNReal.ofReal (1 / 2) := by
  rw [absFun, DivFunction.ofReal_apply_ennrealOfReal (by norm_num)]
  norm_num [abs_of_pos]

example : absFun ∞ = ∞ := by
  refine DivFunction.ofReal_apply_top_of_tendsto_atTop ?_
  refine tendsto_abs_atBot_atTop.comp ?_
  exact (tendsto_atBot_add_const_left atTop (1 : ℝ) tendsto_neg_atTop_atBot).congr
    fun x ↦ (sub_eq_add_neg 1 x).symm

/-! ### The Kullback–Leibler divergence -/

/-- The divergence function of the Kullback–Leibler divergence, `x ↦ x * log x + 1 - x`. -/
private noncomputable def klExampleFun : DivFunction :=
  DivFunction.ofReal klFun convexOn_Ioi_klFun klFun_one

example : klExampleFun 0 = 1 := by
  simp [klExampleFun, klFun_zero,
    DivFunction.ofReal_apply_zero_of_continuousWithinAt continuous_klFun.continuousWithinAt]

example : klExampleFun ∞ = ∞ :=
  DivFunction.ofReal_apply_top_of_tendsto_atTop tendsto_klFun_atTop

/-- The only zero of the Kullback–Leibler function is `1`. -/
private theorem klExampleFun_eq_zero_iff {x : ℝ≥0∞} : klExampleFun x = 0 ↔ x = 1 := by
  refine DivFunction.apply_eq_zero_iff (Ioo_mem_nhds one_pos one_lt_two) ?_
  refine (strictConvexOn_klFun.subset (Ioo_subset_Ico_self.trans Ico_subset_Ici_self)
    (convex_Ioo 0 2)).congr fun x hx ↦ ?_
  exact (DivFunction.realFun_ofReal hx.1 (klFun_nonneg hx.1.le)).symm

/-- Without the correction `1 - x`, the function `x * log x` is negative on `(0, 1)`, and its
divergence function vanishes there. It is not the Kullback–Leibler function. -/
example {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    DivFunction.ofReal (fun x ↦ x * Real.log x)
        (Real.convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)) (by simp)
        (ENNReal.ofReal x) = 0 ∧
      klExampleFun (ENNReal.ofReal x) ≠ 0 := by
  constructor
  · rw [DivFunction.ofReal_apply_ennrealOfReal hx0, ENNReal.ofReal_eq_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hx0.le (Real.log_nonpos hx0.le hx1.le)
  · rw [Ne, klExampleFun_eq_zero_iff, ENNReal.ofReal_eq_one]
    exact hx1.ne

/-- The Kullback–Leibler function is continuous at `0`, so that for `μ` σ-finite no condition is
needed on the zeros of the density `dμ/dν`. -/
example {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [SigmaFinite μ] :
    ∫⁻ x, klExampleFun (μ.rnDeriv ν x) ∂ν ≠ ∞ ↔
      Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν :=
  DivFunction.lintegral_ofReal_ne_top_iff_integrable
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
