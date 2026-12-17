/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals of bounded functions supported in a set of finite measure

A function bounded by a constant `c` and vanishing outside a set `S` of finite measure is
dominated by the integrable function equal to `c` on `S`. So the dominated convergence theorem
applies to a family of such functions with the constant bound alone, without a dominating function
being supplied. This file records that bounded convergence theorem and its consequences for the
complex exponential `exp (z g)` of a real function `g`: the bound
`‖exp (z ∫ g dμ)‖ ≤ exp (‖z‖ c μ(S))` and the convergence of `∫ (exp (z gₖ) - 1) dμ`. These are the
estimates behind the exponential formulas for integrals against Poisson random measures.

## Main results

* `TauCeti.tendsto_integral_of_norm_le_of_support_subset`: bounded convergence for functions that
  are uniformly bounded and vanish outside a fixed set of finite measure.
* `TauCeti.norm_cexp_mul_integral_le`: `‖exp (z ∫ g dμ)‖ ≤ exp (‖z‖ c μ(S))`.
* `TauCeti.tendsto_integral_cexp_mul_sub_one`: `∫ (exp (z gₖ) - 1) dμ → ∫ (exp (z g) - 1) dμ`.
-/

public section

open Function MeasureTheory Filter Complex
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X} {c : ℝ}

/-- **Bounded convergence on a set of finite measure.** If functions `F i`, uniformly bounded by
`c` and vanishing outside a set `S` of finite measure, converge almost everywhere to `f`, then
their integrals converge to that of `f`. -/
theorem tendsto_integral_of_norm_le_of_support_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {F : ι → X → E}
    {f : X → E} (hF : ∀ i, AEStronglyMeasurable (F i) μ) (hμS : μ S < ∞)
    (hFc : ∀ i x, ‖F i x‖ ≤ c) (hFS : ∀ i, support (F i) ⊆ S)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) :
    Tendsto (fun i ↦ ∫ x, F i x ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have := isFiniteMeasure_restrict.mpr hμS.ne
  have hF0 (i : ι) {x : X} (hx : x ∉ S) : F i x = 0 := notMem_support.mp fun h ↦ hx (hFS i h)
  have hf : ∀ᵐ x ∂μ, x ∉ S → f x = 0 := by
    filter_upwards [hlim] with x hx hxS
    exact tendsto_nhds_unique hx (tendsto_const_nhds.congr fun i ↦ (hF0 i hxS).symm)
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hf]
  exact (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ c)
    (.of_forall fun i ↦ (hF i).restrict) (.of_forall fun i ↦ .of_forall (hFc i))
    (integrable_const c) (ae_restrict_of_ae hlim)).congr
    fun i ↦ setIntegral_eq_integral_of_forall_compl_eq_zero fun _ ↦ hF0 i

/-- For a real `y` with `|y| ≤ c`, the modulus of `exp (z y)` is at most `exp (‖z‖ c)`. -/
theorem norm_cexp_mul_ofReal_le (z : ℂ) {y : ℝ} (hy : |y| ≤ c) :
    ‖cexp (z * y)‖ ≤ Real.exp (‖z‖ * c) := by
  refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg z)

/-- The modulus of `exp (z ∫ g dμ)` for `g` bounded by `c` and vanishing outside a set `S` of
finite measure is at most `exp (‖z‖ c μ(S))`. -/
theorem norm_cexp_mul_integral_le {g : X → ℝ} (hμS : μ S < ∞) (hg : ∀ x, |g x| ≤ c)
    (hgS : support g ⊆ S) (z : ℂ) :
    ‖cexp (z * ∫ x, g x ∂μ)‖ ≤ Real.exp (‖z‖ * c * μ.real S) := by
  rw [mul_assoc]
  refine norm_cexp_mul_ofReal_le z ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    notMem_support.mp fun h ↦ hx (hgS h), ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hμS fun x _ ↦ (Real.norm_eq_abs _).trans_le (hg x)

/-- If real functions `s i`, uniformly bounded and vanishing outside a set `S` of finite measure,
converge almost everywhere to `f`, then `∫ (exp (z s i) - 1) dμ` converges to
`∫ (exp (z f) - 1) dμ`. -/
theorem tendsto_integral_cexp_mul_sub_one {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : X → ℝ} {s : ι → X → ℝ} (hs : ∀ i, AEStronglyMeasurable (s i) μ) (hμS : μ S < ∞)
    (hsc : ∀ i x, |s i x| ≤ c) (hsS : ∀ i, support (s i) ⊆ S)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ s i x) l (𝓝 (f x))) (z : ℂ) :
    Tendsto (fun i ↦ ∫ x, (cexp (z * s i x) - 1) ∂μ) l
      (𝓝 (∫ x, (cexp (z * f x) - 1) ∂μ)) := by
  refine tendsto_integral_of_norm_le_of_support_subset (c := Real.exp (‖z‖ * c) + 1)
    (fun i ↦ (by fun_prop : Continuous fun y : ℝ ↦ cexp (z * y) - 1).comp_aestronglyMeasurable
      (hs i)) hμS (fun i x ↦ ?_) (fun i x hx ↦ hsS i fun h ↦ hx (by simp [h])) ?_
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    gcongr
    exact norm_cexp_mul_ofReal_le z (hsc i x)
  · filter_upwards [hlim] with x hx
    exact ((((continuous_ofReal.tendsto _).const_mul z).cexp).sub_const 1).comp hx

end TauCeti
