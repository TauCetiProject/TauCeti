/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.KLFun
import TauCeti.Probability.Moments.Basic

/-!
# Quadratic expansion of entropy at a constant

For a probability measure `μ` and `f ∈ L⁴(μ)`, the quadratic coefficient of `Ent_μ((1 + t f)²)`
is twice the variance of `f` (`MeasureTheory.Measure.tendsto_entropy_sq_affine_div_sq`).
This turns logarithmic Sobolev inequalities into variance bounds, both on finite state spaces and
for smooth functions. The constant-function perturbation in the finite case follows Colin Defant's
[CycleCutoff proof](https://github.com/AxiomMath/CycleCutoff/blob/4e849131d4de455192aaae9ef510b90a1e81fb2b/CycleCutoff/Generator/LsiImpliesPoincare.lean#L60-L130).

Subtracting the tangent at one from `x log x` leaves `InformationTheory.klFun`. It has a double
zero there and is bounded above by `(x - 1)²` on the nonnegative half-line. Thus a fourth moment
suffices for dominated convergence, even when no neighbourhood of zero keeps `1 + t f` positive.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}

/-- A fourth moment suffices for integrability of the entropy integrand of a square on a
finite measure space. -/
theorem MemLp.integrable_sq_mul_log_sq [IsFiniteMeasure μ] (hf : MemLp f 4 μ) :
    Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ := by
  refine ((integrable_const (1 : ℝ)).add (hf.integrable_norm_pow' (p := 4))).mono'
    (Real.continuous_mul_log.comp_aestronglyMeasurable (hf.aestronglyMeasurable.pow 2))
    (.of_forall fun x ↦ ?_)
  rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, (by decide : Even 4).pow_abs,
    show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
  exact Real.abs_mul_log_le_one_add_sq _

namespace Measure

-- Both the pointwise square and its expectation have this quadratic form. The second-order
-- coefficient of the argument drops out because the derivative of `klFun` vanishes at one.
private theorem tendsto_klFun_quadratic_div_sq (a b : ℝ) :
    Tendsto (fun t : ℝ ↦ klFun (1 + 2 * t * a + t ^ 2 * b) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (2 * a ^ 2)) := by
  let g (t : ℝ) := 1 + 2 * t * a + t ^ 2 * b
  let d (t : ℝ) := 2 * a + 2 * t * b
  have hg (t : ℝ) : HasDerivAt g (d t) t := by
    simpa [g, d] using ((((hasDerivAt_id' t).const_mul 2).mul_const a).const_add 1).fun_add
      ((hasDerivAt_pow 2 t).mul_const b)
  have hd : HasDerivAt d (2 * b) 0 := by
    simpa [d] using (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const b).const_add (2 * a)
  have hD : HasDerivAt (fun t ↦ Real.log (g t) * d t) (2 * (2 * a ^ 2)) 0 := by
    refine (((hg 0).log (by simp [g])).fun_mul hd).congr_deriv ?_
    simp [g, d]; ring
  refine hD.tendsto_div_sq_nhdsNE (f := fun t ↦ klFun (g t)) ?_ (by simp [g, klFun_one])
    (by simp [g])
  filter_upwards [(hg 0).continuousAt.eventually_ne (y := 0) (by simp [g])] with t ht
  exact (hasDerivAt_klFun ht).comp t (hg t)

private theorem tendsto_integral_klFun_sq_affine_div_sq [IsFiniteMeasure μ] (hf : MemLp f 4 μ) :
    Tendsto (fun t : ℝ ↦ (∫ x, klFun ((1 + t * f x) ^ 2) ∂μ) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (2 * ∫ x, f x ^ 2 ∂μ)) := by
  have hf₂ : MemLp f 2 μ := hf.mono_exponent (by norm_num)
  simp_rw [← integral_div, ← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ 2 * ((2 * f x) ^ 2 + ‖f x‖ ^ 4)) (.of_forall fun t ↦ ?_) ?_
    ((((hf₂.const_mul 2).integrable_sq).add (hf.integrable_norm_pow' (p := 4))).const_mul 2)
    (.of_forall fun x ↦ ?_)
  · have := hf.aestronglyMeasurable
    fun_prop
  · have hsmall : ∀ᶠ t : ℝ in 𝓝 0, t ^ 2 < 1 :=
      (tendsto_id.pow 2).eventually (gt_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hsmall.filter_mono nhdsWithin_le_nhds] with t ht ht₂
    have ht₀ : t ≠ 0 := ht
    refine .of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (div_nonneg (klFun_nonneg (sq_nonneg _)) (sq_nonneg _))]
    calc
      _ ≤ ((1 + t * f x) ^ 2 - 1) ^ 2 / t ^ 2 :=
        div_le_div_of_nonneg_right (TauCeti.klFun_le_sq_sub_one (sq_nonneg _)) (sq_nonneg _)
      _ = (2 * f x + t * f x ^ 2) ^ 2 := by field_simp; ring
      _ ≤ 2 * ((2 * f x) ^ 2 + (t * f x ^ 2) ^ 2) := add_sq_le
      _ ≤ _ := by
        rw [mul_pow t, Real.norm_eq_abs, (by decide : Even 4).pow_abs,
          show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
        gcongr
        exact mul_le_of_le_one_left (sq_nonneg _) ht₂.le
  · exact (tendsto_klFun_quadratic_div_sq (f x) (f x ^ 2)).congr fun t ↦ by ring_nf

/-- For a probability measure and `f ∈ L⁴`, the entropy of `(1 + t f)²` divided by `t²` tends
to twice the variance of `f` as nonzero `t` tends to zero. -/
theorem tendsto_entropy_sq_affine_div_sq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hf : MemLp f 4 μ) :
    Tendsto (fun t : ℝ ↦ μ.entropy (fun x ↦ (1 + t * f x) ^ 2) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (2 * Var[f; μ])) := by
  have hf₂ : MemLp f 2 μ := hf.mono_exponent (by norm_num)
  rw [variance_eq_sub hf₂, mul_sub]
  refine ((tendsto_integral_klFun_sq_affine_div_sq hf).sub
    (tendsto_klFun_quadratic_div_sq (∫ x, f x ∂μ) (∫ x, f x ^ 2 ∂μ))).congr fun t ↦ ?_
  have hg : MemLp (fun x ↦ 1 + t * f x) 4 μ := (memLp_const 1).add (hf.const_mul t)
  -- The affine terms subtracted in `klFun` cancel between the integral and the mean.
  rw [TauCeti.integral_klFun_comp (h := fun x ↦ (1 + t * f x) ^ 2)
    (hg.aestronglyMeasurable.pow 2) hg.integrable_sq_mul_log_sq, probReal_univ]
  rw [entropy_def, TauCeti.integral_add_mul_sq hf₂, one_pow, mul_one, klFun_apply]
  ring

end Measure

end MeasureTheory
