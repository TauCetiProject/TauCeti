/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Entropy at a constant function on a finite state space

* `MeasureTheory.Measure.tendsto_entropy_sq_affine_div_sq` is the quadratic entropy limit.
* `MeasureTheory.Measure.continuous_entropy_sq_finite` gives continuity in the observable.

The constant-function perturbation follows the strategy of Colin Defant's
[CycleCutoff proof](https://github.com/AxiomMath/CycleCutoff/blob/4e849131d4de455192aaae9ef510b90a1e81fb2b/CycleCutoff/Generator/LsiImpliesPoincare.lean#L60-L130).
This proof computes the coefficient by differentiation and uses the caller's probability measure.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace MeasureTheory.Measure

private theorem tendsto_div_sq_of_hasDerivAt {F D : ℝ → ℝ} {a : ℝ}
    (hF : ∀ᶠ t in 𝓝 0, HasDerivAt F (D t) t) (hD : HasDerivAt D (2 * a) 0)
    (hF0 : F 0 = 0) (hD0 : D 0 = 0) :
    Tendsto (fun t => F t / t ^ 2) (𝓝[≠] 0) (𝓝 a) := by
  have hDlim := hD.tendsto_slope_zero
  have hquot : Tendsto (fun t => D t / (2 * t)) (𝓝[≠] 0) (𝓝 a) := by
    have h := hDlim.div_const 2
    have he (t : ℝ) : ((0 + t)⁻¹ • (D (0 + t) - D 0)) / 2 = D t / (2 * t) := by
      simp only [zero_add, hD0, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
      ring
    simp only [zero_add] at h he
    simpa only [he, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h
  have hlim : Tendsto F (𝓝 0) (𝓝 0) := by
    simpa only [hF0] using (hF.self_of_nhds).continuousAt.tendsto
  have hsq : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2 : Continuous fun t : ℝ => t ^ 2).continuousAt (x := 0) |>.tendsto
  exact HasDerivAt.lhopital_zero_nhdsNE (hF.filter_mono nhdsWithin_le_nhds)
    (Eventually.of_forall fun t => by
      simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
        (hasDerivAt_id t).fun_pow 2)
    (by filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_ne_zero (by norm_num) (by simpa using ht))
    (hlim.mono_left nhdsWithin_le_nhds) (hsq.mono_left nhdsWithin_le_nhds) hquot

private theorem hasDerivAt_affine_sq (c t : ℝ) :
    HasDerivAt (fun s => (1 + s * c) ^ 2) (2 * (1 + t * c) * c) t := by
  simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul] using
    (((hasDerivAt_id t).mul_const c).const_add 1).fun_pow 2

private theorem hasDerivAt_mul_log_comp {f : ℝ → ℝ} {a t : ℝ}
    (hf : HasDerivAt f a t) (ht : f t ≠ 0) :
    HasDerivAt (fun s => f s * Real.log (f s)) ((Real.log (f t) + 1) * a) t :=
  (Real.hasDerivAt_mul_log ht).comp t hf

private theorem hasDerivAt_log_mul_of_one {f D : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a 0) (hD : HasDerivAt D b 0) (h : f 0 = 1) :
    HasDerivAt (fun s => (Real.log (f s) + 1) * D s) (a * D 0 + b) 0 := by
  have hn : f 0 ≠ 0 := by simp [h]
  simpa only [h, Real.log_one, zero_add, div_one, one_mul] using
    ((hf.log hn).add_const 1).fun_mul hD

private theorem variance_coefficient {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure S) [IsProbabilityMeasure μ] (f : S → ℝ) :
    let w (x : S) := μ.real {x}
    2 * (2 * Var[f; μ]) =
      (∑ x, w x * ((2 * f x) * (2 * f x) + 2 * f x ^ 2)) -
        ((∑ x, w x * (2 * f x)) * (∑ x, w x * (2 * f x)) + ∑ x, w x * (2 * f x ^ 2)) := by
  let w (x : S) := μ.real {x}
  have hf2 : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 Integrable.of_finite
  simp only [variance_eq_sub hf2, integral_fintype Integrable.of_finite, Pi.pow_apply, smul_eq_mul]
  change 2 * (2 * ((∑ x, w x * f x ^ 2) - (∑ x, w x * f x) ^ 2)) = _
  have hm : ∑ x, w x * (2 * f x) = 2 * ∑ x, w x * f x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hs (c : ℝ) : ∑ x, w x * (c * f x ^ 2) = c * ∑ x, w x * f x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change _ = (∑ x, w x * ((2 * f x) * (2 * f x) + 2 * f x ^ 2)) -
    ((∑ x, w x * (2 * f x)) * (∑ x, w x * (2 * f x)) + ∑ x, w x * (2 * f x ^ 2))
  simp_rw [show ∀ x : ℝ, (2 * x) * (2 * x) + 2 * x ^ 2 = 6 * x ^ 2 by
    intro x
    ring, hm, hs]
  ring

/-- At the constant function one, the entropy of `(1 + t f)²` divided by `t²` tends to
twice the variance of `f`. -/
theorem tendsto_entropy_sq_affine_div_sq {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure S) [IsProbabilityMeasure μ] (f : S → ℝ) :
    Tendsto (fun t : ℝ => μ.entropy (fun x => (1 + t * f x) ^ 2) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (2 * Var[f; μ])) := by
  let := Fintype.ofFinite S
  let w (x : S) := μ.real {x}
  let g (x : S) (t : ℝ) := (1 + t * f x) ^ 2
  let dg (x : S) (t : ℝ) := 2 * (1 + t * f x) * f x
  let m (t : ℝ) := ∑ x, w x * g x t
  let dm (t : ℝ) := ∑ x, w x * dg x t
  let D (t : ℝ) :=
    (∑ x, w x * ((Real.log (g x t) + 1) * dg x t)) - (Real.log (m t) + 1) * dm t
  have hw : ∑ x, w x = 1 := by simp [w, sum_measureReal_singleton]
  have hm0 : m 0 = 1 := by simpa [m, g] using hw
  have hg (x : S) (t : ℝ) : HasDerivAt (g x) (dg x t) t := hasDerivAt_affine_sq (f x) t
  have hm (t : ℝ) : HasDerivAt m (dm t) t :=
    HasDerivAt.fun_sum fun x _ ↦ (hg x t).const_mul (w x)
  have he (t : ℝ) :
      μ.entropy (fun x => g x t) =
        (∑ x, w x * (g x t * Real.log (g x t))) - m t * Real.log (m t) := by
    simp only [entropy_def, integral_fintype Integrable.of_finite, smul_eq_mul, w, m]
  have hg_ne (x : S) : ∀ᶠ t in 𝓝 (0 : ℝ), g x t ≠ 0 :=
    (hg x 0).continuousAt.eventually_ne (by simp [g])
  have hm_ne : ∀ᶠ t in 𝓝 (0 : ℝ), m t ≠ 0 :=
    (hm 0).continuousAt.eventually_ne (by simp [hm0])
  refine tendsto_div_sq_of_hasDerivAt (D := D) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_all.2 hg_ne, hm_ne] with t hgt hmt
    change HasDerivAt (fun t => μ.entropy (fun x => g x t)) (D t) t
    simp_rw [he]
    exact (HasDerivAt.fun_sum fun x _ =>
      (hasDerivAt_mul_log_comp (hg x t) (hgt x)).const_mul (w x)).sub
        (hasDerivAt_mul_log_comp (hm t) hmt)
  · have hdg (x : S) : HasDerivAt (dg x) (2 * f x ^ 2) 0 := by
      have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (f x)).const_add 1).const_mul 2).mul_const
        (f x)
      convert h using 1
      · simp only [dg, id_eq]
      · ring
    have hdm : HasDerivAt dm (∑ x, w x * (2 * f x ^ 2)) 0 :=
      HasDerivAt.fun_sum fun x _ ↦ (hdg x).const_mul (w x)
    have h := (HasDerivAt.fun_sum (u := univ) fun x _ =>
      (hasDerivAt_log_mul_of_one (hg x 0) (hdg x) (by simp [g])).const_mul (w x)).sub
        (hasDerivAt_log_mul_of_one (hm 0) hdm hm0)
    convert h using 1
    simpa only [dg, zero_mul, add_zero, mul_one, dm] using variance_coefficient μ f
  · simp
  · simp [D, g, hm0, dm]

/-- Squared-function entropy is continuous on a finite state space. -/
theorem continuous_entropy_sq_finite {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure S) [IsFiniteMeasure μ] :
    Continuous (fun f : S → ℝ => μ.entropy (fun x => f x ^ 2)) := by
  let := Fintype.ofFinite S
  let m (f : S → ℝ) := ∑ x, μ.real {x} * f x ^ 2
  have hm : Continuous m := by
    unfold m
    fun_prop
  have h (x : S) : Continuous (fun f : S → ℝ =>
      μ.real {x} * (f x ^ 2 * Real.log (f x ^ 2))) :=
    (Real.continuous_mul_log.comp ((continuous_apply x).pow 2)).const_mul _
  simp only [funext fun f : S → ℝ => μ.entropy_def (fun x => f x ^ 2),
    integral_fintype Integrable.of_finite, smul_eq_mul]
  exact (continuous_finsetSum _ (fun x _ => h x)).sub (Real.continuous_mul_log.comp hm)

end MeasureTheory.Measure
