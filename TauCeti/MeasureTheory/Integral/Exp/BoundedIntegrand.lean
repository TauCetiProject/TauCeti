/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.MeasureTheory.Integral.Bochner.Convergence

/-!
# Complex exponentials of bounded integrands supported in a set of finite measure

Let `g : X → ℝ` be bounded by `c` and vanish outside a set `S` of finite measure. Then
`exp (z ∫ g dμ)` is bounded in modulus by `exp (‖z‖ c μ(S))`, and the integrals
`∫ (exp (z g) - 1) dμ` depend continuously on `g` under bounded almost-everywhere convergence.
These are the estimates behind the exponential formulas for integrals against Poisson random
measures.

## Main results

* `TauCeti.MeasureTheory.norm_cexp_mul_integral_le`: `‖exp (z ∫ g dμ)‖ ≤ exp (‖z‖ c μ(S))`.
* `TauCeti.MeasureTheory.tendsto_integral_cexp_mul_sub_one`:
  `∫ (exp (z gₖ) - 1) dμ → ∫ (exp (z g) - 1) dμ` for such real `gₖ` converging almost everywhere
  to `g`.
-/

public section

open MeasureTheory Filter Function Complex
open scoped ENNReal Topology

namespace TauCeti.MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X} {c : ℝ}

/-- The modulus of `exp (z ∫ g dμ)` for `g` bounded by `c` and vanishing outside a set `S` of
finite measure is at most `exp (‖z‖ c μ(S))`. -/
theorem norm_cexp_mul_integral_le {g : X → ℝ} (hμS : μ S < ∞) (hg : ∀ x, |g x| ≤ c)
    (hgS : support g ⊆ S) (z : ℂ) :
    ‖cexp (z * ∫ x, g x ∂μ)‖ ≤ Real.exp (‖z‖ * c * μ.real S) := by
  rw [mul_assoc]
  refine norm_exp_mul_ofReal_le z ?_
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
    exact norm_exp_mul_ofReal_le z (hsc i x)
  · filter_upwards [hlim] with x hx
    exact ((((continuous_ofReal.tendsto _).const_mul z).cexp).sub_const 1).comp hx

end TauCeti.MeasureTheory
