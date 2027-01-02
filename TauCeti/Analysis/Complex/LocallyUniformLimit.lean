/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Normed.Lp.Summable

/-!
# Termwise differentiation of locally uniformly convergent series

A series of holomorphic functions on an open set `U ⊆ ℂ` that converges locally uniformly on `U`
can be differentiated termwise: by Weierstrass' theorem
(`TendstoLocallyUniformlyOn.deriv`), the series of derivatives converges locally uniformly on `U`
to the derivative of the sum.

## Main results

* `HasSumLocallyUniformlyOn.deriv`: termwise differentiation of a locally uniformly convergent
  series of holomorphic functions.
-/

public section

open Filter

/-- **Termwise differentiation of a series (Weierstrass).** If `∑ₖ F k` converges locally
uniformly to `g` on an open set `U ⊆ ℂ` and every `F k` is holomorphic on `U`, then `∑ₖ (F k)′`
converges locally uniformly to `g′` on `U`. -/
theorem HasSumLocallyUniformlyOn.deriv {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : ι → ℂ → E} {g : ℂ → E} {U : Set ℂ}
    (hF : HasSumLocallyUniformlyOn F g U) (hU : IsOpen U)
    (hd : ∀ k, DifferentiableOn ℂ (F k) U) :
    HasSumLocallyUniformlyOn (fun k ↦ deriv (F k)) (deriv g) U := by
  rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hF ⊢
  refine (hF.deriv (Eventually.of_forall fun I ↦ DifferentiableOn.fun_sum fun k _ ↦ hd k)
    hU).congr fun I z hz ↦ ?_
  rw [Function.comp_apply]
  exact deriv_fun_sum fun k _ ↦ (hd k).differentiableAt (hU.mem_nhds hz)

/-- Pairing a family of entire functions with square-summable weights gives an entire function
if the family admits a square-summable majorant on a neighborhood of each point. -/
theorem Memℓp.differentiable_tsum_mul {ι : Type*} {v : ι → ℂ} (hv : Memℓp v 2)
    {F : ι → ℂ → ℂ} (hd : ∀ i, Differentiable ℂ (F i))
    (hF : ∀ z : ℂ, ∃ U ∈ nhds z, ∃ g : ι → ℝ, Memℓp g 2 ∧ ∀ x ∈ U, ∀ i, ‖F i x‖ ≤ g i) :
    Differentiable ℂ (fun z ↦ ∑' i, F i z * v i) := by
  intro z
  obtain ⟨U, hU, g, hg, hle⟩ := hF z
  refine (Complex.differentiableOn_tsum_of_summable_norm (hg.summable_mul_of_two hv.norm)
    (fun i ↦ ((hd i).mul_const (v i)).differentiableOn) isOpen_interior
    fun i x hx ↦ ?_).differentiableAt (interior_mem_nhds.mpr hU)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hle x (interior_subset hx) i) (norm_nonneg _)
