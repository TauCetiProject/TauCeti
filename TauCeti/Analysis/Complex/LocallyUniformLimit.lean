/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit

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
