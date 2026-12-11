/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Entire functions on a complex normed space have no zero divisors

Let `E` be a complex normed space, of any dimension, and `A` a normed algebra over `ℂ` without
zero divisors. If `f, g : E → A` are complex differentiable on `E` and `f * g = 0`, then `f = 0`
or `g = 0` (`Differentiable.eq_zero_or_eq_zero_of_mul_eq_zero`).

No analyticity on `E` is used, so no hypothesis of finite dimension is needed: if `g w ≠ 0`, then
`g` does not vanish near `w`, so `f` vanishes near `w`. For every `z` the restriction of `f` to the
complex line through `z` and `w` is an entire function of one variable that vanishes near the
parameter of `w`, so it vanishes, in particular at `z`. That restriction is read in the completion
of `A`, where entire functions of one variable are analytic; the completion may have zero
divisors, which is why the product is used in `A` only. For analytic functions on a preconnected
open set, see `AnalyticOnNhd.eqOn_zero_or_eqOn_zero_of_mul_eq_zero`.

## Main results

* `Differentiable.eq_zero_or_eq_zero_of_mul_eq_zero`: if `f` and `g` are complex differentiable on
  a complex normed space, with values in a normed algebra without zero divisors, and `f * g = 0`,
  then `f = 0` or `g = 0`.

## References

* J. Mujica, *Complex Analysis in Banach Spaces*, North-Holland Mathematics Studies 120, 1986
  (the identity principle for holomorphic mappings between normed spaces).
-/

public section

open Filter Set UniformSpace
open scoped Topology

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedRing A] [NormedAlgebra ℂ A]
  [NoZeroDivisors A]

/-- **Entire functions on a complex normed space have no zero divisors.** If `f` and `g` are
complex differentiable on a complex normed space, with values in a normed algebra without zero
divisors, and `f * g = 0`, then `f = 0` or `g = 0`. -/
theorem Differentiable.eq_zero_or_eq_zero_of_mul_eq_zero {f g : E → A} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hfg : f * g = 0) : f = 0 ∨ g = 0 := by
  refine or_iff_not_imp_right.mpr fun hg_ne ↦ funext fun z ↦ ?_
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hg_ne
  -- The restriction of `f` to the complex line through `z` and `w`, read in the completion of `A`.
  set φ : ℂ → Completion A := fun t ↦ Completion.toComplₗᵢ (𝕜 := ℂ) (f (z + t • (w - z))) with hφ
  have hφ_an : AnalyticOnNhd ℂ φ univ := fun t _ ↦
    Differentiable.analyticAt (by simp only [hφ]; fun_prop) t
  -- Near the parameter `1` of `w` the function `g` does not vanish, so `f` vanishes.
  have hg_ne : ∀ᶠ t : ℂ in 𝓝 1, g (z + t • (w - z)) ≠ 0 :=
    (hg.continuous.comp (by fun_prop)).continuousAt.eventually_ne (by simpa using hw)
  have hφ_one : φ =ᶠ[𝓝 1] 0 := by
    filter_upwards [hg_ne] with t ht
    simp [hφ, (mul_eq_zero.mp (congrFun hfg (z + t • (w - z)))).resolve_right ht]
  simpa [hφ] using hφ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ 1) hφ_one (mem_univ 0)
