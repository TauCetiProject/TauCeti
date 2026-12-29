/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The `C¹` distance at a point only depends on the germ

The distance `‖f x - y‖ + ‖Df(x) - A‖` of a map `f` at `x` to a value `y` and a linear map `A`
only depends on `f` near `x`. In particular, a map vanishing near `x` is at the distance
`‖y‖ + ‖A‖`. Estimates of this distance on cut-off maps, such as the distance to a stationary
cylinder along an end of a punctured surface, use these on the parts where the cutoff is `1` or
`0`.

In the same way, bounds on the derivative of a map `g` and on the Lipschitz constant of that
derivative pass to a `C²` map that agrees with `g` near a closed set and is constant off it
(`norm_fderiv_le_and_lipschitzWith_of_eventuallyEq_nhdsSet`), as for a truncation of `g`.

## Main results

* `Filter.EventuallyEq.norm_sub_add_norm_fderiv_sub_eq`: two maps which agree near `x` are at the
  same `C¹` distance at `x` from `y` and `A`.
* `Filter.EventuallyEq.norm_sub_add_norm_fderiv_sub_eq_norm_add_norm`: a map vanishing near `x` is
  at the `C¹` distance `‖y‖ + ‖A‖` at `x` from `y` and `A`.
* `norm_fderiv_le_and_lipschitzWith_of_eventuallyEq_nhdsSet`: bounds on the derivative and its
  Lipschitz constant pass to a map that agrees with `g` near a closed set and is constant off it.
-/

public section

open scoped Topology

namespace Filter.EventuallyEq

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f g : E → F} {x : E}

/-- Two maps which agree near `x` are at the same `C¹` distance at `x` from a value `y` and a
linear map `A`. -/
theorem norm_sub_add_norm_fderiv_sub_eq (h : f =ᶠ[𝓝 x] g) (y : F) (A : E →L[𝕜] F) :
    ‖f x - y‖ + ‖fderiv 𝕜 f x - A‖ = ‖g x - y‖ + ‖fderiv 𝕜 g x - A‖ := by
  rw [h.eq_of_nhds, h.fderiv_eq]

/-- A map which vanishes near `x` is at the `C¹` distance `‖y‖ + ‖A‖` at `x` from a value `y` and a
linear map `A`. -/
theorem norm_sub_add_norm_fderiv_sub_eq_norm_add_norm (h : f =ᶠ[𝓝 x] 0) (y : F)
    (A : E →L[𝕜] F) : ‖f x - y‖ + ‖fderiv 𝕜 f x - A‖ = ‖y‖ + ‖A‖ := by
  rw [h.norm_sub_add_norm_fderiv_sub_eq, fderiv_zero, Pi.zero_apply, Pi.zero_apply, zero_sub,
    zero_sub, norm_neg, norm_neg]

end Filter.EventuallyEq

open Filter Set in
/-- **Derivative bounds of a truncation.** The bounds of the derivative of a map `g` and of the
Lipschitz constant of that derivative pass to a `C²` map `f` that agrees with `g` near a closed set
`D` and is constant off `D`. -/
theorem norm_fderiv_le_and_lipschitzWith_of_eventuallyEq_nhdsSet {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} (hf : ContDiff ℝ 2 f) {D : Set E} (hD : IsClosed D) (hfg : f =ᶠ[𝓝ˢ D] g)
    {c : F} (hc : ∀ y ∉ D, f y = c) {C : NNReal} (hg : ∀ y, ‖fderiv ℝ g y‖ ≤ C)
    (hgL : LipschitzWith C (fderiv ℝ g)) :
    (∀ y, ‖fderiv ℝ f y‖ ≤ C) ∧ LipschitzWith C (fderiv ℝ f) := by
  have hin {y : E} (hy : y ∈ D) : fderiv ℝ f =ᶠ[𝓝 y] fderiv ℝ g :=
    EventuallyEq.fderiv (eventually_nhdsSet_iff_forall.1 hfg y hy)
  have hout {y : E} (hy : y ∉ D) : fderiv ℝ f =ᶠ[𝓝 y] fun _ ↦ 0 := by
    simpa using EventuallyEq.fderiv (𝕜 := ℝ) (f₁ := f) (f := fun _ ↦ c)
      (eventually_of_mem (hD.isOpen_compl.mem_nhds hy) hc)
  refine ⟨fun y ↦ ?_, lipschitzWith_of_nnNorm_fderiv_le
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) fun y ↦ ?_⟩
  · by_cases hy : y ∈ D
    · exact (hin hy).self_of_nhds ▸ hg y
    · simp [(hout hy).self_of_nhds]
  · by_cases hy : y ∈ D
    · rw [(hin hy).fderiv_eq]
      exact norm_fderiv_le_of_lipschitz ℝ hgL
    · simp [(hout hy).fderiv_eq]
