/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.FDeriv.Const
import TauCeti.Analysis.Convex.Lipschitz

/-!
# The `C¹` distance at a point only depends on the germ

The distance `‖f x - y‖ + ‖Df(x) - A‖` of a map `f` at `x` to a value `y` and a linear map `A`
only depends on `f` near `x`. In particular, a map vanishing near `x` is at the distance
`‖y‖ + ‖A‖`. Estimates of this distance on cut-off maps, such as the distance to a stationary
cylinder along an end of a punctured surface, use these on the parts where the cutoff is `1` or
`0`.

In the same way, a bound on the derivative of a map `g` passes to a map that agrees with `g` near a
closed set and is constant off it (`Filter.EventuallyEq.norm_fderiv_le_of_isClosed`), as for a
truncation of `g`, and so does a Lipschitz bound on that derivative
(`Filter.EventuallyEq.lipschitzWith_fderiv_of_isClosed`), since a Lipschitz bound on any map passes
to such a map (`Filter.EventuallyEq.lipschitzWith_of_isClosed`).

## Main results

* `Filter.EventuallyEq.norm_sub_add_norm_fderiv_sub_eq`: two maps which agree near `x` are at the
  same `C¹` distance at `x` from `y` and `A`.
* `Filter.EventuallyEq.norm_sub_add_norm_fderiv_sub_eq_norm_add_norm`: a map vanishing near `x` is
  at the `C¹` distance `‖y‖ + ‖A‖` at `x` from `y` and `A`.
* `Filter.EventuallyEq.lipschitzWith_of_isClosed`: a Lipschitz bound on `k` passes to a map that
  agrees with `k` near a closed set and is constant off it.
* `Filter.EventuallyEq.norm_fderiv_le_of_isClosed` and
  `Filter.EventuallyEq.lipschitzWith_fderiv_of_isClosed`: bounds on the derivative and its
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

namespace Filter.EventuallyEq

open Set

section Truncation

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f g : E → F} {D : Set E} {c : F}

/-- **Derivative bounds of a truncation.** A bound on the derivative of a map `g` passes to a map
`f` that agrees with `g` near a closed set `D` and is constant off `D`. -/
theorem norm_fderiv_le_of_isClosed (hfg : f =ᶠ[𝓝ˢ D] g) (hD : IsClosed D)
    (hc : ∀ y ∉ D, f y = c) {C : ℝ} (hg : ∀ y, ‖fderiv 𝕜 g y‖ ≤ C) (y : E) :
    ‖fderiv 𝕜 f y‖ ≤ C := by
  by_cases hy : y ∈ D
  · exact (EventuallyEq.fderiv (𝕜 := 𝕜)
      (eventually_nhdsSet_iff_forall.1 hfg y hy)).self_of_nhds ▸ hg y
  · rw [(EventuallyEq.fderiv_eq (𝕜 := 𝕜) (f := fun _ ↦ c)
      (eventually_of_mem (hD.isOpen_compl.mem_nhds hy) hc)), fderiv_const_apply, norm_zero]
    exact (norm_nonneg _).trans (hg y)

end Truncation

section Lipschitz

variable {E X : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]
  {h k : E → X} {D : Set E} {c : X}

/-- **Lipschitz bounds of a truncation.** A Lipschitz bound on a map `k` passes to a map `h` that
agrees with `k` near a closed set `D` and is constant off `D`. -/
theorem lipschitzWith_of_isClosed (hhk : h =ᶠ[𝓝ˢ D] k) (hD : IsClosed D)
    (hc : ∀ y ∉ D, h y = c) {C : NNReal} (hk : LipschitzWith C k) : LipschitzWith C h := by
  refine lipschitzOnWith_univ.1 (convex_univ.lipschitzOnWith_of_locally_dist_le fun x _ ↦ ?_)
  rw [nhdsWithin_univ]
  by_cases hx : x ∈ D
  · have hx' := eventually_nhdsSet_iff_forall.1 hhk x hx
    filter_upwards [hx'] with y hy
    rw [hy, hx'.self_of_nhds]
    exact hk.dist_le_mul y x
  · filter_upwards [hD.isOpen_compl.mem_nhds hx] with y hy
    rw [hc y hy, hc x hx, dist_self]
    positivity

end Lipschitz

/-- **The Lipschitz constant of the derivative of a truncation.** A Lipschitz bound on the
derivative of a map `g` passes to a map `f` that agrees with `g` near a closed set `D` and is
constant off `D`. -/
theorem lipschitzWith_fderiv_of_isClosed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {D : Set E} (hfg : f =ᶠ[𝓝ˢ D] g)
    (hD : IsClosed D) {c : F} (hc : ∀ y ∉ D, f y = c) {C : NNReal}
    (hgL : LipschitzWith C (fderiv ℝ g)) : LipschitzWith C (fderiv ℝ f) := by
  have hD' : fderiv ℝ f =ᶠ[𝓝ˢ D] fderiv ℝ g := eventually_nhdsSet_iff_forall.2 fun y hy ↦
    EventuallyEq.fderiv (eventually_nhdsSet_iff_forall.1 hfg y hy)
  refine hD'.lipschitzWith_of_isClosed hD (c := 0) (fun y hy ↦ ?_) hgL
  rw [EventuallyEq.fderiv_eq (𝕜 := ℝ) (f := fun _ ↦ c)
    (eventually_of_mem (hD.isOpen_compl.mem_nhds hy) hc), fderiv_const_apply]

end Filter.EventuallyEq
