/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Basic
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.HessianComparison

/-!
# Degenerate directions of the Hessian of a self-concordant function

Let `f` be self-concordant on `U`. The Hessians of `f` at two points of `U` that are close in the
local norm are comparable (`TauCeti.SelfConcordantOn.hessian_comparison`). Since `U` is convex, it
follows that for every direction `g` the second derivative `D²f(x)[g, g]` is positive at one point
`x` of `U` if and only if it is positive at every point of `U`. A degenerate direction of the
Hessian is therefore degenerate on all of `U`, and a Hessian that is positive definite at one point
of `U` is positive definite on `U`.

## Main results

* `TauCeti.SelfConcordantOn.fderiv_fderiv_self_pos_iff`: for `x, y ∈ U`, `D²f(x)[g, g]` is positive
  if and only if `D²f(y)[g, g]` is.
-/

public section

open scoped Topology

namespace TauCeti.SelfConcordantOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {U : Set E} {x : E}

/-- **The degenerate directions of the Hessian do not depend on the point.** If `f` is
self-concordant on `U` and `x, y ∈ U`, then for every direction `g` the second derivative
`D²f(x)[g, g]` is positive if and only if `D²f(y)[g, g]` is. -/
theorem fderiv_fderiv_self_pos_iff (hf : SelfConcordantOn f U) (hx : x ∈ U) {y : E} (hy : y ∈ U)
    (g : E) :
    0 < fderiv ℝ (fderiv ℝ f) x g g ↔ 0 < fderiv ℝ (fderiv ℝ f) y g g := by
  refine hf.convex.isPreconnected.induction₂
    (fun x y ↦ 0 < fderiv ℝ (fderiv ℝ f) x g g ↔ 0 < fderiv ℝ (fderiv ℝ f) y g g)
    (fun z hz ↦ ?_) (fun _ _ _ _ _ _ ↦ Iff.trans) (fun _ _ _ _ ↦ Iff.symm) hx hy
  -- The Hessians at `z` and at the points `w` with `|w - z|_z < 1` are comparable.
  have hc : Continuous fun w ↦ localNorm f z (w - z) := by
    simp only [localNorm_def]
    fun_prop
  have hz1 : ∀ᶠ w in 𝓝 z, localNorm f z (w - z) < 1 :=
    hc.continuousAt.eventually_lt_const (by simp)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hz1] with w hw hr
  have hsq : 0 < (1 - localNorm f z (w - z)) ^ 2 := pow_pos (sub_pos.2 hr) 2
  obtain ⟨h1, h2⟩ := hf.hessian_comparison (h := w - z) hz (by simpa using hw) hr g
  rw [add_sub_cancel] at h1 h2
  exact ⟨fun h ↦ (mul_pos hsq h).trans_le h1, fun h ↦ (div_pos_iff_of_pos_right hsq).1
    (h.trans_le h2)⟩

end TauCeti.SelfConcordantOn
