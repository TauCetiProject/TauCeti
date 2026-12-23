/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Regularity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Velocity and acceleration along an integral curve

For a time-dependent equation `y' = f(t, y)`, regularity of the field along the graph of
the solution controls the Taylor expansion of `y`. The velocity `t ↦ f t (y t)` inherits
the regularity of the field, and the solution gains one derivative. The regularity gain specializes
the total differential equation theorem `TauCeti.contDiffOn_succ_of_hasFDerivWithinAt_comp`.

The acceleration is the derivative of the field in the direction `(1, f t (y t))`.
It gives a derivative of the velocity within the time set, including one-sided derivatives
at interval endpoints. It also works on a singleton, where the derivative is not unique.
For a field of class `C²` along the graph on a compact interval,
`IsIntegralCurveOn.exists_lipschitzOnWith_velocity_acceleration` supplies both Lipschitz
constants needed for the cubic defect estimates of the midpoint and trapezoidal methods.
No completeness of the state space is required.
-/

public section

open Set Function
open scoped ContDiff NNReal

namespace IsIntegralCurveOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {y : ℝ → E} {f : ℝ → E → E} {s : Set ℝ} {n : ℕ∞}

/-- A solution gains one derivative over the joint regularity of the field on its graph.
The time set is arbitrary and the order may be infinite. -/
theorem contDiffOn_succ (hy : IsIntegralCurveOn y f s)
    (hf : ContDiffOn ℝ n (uncurry f) ((fun t ↦ (t, y t)) '' s)) :
    ContDiffOn ℝ (n + 1) y s :=
  TauCeti.contDiffOn_succ_of_hasFDerivWithinAt_comp
    (V := fun p ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (uncurry f p))
    (contDiffOn_const.smulRight hf) (mapsTo_image _ _)
    fun t ht ↦ (hy t ht).hasFDerivWithinAt

/-- The velocity has the same regularity as the field on the solution graph. -/
theorem contDiffOn_velocity (hy : IsIntegralCurveOn y f s)
    (hf : ContDiffOn ℝ n (uncurry f) ((fun t ↦ (t, y t)) '' s)) :
    ContDiffOn ℝ n (fun t ↦ f t (y t)) s :=
  hf.comp (contDiffOn_id.prodMk (hy.contDiffOn_succ hf).of_succ) (mapsTo_image _ _)

/-- Acceleration along a solution is the total derivative of the field applied to the
time-velocity pair. Only differentiability at the point in question is needed. -/
theorem hasDerivWithinAt_velocity (hy : IsIntegralCurveOn y f s) {t : ℝ} (ht : t ∈ s)
    (hf : DifferentiableAt ℝ (uncurry f) (t, y t)) :
    HasDerivWithinAt (fun r ↦ f r (y r)) (fderiv ℝ (uncurry f) (t, y t) (1, f t (y t))) s t :=
  hf.hasFDerivAt.comp_hasDerivWithinAt (f := fun r ↦ (r, y r)) t
    ((hasDerivAt_id' t).hasDerivWithinAt.prodMk (hy t ht))

/-- A field of class `C^(n+1)` at each point of the solution graph gives a `C^n`
acceleration on the time set. -/
theorem contDiffOn_acceleration (hy : IsIntegralCurveOn y f s)
    (hf : ∀ t ∈ s, ContDiffAt ℝ (n + 1) (uncurry f) (t, y t)) :
    ContDiffOn ℝ n (fun t ↦ fderiv ℝ (uncurry f) (t, y t) (1, f t (y t))) s := by
  have h : ContDiffOn ℝ n (uncurry f) ((fun t ↦ (t, y t)) '' s) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ((hf t ht).of_le le_self_add).contDiffWithinAt
  have hg := contDiffOn_id.prodMk (hy.contDiffOn_succ h).of_succ
  have hd : ContDiffOn ℝ n (fderiv ℝ (uncurry f)) ((fun t ↦ (t, y t)) '' s) := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hf t ht).fderiv_right_succ.contDiffWithinAt
  exact (hd.comp hg (mapsTo_image _ _)).clm_apply
    (contDiffOn_const.prodMk (hy.contDiffOn_velocity h))

/-- On a compact convex time set, a field of class `C²` at the points of the solution graph
gives a Lipschitz velocity with a Lipschitz derivative. The same constants work for all
steps in the interval. -/
theorem exists_lipschitzOnWith_velocity_acceleration (hy : IsIntegralCurveOn y f s)
    (hf : ∀ t ∈ s, ContDiffAt ℝ 2 (uncurry f) (t, y t)) (hs : Convex ℝ s) (hc : IsCompact s) :
    ∃ (M₂ M₃ : ℝ≥0) (y₂ : ℝ → E), LipschitzOnWith M₂ (fun t ↦ f t (y t)) s ∧
      (∀ t ∈ s, HasDerivWithinAt (fun r ↦ f r (y r)) (y₂ t) s t) ∧ LipschitzOnWith M₃ y₂ s := by
  have h : ContDiffOn ℝ (2 : ℕ∞) (uncurry f) ((fun t ↦ (t, y t)) '' s) := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hf t ht).contDiffWithinAt
  obtain ⟨M₂, h₂⟩ := (hy.contDiffOn_velocity h).exists_lipschitzOnWith (by simp) hs hc
  obtain ⟨M₃, h₃⟩ := (hy.contDiffOn_acceleration (n := 1) hf).exists_lipschitzOnWith
    (by simp) hs hc
  exact ⟨M₂, M₃, _, h₂, fun t ht ↦ hy.hasDerivWithinAt_velocity ht
    ((hf t ht).differentiableAt (by norm_num)), h₃⟩

end IsIntegralCurveOn
