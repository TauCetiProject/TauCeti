/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The derivative of a time-dependent map along a curve

Let `f : ℝ → E → F` be a time-dependent map and `c` a curve in `E`. The chain rule
`d/dt f(t, c(t)) = ∂ₜf(t, c(t)) + D_x f(t, c(t)) c'(t)` is usually derived from the joint
differentiability of `f` at `(t, c(t))`. This file proves it when the spatial derivative of `f` is
jointly continuous at `(t, c(t))` and the time derivative merely exists at fixed position `c(t)`.
The time derivatives may be taken within a set, for instance one-sided at the endpoints of an
interval. For a velocity field `f = u` and a particle trajectory `c`, this is the material
derivative `∂ₜu + (u · ∇)u`.

## Main results

* `TauCeti.hasDerivWithinAt_comp_curve_of_continuousWithinAt`: the chain rule along a curve.
-/

public section

open Asymptotics Filter Set Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The chain rule along a curve.** Let `c` be a curve with derivative `c'` at `t` within `s`.
Suppose that `f(·, c t)` has derivative `d` at `t` within `s`, and that, for times in `s` near `t`
and points near `c t`, `f` has spatial derivative `f'`, which is continuous at `(t, c t)`. Then
`τ ↦ f τ (c τ)` has derivative `d + f' t (c t) c'` at `t` within `s`. -/
theorem hasDerivWithinAt_comp_curve_of_continuousWithinAt {f : ℝ → E → F}
    {f' : ℝ → E → E →L[ℝ] F} {c : ℝ → E} {c' : E} {d : F} {s : Set ℝ} {t : ℝ}
    (hc : HasDerivWithinAt c c' s t)
    (hf : HasDerivWithinAt (f · (c t)) d s t)
    (hf' : ∀ᶠ p in 𝓝[s] t ×ˢ 𝓝 (c t), HasFDerivAt (f p.1) (f' p.1 p.2) p.2)
    (hcont : ContinuousWithinAt (fun p : ℝ × E ↦ f' p.1 p.2) (s ×ˢ univ) (t, c t)) :
    HasDerivWithinAt (fun τ ↦ f τ (c τ)) (d + f' t (c t) c') s t := by
  rw [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ] at hcont
  -- By the mean value inequality, the increment in space is `D_x f (c τ - c t)` up to
  -- `o(c τ - c t)`.
  have hspace : (fun τ ↦ f τ (c τ) - f τ (c t) - f' t (c t) (c τ - c t))
      =o[𝓝[s] t] fun τ ↦ c τ - c t := by
    refine isLittleO_iff.2 fun ε hε ↦ ?_
    obtain ⟨S, hS, U, hU, hSU⟩ := mem_prod_iff.1 (hf'.and (Metric.tendsto_nhds.1 hcont ε hε))
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
    filter_upwards [hS, hc.continuousWithinAt (Metric.ball_mem_nhds (c t) hδ)] with τ hτ hcτ
    refine (convex_ball (c t) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz ↦ (hSU (mk_mem_prod hτ (hδU hz))).1.hasFDerivWithinAt)
      (fun z hz ↦ ?_) (Metric.mem_ball_self hδ) hcτ
    simpa [dist_eq_norm] using (hSU (mk_mem_prod hτ (hδU hz))).2.le
  have hinc : HasDerivWithinAt (fun τ ↦ f τ (c τ) - f τ (c t)) (f' t (c t) c') s t := by
    rw [hasDerivWithinAt_iff_isLittleO]
    have hlin := (f' t (c t)).isBigO_comp _ _ |>.trans_isLittleO
      (hasDerivWithinAt_iff_isLittleO.1 hc)
    refine ((hspace.trans_isBigO hc.hasFDerivWithinAt.isBigO_sub).add hlin).congr_left fun τ ↦ ?_
    simp only [map_sub, map_smul, sub_self, sub_zero]
    abel
  exact (hf.add hinc).congr_of_eventuallyEq (.of_forall fun τ ↦ by simp) (by simp)

end TauCeti
