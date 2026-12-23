/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.LineDeriv.Basic

/-!
# Continuous Gâteaux derivatives give strict differentiability

Let `f : E → F` be a map between real normed spaces with a Gâteaux derivative near `x`: for every
`y` near `x` there is a continuous linear map `f' y` such that `f` has line derivative `f' y v` at
`y` along every direction `v`. If `f'` is continuous at `x` in the operator norm, then `f` is
strictly differentiable at `x` with derivative `f' x`
(`TauCeti.hasStrictFDerivAt_of_hasLineDerivAt_of_continuousAt`). In particular `f` is Fréchet
differentiable and continuous at `x`, although only directional derivatives were assumed.

This is the Gâteaux counterpart of Mathlib's `hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt`,
which assumes Fréchet derivatives near `x`. The proof is the same: on a ball about `x` where `f'`
stays within `c` of `f' x`, the mean value inequality along the segment from `b` to `a`, applied
to `t ↦ f (b + t • (a - b)) - t • f' x (a - b)`, bounds `f a - f b - f' x (a - b)` by
`c ‖a - b‖`. Only derivatives along that segment are needed, so line derivatives suffice.

No finite dimension and no completeness are assumed. This is the form of differentiability used in
the Dennis–Moré characterization of superlinear convergence, where the derivative is only assumed
to be a Gâteaux derivative continuous at the limit point.
-/

public section

open Asymptotics ContinuousLinearMap Filter Metric Set
open scoped Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Continuous Gâteaux derivatives give strict differentiability.** If, for every `y` near `x`,
`f` has line derivative `f' y v` at `y` along every direction `v`, for continuous linear maps
`f' y`, and `f'` is continuous at `x`, then `f` is strictly differentiable at `x` with derivative
`f' x`. -/
theorem hasStrictFDerivAt_of_hasLineDerivAt_of_continuousAt {f : E → F} {f' : E → E →L[ℝ] F}
    {x : E} (hder : ∀ᶠ y in 𝓝 x, ∀ v, HasLineDerivAt ℝ f (f' y v) y v)
    (hcont : ContinuousAt f' x) : HasStrictFDerivAt f (f' x) x := by
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]
  refine fun c hc ↦ Metric.eventually_nhds_iff_ball.mpr ?_
  -- A ball on which the line derivatives exist and `f'` stays within `c` of `f' x`.
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.mp (inter_mem hder (hcont <| ball_mem_nhds _ hc))
  refine ⟨ε, ε0, ?_⟩
  rintro ⟨a, b⟩ h
  rw [← ball_prod_same, prodMk_mem_set_prod_eq] at h
  -- The mean value inequality for `t ↦ f (b + t • (a - b)) - t • f' x (a - b)` on `[0, 1]`.
  set v := a - b
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, b + t • v ∈ ball x ε := fun t ht ↦
    (convex_ball x ε).add_smul_sub_mem h.2 h.1 ht
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ ↦ f (b + t • v) - t • f' x v)
      (f' (b + t • v) v - f' x v) (Icc 0 1) t := fun t ht ↦
    (((hε (hseg t ht)).1 v).hasDerivAt_add_smul.sub
      ((hasDerivAt_id t).smul_const (f' x v) |>.congr_deriv (one_smul ℝ _))).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖f' (b + t • v) v - f' x v‖ ≤ c * ‖v‖ := fun t ht ↦ by
    have hc' : ‖f' (b + t • v) - f' x‖ ≤ c := by
      rw [← dist_eq_norm]
      exact (hε (hseg t (Ico_subset_Icc_self ht))).2.le
    calc ‖f' (b + t • v) v - f' x v‖ = ‖(f' (b + t • v) - f' x) v‖ := by
          rw [sub_apply]
      _ ≤ c * ‖v‖ := (le_opNorm _ v).trans (by gcongr)
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  simpa [v, sub_sub, add_comm] using this

end TauCeti
