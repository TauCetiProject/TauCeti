/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.ODE.ExponentialIntegrators.EvolutionFamily
public import TauCeti.Analysis.ODE.Propagator
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall

/-!
# One-sided growth bounds for linear evolution equations

For `x' = A(t) x` in a real inner product space, an upper bound `ω` on the quadratic form
of `A(t)` on unit vectors gives `‖x t‖ ≤ exp (ω * (t - s)) * ‖x s‖` for `s ≤ t`. Unlike a bound
on the absolute value of the quadratic form, this allows `ω < 0` and hence exponential decay.
No bound on the skew part of `A(t)` is needed.

* `TauCeti.ExponentialIntegrators.norm_le_exp_mul_norm_of_inner_le` applies Grönwall's inequality
  to the squared norm. It does not require continuity of `A` or completeness of the space.
* `Continuous.hasGrowthBound_propagator_of_inner_le` gives the corresponding growth bound for
  the propagator of a continuous coefficient, using `TauCeti.hasDerivAt_propagator_left`.
* `ContinuousLinearMap.norm_exp_smul_le_of_inner_le` gives the operator norm bound in the
  autonomous case.

For the constant matrix case see M. Hochbruck and A. Ostermann, *Exponential integrators*,
Acta Numerica **19** (2010), Example 2.3, with the opposite sign convention for `A`.
-/

public section

open Set NormedSpace
open scoped RealInnerProductSpace

namespace TauCeti.ExponentialIntegrators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ω : ℝ}

/-- **One-sided growth bound.** Every solution of `x' = A(t) x` on `[s, b]` grows at most
exponentially with rate `ω` if `⟪A(t) v, v⟫ ≤ ω ‖v‖²` throughout the interval. The derivatives
at the endpoints are taken within the interval. -/
theorem norm_le_exp_mul_norm_of_inner_le {A : ℝ → H →L[ℝ] H} {x : ℝ → H} {s b : ℝ}
    (hA : ∀ r ∈ Icc s b, ∀ v, ⟪A r v, v⟫ ≤ ω * ‖v‖ ^ 2)
    (hx : ∀ r ∈ Icc s b, HasDerivWithinAt x (A r (x r)) (Icc s b) r) :
    ∀ t ∈ Icc s b, ‖x t‖ ≤ Real.exp (ω * (t - s)) * ‖x s‖ := by
  have hd (r : ℝ) (hr : r ∈ Ico s b) : HasDerivWithinAt (fun u ↦ ‖x u‖ ^ 2)
      (2 * ⟪x r, A r (x r)⟫) (Ici r) r :=
    (hx r (Ico_subset_Icc_self hr)).norm_sq.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr)
  have hle (r : ℝ) (hr : r ∈ Ico s b) :
      2 * ⟪x r, A r (x r)⟫ ≤ 2 * ω * ‖x r‖ ^ 2 + 0 := by
    rw [real_inner_comm, add_zero, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA r (Ico_subset_Icc_self hr) _) zero_le_two
  intro t ht
  have h := le_gronwallBound_of_liminf_deriv_right_le (f := fun u ↦ ‖x u‖ ^ 2)
    (f' := fun r ↦ 2 * ⟪x r, A r (x r)⟫)
    (fun r hr ↦ (hx r hr).norm_sq.continuousWithinAt)
    (fun r hr _ h ↦ (hd r hr).liminf_right_slope_le h) le_rfl hle t ht
  refine le_of_sq_le_sq (h.trans_eq ?_) (by positivity)
  rw [gronwallBound_ε0, mul_assoc, two_mul, Real.exp_add]
  ring

variable [CompleteSpace H]

/-- The propagator of a continuous coefficient with quadratic form bounded above by
`ω ‖v‖²` has growth bound `(1, ω)`, even when the operator norms are unbounded in time. -/
theorem _root_.Continuous.hasGrowthBound_propagator_of_inner_le {A : ℝ → H →L[ℝ] H}
    (hA : Continuous A) (hω : ∀ r v, ⟪A r v, v⟫ ≤ ω * ‖v‖ ^ 2) :
    HasGrowthBound (propagator A) 1 ω := by
  refine hasGrowthBound_iff.2 fun s t hst ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v ↦ ?_
  have hd (r : ℝ) : HasDerivAt (fun u ↦ propagator A u s v) (A r (propagator A r s v)) r := by
    simpa using (hasDerivAt_propagator_left hA s r).clm_apply (hasDerivAt_const r v)
  simpa using norm_le_exp_mul_norm_of_inner_le (x := fun u ↦ propagator A u s v)
    (fun r _ ↦ hω r) (fun r _ ↦ (hd r).hasDerivWithinAt) t (right_mem_Icc.2 hst)

/-- If `⟪A v, v⟫ ≤ ω ‖v‖²`, then `‖exp (t • A)‖ ≤ exp (ω * t)` for all nonnegative times.
In particular, the exponential of a dissipative operator is a contraction. -/
theorem _root_.ContinuousLinearMap.norm_exp_smul_le_of_inner_le (A : H →L[ℝ] H)
    (hA : ∀ v, ⟪A v, v⟫ ≤ ω * ‖v‖ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • A)‖ ≤ Real.exp (ω * t) := by
  simpa using ((continuous_const (y := A)).hasGrowthBound_propagator_of_inner_le
    (fun _ ↦ hA)).norm_le ht

end TauCeti.ExponentialIntegrators
