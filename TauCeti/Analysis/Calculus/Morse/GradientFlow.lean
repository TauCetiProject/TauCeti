/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
-- Private: monotonicity, constant-curve recognition, time reparametrization, the fundamental
-- theorem of calculus, the gradient of `-f`, the calculus of `Cⁿ` maps, the inverse function
-- theorem and the regularity of ODE solutions are used only in proofs; no declaration below
-- exposes their APIs.
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Transform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.ODE.Monotone
import TauCeti.Analysis.ODE.Regularity

/-!
# Negative gradient trajectories

This file develops the first dynamical facts about negative gradient trajectories in a real
Hilbert space.  A curve `γ` is read through Mathlib's existing `IsIntegralCurveOn` predicate for
the autonomous vector field `fun _ x ↦ -∇ f x`; no parallel notion of trajectory is introduced.

Where `f` is differentiable along the trajectory, the basic calculation is

`d/dt f(γ(t)) = -‖∇f(γ(t))‖²`.

On any interval of such times, `f ∘ γ` is antitone, and strictly antitone if the trajectory
contains no critical point. Integrating the calculation gives the energy identity

`∫ t in a..b, ‖∇f(γ(t))‖² = f(γ(a)) - f(γ(b))`,

with no integrability hypothesis: the squared gradient is the nonnegative derivative of `-f ∘ γ`,
hence automatically integrable on compact time intervals.

In particular a periodic negative gradient trajectory is stationary in the dynamical sense that
its gradient vanishes at every point of the curve.  These statements are the entry point to the
gradient-flow, stable/unstable-manifold, and broken-trajectory constructions in the dynamical
route to Morse homology.

## Main results

* `TauCeti.isIntegralCurve_const_neg_gradient_iff`: the constant curves are precisely those at
  critical points of `f`.
* `IsIntegralCurveOn.hasDerivWithinAt_comp_neg_gradient`: derivative of `f` along a
  negative gradient trajectory.
* `IsIntegralCurve.contDiff_neg_gradient`: a global trajectory of a `Cⁿ` function, `1 ≤ n`, is
  `Cⁿ`.
* `IsIntegralCurveOn.antitoneOn_comp_neg_gradient` and
  `IsIntegralCurveOn.strictAntiOn_comp_neg_gradient`: Lyapunov monotonicity and strict
  descent away from critical points.
* `IsIntegralCurve.exists_pos_forall_dist_lt_mem_Ioo`: near a point which is not critical, a
  global trajectory passes only at nearby times; `IsIntegralCurve.comap_nhds_le_nhds` is the same
  statement for filters.
* `IsIntegralCurve.exists_contDiffAt_levelHittingTime`: near a point which is not critical, the
  time at which a global trajectory of a `Cⁿ` function reaches a given level of `f` is `Cⁿ`: it
  is a local inverse of `t ↦ f (γ t)`.
* `IsIntegralCurveOn.intervalIntegrable_norm_gradient_sq`: finite energy on compact time
  intervals.
* `IsIntegralCurveOn.integral_norm_gradient_sq_eq_sub` and
  `IsIntegralCurve.integral_norm_gradient_sq_eq_sub`: the energy identity.
* `IsIntegralCurveOn.intervalIntegrable_norm_gradient`: the speed is integrable on compact time
  intervals.
* `IsIntegralCurveOn.mul_sq_le_sub_of_le_norm_gradient`: if `f` is differentiable along a trajectory
  on a closed interval of length `ℓ` and the speed is at least `κ ≥ 0`, then `f` drops by at least
  `ℓ κ²`.
* `IsIntegralCurveOn.exists_norm_gradient_lt`: a negative gradient trajectory on `[s, ∞)` with
  energy bounded below attains arbitrarily small gradient norm, without compactness or a
  differentiability assumption on `f`.
* `IsIntegralCurveOn.comp_neg_neg_gradient` and `IsIntegralCurve.comp_neg_neg_gradient`:
  reversing time turns a negative gradient trajectory of `f` on `s` (or for all time) into one
  of `-f` on `-s` (or for all time).
* `IsIntegralCurve.gradient_eq_zero_of_eventually_const_value`: a trajectory on which
  `f` is eventually constant passes through critical points.
* `IsIntegralCurve.gradient_eq_zero_of_periodic` and
  `IsIntegralCurve.eq_of_periodic_neg_gradient`: a periodic negative gradient trajectory
  consists entirely of critical points and is constant.
* `IsIntegralCurve.eq_const_of_tendsto`: a trajectory with the same limit at both ends is
  constant.
* `TauCeti.le_or_le_of_forall_castSucc_eq_succ`: the level ranges of the pieces of a broken
  trajectory overlap at most at their ends.
* `Flow.IsNegativeGradient`: every orbit of a flow solves the negative gradient equation.
* `Flow.isNegativeGradient_iff`: the introduction and elimination rule for that predicate.
* `Flow.IsNegativeGradient.isIntegralCurve`: the orbit curve through a point, as an integral
  curve of the negative gradient field.
* `Flow.IsNegativeGradient.orbit_antitone`: the defining function is antitone along every orbit
  of its negative gradient flow.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 2.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Set
open scoped Gradient Interval Pointwise Topology

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {γ : ℝ → E} {s : Set ℝ} {t a b : ℝ}

namespace TauCeti

/-- A constant curve is an integral curve of the negative gradient field exactly when its value
is a critical point of `f`. -/
@[simp]
theorem isIntegralCurve_const_neg_gradient_iff {x : E} :
    IsIntegralCurve (fun _ : ℝ ↦ x) (fun _ y ↦ -∇ f y) ↔ ∇ f x = 0 := by
  constructor
  · intro h
    have hderiv := (h 0).deriv
    simpa only [deriv_const, neg_eq_zero] using hderiv.symm
  · intro hx
    exact isIntegralCurve_const fun _ ↦ by simp [hx]

end TauCeti

namespace IsIntegralCurveOn

/-- Along a negative gradient trajectory, the derivative of `f` is the negative squared norm of
its gradient.  This within-set form is the one used for trajectories on their maximal interval of
definition. -/
theorem hasDerivWithinAt_comp_neg_gradient
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) s) (ht : t ∈ s)
    (hf : DifferentiableAt ℝ f (γ t)) :
    HasDerivWithinAt (f ∘ γ) (-‖∇ f (γ t)‖ ^ 2) s t := by
  have hcomp := hf.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
  apply hcomp.congr_deriv
  rw [TauCeti.fderiv_apply_neg_gradient]

/-- The value of `f` is antitone along a negative gradient trajectory on a convex time domain. -/
theorem antitoneOn_comp_neg_gradient
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) s) (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, DifferentiableAt ℝ f (γ t)) :
    AntitoneOn (f ∘ γ) s :=
  hγ.antitoneOn_comp_of_fderiv_apply_nonpos hs hf fun t _ ↦
    TauCeti.fderiv_apply_neg_gradient_nonpos f (γ t)

/-- Away from critical points, the value of `f` is strictly decreasing along a negative gradient
trajectory on a convex time domain. -/
theorem strictAntiOn_comp_neg_gradient
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) s) (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, DifferentiableAt ℝ f (γ t))
    (hcrit : ∀ t ∈ interior s, ∇ f (γ t) ≠ 0) :
    StrictAntiOn (f ∘ γ) s := by
  apply strictAntiOn_of_hasDerivWithinAt_neg hs
  · exact fun t ht ↦ (hf t ht).continuousAt.comp_continuousWithinAt
      (hγ.continuousWithinAt ht)
  · intro t ht
    exact (hasDerivWithinAt_comp_neg_gradient hγ (interior_subset ht)
      (hf t (interior_subset ht))).mono interior_subset
  · intro t ht
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hcrit t ht)))

/-- The squared gradient along a negative gradient trajectory is integrable on every compact
time interval, assuming only differentiability of the defining function along that interval: it
is the nonnegative derivative of `-f ∘ γ`. -/
theorem intervalIntegrable_norm_gradient_sq
    (a b : ℝ) (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) [[a, b]])
    (hf : ∀ t ∈ [[a, b]], DifferentiableAt ℝ f (γ t)) :
    IntervalIntegrable (fun t ↦ ‖∇ f (γ t)‖ ^ 2) volume a b := by
  have hd : ∀ t ∈ [[a, b]],
      HasDerivWithinAt (fun t ↦ -f (γ t)) (‖∇ f (γ t)‖ ^ 2) [[a, b]] t := fun t ht ↦ by
    simpa only [neg_neg, Function.comp_def] using
      (hasDerivWithinAt_comp_neg_gradient hγ ht (hf t ht)).fun_neg
  exact intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t _ ↦ sq_nonneg _)

/-- **Energy identity for a negative gradient trajectory.**  Between two times of the trajectory's
time domain, the drop in `f` equals the integral of the squared norm of its gradient along the
trajectory.  No integrability hypothesis is needed: see `intervalIntegrable_norm_gradient_sq`. -/
theorem integral_norm_gradient_sq_eq_sub
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) s) (hsub : [[a, b]] ⊆ s)
    (hf : ∀ t ∈ [[a, b]], DifferentiableAt ℝ f (γ t)) :
    ∫ t in a..b, ‖∇ f (γ t)‖ ^ 2 = f (γ a) - f (γ b) := by
  have hd : ∀ t ∈ [[a, b]],
      HasDerivWithinAt (fun t ↦ -f (γ t)) (‖∇ f (γ t)‖ ^ 2) [[a, b]] t := fun t ht ↦ by
    simpa only [neg_neg, Function.comp_def] using
      (hasDerivWithinAt_comp_neg_gradient (hγ.mono hsub) ht (hf t ht)).fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ ((hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (intervalIntegrable_norm_gradient_sq a b (hγ.mono hsub) hf), neg_sub_neg]

/-- The speed `‖∇f(γ(t))‖` of a negative gradient trajectory is integrable on every compact time
interval, assuming only differentiability of the defining function along that interval: it is
the square root of the integrable squared gradient, and is dominated by `1 + ‖∇f(γ(t))‖²`. -/
theorem intervalIntegrable_norm_gradient
    (a b : ℝ) (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) [[a, b]])
    (hf : ∀ t ∈ [[a, b]], DifferentiableAt ℝ f (γ t)) :
    IntervalIntegrable (fun t ↦ ‖∇ f (γ t)‖) volume a b := by
  have hsq := intervalIntegrable_norm_gradient_sq a b hγ hf
  refine ((intervalIntegrable_const (c := (1 : ℝ))).add hsq).mono_fun' ?_
    (Eventually.of_forall fun t ↦ ?_)
  · have hmeas := Real.continuous_sqrt.comp_aestronglyMeasurable
      (intervalIntegrable_iff.mp hsq).aestronglyMeasurable
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hmeas
  · simp only [norm_norm]
    nlinarith [sq_nonneg (‖∇ f (γ t)‖ - 1)]

/-- **Energy drop from a lower bound on the speed.** If the gradient has norm at least `κ ≥ 0`
along a negative gradient trajectory during `[a, b]`, then `f` drops by at least `(b - a) κ²`. -/
theorem mul_sq_le_sub_of_le_norm_gradient {κ : ℝ} (hab : a ≤ b)
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) s) (hsub : Icc a b ⊆ s)
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f (γ t)) (hκ : 0 ≤ κ)
    (hle : ∀ t ∈ Icc a b, κ ≤ ‖∇ f (γ t)‖) :
    (b - a) * κ ^ 2 ≤ f (γ a) - f (γ b) := by
  rw [← uIcc_of_le hab] at hsub hf hle
  rw [← integral_norm_gradient_sq_eq_sub hγ hsub hf, ← smul_eq_mul,
    ← intervalIntegral.integral_const]
  exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (intervalIntegrable_norm_gradient_sq a b (hγ.mono hsub) hf) fun t ht ↦
      pow_le_pow_left₀ hκ (hle t (by rwa [uIcc_of_le hab])) 2

/-- A lower bound on the energy of a negative gradient trajectory on `[s, ∞)` forces its
gradient norm below every positive threshold somewhere on that ray. Otherwise the energy
drop grows at least linearly with elapsed time. At any point of nondifferentiability the
gradient vanishes by definition. -/
theorem exists_norm_gradient_lt {s b κ : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ici s))
    (hb : ∀ t ∈ Ici s, b ≤ f (γ t)) (hκ : 0 < κ) :
    ∃ t ≥ s, ‖∇ f (γ t)‖ < κ := by
  by_contra! h
  have hsq := sq_pos_of_pos hκ
  obtain ⟨t, ht⟩ := exists_gt ((f (γ s) - b) / κ ^ 2 + s)
  have hst : s ≤ t :=
    (le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr (hb s le_rfl)) hsq.le)).trans ht.le
  have hdiff : ∀ u ∈ Icc s t, DifferentiableAt ℝ f (γ u) := by
    intro u hu
    by_contra hne
    exact (norm_pos_iff.mp (hκ.trans_le (h u hu.1))) (gradient_eq_zero_of_not_differentiableAt hne)
  have hdrop := hγ.mul_sq_le_sub_of_le_norm_gradient hst Icc_subset_Ici_self
    hdiff hκ.le (fun u hu ↦ h u hu.1)
  exact ((div_lt_iff₀ hsq).mp (lt_sub_iff_add_lt.mpr ht)).not_ge
    (hdrop.trans (sub_le_sub_left (hb t hst) _))

/-- **Time reversal.** Reversing time turns a negative gradient trajectory of `f` on `s` into a
negative gradient trajectory of `-f` on `-s`. For instance a trajectory on `(-∞, a]` becomes one
on `[-a, ∞)`, by `Set.neg_Iic`. -/
theorem comp_neg_neg_gradient (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) s) :
    IsIntegralCurveOn (fun t ↦ γ (-t)) (fun _ x ↦ -∇ (-f) x) (-s) := by
  convert hγ.comp_mul (-1) using 1 <;> ext <;> simp

end IsIntegralCurveOn

namespace IsIntegralCurve

/-- Along a global negative gradient trajectory, the derivative of `f` is the negative squared
norm of its gradient. -/
theorem hasDerivAt_comp_neg_gradient
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) (hf : DifferentiableAt ℝ f (γ t)) :
    HasDerivAt (f ∘ γ) (-‖∇ f (γ t)‖ ^ 2) t :=
  ((hγ.isIntegralCurveOn univ).hasDerivWithinAt_comp_neg_gradient (mem_univ t) hf).hasDerivAt
    univ_mem

/-- **Trajectories are as regular as the function.** A global negative gradient trajectory of a
`Cⁿ` function `f`, `1 ≤ n`, is `Cⁿ`: its velocity `-∇f(γ)` is the composite of the `Cⁿ⁻¹`
gradient with the curve itself. -/
theorem contDiff_neg_gradient (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) {n : ℕ∞}
    (hf : ContDiff ℝ n f) (hn : 1 ≤ n) : ContDiff ℝ n γ := by
  have hsub : ((n - 1 : ℕ∞) : WithTop ℕ∞) + 1 = n := by
    exact_mod_cast tsub_add_cancel_of_le hn
  have h := TauCeti.contDiff_succ_of_hasDerivAt (n := n - 1) (X := fun _ y ↦ -∇ f y)
    ((hf.gradient_right (m := ((n - 1 : ℕ∞) : WithTop ℕ∞)) hsub.le).neg.comp contDiff_snd) hγ
  rwa [hsub] at h

/-- The value of `f` is antitone along a global negative gradient trajectory. -/
theorem antitone_comp_neg_gradient
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) (hf : ∀ t, DifferentiableAt ℝ f (γ t)) :
    Antitone (f ∘ γ) :=
  hγ.antitone_comp_of_fderiv_apply_nonpos hf fun t ↦
    TauCeti.fderiv_apply_neg_gradient_nonpos f (γ t)

/-- If a global negative gradient trajectory contains no critical point, then the value of `f` is
strictly decreasing along it. -/
theorem strictAnti_comp_neg_gradient
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) (hcrit : ∀ t, ∇ f (γ t) ≠ 0) :
    StrictAnti (f ∘ γ) :=
  strictAnti_of_hasDerivAt_neg
    (fun t ↦ hasDerivAt_comp_neg_gradient hγ
      (by_contra fun h ↦ hcrit t (gradient_eq_zero_of_not_differentiableAt h)))
    fun t ↦ neg_lt_zero.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hcrit t)))

/-- **Strict decrease at a regular point.** If `γ s₀` is not a critical point of `f`, then along
the global negative gradient trajectory `γ` the value of `f` is larger than `f (γ s₀)` at all times
just before `s₀`, and smaller at all times just after. -/
theorem eventually_nhdsLT_lt_and_eventually_nhdsGT_lt_comp_neg_gradient
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) {s₀ : ℝ} (hf : DifferentiableAt ℝ f (γ s₀))
    (hcrit : ∇ f (γ s₀) ≠ 0) :
    (∀ᶠ t in 𝓝[<] s₀, f (γ s₀) < f (γ t)) ∧ ∀ᶠ t in 𝓝[>] s₀, f (γ t) < f (γ s₀) := by
  -- `-(f ∘ γ)` has positive derivative at `s₀`.
  have hd := (hasDerivAt_comp_neg_gradient hγ hf).neg
  have hpos : 0 < -(-‖∇ f (γ s₀)‖ ^ 2) := by
    rw [neg_neg]; exact pow_pos (norm_pos_iff.2 hcrit) 2
  refine ⟨?_, ?_⟩
  · filter_upwards [hd.hasDerivWithinAt.eventually_nhdsLT_lt_of_pos hpos] with t ht
    simpa only [Pi.neg_apply, Function.comp_apply, neg_lt_neg_iff] using ht
  · filter_upwards [hd.hasDerivWithinAt.eventually_nhdsGT_lt_of_pos hpos] with t ht
    simpa only [Pi.neg_apply, Function.comp_apply, neg_lt_neg_iff] using ht

/-- **Near a regular point, a trajectory passes only at nearby times.** If `γ s₀` is not a
critical point of `f`, then for every `δ > 0` there is a ball around `γ s₀` that the global
negative gradient trajectory `γ` meets only at times within `δ` of `s₀`. The value of `f`
decreases along `γ`, with negative derivative at `s₀`, and the ball is chosen so small that `f`
stays strictly between its values at two times within `δ` before and after `s₀`. -/
theorem exists_pos_forall_dist_lt_mem_Ioo
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) (hf : ∀ t, DifferentiableAt ℝ f (γ t))
    {s₀ : ℝ} (hcrit : ∇ f (γ s₀) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ s, dist (γ s) (γ s₀) < r → s ∈ Ioo (s₀ - δ) (s₀ + δ) := by
  have hanti := antitone_comp_neg_gradient hγ hf
  obtain ⟨hlt, hgt⟩ :=
    eventually_nhdsLT_lt_and_eventually_nhdsGT_lt_comp_neg_gradient hγ (hf s₀) hcrit
  obtain ⟨t₁, ht₁, ht₁I⟩ := (hlt.and (Ioo_mem_nhdsLT (by linarith : s₀ - δ < s₀))).exists
  obtain ⟨t₂, ht₂, ht₂I⟩ := (hgt.and (Ioo_mem_nhdsGT (by linarith : s₀ < s₀ + δ))).exists
  -- Points close to `γ s₀` have values of `f` strictly between those at `t₁` and `t₂`.
  set ε := min (f (γ t₁) - f (γ s₀)) (f (γ s₀) - f (γ t₂))
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  obtain ⟨r, hr, hfr⟩ := Metric.continuousAt_iff.1 (hf s₀).continuousAt ε hε0
  refine ⟨r, hr, fun s hs ↦ ?_⟩
  have hfs := hfr hs
  rw [Real.dist_eq, abs_lt] at hfs
  constructor
  · by_contra h
    have := hanti (show s ≤ t₁ by linarith [ht₁I.1])
    simp only [Function.comp_apply] at this
    linarith [min_le_left (f (γ t₁) - f (γ s₀)) (f (γ s₀) - f (γ t₂))]
  · by_contra h
    have := hanti (show t₂ ≤ s by linarith [ht₂I.2])
    simp only [Function.comp_apply] at this
    linarith [min_le_right (f (γ t₁) - f (γ s₀)) (f (γ s₀) - f (γ t₂))]

/-- **Near a regular point, a trajectory passes only at nearby times**, in the language of
filters: if `γ s₀` is not a critical point of `f`, the times at which the global negative gradient
trajectory `γ` is close to `γ s₀` are close to `s₀`. This is the form in which bump functions at
`γ s₀` are localized in time along `γ`
(`TauCeti.exists_contDiff_tsupport_subset_integral_comp_mul_pos`). -/
theorem comap_nhds_le_nhds (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x))
    (hf : ∀ t, DifferentiableAt ℝ f (γ t)) {s₀ : ℝ} (hcrit : ∇ f (γ s₀) ≠ 0) :
    comap γ (𝓝 (γ s₀)) ≤ 𝓝 s₀ := by
  intro S hS
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.1 hS
  obtain ⟨r, hr, hrs⟩ := hγ.exists_pos_forall_dist_lt_mem_Ioo hf hcrit hδ
  exact mem_comap.2 ⟨Metric.ball (γ s₀) r, Metric.ball_mem_nhds _ hr,
    fun s hs ↦ hδS (by rw [Real.ball_eq_Ioo]; exact hrs s hs)⟩

/-- **The level-hitting time near a regular point.** Let `f` be `Cⁿ`, `n ≠ 0`, and `γ` a negative
gradient trajectory with `∇f(γ s₀) ≠ 0`, so that `γ` is `Cⁿ` as well. Then `f ∘ γ` has a local
inverse `σ` near `s₀`, of class `Cⁿ` on an open set `T` containing `f (γ s₀)`:
`f (γ (σ a)) = a` for `a ∈ T`, and `σ (f (γ s)) = s` for `s` near `s₀`. So for `f x ∈ T`,
`σ (f x)` is the time at which the trajectory reaches the level of `f` at `x`. -/
theorem exists_contDiffAt_levelHittingTime (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) {n : ℕ∞}
    (hf : ContDiff ℝ n f) (hn0 : (n : WithTop ℕ∞) ≠ 0) {s₀ : ℝ} (hcrit : ∇ f (γ s₀) ≠ 0) :
    ∃ σ : ℝ → ℝ, ∃ T : Set ℝ, IsOpen T ∧ f (γ s₀) ∈ T ∧ (∀ a ∈ T, ContDiffAt ℝ n σ a) ∧
      (∀ a ∈ T, f (γ (σ a)) = a) ∧ ∀ᶠ s in 𝓝 s₀, σ (f (γ s)) = s := by
  have hγn := hγ.contDiff_neg_gradient hf (Order.one_le_iff_ne_zero.2 (by exact_mod_cast hn0))
  have hφ (t : ℝ) := hγ.hasDerivAt_comp_neg_gradient (t := t) (hf.differentiable hn0 _)
  have hφ0 : -‖∇ f (γ s₀)‖ ^ 2 ≠ 0 := by simpa using hcrit
  have hφn : ContDiff ℝ n (f ∘ γ) := hf.comp hγn
  -- The inverse function theorem for `f ∘ γ`, whose derivative `-‖∇f(γ t)‖²` is nonzero at `s₀`.
  set Φ := hφn.contDiffAt.toOpenPartialHomeomorph (f ∘ γ) ((hφ s₀).hasFDerivAt_equiv hφ0) hn0
  have hs₀ : s₀ ∈ Φ.source :=
    hφn.contDiffAt.mem_toOpenPartialHomeomorph_source ((hφ s₀).hasFDerivAt_equiv hφ0) hn0
  have hinv : Φ.symm (f (γ s₀)) = s₀ := Φ.left_inv hs₀
  have hgc : Continuous fun t ↦ ∇ f (γ t) :=
    (hf.continuous_gradient hn0).comp hγ.continuous
  refine ⟨Φ.symm, Φ.target ∩ Φ.symm ⁻¹' {t | ∇ f (γ t) ≠ 0},
    Φ.isOpen_inter_preimage_symm (isOpen_ne_fun hgc continuous_const),
    ⟨Φ.map_source hs₀, by simpa [hinv] using hcrit⟩,
    fun a ha ↦ Φ.contDiffAt_symm_deriv (by simpa using ha.2) ha.1 (hφ _) hφn.contDiffAt,
    fun a ha ↦ Φ.right_inv ha.1, ?_⟩
  filter_upwards [Φ.open_source.mem_nhds hs₀] with s hs using Φ.left_inv hs

/-- Along a negative gradient trajectory from `p` at `-∞` to `q` at `+∞`, the value of `f` lies
between `f q` and `f p`, since it decreases. -/
theorem mem_Icc_comp_neg_gradient (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x))
    (hf : ∀ t, DifferentiableAt ℝ f (γ t)) {p q : E} (hfp : ContinuousAt f p)
    (hfq : ContinuousAt f q) (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    (s : ℝ) : f (γ s) ∈ Icc (f q) (f p) :=
  ⟨(hγ.antitone_comp_neg_gradient hf).le_of_tendsto (hfq.tendsto.comp htop) s,
    (hγ.antitone_comp_neg_gradient hf).ge_of_tendsto (hfp.tendsto.comp hbot) s⟩

/-- Along a negative gradient trajectory from `p` at `-∞` to `q` at `+∞`, the value of `f` at a
point which is not a critical point lies strictly between `f q` and `f p`: it decreases, strictly
near that point. -/
theorem mem_Ioo_comp_neg_gradient (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x))
    (hf : ∀ t, DifferentiableAt ℝ f (γ t)) {p q : E} (hfp : ContinuousAt f p)
    (hfq : ContinuousAt f q) (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    {s₀ : ℝ} (hcrit : ∇ f (γ s₀) ≠ 0) : f (γ s₀) ∈ Ioo (f q) (f p) := by
  obtain ⟨hlt, hgt⟩ :=
    eventually_nhdsLT_lt_and_eventually_nhdsGT_lt_comp_neg_gradient hγ (hf s₀) hcrit
  obtain ⟨t₁, ht₁⟩ := hlt.exists
  obtain ⟨t₂, ht₂⟩ := hgt.exists
  exact ⟨(hγ.mem_Icc_comp_neg_gradient hf hfp hfq hbot htop t₂).1.trans_lt ht₂,
    ht₁.trans_le (hγ.mem_Icc_comp_neg_gradient hf hfp hfq hbot htop t₁).2⟩

/-- **Energy identity for a global negative gradient trajectory.**  The drop in `f` between two
times equals the integral of the squared norm of its gradient along the trajectory. -/
theorem integral_norm_gradient_sq_eq_sub
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) (hf : ∀ t, DifferentiableAt ℝ f (γ t)) :
    ∫ t in a..b, ‖∇ f (γ t)‖ ^ 2 = f (γ a) - f (γ b) :=
  (hγ.isIntegralCurveOn univ).integral_norm_gradient_sq_eq_sub (subset_univ _) fun t _ ↦ hf t

/-- If the value of `f` is eventually constant along a global negative gradient trajectory, then
the gradient of `f` vanishes at the corresponding point. -/
theorem gradient_eq_zero_of_eventually_const_value
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) {c : ℝ} (hval : ∀ᶠ u in 𝓝 t, f (γ u) = c) :
    ∇ f (γ t) = 0 := by
  by_cases hf : DifferentiableAt ℝ f (γ t)
  swap
  · exact gradient_eq_zero_of_not_differentiableAt hf
  have hzero : deriv (f ∘ γ) t = 0 := by
    have heq : (f ∘ γ) =ᶠ[𝓝 t] fun _ ↦ c := hval
    rw [heq.deriv_eq, deriv_const]
  rw [(hasDerivAt_comp_neg_gradient hγ hf).deriv] at hzero
  simpa only [neg_eq_zero, sq_eq_zero_iff, norm_eq_zero] using hzero

/-- A periodic negative gradient trajectory consists entirely of critical points.  Thus negative
gradient dynamics has no nonconstant periodic orbit. -/
theorem gradient_eq_zero_of_periodic
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) (hf : ∀ t, DifferentiableAt ℝ f (γ t))
    {T : ℝ} (hT : 0 < T) (hper : Periodic γ T) (t : ℝ) :
    ∇ f (γ t) = 0 := by
  have hanti := antitone_comp_neg_gradient hγ hf
  refine gradient_eq_zero_of_eventually_const_value hγ (c := f (γ t)) ?_
  filter_upwards [Icc_mem_nhds (sub_lt_self t hT) (lt_add_of_pos_right t hT)] with u hu
  apply le_antisymm
  · simpa only [Function.comp_apply, hper.sub_eq] using hanti hu.1
  · simpa only [Function.comp_apply, hper t] using hanti hu.2

/-- A periodic negative gradient trajectory is constant. -/
theorem eq_of_periodic_neg_gradient
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) (hf : ∀ t, DifferentiableAt ℝ f (γ t))
    {T : ℝ} (hT : 0 < T) (hper : Periodic γ T) (t u : ℝ) :
    γ t = γ u := by
  apply is_const_of_deriv_eq_zero (fun v ↦ (hγ v).differentiableAt) _ t u
  intro v
  rw [(hγ v).deriv]
  exact neg_eq_zero.mpr (gradient_eq_zero_of_periodic hγ hf hT hper v)

/-- **A negative gradient trajectory with the same limit at both ends is constant.** If `f` is
differentiable along the trajectory and continuous at the common limit `p`, then `f` takes the
value `f p` all along it, so its gradient vanishes there and the trajectory stays at `p`. -/
theorem eq_const_of_tendsto (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x))
    (hf : ∀ t, DifferentiableAt ℝ f (γ t)) {p : E} (hfp : ContinuousAt f p)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 p)) : γ = fun _ ↦ p := by
  have hval : ∀ t, f (γ t) = f p := fun t ↦
    have h := hγ.mem_Icc_comp_neg_gradient hf hfp hfp hbot htop t
    le_antisymm h.2 h.1
  have hconst : ∀ t, γ t = γ 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun t ↦ (hγ t).differentiableAt) (fun u ↦ by
      simp only [(hγ u).deriv, gradient_eq_zero_of_eventually_const_value hγ
        (Eventually.of_forall fun r ↦ hval r), neg_zero]) t 0
  funext t
  rw [hconst t]
  exact tendsto_nhds_unique tendsto_const_nhds (htop.congr hconst)

/-- **Time reversal.** Reversing time turns a global negative gradient trajectory of `f` into a
global negative gradient trajectory of `-f`. -/
theorem comp_neg_neg_gradient (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) :
    IsIntegralCurve (fun t ↦ γ (-t)) (fun _ x ↦ -∇ (-f) x) := by
  rw [← isIntegralCurveOn_univ] at *
  simpa using hγ.comp_neg_neg_gradient

end IsIntegralCurve

namespace TauCeti

/-- **The level ranges of a broken string.** Let `γ j`, for `j ≤ n`, be negative gradient
trajectories of a differentiable function `f`, from `p j` at `-∞` to `q j` at `+∞`, forming a broken
string: `q j = p (j + 1)`. Then the ranges of values `[f (q j), f (p j)]` of two different pieces
overlap at most at their ends, the hypothesis on the windows of
`TauCeti.exists_forall_sub_ae_eq_of_forall_mem_nhds_range_sup_metricVariations_eq_top`. Indeed
`f` decreases along each piece, so `f ∘ p` is antitone. -/
theorem le_or_le_of_forall_castSucc_eq_succ {n : ℕ} (hf : Differentiable ℝ f)
    {γ : Fin (n + 1) → ℝ → E} (hγ : ∀ j, IsIntegralCurve (γ j) (fun _ x ↦ -∇ f x))
    {p q : Fin (n + 1) → E} (hbot : ∀ j, Tendsto (γ j) atBot (𝓝 (p j)))
    (htop : ∀ j, Tendsto (γ j) atTop (𝓝 (q j))) (hmatch : ∀ j : Fin n, q j.castSucc = p j.succ)
    (i j : Fin (n + 1)) (hij : i ≠ j) :
    f (p j) ≤ f (q i) ∨ f (p i) ≤ f (q j) := by
  -- Along each piece, `f` decreases from `f (p j)` to `f (q j)`.
  have hpq (j : Fin (n + 1)) : f (q j) ≤ f (p j) := by
    obtain ⟨h₁, h₂⟩ := (hγ j).mem_Icc_comp_neg_gradient (fun _ ↦ hf _)
      hf.continuous.continuousAt hf.continuous.continuousAt (hbot j) (htop j) 0
    exact h₁.trans h₂
  have hanti : Antitone (f ∘ p) := Fin.antitone_iff_succ_le.2 fun k ↦ by
    simpa [← hmatch k] using hpq k.castSucc
  -- For `i < j`, the piece `i` ends at `p (i + 1)`, and `f (p j) ≤ f (p (i + 1))`.
  have key (i j : Fin (n + 1)) (hij : i < j) : f (p j) ≤ f (q i) := by
    obtain ⟨k, rfl⟩ : ∃ k : Fin n, k.castSucc = i :=
      ⟨i.castLT (by have := Fin.lt_def.1 hij; have := j.isLt; omega), Fin.castSucc_castLT _ _⟩
    rw [hmatch k]
    exact hanti (Fin.castSucc_lt_iff_succ_le.1 hij)
  rcases hij.lt_or_gt with h | h
  · exact .inl (key i j h)
  · exact .inr (key j i h)

end TauCeti

end

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {φ : _root_.Flow ℝ E}

/-- A real flow is the **negative gradient flow** of `f` when each of its orbit curves solves
`γ' = -∇f(γ)`.  Regularity and uniqueness assumptions used to construct the flow remain
separate; this predicate records precisely the differential equation needed by its dynamical
consequences. -/
def IsNegativeGradient (φ : _root_.Flow ℝ E) (f : E → ℝ) : Prop :=
  ∀ x, IsIntegralCurve (fun t ↦ φ t x) (fun _ y ↦ -∇ f y)

/-- The introduction and elimination rule for a negative-gradient flow. -/
theorem isNegativeGradient_iff : IsNegativeGradient φ f ↔
    ∀ x, IsIntegralCurve (fun t ↦ φ t x) (fun _ y ↦ -∇ f y) :=
  Iff.rfl

/-- Each orbit curve of a negative gradient flow solves the negative gradient equation. -/
theorem IsNegativeGradient.isIntegralCurve (hφ : IsNegativeGradient φ f) (x : E) :
    IsIntegralCurve (fun t ↦ φ t x) (fun _ y ↦ -∇ f y) :=
  hφ x

/-- The defining function is antitone along every orbit of its negative gradient flow. -/
theorem IsNegativeGradient.orbit_antitone (hφ : IsNegativeGradient φ f) (x : E)
    (hf : ∀ t, DifferentiableAt ℝ f (φ t x)) :
    Antitone (fun t ↦ f (φ t x)) := by
  simpa only [Function.comp_def] using
    (hφ x).antitone_comp_neg_gradient hf

end Flow
