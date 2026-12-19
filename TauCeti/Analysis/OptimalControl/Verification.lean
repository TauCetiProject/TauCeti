/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import TauCeti.Analysis.OptimalControl.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The verification theorem

Let `w : ℝ × ℝⁿ → ℝ` be of class `C¹` with `w(T, ·) = g`, and suppose that `w` satisfies the
Hamilton–Jacobi–Bellman inequality `0 ≤ ∂ₜw(s, x) + Dₓw(s, x)(f(x, u)) + L(x, u)` for every time
`s` between `t` and `T`, every state `x` and every control value `u ∈ U`. Then every admissible
pair from `(t, x)` costs at least `w(t, x)`. If an admissible pair `(α, y)` attains equality along
its trajectory at almost every time, its cost is `w(t, x)`, so it is optimal and `w(t, x)` is the
least cost from `(t, x)`.

The proof is the chain rule along a trajectory. A trajectory `y` is an indefinite integral of the
integrable velocity `s ↦ f(y s, α s)`, so it is absolutely continuous on `[t, T]` with that
derivative at almost every time. Hence `s ↦ w(s, y s)` is absolutely continuous, and the
fundamental theorem of calculus for absolutely continuous functions gives
`w(T, y T) - w(t, x) = ∫ s in t..T, (∂ₜw(s, y s) + Dₓw(s, y s)(f(y s, α s)))`.

No standing assumption of the control problem is used: `U` may be unbounded and the costs need not
be bounded below, as in the linear-quadratic problem.

## Main results

* `TauCeti.ControlProblem.IsAdmissiblePair.absolutelyContinuousOnInterval` and
  `TauCeti.ControlProblem.IsAdmissiblePair.ae_hasDerivAt`: a trajectory is absolutely continuous on
  `[t, T]`, with derivative `f(y s, α s)` at almost every `s ∈ (t, T)`.
* `TauCeti.ControlProblem.IsAdmissiblePair.integral_timeFDeriv_add_spatialFDeriv`: the chain rule
  `∫ s in t..T, (∂ₜw + Dₓw(f))(s, y s) = w(T, y T) - w(t, x)` for `C¹` functions `w`.
* `TauCeti.ControlProblem.IsAdmissiblePair.cost_eq_add_integral`: if `w(T, ·) = g`, the cost of an
  admissible pair is `w(t, x) + ∫ s in t..T, (∂ₜw + Dₓw(f) + L)(s, y s, α s)`.
* `TauCeti.ControlProblem.IsAdmissiblePair.le_cost_of_hjb` and
  `TauCeti.ControlProblem.IsAdmissiblePair.cost_eq_of_hjb`: the two halves of the verification
  theorem.
* `TauCeti.ControlProblem.isLeast_costs_of_hjb`: the verification theorem.

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §5.1.4, for piecewise continuous controls and equality
  everywhere.
* L. C. Evans, *An Introduction to Mathematical Optimal Control Theory*, lecture notes, Theorem 5.2,
  for the maximization of a payoff.
-/

public section

open MeasureTheory Set Filter

namespace TauCeti.ControlProblem

variable {n m : ℕ} {P : ControlProblem n m} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
  {α : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin n)}
  {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}

namespace IsAdmissiblePair

/-! ### Regularity of trajectories -/

/-- A trajectory is absolutely continuous on `[t, T]`: it is an indefinite integral of its
integrable velocity. -/
theorem absolutelyContinuousOnInterval (h : P.IsAdmissiblePair t x α y) (ht : t ≤ P.T) :
    AbsolutelyContinuousOnInterval y t P.T := by
  have hI := h.intervalIntegrable_f ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  refine ((LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval.add
    (hI.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  exact (h.eq_integral s hs).symm

/-- A trajectory has derivative `f(y s, α s)` at almost every time `s ∈ (t, T)`. -/
theorem ae_hasDerivAt (h : P.IsAdmissiblePair t x α y) :
    ∀ᵐ s, s ∈ Ioo t P.T → HasDerivAt y (P.f (y s) (α s)) s := by
  rcases le_or_gt t P.T with ht | ht
  · filter_upwards [(h.intervalIntegrable_f ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩).ae_hasDerivAt_integral]
      with s hs hsI
    have hsI' : s ∈ uIcc t P.T := by rw [uIcc_of_le ht]; exact Ioo_subset_Icc_self hsI
    refine ((hs hsI' t left_mem_uIcc).const_add x).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hsI.1 hsI.2] with r hr
    exact h.eq_integral r (Ioo_subset_Icc_self hr)
  · exact ae_of_all _ fun s hs ↦ absurd (hs.1.trans hs.2) ht.not_gt

/-! ### The chain rule along a trajectory -/

/-- Along an admissible pair from `(t, x)` with `t ≤ T`, the derivative of `s ↦ w(s, y s)` is
`∂ₜw(s, y s) + Dₓw(s, y s)(f(y s, α s))` at almost every time of `(t, T]`. -/
private theorem ae_deriv_eq (h : P.IsAdmissiblePair t x α y) (ht : t ≤ P.T)
    (hw : ContDiff ℝ 1 w) :
    ∀ᵐ s, s ∈ uIoc t P.T → deriv (fun s ↦ w (s, y s)) s =
      timeFDeriv w s (y s) + spatialFDeriv (𝕜 := ℝ) w (y s) s (P.f (y s) (α s)) := by
  filter_upwards [h.ae_hasDerivAt, Measure.ae_ne volume P.T] with s hs hsT hsI
  rw [uIoc_of_le ht] at hsI
  exact (hasDerivAt_comp_prodMk (hw.differentiable one_ne_zero _)
    (hs ⟨hsI.1, hsI.2.lt_of_ne hsT⟩)).deriv

/-- Along an admissible pair from `(t, x)` with `t ≤ T`, the function `s ↦ w(s, y s)` is
absolutely continuous on `[t, T]` for every `C¹` function `w`. -/
private theorem absolutelyContinuousOnInterval_comp (h : P.IsAdmissiblePair t x α y)
    (ht : t ≤ P.T) (hw : ContDiff ℝ 1 w) :
    AbsolutelyContinuousOnInterval (fun s ↦ w (s, y s)) t P.T :=
  (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.prodMk
    (h.absolutelyContinuousOnInterval ht)).comp_of_contDiffAt fun _ _ ↦ hw.contDiffAt

/-- Along an admissible pair from `(t, x)` with `t ≤ T`, the time derivative
`∂ₜw(s, y s) + Dₓw(s, y s)(f(y s, α s))` of `w` along the trajectory is interval integrable on
`t..T` for every `C¹` function `w`. -/
theorem intervalIntegrable_timeFDeriv_add_spatialFDeriv (h : P.IsAdmissiblePair t x α y)
    (ht : t ≤ P.T) (hw : ContDiff ℝ 1 w) :
    IntervalIntegrable
      (fun s ↦ timeFDeriv w s (y s) + spatialFDeriv (𝕜 := ℝ) w (y s) s (P.f (y s) (α s)))
      volume t P.T :=
  (absolutelyContinuousOnInterval_comp h ht hw).intervalIntegrable_deriv.congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).2 (h.ae_deriv_eq ht hw))

/-- **The chain rule along a trajectory.** For an admissible pair `(α, y)` from `(t, x)` with
`t ≤ T` and a `C¹` function `w`,
`∫ s in t..T, (∂ₜw(s, y s) + Dₓw(s, y s)(f(y s, α s))) = w(T, y T) - w(t, x)`. -/
theorem integral_timeFDeriv_add_spatialFDeriv (h : P.IsAdmissiblePair t x α y) (ht : t ≤ P.T)
    (hw : ContDiff ℝ 1 w) :
    ∫ s in t..P.T, (timeFDeriv w s (y s) + spatialFDeriv (𝕜 := ℝ) w (y s) s (P.f (y s) (α s))) =
      w (P.T, y P.T) - w (t, x) := by
  rw [← h.apply_initial ht]
  exact (intervalIntegral.integral_congr_ae (h.ae_deriv_eq ht hw)).symm.trans
    (absolutelyContinuousOnInterval_comp h ht hw).integral_deriv_eq_sub

/-- If `w` is `C¹` with `w(T, ·) = g`, the cost of an admissible pair `(α, y)` from `(t, x)` with
`t ≤ T` is `w(t, x)` plus the integral of `∂ₜw + Dₓw(f) + L` along the pair. -/
theorem cost_eq_add_integral (h : P.IsAdmissiblePair t x α y) (ht : t ≤ P.T)
    (hw : ContDiff ℝ 1 w) (hwT : ∀ x, w (P.T, x) = P.g x) :
    P.cost t α y = w (t, x) + ∫ s in t..P.T, (timeFDeriv w s (y s) +
      spatialFDeriv (𝕜 := ℝ) w (y s) s (P.f (y s) (α s)) + P.L (y s) (α s)) := by
  rw [intervalIntegral.integral_add (h.intervalIntegrable_timeFDeriv_add_spatialFDeriv ht hw)
    (h.intervalIntegrable_L ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩),
    h.integral_timeFDeriv_add_spatialFDeriv ht hw, cost_def, ← hwT]
  ring

/-! ### Verification -/

/-- **Verification, lower bound.** If `w` is `C¹` with `w(T, ·) = g` and satisfies the
Hamilton–Jacobi–Bellman inequality `0 ≤ ∂ₜw(s, x') + Dₓw(s, x')(f(x', u)) + L(x', u)` for every
`s ∈ (t, T)`, every state `x'` and every `u ∈ U`, then every admissible pair from `(t, x)`, with
`t ≤ T`, costs at least `w(t, x)`. -/
theorem le_cost_of_hjb (h : P.IsAdmissiblePair t x α y) (ht : t ≤ P.T) (hw : ContDiff ℝ 1 w)
    (hwT : ∀ x, w (P.T, x) = P.g x)
    (hHJB : ∀ s ∈ Ioo t P.T, ∀ x', ∀ u ∈ P.U,
      0 ≤ timeFDeriv w s x' + spatialFDeriv (𝕜 := ℝ) w x' s (P.f x' u) + P.L x' u) :
    w (t, x) ≤ P.cost t α y := by
  rw [h.cost_eq_add_integral ht hw hwT, le_add_iff_nonneg_right]
  refine intervalIntegral.integral_nonneg_of_ae_restrict ht ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [Measure.ae_ne volume t, Measure.ae_ne volume P.T] with s hst hsT hs
  exact hHJB s ⟨hs.1.lt_of_ne' hst, hs.2.lt_of_ne hsT⟩ (y s) (α s) (h.mem s)

/-- **Verification, equality.** If `w` is `C¹` with `w(T, ·) = g` and an admissible pair `(α, y)`
from `(t, x)`, with `t ≤ T`, attains `∂ₜw + Dₓw(f) + L = 0` along its trajectory at almost every
time of `(t, T)`, then its cost is `w(t, x)`. -/
theorem cost_eq_of_hjb (h : P.IsAdmissiblePair t x α y) (ht : t ≤ P.T) (hw : ContDiff ℝ 1 w)
    (hwT : ∀ x, w (P.T, x) = P.g x)
    (hmin : ∀ᵐ s, s ∈ Ioo t P.T → timeFDeriv w s (y s) +
      spatialFDeriv (𝕜 := ℝ) w (y s) s (P.f (y s) (α s)) + P.L (y s) (α s) = 0) :
    P.cost t α y = w (t, x) := by
  rw [h.cost_eq_add_integral ht hw hwT, add_eq_left]
  refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
  filter_upwards [hmin, Measure.ae_ne volume P.T] with s hs hsT hsI
  rw [uIoc_of_le ht] at hsI
  exact hs ⟨hsI.1, hsI.2.lt_of_ne hsT⟩

end IsAdmissiblePair

/-- **The verification theorem.** Let `t ≤ T` and let `w : ℝ × ℝⁿ → ℝ` be `C¹` with
`w(T, ·) = g`, satisfying `0 ≤ ∂ₜw(s, x') + Dₓw(s, x')(f(x', u)) + L(x', u)` for every
`s ∈ (t, T)`, every state `x'` and every `u ∈ U`. If an admissible pair `(α, y)` from `(t, x)`
attains equality along its trajectory at almost every time of `(t, T)`, then its cost is `w(t, x)`
and `w(t, x)` is the least cost of the admissible pairs from `(t, x)`; so `(α, y)` is optimal. -/
theorem isLeast_costs_of_hjb (hw : ContDiff ℝ 1 w) (hwT : ∀ x, w (P.T, x) = P.g x)
    (ht : t ≤ P.T)
    (hHJB : ∀ s ∈ Ioo t P.T, ∀ x', ∀ u ∈ P.U,
      0 ≤ timeFDeriv w s x' + spatialFDeriv (𝕜 := ℝ) w x' s (P.f x' u) + P.L x' u)
    (h : P.IsAdmissiblePair t x α y)
    (hmin : ∀ᵐ s, s ∈ Ioo t P.T → timeFDeriv w s (y s) +
      spatialFDeriv (𝕜 := ℝ) w (y s) s (P.f (y s) (α s)) + P.L (y s) (α s) = 0) :
    P.cost t α y = w (t, x) ∧ IsLeast (P.costs t x) (w (t, x)) := by
  have hc := h.cost_eq_of_hjb ht hw hwT hmin
  refine ⟨hc, hc ▸ h.cost_mem_costs, ?_⟩
  intro c hcmem
  obtain ⟨_, _, hβz, rfl⟩ := mem_costs.1 hcmem
  exact hβz.le_cost_of_hjb ht hw hwT hHJB

/-! ### Example

For `y' = u` in `ℝ¹` with `|u| ≤ 1`, no running cost and `g(x) = x`, the function
`w(s, x) = x - (T - s)` satisfies `∂ₜw + ∂ₓw u + L = 1 + u ≥ 0`, with equality for `u = -1`. So the
constant control `-1` is optimal and the value from `(t, x)` is `x - (T - t)`, the left end of the
reachable set `[x - (T - t), x + (T - t)]`. -/

example (T t : ℝ) (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin 1)) :
    IsLeast (ControlProblem.costs
      { U := Metric.closedBall 0 1
        f := fun _ u ↦ u
        L := fun _ _ ↦ 0
        g := fun x ↦ x 0
        T := T } t x) (x 0 - (T - t)) := by
  set Λ : ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ ↦ ℝ) 0).comp (ContinuousLinearMap.snd ℝ ℝ _) +
      ContinuousLinearMap.fst ℝ ℝ _ with hΛ
  have hd : ∀ z, fderiv ℝ (fun z ↦ Λ z - T) z = Λ := fun z ↦ (Λ.hasFDerivAt.sub_const T).fderiv
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  -- The constant control `-1` and its trajectory `s ↦ x - (s - t)`.
  have hpair : ControlProblem.IsAdmissiblePair
      { U := Metric.closedBall 0 1
        f := fun _ u ↦ u
        L := fun _ _ ↦ 0
        g := fun x ↦ x 0
        T := T } t x (fun _ ↦ -e) (fun s ↦ x - (s - t) • e) := by
    refine ⟨measurable_const, fun _ ↦ by simp [e], by fun_prop,
      integrableOn_const measure_Icc_lt_top.ne, integrableOn_const measure_Icc_lt_top.ne,
      fun s _ ↦ ?_⟩
    simp [sub_eq_add_neg]
  have := (isLeast_costs_of_hjb (w := fun z ↦ Λ z - T) (Λ.contDiff.sub contDiff_const)
    (fun x ↦ by simp [hΛ]) ht ?_ hpair ?_).2
  · convert this using 1
    simp [hΛ]
    ring
  · intro s _ x' u hu
    simp only [timeFDeriv_apply, spatialFDeriv_apply, hd]
    simp [hΛ]
    have hu1 : ‖u 0‖ ≤ 1 := (PiLp.norm_apply_le u 0).trans (mem_closedBall_zero_iff.1 hu)
    linarith [neg_abs_le (u 0), Real.norm_eq_abs (u 0)]
  · refine ae_of_all _ fun s _ ↦ ?_
    simp only [timeFDeriv_apply, spatialFDeriv_apply, hd]
    simp [hΛ, e]

end TauCeti.ControlProblem
