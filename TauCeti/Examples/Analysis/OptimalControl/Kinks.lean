/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Rademacher
public import TauCeti.Analysis.OptimalControl.HamiltonJacobiBellman
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Value functions with kinks

Take the control problem `y' = u` in `ℝⁿ` with control values in the closed unit ball, no running
cost, a terminal cost `g` and a terminal time `T`. From `(t, x)` with `t ≤ T`, the trajectories
reach exactly the points of the closed ball of radius `T - t` around `x` at time `T`, so the value
function is the infimum of `g` over that ball. For the terminal costs `±min(‖x‖, 1)` this gives
explicit value functions with kinks, which illustrate the theory of viscosity solutions of the
Hamilton–Jacobi–Bellman equation `-∂ₜv + ‖Dₓv‖ = 0`.

## Main results

* `TauCeti.KinksExample.costs_eq` and `TauCeti.KinksExample.valueFunction_eq`: the costs
  from `(t, x)` are the values of `g` on the closed ball of radius `T - t` around `x`, and the
  value is their infimum.
* `TauCeti.KinksExample.valueFunction_min_norm`: for `g(x) = min(‖x‖, 1)` the value is
  `min(max(0, ‖x‖ - (T - t)), 1)`, with a convex kink on the sphere `‖x‖ = T - t` and a concave
  kink on the sphere `‖x‖ = 1 + (T - t)`.
* `TauCeti.KinksExample.valueFunction_neg_min_norm`: for `g(x) = -min(‖x‖, 1)` and `n ≠ 0` the
  value is `-min(‖x‖ + (T - t), 1)`, which is `-‖x‖ - (T - t)` near `x = 0` when `T - t < 1`.
* `TauCeti.KinksExample.hamiltonian_eq`: the Hamiltonian of the problem is `H(x, p) = ‖p‖`.
* `TauCeti.KinksExample.isHamiltonJacobiViscositySolution_min_norm` and
  `TauCeti.KinksExample.isHamiltonJacobiViscositySolution_neg_min_norm`: both explicit value
  functions are viscosity solutions of `-∂ₜv + ‖Dₓv‖ = 0` on `(0, T) × ℝⁿ`.
* `TauCeti.KinksExample.not_differentiableAt_valueFunction_neg_min_norm`: the second value
  function is not differentiable at `(t, 0)` when `T - 1 < t < T`, and
  `TauCeti.KinksExample.not_isViscositySubsolution_neg_min_norm`: it is not a viscosity
  subsolution of the equation multiplied by `-1`, `∂ₜv - ‖Dₓv‖ = 0`, so the sign of the equation
  matters.
* `TauCeti.KinksExample.ae_differentiableAt_and_eq_aeSolution` and
  `TauCeti.KinksExample.not_isHamiltonJacobiViscositySupersolution_aeSolution`: the Lipschitz
  function `w(t, x) = min(0, ‖x‖ - (T - t))` solves `-∂ₜw + ‖Dₓw‖ = 0` at almost every point,
  with its genuine derivative, but it is not a viscosity supersolution on `(0, T) × ℝⁿ`.

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §5.3.
* J. Calder, *Lecture notes on viscosity solutions*, University of Minnesota, 2018, §2.
-/

public section

noncomputable section

namespace TauCeti.KinksExample

open Set MeasureTheory Filter
open scoped Topology

variable {n : ℕ}

/-- The control problem `y' = u` in `ℝⁿ` with control values in the closed unit ball, no running
cost, terminal cost `g` and terminal time `T`. -/
def problem (g : EuclideanSpace ℝ (Fin n) → ℝ) (T : ℝ) : ControlProblem n n where
  U := Metric.closedBall 0 1
  f _ u := u
  L _ _ := 0
  g := g
  T := T

variable {g : EuclideanSpace ℝ (Fin n) → ℝ} {T t : ℝ} {x : EuclideanSpace ℝ (Fin n)}

@[simp] theorem problem_U : (problem g T).U = Metric.closedBall 0 1 := (rfl)

@[simp] theorem problem_f (x u : EuclideanSpace ℝ (Fin n)) : (problem g T).f x u = u := (rfl)

@[simp] theorem problem_L (x u : EuclideanSpace ℝ (Fin n)) : (problem g T).L x u = 0 := (rfl)

@[simp] theorem problem_g : (problem g T).g = g := (rfl)

@[simp] theorem problem_T : (problem g T).T = T := (rfl)

/-! ### Reachable points and the value function -/

/-- A constant control `u` in the closed unit ball, with the straight line `s ↦ x + (s - t) u`, is
an admissible pair from `(t, x)`. -/
theorem isAdmissiblePair_const {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ ≤ 1) :
    (problem g T).IsAdmissiblePair t x (fun _ ↦ u) (fun s ↦ x + (s - t) • u) where
  measurable := measurable_const
  mem _ := mem_closedBall_zero_iff.2 hu
  continuousOn := by fun_prop
  integrableOn_f := continuous_const.integrableOn_Icc
  integrableOn_L := integrableOn_zero
  eq_integral s _ := by simp

/-- For `t ≤ T`, the costs of the admissible pairs from `(t, x)` are the values of `g` on the closed
ball of radius `T - t` around `x`: every trajectory ends in that ball, and a straight line reaches
each of its points. -/
theorem costs_eq (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin n)) :
    (problem g T).costs t x = g '' Metric.closedBall x (T - t) := by
  ext c
  rw [ControlProblem.mem_costs]
  constructor
  · rintro ⟨α, y, h, rfl⟩
    refine ⟨y T, ?_, by simp [ControlProblem.cost_def]⟩
    rw [mem_closedBall_iff_norm]
    simpa using h.norm_sub_le_mul (M := 1) (fun _ u hu ↦ by simpa using hu) ⟨ht, le_rfl⟩
  · rintro ⟨z, hz, rfl⟩
    rw [mem_closedBall_iff_norm] at hz
    have hu : ‖(T - t)⁻¹ • (z - x)‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (sub_nonneg.2 ht)]
      exact inv_mul_le_one_of_le₀ hz (sub_nonneg.2 ht)
    refine ⟨_, _, isAdmissiblePair_const hu, ?_⟩
    rcases (sub_nonneg.2 ht).eq_or_lt with h | h
    · rw [← h, norm_le_zero_iff, sub_eq_zero] at hz
      simp [ControlProblem.cost_def, ← h, hz]
    · simp [ControlProblem.cost_def, smul_inv_smul₀ h.ne']

/-- For `t ≤ T`, the value from `(t, x)` is the infimum of `g` on the closed ball of radius
`T - t` around `x`. -/
theorem valueFunction_eq (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin n)) :
    (problem g T).valueFunction t x = sInf (g '' Metric.closedBall x (T - t)) := by
  rw [ControlProblem.valueFunction_def, costs_eq ht]

/-- For `g(x) = min(‖x‖, 1)` and `t ≤ T`, the value from `(t, x)` is
`min(max(0, ‖x‖ - (T - t)), 1)`: the closest point to the origin in the reachable ball has norm
`max(0, ‖x‖ - (T - t))`. -/
theorem valueFunction_min_norm (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin n)) :
    (problem (fun z ↦ min ‖z‖ 1) T).valueFunction t x = min (max 0 (‖x‖ - (T - t))) 1 := by
  rw [valueFunction_eq ht, ← image_image (fun r ↦ min r 1) norm]
  refine ((monotone_id.min monotone_const).map_isLeast ⟨?_, ?_⟩).csInf_eq
  · rcases le_or_gt ‖x‖ (T - t) with hx | hx
    · exact ⟨0, by simpa [mem_closedBall_iff_norm] using hx, by simp [hx]⟩
    · have hx0 : 0 < ‖x‖ := (sub_nonneg.2 ht).trans_lt hx
      refine ⟨((‖x‖ - (T - t)) / ‖x‖) • x, ?_, ?_⟩
      · rw [mem_closedBall_iff_norm, show (‖x‖ - (T - t)) / ‖x‖ = 1 - (T - t) / ‖x‖ by
          field_simp, sub_smul, one_smul, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 ht) hx0.le), div_mul_cancel₀ _ hx0.ne']
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_pos.2 hx).le hx0.le),
          div_mul_cancel₀ _ hx0.ne', max_eq_right (sub_pos.2 hx).le]
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_iff_norm'] at hz
    exact max_le (norm_nonneg z) (by linarith [norm_sub_norm_le x z])

/-- For `g(x) = -min(‖x‖, 1)`, `n ≠ 0` and `t ≤ T`, the value from `(t, x)` is
`-min(‖x‖ + (T - t), 1) = max(-1, -(‖x‖ + (T - t)))`: the farthest point from the origin in the
reachable ball has norm `‖x‖ + (T - t)`. -/
theorem valueFunction_neg_min_norm [NeZero n] (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin n)) :
    (problem (fun z ↦ -min ‖z‖ 1) T).valueFunction t x = -min (‖x‖ + (T - t)) 1 := by
  rw [valueFunction_eq ht, ← image_image (fun r ↦ -min r 1) norm]
  refine ((monotone_id.min monotone_const).neg.map_isGreatest ⟨?_, ?_⟩).csInf_eq
  · obtain ⟨e, he, hxe⟩ : ∃ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 ∧ x = ‖x‖ • e := by
      rcases eq_or_ne x 0 with h0 | h0
      · obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_le_one
        exact ⟨e, he, by simp [h0]⟩
      · exact ⟨NormedSpace.normalize x, NormedSpace.norm_normalize h0,
          (NormedSpace.norm_smul_normalize x).symm⟩
    have hr : 0 ≤ ‖x‖ + (T - t) := add_nonneg (norm_nonneg x) (sub_nonneg.2 ht)
    refine ⟨(‖x‖ + (T - t)) • e, ?_, ?_⟩
    · rw [mem_closedBall_iff_norm]
      nth_rw 2 [hxe]
      rw [← sub_smul, add_sub_cancel_left, norm_smul, he, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 ht)]
    · rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr]
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_iff_norm] at hz
    linarith [norm_le_norm_add_norm_sub' z x]

/-! ### The Hamilton–Jacobi–Bellman equation -/

/-- If the terminal cost is bounded and Lipschitz, the problem satisfies the standing
assumptions. -/
theorem assumptions (hg : ∃ M, ∀ x, |g x| ≤ M) (hgL : ∃ K, LipschitzWith K g) :
    (problem g T).Assumptions where
  isCompact_U := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  nonempty_U := ⟨0, by simp⟩
  continuousOn_f := continuous_snd.continuousOn
  continuousOn_L := continuousOn_const
  bounded_f := ⟨1, fun _ u hu ↦ by simpa using hu⟩
  bounded_L := ⟨0, by simp⟩
  bounded_g := hg
  lipschitz_f := ⟨0, fun _ _ ↦ LipschitzWith.const _⟩
  lipschitz_L := ⟨0, fun _ _ ↦ LipschitzWith.const _⟩
  lipschitz_g := hgL

/-- The Hamiltonian of the problem is `H(x, p) = sup_{‖u‖ ≤ 1} (-p u) = ‖p‖`. -/
theorem hamiltonian_eq (x : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : (problem g T).hamiltonian x p = ‖p‖ := by
  rw [ControlProblem.hamiltonian_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (image_nonempty.2 ⟨0, by simp⟩) ?_
    fun r hr ↦ ?_
  · rintro _ ⟨u, hu, rfl⟩
    simpa using (neg_le_abs _).trans (p.unit_le_opNorm u (mem_closedBall_zero_iff.1 hu))
  · obtain ⟨u, hu, hru⟩ := p.exists_lt_apply_of_lt_opNorm hr
    rw [Real.norm_eq_abs] at hru
    rcases le_total (p u) 0 with hpu | hpu
    · exact ⟨_, ⟨u, by simpa using hu.le, rfl⟩, by simpa [abs_of_nonpos hpu] using hru⟩
    · exact ⟨_, ⟨-u, by simpa using hu.le, rfl⟩, by simpa [abs_of_nonneg hpu] using hru⟩

/-- If the terminal cost is bounded and Lipschitz, the value function is a viscosity solution of
`-∂ₜv + ‖Dₓv‖ = 0` on `(0, T) × ℝⁿ`. -/
theorem isHamiltonJacobiViscositySolution_valueFunction (hg : ∃ M, ∀ x, |g x| ≤ M)
    (hgL : ∃ K, LipschitzWith K g) :
    IsHamiltonJacobiViscositySolution (fun _ p ↦ ‖p‖) (Ioo 0 T ×ˢ univ)
      (fun z ↦ (problem g T).valueFunction z.1 z.2) := by
  simpa [funext₂ fun x p ↦ hamiltonian_eq (g := g) (T := T) x p] using
    ControlProblem.isHamiltonJacobiViscositySolution_valueFunction (assumptions (T := T) hg hgL)

/-- The function `min(max(0, ‖x‖ - (T - t)), 1)`, which has a convex kink on the sphere
`‖x‖ = T - t` and a concave kink on the sphere `‖x‖ = 1 + (T - t)`, is a viscosity solution of
`-∂ₜv + ‖Dₓv‖ = 0` on `(0, T) × ℝⁿ`: it is the value function for `g(x) = min(‖x‖, 1)`. -/
theorem isHamiltonJacobiViscositySolution_min_norm :
    IsHamiltonJacobiViscositySolution (fun _ p ↦ ‖p‖) (Ioo 0 T ×ˢ univ)
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦ min (max 0 (‖z.2‖ - (T - z.1))) 1) :=
  (isHamiltonJacobiViscositySolution_valueFunction ⟨1, fun x ↦ by
    simp [abs_of_nonneg (le_min (norm_nonneg x) zero_le_one)]⟩
    ⟨1, lipschitzWith_one_norm.min_const 1⟩).congr
    fun z hz ↦ valueFunction_min_norm hz.1.2.le z.2

/-- The function `-min(‖x‖ + (T - t), 1)`, which has a concave kink at `x = 0` for
`T - 1 < t < T` and a convex kink on the sphere `‖x‖ = 1 - (T - t)`, is a viscosity solution of
`-∂ₜv + ‖Dₓv‖ = 0` on `(0, T) × ℝⁿ` for `n ≠ 0`: it is the value function for
`g(x) = -min(‖x‖, 1)`. -/
theorem isHamiltonJacobiViscositySolution_neg_min_norm [NeZero n] :
    IsHamiltonJacobiViscositySolution (fun _ p ↦ ‖p‖) (Ioo 0 T ×ˢ univ)
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦ -min (‖z.2‖ + (T - z.1)) 1) :=
  (isHamiltonJacobiViscositySolution_valueFunction ⟨1, fun x ↦ by
    simp [abs_of_nonneg (le_min (norm_nonneg x) zero_le_one)]⟩
    ⟨1, (lipschitzWith_one_norm.min_const 1).neg⟩).congr
    fun z hz ↦ valueFunction_neg_min_norm hz.1.2.le z.2

/-! ### The concave kink of the second value function -/

/-- Near `(t₀, 0)` with `T - 1 < t₀ < T`, the value function for `g(x) = -min(‖x‖, 1)` is
`-(‖x‖ + (T - t))`. -/
private theorem valueFunction_neg_min_norm_eventuallyEq [NeZero n] {t₀ : ℝ} (h₁ : T - 1 < t₀)
    (h₂ : t₀ < T) :
    (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (problem (fun z ↦ -min ‖z‖ 1) T).valueFunction z.1 z.2) =ᶠ[𝓝 (t₀, 0)]
      fun z ↦ -(‖z.2‖ + (T - z.1)) := by
  have hc : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖z.2‖ + (T - z.1) := by fun_prop
  filter_upwards [continuousAt_fst.eventually_lt continuousAt_const h₂,
    hc.continuousAt.eventually_lt continuousAt_const (show ‖(0 : EuclideanSpace ℝ (Fin n))‖ +
      (T - t₀) < 1 by rw [norm_zero]; linarith)] with z hz hz'
  rw [valueFunction_neg_min_norm hz.le, min_eq_left hz'.le]

/-- For `n ≠ 0` and `T - 1 < t < T`, the value function for `g(x) = -min(‖x‖, 1)` is not
differentiable at `(t, 0)`: there it is `-‖x‖ - (T - t)`. -/
theorem not_differentiableAt_valueFunction_neg_min_norm [NeZero n] (h₁ : T - 1 < t)
    (h₂ : t < T) :
    ¬DifferentiableAt ℝ (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (problem (fun z ↦ -min ‖z‖ 1) T).valueFunction z.1 z.2) (t, 0) := fun h ↦ by
  have h' := (h.congr_of_eventuallyEq (valueFunction_neg_min_norm_eventuallyEq h₁ h₂).symm).comp
    (0 : EuclideanSpace ℝ (Fin n)) ((differentiableAt_const t).prodMk differentiableAt_id)
  refine not_differentiableAt_norm_zero _ ((h'.neg.sub_const (T - t)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ ?_))
  simp

/-- For `n ≠ 0` and `0 < T`, the value function for `g(x) = -min(‖x‖, 1)` is not a viscosity
subsolution on `(0, T) × ℝⁿ` of the equation multiplied by `-1`, `∂ₜv - ‖Dₓv‖ = 0`, written as
`F(z, v, Dv) = 0` with `F(z, r, p) = p(1, 0) - ‖p ∘ (x ↦ (0, x))‖`. Indeed the test function
`φ(t, x) = t` touches it from above at `(t₀, 0)` for `max(0, T - 1) < t₀ < T`, where
`∂ₜφ - ‖Dₓφ‖ = 1 > 0`, whereas it is a viscosity solution of `-∂ₜv + ‖Dₓv‖ = 0`. -/
theorem not_isViscositySubsolution_neg_min_norm [NeZero n] (hT : 0 < T) :
    ¬IsViscositySubsolution
      (fun _ _ p ↦ p (1, 0) - ‖p.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖)
      (Ioo 0 T ×ˢ univ) (fun z ↦ (problem (fun z ↦ -min ‖z‖ 1) T).valueFunction z.1 z.2) := by
  intro h
  have h₁ : T - 1 < max (T / 2) (T - 1 / 2) := lt_max_of_lt_right (by linarith)
  have h₂ : max (T / 2) (T - 1 / 2) < T := max_lt (by linarith) (by linarith)
  have heq := valueFunction_neg_min_norm_eventuallyEq (n := n) h₁ h₂
  have hle := h.le_zero ⟨⟨lt_max_of_lt_left (by linarith), h₂⟩, mem_univ _⟩ contDiffAt_fst
    (heq.mono fun z hz ↦ by
      simp only [hz, heq.eq_of_nhds, norm_zero]
      linarith [norm_nonneg z.2])
  norm_num [fderiv_fst] at hle

/-! ### A Lipschitz solution almost everywhere that is not a viscosity solution -/

/-- The function `w(t, x) = min(0, ‖x‖ - (T - t))` on `ℝ × ℝⁿ`. -/
def aeSolution (T : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  min 0 (‖z.2‖ - (T - z.1))

theorem aeSolution_def (z : ℝ × EuclideanSpace ℝ (Fin n)) :
    aeSolution T z = min 0 (‖z.2‖ - (T - z.1)) := (rfl)

/-- The function `w(t, x) = min(0, ‖x‖ - (T - t))` is `2`-Lipschitz. -/
theorem lipschitzWith_aeSolution : LipschitzWith 2 (aeSolution (n := n) T) := by
  have := ((lipschitzWith_one_norm.comp
    (LipschitzWith.prod_snd : LipschitzWith 1 (Prod.snd : ℝ × EuclideanSpace ℝ (Fin n) → _))).sub
    ((LipschitzWith.const T).sub LipschitzWith.prod_fst)).const_min 0
  exact this.weaken (by norm_num)

/-- For `n ≠ 0`, the function `w(t, x) = min(0, ‖x‖ - (T - t))` satisfies `-∂ₜw + ‖Dₓw‖ = 0`
wherever it is differentiable. -/
theorem neg_timeFDeriv_add_norm_spatialFDeriv_aeSolution [NeZero n]
    {z : ℝ × EuclideanSpace ℝ (Fin n)} (hz : DifferentiableAt ℝ (aeSolution T) z) :
    -timeFDeriv (aeSolution T) z.1 z.2 + ‖spatialFDeriv (𝕜 := ℝ) (aeSolution T) z.2 z.1‖ = 0 := by
  rcases le_or_gt (T - z.1) ‖z.2‖ with h | h
  · -- `w` attains its maximum `0` at `z`, so its derivative vanishes there.
    have hmax : IsLocalMax (aeSolution T) z := Eventually.of_forall fun w ↦ by
      simp only [aeSolution_def, min_eq_left (sub_nonneg.2 h)]
      exact min_le_left _ _
    simp [spatialFDeriv_def, hmax.fderiv_eq_zero]
  have heq : aeSolution T =ᶠ[𝓝 z] fun w ↦ ‖w.2‖ - (T - w.1) := by
    have hc : Continuous fun w : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖w.2‖ - (T - w.1) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const (sub_neg.2 h)] with w hw
    exact min_eq_right hw.le
  rcases eq_or_ne z.2 0 with h0 | h0
  · -- Near `(t, 0)`, `w` is `‖x‖ - (T - t)`, which is not differentiable there.
    rw [← Prod.mk.eta (p := z), h0] at hz heq
    have h' := (hz.congr_of_eventuallyEq heq.symm).comp (0 : EuclideanSpace ℝ (Fin n))
      ((differentiableAt_const z.1).prodMk differentiableAt_id)
    refine absurd ((h'.add_const (T - z.1)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ ?_)) (not_differentiableAt_norm_zero _)
    simp
  -- Away from the kinks, `w` is `‖x‖ - (T - t)`, with `∂ₜw = 1` and `‖Dₓw‖ = 1`.
  have hN := (contDiffAt_norm ℝ h0 (n := 1)).differentiableAt one_ne_zero
  have hD : HasFDerivAt (fun w : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖w.2‖ - (T - w.1)) _ z :=
    (hN.hasFDerivAt.comp z hasFDerivAt_snd).sub
      ((hasFDerivAt_const (𝕜 := ℝ) T z).sub hasFDerivAt_fst)
  rw [timeFDeriv_apply, spatialFDeriv_def, Prod.mk.eta, heq.fderiv_eq, hD.fderiv]
  have hcomp : ((fderiv ℝ (‖·‖) z.2).comp (ContinuousLinearMap.snd ℝ ℝ _) -
      (0 - ContinuousLinearMap.fst ℝ ℝ _)).comp (ContinuousLinearMap.inr ℝ ℝ _) =
      fderiv ℝ (‖·‖) z.2 := by
    ext v
    simp
  rw [hcomp, norm_fderiv_norm hN]
  simp

/-- For `n ≠ 0` and every additive Haar measure `μ` on `ℝ × ℝⁿ`, the function
`w(t, x) = min(0, ‖x‖ - (T - t))` is differentiable and satisfies `-∂ₜw + ‖Dₓw‖ = 0` at
`μ`-almost every point. -/
theorem ae_differentiableAt_and_eq_aeSolution [NeZero n]
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [μ.IsAddHaarMeasure] :
    ∀ᵐ z ∂μ, DifferentiableAt ℝ (aeSolution T) z ∧
      -timeFDeriv (aeSolution T) z.1 z.2 + ‖spatialFDeriv (𝕜 := ℝ) (aeSolution T) z.2 z.1‖ = 0 :=
  lipschitzWith_aeSolution.ae_differentiableAt.mono fun _ hz ↦
    ⟨hz, neg_timeFDeriv_add_norm_spatialFDeriv_aeSolution hz⟩

/-- For `0 < T`, the function `w(t, x) = min(0, ‖x‖ - (T - t))` is not a viscosity supersolution of
`-∂ₜw + ‖Dₓw‖ = 0` on `(0, T) × ℝⁿ`: the test function `φ(t, x) = t - T` touches it from below at
`(T / 2, 0)`, where `-∂ₜφ + ‖Dₓφ‖ = -1 < 0`. -/
theorem not_isHamiltonJacobiViscositySupersolution_aeSolution (hT : 0 < T) :
    ¬IsHamiltonJacobiViscositySupersolution (fun _ p ↦ ‖p‖) (Ioo 0 T ×ˢ univ)
      (aeSolution (n := n) T) := by
  intro h
  have hmin : IsMinOn (fun w ↦ aeSolution T w - (w.1 - T)) (Ioo 0 T ×ˢ univ)
      (T / 2, (0 : EuclideanSpace ℝ (Fin n))) := fun w hw ↦ by
    have := hw.1.2
    simp only [mem_ofPred_eq, aeSolution_def, norm_zero]
    rcases min_cases 0 (‖w.2‖ - (T - w.1)) with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;>
      rw [h₁] <;> rw [min_eq_right (by linarith)] <;> linarith [norm_nonneg w.2]
  have hle := h.zero_le (contDiff_fst.sub contDiff_const)
    ⟨⟨half_pos hT, half_lt_self hT⟩, mem_univ _⟩ hmin.isLocalMinOn
  norm_num [spatialFDeriv_def, fderiv_sub_const, fderiv_fst] at hle

end TauCeti.KinksExample
