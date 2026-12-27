/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.PicardLindelof
public import TauCeti.Analysis.OptimalControl.Trajectory
import TauCeti.Examples.Analysis.ODE.NonlinearCaratheodory.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Examples of controlled trajectories

Worked cases of the admissible pairs of `TauCeti.ControlProblem`, which show why the equation is
read in integral form, why the running cost has to be integrable, why uniqueness needs the
Lipschitz condition, and that the Grönwall estimate of
`TauCeti.ControlProblem.IsAdmissiblePair.norm_sub_le_exp_mul` is sharp.

* *Linear dynamics.* For `y' = a y + u` with controls in the closed unit ball
  (`TauCeti.ControlledTrajectoryExample.linearProblem`), a constant control `c` has the trajectory
  `y s = e^(a (s - t)) (x + c / a) - c / a` when `a ≠ 0`
  (`isAdmissiblePair_linearProblem_const`), and `y s = x + (s - t) c` when `a = 0`
  (`isAdmissiblePair_linearProblem_zero_const`). A bang-bang control, equal to `c` before a
  switching time `τ ≥ t` and to `d` from `τ` on, follows the trajectory of the constant control
  `c` up to `τ` and then that of `d` from the state reached at `τ`
  (`isAdmissiblePair_linearProblem_bangBang` for `a ≠ 0`,
  `isAdmissiblePair_linearProblem_zero_piecewise` for `a = 0`). For `y' = u`, the bang-bang
  control equal to `c` before `1` and to `-c` from `1` on has the trajectory
  `y s = min(s, 2 - s) c` from `(0, 0)` (`isAdmissiblePair_linearProblem_zero_bangBang`), and no
  other (`eqOn_min_smul_of_isAdmissiblePair`). That trajectory is not differentiable at `1`
  (`not_differentiableAt_min_smul`), and the field `s ↦ f(y, α s)` is not continuous there
  (`not_continuousAt_bangBang`), so Mathlib's `IsPicardLindelof` does not hold for it on any time
  interval around `1` (`not_isPicardLindelof_bangBang`). So trajectories of measurable controls
  need not be classical solutions, and the equation has to be read in integral form.
* *Sharpness of the Grönwall estimate.* Two trajectories of `y' = a y + u` with a common control
  satisfy `y s - y' s = e^(a (s - t)) (x - x')` (`sub_eq_exp_smul`). For `a = 1` the Grönwall
  estimate with Lipschitz constant `1` is an equality; for `a = -1` it is strict at every
  `s > t` when `x ≠ x'`. It is also an equality for `y' = y`, whose dynamics ignore the control
  (`TauCeti.ControlledTrajectoryExample.growthProblem`, `growthProblem_norm_sub_eq`): there every
  control has the trajectory `y s = e^(s - t) x` (`isAdmissiblePair_growthProblem`).
* *Uniqueness needs the Lipschitz condition.* The field `f(x, u) = 2 √‖x‖ v`, with `‖v‖ = 1`
  (`TauCeti.ControlledTrajectoryExample.sqrtProblem`), is continuous but not Lipschitz
  (`not_lipschitzWith_sqrtProblem_f`), and both `y = 0` and `y s = (s - t)² v` are trajectories
  from `(t, 0)` for the same control (`exists_isAdmissiblePair_ne`).
* *Admissibility needs the integrable running cost.* For `y' = u` with unconstrained controls and
  running cost `‖u‖² / 2` (`TauCeti.ControlledTrajectoryExample.quadraticProblem`), the control
  `α(s) = s^(-1/2) v` has integrable velocity, and the curve `y s = x + 2 √s v` solves the
  integral equation from `(0, x)` (`integrableOn_invSqrtControl`, `sqrtTrajectory_eq_integral`),
  but its running cost `‖v‖² / (2 s)` is not integrable
  (`not_integrableOn_quadraticProblem_L_invSqrtControl`), so the control has no admissible pair
  (`not_isAdmissiblePair_invSqrtControl`). Mathlib's integral of a non-integrable function is `0`,
  so without that clause the pair would be given the finite cost `0` (`cost_invSqrtControl`).

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §3.3.1.
-/

public section

noncomputable section

namespace TauCeti.ControlledTrajectoryExample

open MeasureTheory Set Real Filter
open scoped NNReal Topology

variable {n : ℕ} {t T a : ℝ} {x x' : EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin n) → ℝ}

/-! ### Linear dynamics `y' = a y + u` -/

/-- The control problem `y' = a y + u` in `ℝⁿ`, with control values in the closed unit ball, no
running cost, terminal cost `g` and terminal time `T`. -/
def linearProblem (a : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ) (T : ℝ) : ControlProblem n n where
  U := Metric.closedBall 0 1
  f x u := a • x + u
  L _ _ := 0
  g := g
  T := T

@[simp] theorem linearProblem_U : (linearProblem a g T).U = Metric.closedBall 0 1 := (rfl)

@[simp] theorem linearProblem_f (x u : EuclideanSpace ℝ (Fin n)) :
    (linearProblem a g T).f x u = a • x + u := (rfl)

@[simp] theorem linearProblem_L (x u : EuclideanSpace ℝ (Fin n)) :
    (linearProblem a g T).L x u = 0 := (rfl)

@[simp] theorem linearProblem_g : (linearProblem a g T).g = g := (rfl)

@[simp] theorem linearProblem_T : (linearProblem a g T).T = T := (rfl)

/-- For `a ≠ 0`, the constant control `c` has the trajectory
`y s = e^(a (s - t)) (x + c / a) - c / a` from `(t, x)`. -/
theorem isAdmissiblePair_linearProblem_const (ha : a ≠ 0) {c : EuclideanSpace ℝ (Fin n)}
    (hc : ‖c‖ ≤ 1) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (linearProblem a g T).IsAdmissiblePair t x (fun _ ↦ c)
      (fun s ↦ exp (a * (s - t)) • (x + a⁻¹ • c) - a⁻¹ • c) := by
  have hd (s : ℝ) : HasDerivAt (fun s ↦ exp (a * (s - t)) • (x + a⁻¹ • c) - a⁻¹ • c)
      (a • (exp (a * (s - t)) • (x + a⁻¹ • c) - a⁻¹ • c) + c) s := by
    refine (((((hasDerivAt_id' s).sub_const t).const_mul a).exp.smul_const
      (x + a⁻¹ • c)).sub_const (a⁻¹ • c)).congr_deriv ?_
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul, sub_add_cancel, mul_one,
      mul_comm]
  exact ControlProblem.isAdmissiblePair_of_hasDeriv_right measurable_const (by simpa using hc)
    (by fun_prop) (by simp)
    (fun s _ ↦ by simpa only [linearProblem_f] using (hd s).hasDerivWithinAt)
    (Continuous.integrableOn_Icc (by simp only [linearProblem_f]; fun_prop)) (by simp)

/-- For `a = 0`, the constant control `c` has the trajectory `y s = x + (s - t) c` from
`(t, x)`. -/
theorem isAdmissiblePair_linearProblem_zero_const {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ ≤ 1)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (linearProblem 0 g T).IsAdmissiblePair t x (fun _ ↦ c) (fun s ↦ x + (s - t) • c) := by
  have hd (s : ℝ) : HasDerivAt (fun s ↦ x + (s - t) • c) ((0 : ℝ) • (x + (s - t) • c) + c) s := by
    simpa using (((hasDerivAt_id s).sub_const t).smul_const c).const_add x
  exact ControlProblem.isAdmissiblePair_of_hasDeriv_right measurable_const (by simpa using hc)
    (by fun_prop) (by simp)
    (fun s _ ↦ by simpa only [linearProblem_f] using (hd s).hasDerivWithinAt)
    (Continuous.integrableOn_Icc (by simp only [linearProblem_f]; fun_prop)) (by simp)

/-- For `y' = u` with no running cost, the constant control `c` costs `g (x + (T - t) c)` from
`(t, x)`. -/
theorem cost_linearProblem_zero_const (c : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (linearProblem 0 g T).cost t (fun _ ↦ c) (fun s ↦ x + (s - t) • c) = g (x + (T - t) • c) := by
  simp [ControlProblem.cost_def]

/-- For `a ≠ 0`, the bang-bang control equal to `c` before `τ` and to `d` from `τ` on has, from
`(t, x)` with `t ≤ τ`, the trajectory that follows the constant control `c` up to `τ` and then the
constant control `d` from the state reached at `τ`. -/
theorem isAdmissiblePair_linearProblem_bangBang (ha : a ≠ 0) {c d : EuclideanSpace ℝ (Fin n)}
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) {τ : ℝ} (htτ : t ≤ τ) (x : EuclideanSpace ℝ (Fin n)) :
    (linearProblem a g T).IsAdmissiblePair t x ((Iio τ).piecewise (fun _ ↦ c) fun _ ↦ d)
      ((Iio τ).piecewise (fun s ↦ exp (a * (s - t)) • (x + a⁻¹ • c) - a⁻¹ • c)
        fun s ↦ exp (a * (s - τ)) •
          (exp (a * (τ - t)) • (x + a⁻¹ • c) - a⁻¹ • c + a⁻¹ • d) - a⁻¹ • d) :=
  (isAdmissiblePair_linearProblem_const ha hc t x).piecewise
    (isAdmissiblePair_linearProblem_const ha hd τ _) htτ

/-- For `y' = u`, the bang-bang control equal to `c` before `τ` and to `d` from `τ` on has, from
`(t, x)` with `t ≤ τ`, the piecewise affine trajectory equal to `x + (s - t) c` before `τ` and to
`x + (τ - t) c + (s - τ) d` from `τ` on. -/
theorem isAdmissiblePair_linearProblem_zero_piecewise {c d : EuclideanSpace ℝ (Fin n)}
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) {τ : ℝ} (htτ : t ≤ τ) (x : EuclideanSpace ℝ (Fin n)) :
    (linearProblem 0 g T).IsAdmissiblePair t x ((Iio τ).piecewise (fun _ ↦ c) fun _ ↦ d)
      ((Iio τ).piecewise (fun s ↦ x + (s - t) • c) fun s ↦ x + (τ - t) • c + (s - τ) • d) :=
  (isAdmissiblePair_linearProblem_zero_const hc t x).piecewise
    (isAdmissiblePair_linearProblem_zero_const hd τ _) htτ

/-- For `y' = u`, the bang-bang control equal to `c` before `1` and to `-c` from `1` on has the
trajectory `y s = min(s, 2 - s) c` from `(0, 0)`. -/
theorem isAdmissiblePair_linearProblem_zero_bangBang {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ ≤ 1) :
    (linearProblem 0 g T).IsAdmissiblePair 0 0 ((Iio 1).piecewise (fun _ ↦ c) fun _ ↦ -c)
      (fun s ↦ min s (2 - s) • c) := by
  have h := isAdmissiblePair_linearProblem_zero_piecewise (g := g) (T := T) (d := -c) hc
    (by simpa using hc) zero_le_one 0
  convert h using 1
  funext s
  rcases lt_or_ge s 1 with hs | hs
  · rw [piecewise_eq_of_mem _ _ _ hs, min_eq_left (by linarith)]
    simp
  · rw [piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 hs), min_eq_right (by linarith)]
    module

/-- For `y' = u`, every trajectory from `(0, 0)` of the bang-bang control equal to `c` before `1`
and to `-c` from `1` on is `y s = min(s, 2 - s) c` on `[0, T]`. -/
theorem eqOn_min_smul_of_isAdmissiblePair {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ ≤ 1)
    {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy : (linearProblem 0 g T).IsAdmissiblePair 0 0
      ((Iio 1).piecewise (fun _ ↦ c) fun _ ↦ -c) y) :
    EqOn y (fun s ↦ min s (2 - s) • c) (Icc 0 T) := by
  simpa only [linearProblem_T] using ControlProblem.eqOn_of_isAdmissiblePair (K := 0)
    (fun u _ ↦ by simp) hy (isAdmissiblePair_linearProblem_zero_bangBang hc)

/-- The trajectory `y s = min(s, 2 - s) c` of a bang-bang control is not differentiable at the
switching time `1` when `c ≠ 0`. -/
theorem not_differentiableAt_min_smul {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0) :
    ¬ DifferentiableAt ℝ (fun s : ℝ ↦ min s (2 - s) • c) 1 := by
  intro h
  -- The derivatives from the left and from the right are `c` and `-c`.
  have hl : HasDerivWithinAt (fun s : ℝ ↦ min s (2 - s) • c) ((1 : ℝ) • c) (Iic 1) 1 :=
    ((hasDerivAt_id' (1 : ℝ)).smul_const c).hasDerivWithinAt.congr
      (fun s hs ↦ by rw [min_eq_left (by linarith [mem_Iic.1 hs])]) (by norm_num)
  have hr : HasDerivWithinAt (fun s : ℝ ↦ min s (2 - s) • c) ((-1 : ℝ) • c) (Ici 1) 1 :=
    (((hasDerivAt_id' (1 : ℝ)).const_sub 2).smul_const c).hasDerivWithinAt.congr
      (fun s hs ↦ by rw [min_eq_right (by linarith [mem_Ici.1 hs])]) (by norm_num)
  have h₁ := (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hl
  have h₂ := (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hr
  have h₃ : (2 : ℝ) • c = 0 := by linear_combination (norm := module) h₁.symm.trans h₂
  exact hc ((smul_eq_zero.1 h₃).resolve_left two_ne_zero)

/-- For `y' = u` and the bang-bang control equal to `c` before `1` and to `-c` from `1` on, the
field `s ↦ f(z, α s)` is not continuous at `1` when `c ≠ 0`, whatever the state `z`. -/
theorem not_continuousAt_bangBang {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0)
    (z : EuclideanSpace ℝ (Fin n)) :
    ¬ ContinuousAt (fun s : ℝ ↦
      (linearProblem 0 g T).f z ((Iio 1).piecewise (fun _ ↦ c) (fun _ ↦ -c) s)) 1 := by
  intro h
  simp only [linearProblem_f, zero_smul, zero_add] at h
  -- From the left the control tends to `c`, but its value at `1` is `-c`.
  have hl : Tendsto ((Iio (1 : ℝ)).piecewise (fun _ ↦ c) fun _ ↦ -c) (𝓝[<] 1) (𝓝 c) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [piecewise_eq_of_mem _ _ _ hs]
  refine not_continuousAt_of_tendsto hl nhdsWithin_le_nhds (disjoint_nhds_nhds.2 ?_) h
  rw [piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 le_rfl)]
  have : HasUniqueDiv (EuclideanSpace ℝ (Fin n)) := .of_isTorsionFree ℝ _
  exact fun h ↦ hc (self_eq_neg.1 h.symm)

/-- For `y' = u` and the bang-bang control equal to `c ≠ 0` before `1` and to `-c` from `1` on,
Mathlib's `IsPicardLindelof` fails for the field `(s, z) ↦ f(z, α s)` on every time interval
containing `1` in its interior, because the field is not continuous in time. -/
theorem not_isPicardLindelof_bangBang {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0)
    {tmin tmax : ℝ} (h1 : 1 ∈ Ioo tmin tmax) (t₀ : Icc tmin tmax) (x₀ : EuclideanSpace ℝ (Fin n))
    (b r L K : ℝ≥0) :
    ¬ IsPicardLindelof (fun s z ↦
      (linearProblem 0 g T).f z ((Iio 1).piecewise (fun _ ↦ c) (fun _ ↦ -c) s)) t₀ x₀ b r L K :=
  fun h ↦ not_continuousAt_bangBang hc x₀ <|
    (h.continuousOn x₀ (Metric.mem_closedBall_self b.coe_nonneg)).continuousAt
      (Icc_mem_nhds h1.1 h1.2)

/-! ### Sharpness of the Grönwall estimate -/

/-- Two trajectories of `y' = a y + u` with a common control from `(t, x)` and `(t, x')` satisfy
`y s - y' s = e^(a (s - t)) (x - x')` on `[t, T]`. -/
theorem sub_eq_exp_smul {α : ℝ → EuclideanSpace ℝ (Fin n)}
    {y y' : ℝ → EuclideanSpace ℝ (Fin n)} (h : (linearProblem a g T).IsAdmissiblePair t x α y)
    (h' : (linearProblem a g T).IsAdmissiblePair t x' α y') {s : ℝ} (hs : s ∈ Icc t T) :
    y s - y' s = exp (a * (s - t)) • (x - x') :=
  h.sub_eq_exp_smul_of_f_eq (h := id) (fun _ _ _ ↦ by simp) h' (by simpa using hs)

/-- Two trajectories of `y' = a y + u` with a common control satisfy
`‖y s - y' s‖ = e^(a (s - t)) ‖x - x'‖` on `[t, T]`. -/
theorem norm_sub_eq_exp_mul {α : ℝ → EuclideanSpace ℝ (Fin n)}
    {y y' : ℝ → EuclideanSpace ℝ (Fin n)} (h : (linearProblem a g T).IsAdmissiblePair t x α y)
    (h' : (linearProblem a g T).IsAdmissiblePair t x' α y') {s : ℝ} (hs : s ∈ Icc t T) :
    ‖y s - y' s‖ = exp (a * (s - t)) * ‖x - x'‖ := by
  rw [sub_eq_exp_smul h h' hs, norm_smul, norm_of_nonneg (exp_pos _).le]

/-- For `y' = y + u` the Grönwall estimate `‖y s - y' s‖ ≤ e^(K (s - t)) ‖x - x'‖` with the
Lipschitz constant `K = 1` is an equality. -/
example {α : ℝ → EuclideanSpace ℝ (Fin n)} {y y' : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : (linearProblem 1 g T).IsAdmissiblePair t x α y)
    (h' : (linearProblem 1 g T).IsAdmissiblePair t x' α y') {s : ℝ} (hs : s ∈ Icc t T) :
    ‖y s - y' s‖ = exp (((1 : ℝ≥0) : ℝ) * (s - t)) * ‖x - x'‖ := by
  simpa using norm_sub_eq_exp_mul h h' hs

/-- For `y' = -y + u`, with Lipschitz constant `K = 1`, the Grönwall estimate is strict after
the initial time for distinct initial states: `y s - y' s = e^(-(s - t)) (x - x')`. -/
example {α : ℝ → EuclideanSpace ℝ (Fin n)} {y y' : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : (linearProblem (-1) g T).IsAdmissiblePair t x α y)
    (h' : (linearProblem (-1) g T).IsAdmissiblePair t x' α y') {s : ℝ} (hs : s ∈ Icc t T)
    (hts : t < s) (hx : x ≠ x') :
    y s - y' s = exp (-(s - t)) • (x - x') ∧
      ‖y s - y' s‖ < exp (((1 : ℝ≥0) : ℝ) * (s - t)) * ‖x - x'‖ := by
  refine ⟨by simpa using sub_eq_exp_smul h h' hs, ?_⟩
  rw [norm_sub_eq_exp_mul h h' hs]
  gcongr
  · exact norm_pos_iff.2 (sub_ne_zero.2 hx)
  · simp

/-- The control problem `y' = y` in `ℝⁿ`, whose dynamics ignore the control, with control values
in the closed unit ball, no running cost, terminal cost `g` and terminal time `T`. -/
def growthProblem (g : EuclideanSpace ℝ (Fin n) → ℝ) (T : ℝ) : ControlProblem n n where
  U := Metric.closedBall 0 1
  f x _ := x
  L _ _ := 0
  g := g
  T := T

@[simp] theorem growthProblem_U : (growthProblem g T).U = Metric.closedBall 0 1 := (rfl)

@[simp] theorem growthProblem_f (x u : EuclideanSpace ℝ (Fin n)) :
    (growthProblem g T).f x u = x := (rfl)

@[simp] theorem growthProblem_L (x u : EuclideanSpace ℝ (Fin n)) :
    (growthProblem g T).L x u = 0 := (rfl)

@[simp] theorem growthProblem_g : (growthProblem g T).g = g := (rfl)

@[simp] theorem growthProblem_T : (growthProblem g T).T = T := (rfl)

/-- For `y' = y`, every measurable control with values in the closed unit ball has the trajectory
`y s = e^(s - t) x` from `(t, x)`. -/
theorem isAdmissiblePair_growthProblem {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : Measurable α)
    (hαU : ∀ s, ‖α s‖ ≤ 1) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (growthProblem g T).IsAdmissiblePair t x α (fun s ↦ exp (s - t) • x) :=
  ⟨hα, by simpa using hαU, by fun_prop,
    Continuous.integrableOn_Icc (by simp only [growthProblem_f]; fun_prop), by simp,
    fun s _ ↦ by simp [sub_smul]⟩

/-- For `y' = y`, where `f(·, u)` is `1`-Lipschitz, two trajectories of the same control are at
distance exactly `e^(s - t) ‖x - x'‖`: the Grönwall estimate
`ControlProblem.IsAdmissiblePair.norm_sub_le_exp_mul` is an equality. -/
theorem growthProblem_norm_sub_eq {α : ℝ → EuclideanSpace ℝ (Fin n)}
    {y y' : ℝ → EuclideanSpace ℝ (Fin n)} (h : (growthProblem g T).IsAdmissiblePair t x α y)
    (h' : (growthProblem g T).IsAdmissiblePair t x' α y') {s : ℝ} (hs : s ∈ Icc t T) :
    ‖y s - y' s‖ = exp (s - t) * ‖x - x'‖ := by
  rw [h.sub_eq_exp_smul_of_f_eq (a := 1) (h := 0) (fun _ _ _ ↦ by simp) h' (by simpa using hs),
    norm_smul, norm_of_nonneg (exp_pos _).le, one_mul]

/-! ### Uniqueness needs the Lipschitz condition -/

/-- The control problem `y' = 2 √‖y‖ v` in `ℝⁿ`, whose dynamics ignore the control, with
unconstrained control values, no costs and terminal time `T`. -/
def sqrtProblem (v : EuclideanSpace ℝ (Fin n)) (T : ℝ) : ControlProblem n n where
  U := univ
  f x _ := (2 * √‖x‖) • v
  L _ _ := 0
  g _ := 0
  T := T

@[simp] theorem sqrtProblem_U (v : EuclideanSpace ℝ (Fin n)) : (sqrtProblem v T).U = univ := (rfl)

@[simp] theorem sqrtProblem_f (v x u : EuclideanSpace ℝ (Fin n)) :
    (sqrtProblem v T).f x u = (2 * √‖x‖) • v := (rfl)

@[simp] theorem sqrtProblem_L (v x u : EuclideanSpace ℝ (Fin n)) :
    (sqrtProblem v T).L x u = 0 := (rfl)

@[simp] theorem sqrtProblem_g (v x : EuclideanSpace ℝ (Fin n)) : (sqrtProblem v T).g x = 0 :=
  (rfl)

@[simp] theorem sqrtProblem_T (v : EuclideanSpace ℝ (Fin n)) : (sqrtProblem v T).T = T := (rfl)

/-- The dynamics `f(x, u) = 2 √‖x‖ v` are continuous. -/
theorem continuous_sqrtProblem_f (v : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    Continuous (Function.uncurry (sqrtProblem v T).f) := by
  simp only [Function.uncurry_def, sqrtProblem_f]
  fun_prop

/-- For `v ≠ 0`, the dynamics `x ↦ 2 √‖x‖ v` are not Lipschitz, with any constant. -/
theorem not_lipschitzWith_sqrtProblem_f {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (T : ℝ)
    (K : ℝ≥0) (u : EuclideanSpace ℝ (Fin n)) :
    ¬ LipschitzWith K (fun x ↦ (sqrtProblem v T).f x u) := by
  intro h
  -- Restricted to the line through the unit vector `‖v‖⁻¹ • v`, the dynamics are the scalar field
  -- `a ↦ 2 √|a|` times `v`, which would then be Lipschitz with constant `K / ‖v‖`.
  have hr : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine TauCeti.Examples.NonlinearCaratheodory.not_lipschitzWith_sqrt (K / ‖v‖₊)
    (LipschitzWith.of_dist_le_mul fun a b ↦ ?_)
  have hn (c : ℝ) : ‖c • ‖v‖⁻¹ • v‖ = |c| := by
    rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne', mul_one, norm_eq_abs]
  have := h.dist_le_mul (a • ‖v‖⁻¹ • v) (b • ‖v‖⁻¹ • v)
  rw [dist_eq_norm, dist_eq_norm, ← sub_smul, hn, sqrtProblem_f, sqrtProblem_f, ← sub_smul,
    norm_smul, hn, hn] at this
  rw [NNReal.coe_div, coe_nnNorm, dist_eq_norm, dist_eq_norm, div_mul_eq_mul_div,
    le_div_iff₀ hr]
  simpa using this

/-- The zero curve is a trajectory of `y' = 2 √‖y‖ v` from `(t, 0)`, for every control. -/
theorem isAdmissiblePair_sqrtProblem_zero (v : EuclideanSpace ℝ (Fin n))
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : Measurable α) (t : ℝ) :
    (sqrtProblem v T).IsAdmissiblePair t 0 α (fun _ ↦ 0) :=
  ControlProblem.isAdmissiblePair_of_hasDeriv_right hα (by simp) continuousOn_const rfl
    (fun s _ ↦ by
      simpa using hasDerivWithinAt_const s (Ioi s) (0 : EuclideanSpace ℝ (Fin n)))
    (by simp) (by simp)

/-- For `‖v‖ = 1`, the curve `y s = (s - t)² v` is a trajectory of `y' = 2 √‖y‖ v` from `(t, 0)`,
for every control. -/
theorem isAdmissiblePair_sqrtProblem_sq {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : Measurable α) (t : ℝ) :
    (sqrtProblem v T).IsAdmissiblePair t 0 α (fun s ↦ (s - t) ^ 2 • v) := by
  have hf (s : ℝ) (hs : t ≤ s) :
      (sqrtProblem v T).f ((s - t) ^ 2 • v) (α s) = (2 * (s - t)) • v := by
    simp [norm_smul, hv, sqrt_sq (sub_nonneg.2 hs)]
  refine ControlProblem.isAdmissiblePair_of_hasDeriv_right hα (by simp) (by fun_prop) (by simp)
    (fun s hs ↦ ?_) ?_ (by simp)
  · rw [hf s hs.1.le]
    simpa [mul_comm] using
      ((((hasDerivAt_id s).sub_const t).pow 2).smul_const v).hasDerivWithinAt
  · refine (Continuous.integrableOn_Icc (f := fun s ↦ (2 * (s - t)) • v)
      (by fun_prop)).congr_fun (fun s hs ↦ (hf s hs.1).symm) measurableSet_Icc

/-- Without the Lipschitz condition, trajectories are not unique: for `‖v‖ = 1`, the equation
`y' = 2 √‖y‖ v` has two trajectories from `(t, 0)` with the same control that differ at every time
`s ≠ t`. -/
theorem exists_isAdmissiblePair_ne {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : Measurable α) (t : ℝ) :
    ∃ y y', (sqrtProblem v T).IsAdmissiblePair t 0 α y ∧
      (sqrtProblem v T).IsAdmissiblePair t 0 α y' ∧ ∀ s ≠ t, y s ≠ y' s := by
  refine ⟨_, _, isAdmissiblePair_sqrtProblem_zero v hα t, isAdmissiblePair_sqrtProblem_sq hv hα t,
    fun s hs ↦ ?_⟩
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  simp [eq_comm (a := (0 : EuclideanSpace ℝ (Fin n))), smul_eq_zero, hv0, sub_eq_zero, hs]

/-! ### Admissibility needs the integrable running cost -/

/-- The control problem `y' = u` in `ℝⁿ`, with unconstrained control values, running cost
`‖u‖² / 2`, no terminal cost and terminal time `T`. -/
def quadraticProblem (T : ℝ) : ControlProblem n n where
  U := univ
  f _ u := u
  L _ u := ‖u‖ ^ 2 / 2
  g _ := 0
  T := T

@[simp] theorem quadraticProblem_U : (quadraticProblem (n := n) T).U = univ := (rfl)

@[simp] theorem quadraticProblem_f (x u : EuclideanSpace ℝ (Fin n)) :
    (quadraticProblem T).f x u = u := (rfl)

@[simp] theorem quadraticProblem_L (x u : EuclideanSpace ℝ (Fin n)) :
    (quadraticProblem T).L x u = ‖u‖ ^ 2 / 2 := (rfl)

@[simp] theorem quadraticProblem_g (x : EuclideanSpace ℝ (Fin n)) :
    (quadraticProblem T).g x = 0 := (rfl)

@[simp] theorem quadraticProblem_T : (quadraticProblem (n := n) T).T = T := (rfl)

/-- The control `α(s) = s^(-1/2) v`, which is `0` for `s ≤ 0`. -/
def invSqrtControl (v : EuclideanSpace ℝ (Fin n)) (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (√s)⁻¹ • v

/-- The curve `y s = 2 √s v`, which solves the integral equation of `y' = u` for the control
`invSqrtControl v` from `(0, 0)`. -/
def sqrtTrajectory (v : EuclideanSpace ℝ (Fin n)) (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (2 * √s) • v

@[simp]
theorem invSqrtControl_apply (v : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    invSqrtControl v s = (√s)⁻¹ • v :=
  (rfl)

@[simp]
theorem sqrtTrajectory_apply (v : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    sqrtTrajectory v s = (2 * √s) • v :=
  (rfl)

/-- The trajectory `s ↦ 2 √s v` is continuous. -/
theorem continuous_sqrtTrajectory (v : EuclideanSpace ℝ (Fin n)) :
    Continuous (sqrtTrajectory v) := by
  rw [funext (sqrtTrajectory_apply v)]
  fun_prop

/-- The control `s ↦ s^(-1/2) v` is measurable. -/
theorem measurable_invSqrtControl (v : EuclideanSpace ℝ (Fin n)) :
    Measurable (invSqrtControl v) := by
  rw [funext (invSqrtControl_apply v)]
  fun_prop

/-- The control `s ↦ s^(-1/2) v` is integrable on `[0, T]`. -/
theorem integrableOn_invSqrtControl (v : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    IntegrableOn (invSqrtControl v) (Icc 0 T) := by
  rcases le_or_gt 0 T with hT | hT
  · have hi : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 / 2) : ℝ)) volume 0 T :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT] at hi
    replace hi : IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2) : ℝ) • v) (Icc 0 T) := hi.smul_const v
    refine hi.congr_fun (fun s hs ↦ ?_) measurableSet_Icc
    simp [rpow_neg hs.1, sqrt_eq_rpow]
  · simp [Icc_eq_empty_of_lt hT]

/-- The curve `y s = x + 2 √s v` solves `y s = x + ∫ r in 0..s, α r` for `α(r) = r^(-1/2) v`, at
every `s ≥ 0`. -/
theorem sqrtTrajectory_eq_integral (v x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 ≤ s) :
    x + sqrtTrajectory v s =
      x + ∫ r in 0..s, (quadraticProblem T).f (x + sqrtTrajectory v r) (invSqrtControl v r) := by
  simp only [quadraticProblem_f]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := sqrtTrajectory v) hs
    (continuous_sqrtTrajectory v).continuousOn (fun r hr ↦ ?_)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs).2 (integrableOn_invSqrtControl v s))]
  · simp
  · rw [funext (sqrtTrajectory_apply v), invSqrtControl_apply]
    refine (((hasDerivAt_sqrt hr.1.ne').const_mul 2).smul_const v).congr_deriv ?_
    congr 1
    field_simp

/-- The running cost `‖α s‖² / 2 = ‖v‖² / (2 s)` along the control `α(s) = s^(-1/2) v` is not
integrable on `[0, T]` when `v ≠ 0` and `0 < T`, whatever the curve `y`. -/
theorem not_integrableOn_quadraticProblem_L_invSqrtControl {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ≠ 0) (hT : 0 < T) (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    ¬ IntegrableOn (fun s ↦ (quadraticProblem T).L (y s) (invSqrtControl v s))
      (Icc 0 T) := by
  intro h
  have hc : ‖v‖ ^ 2 / 2 ≠ 0 := by positivity
  have hL : EqOn (fun s ↦ (quadraticProblem T).L (y s) (invSqrtControl v s))
      (fun s ↦ ‖v‖ ^ 2 / 2 * s⁻¹) (Icc 0 T) := fun s hs ↦ by
    simp only [quadraticProblem_L, invSqrtControl_apply, norm_smul, mul_pow, norm_inv,
      norm_of_nonneg (sqrt_nonneg s), inv_pow, sq_sqrt hs.1]
    ring
  -- So `s ↦ s⁻¹` would be integrable on `[0, T]`, which it is not.
  have hinv : IntegrableOn (fun s : ℝ ↦ (‖v‖ ^ 2 / 2)⁻¹ * (‖v‖ ^ 2 / 2 * s⁻¹)) (Icc 0 T) :=
    (h.congr_fun hL measurableSet_Icc).const_mul _
  simp only [inv_mul_cancel_left₀ hc] at hinv
  have := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 hinv
  simp [hT.ne] at this

/-- The control `α(s) = s^(-1/2) v` has no admissible pair from any `(0, x)` when `v ≠ 0` and
`0 < T`, although its velocity is integrable and `y s = x + 2 √s v` solves the integral
equation. -/
theorem not_isAdmissiblePair_invSqrtControl {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (hT : 0 < T) (x : EuclideanSpace ℝ (Fin n)) (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    ¬ (quadraticProblem T).IsAdmissiblePair 0 x (invSqrtControl v) y :=
  fun h ↦ not_integrableOn_quadraticProblem_L_invSqrtControl hv hT y <| by
    simpa only [quadraticProblem_T] using h.integrableOn_L

/-- Mathlib's integral of a non-integrable function is `0`, so the cost of the pair formed by the
control `α(s) = s^(-1/2) v` and any curve `y` is the junk value `0` when `v ≠ 0` and `0 < T`. -/
theorem cost_invSqrtControl {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (hT : 0 < T)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    (quadraticProblem T).cost 0 (invSqrtControl v) y = 0 := by
  rw [ControlProblem.cost_def, quadraticProblem_T, intervalIntegral.integral_undef fun h ↦
    not_integrableOn_quadraticProblem_L_invSqrtControl hv hT y
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).1 h)]
  simp

/-! ### The numerical checks -/

/-- For `y' = u` with no running cost, terminal cost `min(‖x‖, 1)` and `T = 2`, the constant
control `c` with `‖c‖ = 1`, whose trajectory from `(0, 0)` is `y s = s c`, costs `1`, while the
constant control `0` costs `0`. -/
example {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ = 1) :
    (linearProblem 0 (fun x ↦ min ‖x‖ 1) 2).cost 0 (fun _ ↦ c) (fun s ↦ 0 + (s - 0) • c) = 1 ∧
      (linearProblem 0 (fun x ↦ min ‖x‖ 1) 2).cost 0 (fun _ ↦ 0)
        (fun s ↦ 0 + (s - 0) • (0 : EuclideanSpace ℝ (Fin n))) = 0 := by
  rw [cost_linearProblem_zero_const, cost_linearProblem_zero_const]
  norm_num [norm_smul, hc]

/-- For `y' = -y + u`, the constant control `c` has the trajectory `y s = c + e^(-(s - t)) (x - c)`
from `(t, x)`. -/
example {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ ≤ 1) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (linearProblem (-1) g T).IsAdmissiblePair t x (fun _ ↦ c)
      (fun s ↦ c + exp (-(s - t)) • (x - c)) := by
  convert isAdmissiblePair_linearProblem_const (g := g) (T := T) (a := -1) (by norm_num) hc t x
    using 1
  funext s
  simp only [neg_one_mul, inv_neg, inv_one, neg_smul, one_smul]
  module

/-- For `y' = u` in one dimension with `T = 2`, the bang-bang control equal to `1` before `1` and
to `-1` from `1` on has the trajectory `min(s, 2 - s)` from `(0, 0)`: it reaches `1` at the
switching time and is back at `0` at time `2`. -/
example {g : EuclideanSpace ℝ (Fin 1) → ℝ} {c : EuclideanSpace ℝ (Fin 1)}
    (hc : c = EuclideanSpace.single 0 1) :
    (linearProblem 0 g 2).IsAdmissiblePair 0 0 ((Iio 1).piecewise (fun _ ↦ c) fun _ ↦ -c)
        (fun s ↦ min s (2 - s) • c) ∧
      min (1 : ℝ) (2 - 1) • c = c ∧ min (2 : ℝ) (2 - 2) • c = 0 :=
  ⟨isAdmissiblePair_linearProblem_zero_bangBang (by simp [hc]), by norm_num, by norm_num⟩

end TauCeti.ControlledTrajectoryExample
