/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OptimalControl.Trajectory
public import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Examples of controlled trajectories

Worked cases of `TauCeti.Analysis.OptimalControl.Basic` and
`TauCeti.Analysis.OptimalControl.Trajectory` on the line `ℝ¹ = EuclideanSpace ℝ (Fin 1)`, with
control values in `[-1, 1]` unless said otherwise. We write `e` for the unit vector
`EuclideanSpace.single 0 1`.

* For dynamics `f(x, u) = a x + h(u)`, affine in the state, two trajectories of the same control
  differ by `e^(a (s - t)) (x - x')` (`sub_eq_exp_smul_of_f_eq`). For `y' = -y + u` this is
  `e^(-(s - t)) (x - x')`, well below the Grönwall bound `e^(s - t) ‖x - x'‖`
  (`relaxationProblem_norm_sub_eq`); for `y' = y` the Grönwall bound is attained
  (`growthProblem_norm_sub_eq`).
* The trajectories of `y' = u` and of `y' = -y + u` under a constant control
  (`velocityProblem_isAdmissiblePair_const`, `relaxationProblem_isAdmissiblePair_const`) and under
  a bang-bang control, which switches once between two control values
  (`velocityProblem_isAdmissiblePair_bangBang`, `relaxationProblem_isAdmissiblePair_bangBang`).
* For `y' = u`, the control equal to `1` before time `1` and to `-1` afterwards has, from
  `(0, 0)`, the trajectory `s ↦ min(s, 2 - s) e` (`velocityProblem_eqOn_tent`), which is not
  differentiable at `1` (`not_differentiableAt_tent`). Its velocity field `s ↦ f(y, α s)` is not
  continuous in time, so Mathlib's `IsPicardLindelof` does not hold for it on any time interval
  around `1` (`not_isPicardLindelof_bangBang`); the trajectory is a solution in Carathéodory's
  sense only.
* Without a Lipschitz condition trajectories are not unique: for `f(x, u) = 2 √‖x‖ e`, which is
  continuous, both `0` and `s ↦ (s - t)² e` are trajectories from `(t, 0)`
  (`sqrtProblem_isAdmissiblePair_zero`, `sqrtProblem_isAdmissiblePair_sq`), so `f(·, u)` is not
  Lipschitz (`sqrtProblem_not_lipschitzWith`).
* Integrability of the running cost is part of admissibility. For `y' = u` with `u ∈ ℝ` and
  `L(x, u) = ‖u‖² / 2`, the control `α(s) = s^(-1/2) e` has integrable velocity, and the curve
  `y(s) = x + 2 √s e` solves the integral equation on `[0, 1]`
  (`quadraticProblem_eq_integral`), but the running cost `1 / (2 s)` is not integrable on
  `[0, 1]` (`quadraticProblem_not_integrableOn_L`), so the pair is not admissible
  (`quadraticProblem_not_isAdmissiblePair`). Mathlib's integral of the running cost is the junk
  value `0`, so without that clause the pair would have the finite cost `0`
  (`quadraticProblem_cost_eq_zero`).

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §3.3.1.
-/

public section

noncomputable section

open MeasureTheory Set Filter Real
open scoped Topology NNReal

namespace TauCeti.ControlledTrajectoryExample

open ControlProblem

/-! ### Dynamics affine in the state -/

/-- The integral of `ρ ↦ a e^(a (ρ - t)) v` from `t` to `s` is `(e^(a (s - t)) - 1) v`. -/
private theorem integral_smul_exp_mul_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a t s : ℝ) (v : E) :
    ∫ ρ in t..s, a • exp (a * (ρ - t)) • v = (exp (a * (s - t)) - 1) • v := by
  have hderiv (ρ : ℝ) : HasDerivAt (fun ρ ↦ exp (a * (ρ - t)) • v)
      (a • exp (a * (ρ - t)) • v) ρ := by
    have := ((((hasDerivAt_id ρ).sub_const t).const_mul a).exp).smul_const v
    simp only [id_eq, mul_one] at this
    convert this using 1
    rw [smul_smul, mul_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ ↦ hderiv ρ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [sub_smul]

section Affine

variable {n m : ℕ} {t : ℝ} {x x' : EuclideanSpace ℝ (Fin n)}
  {α : ℝ → EuclideanSpace ℝ (Fin m)} {y y' : ℝ → EuclideanSpace ℝ (Fin n)}

/-- The linear problem `z' = a z` with unconstrained controls, terminal time `T` and no costs. -/
private def scalingProblem (n m : ℕ) (a T : ℝ) : ControlProblem n m where
  U := univ
  f z _ := a • z
  L _ _ := 0
  g _ := 0
  T := T

private theorem scalingProblem_f (a T : ℝ) (z : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : (scalingProblem n m a T).f z u = a • z := (rfl)

private theorem scalingProblem_lipschitzWith (a T : ℝ) :
    ∀ u ∈ (scalingProblem n m a T).U,
      LipschitzWith ‖a‖₊ fun z ↦ (scalingProblem n m a T).f z u := by
  intro u _
  simp only [scalingProblem_f]
  exact lipschitzWith_smul a

/-- A curve continuous on `[t, T]` solving `z s = z₀ + ∫ r in t..s, a z r` there is a trajectory of
`z' = a z`. -/
private theorem scalingProblem_isAdmissiblePair {a T : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {z : ℝ → EuclideanSpace ℝ (Fin n)} (hz : ContinuousOn z (Icc t T))
    (heq : ∀ s ∈ Icc t T, z s = z₀ + ∫ r in t..s, a • z r) :
    (scalingProblem n m a T).IsAdmissiblePair t z₀ (fun _ ↦ 0) z :=
  ⟨measurable_const, fun _ ↦ mem_univ _, hz, (hz.const_smul a).integrableOn_compact isCompact_Icc,
    integrableOn_zero, heq⟩

/-- For dynamics `f(x, u) = a x + h(u)` on `ℝⁿ × U`, affine in the state, two trajectories of the
same control from `(t, x)` and `(t, x')` differ by `e^(a (s - t)) (x - x')` on `[t, T]`. -/
theorem sub_eq_exp_smul_of_f_eq {P : ControlProblem n m} {a : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x, ∀ u ∈ P.U, P.f x u = a • x + h u)
    (hy : P.IsAdmissiblePair t x α y) (hy' : P.IsAdmissiblePair t x' α y') {s : ℝ}
    (hs : s ∈ Icc t P.T) : y s - y' s = exp (a * (s - t)) • (x - x') := by
  -- Both sides are trajectories from `(t, x - x')` of the linear problem `z' = a z`.
  have hd : (scalingProblem n m a P.T).IsAdmissiblePair t (x - x') (fun _ ↦ 0)
      (fun r ↦ y r - y' r) := by
    refine scalingProblem_isAdmissiblePair (hy.continuousOn.sub hy'.continuousOn) fun r hr ↦ ?_
    have ht : t ∈ Icc t P.T := ⟨le_rfl, hr.1.trans hr.2⟩
    rw [hy.eq_integral r hr, hy'.eq_integral r hr, add_sub_add_comm,
      ← intervalIntegral.integral_sub (hy.intervalIntegrable_f ht hr)
        (hy'.intervalIntegrable_f ht hr)]
    refine congrArg _ (intervalIntegral.integral_congr fun ρ _ ↦ ?_)
    simp only [hf _ _ (hy.mem ρ), smul_sub, add_sub_add_right_eq_sub]
  have hD : (scalingProblem n m a P.T).IsAdmissiblePair t (x - x') (fun _ ↦ 0)
      (fun r ↦ exp (a * (r - t)) • (x - x')) := by
    refine scalingProblem_isAdmissiblePair (by fun_prop) fun r _ ↦ ?_
    rw [integral_smul_exp_mul_smul, sub_smul, one_smul, add_sub_cancel]
  exact eqOn_of_isAdmissiblePair (scalingProblem_lipschitzWith a P.T) hd hD hs

end Affine

/-! ### Bang-bang controls -/

/-- The bang-bang control equal to `c` before the switching time `τ` and to `d` from `τ` on. -/
def bangBang {E : Type*} (τ : ℝ) (c d : E) : ℝ → E :=
  (Iio τ).piecewise (fun _ ↦ c) (fun _ ↦ d)

/-- Before the switching time, the bang-bang control takes its first value. -/
theorem bangBang_of_lt {E : Type*} {τ s : ℝ} (c d : E) (hs : s < τ) : bangBang τ c d s = c :=
  piecewise_eq_of_mem _ _ _ hs

/-- From the switching time on, the bang-bang control takes its second value. -/
theorem bangBang_of_le {E : Type*} {τ s : ℝ} (c d : E) (hs : τ ≤ s) : bangBang τ c d s = d :=
  piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 hs)

/-! ### The problem `y' = u` -/

/-- The control problem `y' = u` on the line with `‖u‖ ≤ 1`, no running cost, terminal cost `g`
and terminal time `T`. -/
@[expose, simps]
def velocityProblem (g : EuclideanSpace ℝ (Fin 1) → ℝ) (T : ℝ) : ControlProblem 1 1 where
  U := Metric.closedBall 0 1
  f _ u := u
  L _ _ := 0
  g := g
  T := T

variable {g : EuclideanSpace ℝ (Fin 1) → ℝ} {t T τ : ℝ} {c d x x' : EuclideanSpace ℝ (Fin 1)}
  {α : ℝ → EuclideanSpace ℝ (Fin 1)} {y y' : ℝ → EuclideanSpace ℝ (Fin 1)}

/-- For `y' = u`, the constant control `c` has the trajectory `s ↦ x + (s - t) c`. -/
theorem velocityProblem_isAdmissiblePair_const (x : EuclideanSpace ℝ (Fin 1))
    (hc : c ∈ Metric.closedBall 0 1) :
    (velocityProblem g T).IsAdmissiblePair t x (fun _ ↦ c) (fun s ↦ x + (s - t) • c) :=
  ⟨measurable_const, fun _ ↦ hc, by fun_prop, integrableOn_const measure_Icc_lt_top.ne,
    integrableOn_const measure_Icc_lt_top.ne, fun s _ ↦ by simp⟩

/-- For `y' = u` with no running cost, the constant control `c` costs `g(x + (T - t) c)` from
`(t, x)`. -/
theorem velocityProblem_cost_const (x : EuclideanSpace ℝ (Fin 1)) :
    (velocityProblem g T).cost t (fun _ ↦ c) (fun s ↦ x + (s - t) • c) =
      g (x + (T - t) • c) := by
  simp [cost_def]

/-- For `y' = u` with `g(x) = min(‖x‖, 1)` and `T = 2`, the constant control `1`, whose trajectory
from `(0, 0)` is `s ↦ s e`, costs `g(2 e) = 1`. -/
theorem velocityProblem_cost_const_one :
    (velocityProblem (fun x ↦ min ‖x‖ 1) 2).cost 0 (fun _ ↦ EuclideanSpace.single 0 1)
      (fun s ↦ s • EuclideanSpace.single 0 1) = 1 := by
  norm_num [cost_def, norm_smul]

/-- For `y' = u` with `g(x) = min(‖x‖, 1)` and `T = 2`, the constant control `0`, whose trajectory
from `(0, 0)` is `0`, costs `0`. -/
theorem velocityProblem_cost_const_zero :
    (velocityProblem (fun x ↦ min ‖x‖ 1) 2).cost 0 (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  simp [cost_def]

/-- For `y' = u`, the bang-bang control switching from `c` to `d` at `τ ≥ t` has the piecewise
affine trajectory equal to `x + (s - t) c` before `τ` and to `x + (τ - t) c + (s - τ) d` from `τ`
on. -/
theorem velocityProblem_isAdmissiblePair_bangBang (x : EuclideanSpace ℝ (Fin 1))
    (hc : c ∈ Metric.closedBall 0 1) (hd : d ∈ Metric.closedBall 0 1) (htτ : t ≤ τ) :
    (velocityProblem g T).IsAdmissiblePair t x (bangBang τ c d)
      ((Iio τ).piecewise (fun s ↦ x + (s - t) • c) (fun s ↦ x + (τ - t) • c + (s - τ) • d)) :=
  (velocityProblem_isAdmissiblePair_const x hc).piecewise
    (velocityProblem_isAdmissiblePair_const _ hd) htτ

/-- The tent `s ↦ min(s, 2 - s) e` is the piecewise affine trajectory of the bang-bang control. -/
private theorem min_smul_eq_piecewise :
    (fun s : ℝ ↦ min s (2 - s) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      (Iio 1).piecewise (fun s ↦ 0 + (s - 0) • EuclideanSpace.single 0 1)
        (fun s ↦ 0 + ((1 : ℝ) - 0) • EuclideanSpace.single 0 1 +
          (s - 1) • -EuclideanSpace.single 0 1) := by
  funext s
  rcases lt_or_ge s 1 with hs | hs
  · rw [piecewise_eq_of_mem _ _ _ hs, min_eq_left (by linarith)]
    module
  · rw [piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 hs), min_eq_right (by linarith)]
    module

/-- For `y' = u`, the control equal to `1` before time `1` and to `-1` afterwards has, from
`(0, 0)`, the trajectory `s ↦ min(s, 2 - s) e`. -/
theorem velocityProblem_isAdmissiblePair_tent :
    (velocityProblem g T).IsAdmissiblePair 0 0
      (bangBang 1 (EuclideanSpace.single 0 1) (-EuclideanSpace.single 0 1))
      (fun s ↦ min s (2 - s) • EuclideanSpace.single 0 1) := by
  rw [min_smul_eq_piecewise]
  exact velocityProblem_isAdmissiblePair_bangBang (c := EuclideanSpace.single 0 1)
    (d := -EuclideanSpace.single 0 1) 0 (by simp) (by simp) zero_le_one

/-- For `y' = u`, every trajectory from `(0, 0)` of the control equal to `1` before time `1` and
to `-1` afterwards is `s ↦ min(s, 2 - s) e` on `[0, T]`. -/
theorem velocityProblem_eqOn_tent
    (hy : (velocityProblem g T).IsAdmissiblePair 0 0
      (bangBang 1 (EuclideanSpace.single 0 1) (-EuclideanSpace.single 0 1)) y) :
    EqOn y (fun s ↦ min s (2 - s) • EuclideanSpace.single 0 1) (Icc 0 T) :=
  eqOn_of_isAdmissiblePair (K := 0) (fun _ _ ↦ LipschitzWith.const _) hy
    velocityProblem_isAdmissiblePair_tent

/-- The trajectory `s ↦ min(s, 2 - s) e` is not differentiable at the switching time `1`. -/
theorem not_differentiableAt_tent :
    ¬ DifferentiableAt ℝ (fun s : ℝ ↦ min s (2 - s) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      1 := by
  intro hdiff
  -- Its coordinate is `min(s, 2 - s) = 1 - |s - 1|`, so `|·|` would be differentiable at `0`.
  have h₀ : DifferentiableAt ℝ (fun s : ℝ ↦ min s (2 - s)) (0 + 1) := by
    rw [zero_add]
    convert (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).differentiableAt.comp (1 : ℝ) hdiff using 1
    funext s
    simp
  have h₁ : DifferentiableAt ℝ (fun s : ℝ ↦ 1 - min (s + 1) (2 - (s + 1))) 0 :=
    (differentiableAt_const 1).sub (h₀.comp (0 : ℝ) (differentiableAt_id.add_const (1 : ℝ)))
  refine not_differentiableAt_abs_zero (h₁.congr_of_eventuallyEq (Eventually.of_forall
    fun s ↦ ?_))
  dsimp only
  rcases le_total s 0 with hs | hs
  · rw [abs_of_nonpos hs, min_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg hs, min_eq_right (by linarith)]
    ring

/-- The velocity field `s ↦ f(y, α s)` of the control equal to `1` before time `1` and to `-1`
afterwards is not continuous in time, so Mathlib's `IsPicardLindelof` fails for it on every time
interval containing `1` in its interior. -/
theorem not_isPicardLindelof_bangBang {tmin tmax : ℝ} (h1 : 1 ∈ Ioo tmin tmax)
    (t₀ : Icc tmin tmax) (x₀ : EuclideanSpace ℝ (Fin 1)) (a r L K : ℝ≥0) :
    ¬ IsPicardLindelof (fun s z ↦ (velocityProblem g T).f z
      (bangBang 1 (EuclideanSpace.single 0 1) (-EuclideanSpace.single 0 1) s)) t₀ x₀ a r L K := by
  intro hP
  have hcont : ContinuousAt
      (bangBang 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (-EuclideanSpace.single 0 1)) 1 :=
    (hP.continuousOn x₀ (Metric.mem_closedBall_self a.coe_nonneg) 1 (Ioo_subset_Icc_self h1))
      |>.continuousAt (Icc_mem_nhds h1.1 h1.2)
  have hlim : Tendsto
      (bangBang 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (-EuclideanSpace.single 0 1))
      (𝓝[<] 1) (𝓝 (EuclideanSpace.single 0 1)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
      (bangBang_of_lt _ _ hs).symm)
  have heq := tendsto_nhds_unique hlim (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  rw [bangBang_of_le _ _ le_rfl] at heq
  have := congrArg (· 0) heq
  norm_num at this

/-! ### The problem `y' = -y + u` -/

/-- The control problem `y' = -y + u` on the line with `‖u‖ ≤ 1`, no running cost, terminal cost
`g` and terminal time `T`. -/
@[expose, simps]
def relaxationProblem (g : EuclideanSpace ℝ (Fin 1) → ℝ) (T : ℝ) : ControlProblem 1 1 where
  U := Metric.closedBall 0 1
  f x u := -x + u
  L _ _ := 0
  g := g
  T := T

/-- For `y' = -y + u`, the constant control `c` has the trajectory
`s ↦ c + e^(-(s - t)) (x - c)`, which relaxes towards `c`. -/
theorem relaxationProblem_isAdmissiblePair_const (x : EuclideanSpace ℝ (Fin 1))
    (hc : c ∈ Metric.closedBall 0 1) :
    (relaxationProblem g T).IsAdmissiblePair t x (fun _ ↦ c)
      (fun s ↦ c + exp (-(s - t)) • (x - c)) := by
  refine ⟨measurable_const, fun _ ↦ hc, by fun_prop,
    (Continuous.continuousOn (by simp only [relaxationProblem_f]; fun_prop)).integrableOn_compact
      isCompact_Icc,
    integrableOn_const measure_Icc_lt_top.ne, fun s _ ↦ ?_⟩
  have h : ∫ r in t..s, (relaxationProblem g T).f (c + exp (-(r - t)) • (x - c)) c =
      (exp (-(s - t)) - 1) • (x - c) := by
    convert integral_smul_exp_mul_smul (-1) t s (x - c) using 1 <;> simp
  rw [h, sub_smul, one_smul]
  abel

/-- For `y' = -y + u`, the bang-bang control switching from `c` to `d` at `τ ≥ t` has the
trajectory relaxing towards `c` before `τ` and towards `d` from `τ` on. -/
theorem relaxationProblem_isAdmissiblePair_bangBang (x : EuclideanSpace ℝ (Fin 1))
    (hc : c ∈ Metric.closedBall 0 1) (hd : d ∈ Metric.closedBall 0 1) (htτ : t ≤ τ) :
    (relaxationProblem g T).IsAdmissiblePair t x (bangBang τ c d)
      ((Iio τ).piecewise (fun s ↦ c + exp (-(s - t)) • (x - c))
        (fun s ↦ d + exp (-(s - τ)) • (c + exp (-(τ - t)) • (x - c) - d))) :=
  (relaxationProblem_isAdmissiblePair_const x hc).piecewise
    (relaxationProblem_isAdmissiblePair_const _ hd) htτ

/-- For `y' = -y + u`, two trajectories of the same control from `(t, x)` and `(t, x')` differ by
`e^(-(s - t)) (x - x')` on `[t, T]`. -/
theorem relaxationProblem_sub_eq (hy : (relaxationProblem g T).IsAdmissiblePair t x α y)
    (hy' : (relaxationProblem g T).IsAdmissiblePair t x' α y') {s : ℝ} (hs : s ∈ Icc t T) :
    y s - y' s = exp (-(s - t)) • (x - x') := by
  simpa using sub_eq_exp_smul_of_f_eq (a := -1) (h := id) (fun x u _ ↦ by simp) hy hy' hs

/-- For `y' = -y + u`, where `f(·, u)` is `1`-Lipschitz, two trajectories of the same control are
at distance `e^(-(s - t)) ‖x - x'‖`, well below the Grönwall bound `e^(s - t) ‖x - x'‖` when
`s > t`. -/
theorem relaxationProblem_norm_sub_eq (hy : (relaxationProblem g T).IsAdmissiblePair t x α y)
    (hy' : (relaxationProblem g T).IsAdmissiblePair t x' α y') {s : ℝ} (hs : s ∈ Icc t T) :
    ‖y s - y' s‖ = exp (-(s - t)) * ‖x - x'‖ := by
  rw [relaxationProblem_sub_eq hy hy' hs, norm_smul, norm_of_nonneg (exp_pos _).le]

/-! ### The problem `y' = y` -/

/-- The control problem `y' = y` on the line, whose dynamics ignores the control, with
`‖u‖ ≤ 1`, no running cost, terminal cost `g` and terminal time `T`. -/
@[expose, simps]
def growthProblem (g : EuclideanSpace ℝ (Fin 1) → ℝ) (T : ℝ) : ControlProblem 1 1 where
  U := Metric.closedBall 0 1
  f x _ := x
  L _ _ := 0
  g := g
  T := T

/-- For `y' = y`, every measurable control with values in `[-1, 1]` has the trajectory
`s ↦ e^(s - t) x` from `(t, x)`. -/
theorem growthProblem_isAdmissiblePair (x : EuclideanSpace ℝ (Fin 1)) (hα : Measurable α)
    (hαU : ∀ s, α s ∈ Metric.closedBall 0 1) :
    (growthProblem g T).IsAdmissiblePair t x α (fun s ↦ exp (s - t) • x) := by
  refine ⟨hα, hαU, by fun_prop,
    (Continuous.continuousOn (by simp only [growthProblem_f]; fun_prop)).integrableOn_compact
      isCompact_Icc, integrableOn_const measure_Icc_lt_top.ne, fun s _ ↦ ?_⟩
  have h : ∫ r in t..s, (growthProblem g T).f (exp (r - t) • x) (α r) = (exp (s - t) - 1) • x := by
    convert integral_smul_exp_mul_smul 1 t s x using 1 <;> simp
  rw [h, sub_smul, one_smul, add_sub_cancel]

/-- For `y' = y`, where `f(·, u)` is `1`-Lipschitz, two trajectories of the same control are at
distance exactly `e^(s - t) ‖x - x'‖`: the Grönwall estimate
`ControlProblem.IsAdmissiblePair.norm_sub_le_exp_mul` is an equality. -/
theorem growthProblem_norm_sub_eq (hy : (growthProblem g T).IsAdmissiblePair t x α y)
    (hy' : (growthProblem g T).IsAdmissiblePair t x' α y') {s : ℝ} (hs : s ∈ Icc t T) :
    ‖y s - y' s‖ = exp (s - t) * ‖x - x'‖ := by
  rw [sub_eq_exp_smul_of_f_eq (a := 1) (h := 0) (fun x u _ ↦ by simp) hy hy' hs, norm_smul,
    norm_of_nonneg (exp_pos _).le, one_mul]

/-! ### Non-uniqueness without a Lipschitz condition -/

/-- The control problem `y' = 2 √‖y‖ e` on the line, whose dynamics ignores the control and is
continuous but not Lipschitz at `0`, with `‖u‖ ≤ 1`, no costs and terminal time `T`. -/
@[expose, simps]
def sqrtProblem (T : ℝ) : ControlProblem 1 1 where
  U := Metric.closedBall 0 1
  f x _ := (2 * √‖x‖) • EuclideanSpace.single 0 1
  L _ _ := 0
  g _ := 0
  T := T

/-- The dynamics of `y' = 2 √‖y‖ e` is continuous. -/
theorem sqrtProblem_continuous_f : Continuous (Function.uncurry (sqrtProblem T).f) := by
  rw [Function.uncurry_def]
  simp only [sqrtProblem_f]
  fun_prop

/-- For `y' = 2 √‖y‖ e`, the constant curve `0` is a trajectory from `(t, 0)`. -/
theorem sqrtProblem_isAdmissiblePair_zero :
    (sqrtProblem T).IsAdmissiblePair t 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨measurable_const, fun _ ↦ by simp, continuousOn_const, by simp, by simp, fun _ _ ↦ by simp⟩

/-- For `y' = 2 √‖y‖ e`, the curve `s ↦ (s - t)² e` is a trajectory from `(t, 0)`. -/
theorem sqrtProblem_isAdmissiblePair_sq :
    (sqrtProblem T).IsAdmissiblePair t 0 (fun _ ↦ 0)
      (fun s ↦ (s - t) ^ 2 • EuclideanSpace.single 0 1) := by
  refine ⟨measurable_const, fun _ ↦ by simp, by fun_prop,
    (Continuous.continuousOn (by simp only [sqrtProblem_f]; fun_prop)).integrableOn_compact
      isCompact_Icc, by simp, fun s hs ↦ ?_⟩
  have hcongr : EqOn (fun r ↦ (sqrtProblem T).f ((r - t) ^ 2 • EuclideanSpace.single 0 1) 0)
      (fun r ↦ (2 * (r - t)) • EuclideanSpace.single 0 1) (uIcc t s) := fun r hr ↦ by
    rw [uIcc_of_le hs.1] at hr
    simp [norm_smul, sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.2 hr.1)]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const, zero_add,
    smul_eq_mul]
  congr 1
  ring

/-- For `y' = 2 √‖y‖ e`, the dynamics is not Lipschitz in the state for any control value: if it
were, the two trajectories `0` and `s ↦ (s - t)² e` from `(t, 0)` would agree. -/
theorem sqrtProblem_not_lipschitzWith (K : ℝ≥0) (u : EuclideanSpace ℝ (Fin 1)) :
    ¬ LipschitzWith K fun x ↦ (sqrtProblem T).f x u := by
  intro hK
  have hT : T ∈ Icc (T - 1) (sqrtProblem T).T := by simp
  have h := eqOn_of_isAdmissiblePair (P := sqrtProblem T) (t := T - 1)
    (fun _ _ ↦ by simpa using hK) sqrtProblem_isAdmissiblePair_zero
    sqrtProblem_isAdmissiblePair_sq hT
  have := congrArg (· 0) h
  norm_num at this

/-! ### Integrability of the running cost -/

/-- The control problem `y' = u` on the line with unbounded control values, running cost
`L(x, u) = ‖u‖² / 2`, no terminal cost and terminal time `1`. -/
@[expose, simps]
def quadraticProblem : ControlProblem 1 1 where
  U := univ
  f _ u := u
  L _ u := ‖u‖ ^ 2 / 2
  g _ := 0
  T := 1

/-- The control `α(s) = s^(-1/2) e` for `s > 0`, and `0` for `s ≤ 0`. -/
def invSqrtControl (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (√s)⁻¹ • EuclideanSpace.single 0 1

/-- The function `s ↦ 2 √s` has derivative `s^(-1/2)` at every `s > 0`. -/
private theorem hasDerivAt_two_mul_sqrt {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s ↦ 2 * √s) (√s)⁻¹ s := by
  convert (hasDerivAt_sqrt hs.ne').const_mul 2 using 1
  field_simp

/-- The function `s ↦ s^(-1/2)`, a nonnegative derivative, is integrable on `[0, 1]`. -/
private theorem integrableOn_inv_sqrt : IntegrableOn (fun s ↦ (√s)⁻¹) (Icc 0 1) :=
  (integrableOn_Icc_iff_integrableOn_Ioc eNorm_ne_top).2 <|
    intervalIntegral.integrableOn_deriv_of_nonneg (by fun_prop)
      (fun s hs ↦ hasDerivAt_two_mul_sqrt hs.1) fun s _ ↦ by positivity

/-- The velocity `s ↦ s^(-1/2) e` of the control `invSqrtControl` is integrable on `[0, 1]`. -/
theorem quadraticProblem_integrableOn_f (y : ℝ → EuclideanSpace ℝ (Fin 1)) :
    IntegrableOn (fun s ↦ quadraticProblem.f (y s) (invSqrtControl s)) (Icc 0 quadraticProblem.T) :=
  integrableOn_inv_sqrt.smul_const _

/-- The curve `y(s) = x + 2 √s e` solves the integral equation of `y' = u` for the control
`invSqrtControl` on `[0, 1]`. -/
theorem quadraticProblem_eq_integral (x : EuclideanSpace ℝ (Fin 1)) :
    ∀ s ∈ Icc 0 quadraticProblem.T, x + (2 * √s) • EuclideanSpace.single 0 1 =
      x + ∫ r in 0..s, quadraticProblem.f (x + (2 * √r) • EuclideanSpace.single 0 1)
        (invSqrtControl r) := by
  intro s hs
  simp only [quadraticProblem_f, invSqrtControl, intervalIntegral.integral_smul_const]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 (by fun_prop)
    (fun r hr ↦ hasDerivAt_two_mul_sqrt hr.1)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).2
      (integrableOn_inv_sqrt.mono_set (Icc_subset_Icc_right hs.2)))]
  simp

/-- The running cost `1 / (2 s)` of the control `invSqrtControl` is not integrable on `[0, 1]`. -/
theorem quadraticProblem_not_integrableOn_L (y : ℝ → EuclideanSpace ℝ (Fin 1)) :
    ¬ IntegrableOn (fun s ↦ quadraticProblem.L (y s) (invSqrtControl s))
      (Icc 0 quadraticProblem.T) := by
  intro h
  have hinv : IntegrableOn (fun s : ℝ ↦ s⁻¹) (Icc 0 1) := by
    have h₂ : IntegrableOn (fun s ↦ 2 * quadraticProblem.L (y s) (invSqrtControl s)) (Icc 0 1) :=
      h.const_mul 2
    refine h₂.congr_fun (fun s hs ↦ ?_) measurableSet_Icc
    simp [invSqrtControl, norm_smul, inv_pow, sq_sqrt hs.1]
    ring
  have := intervalIntegrable_inv_iff.1
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hinv)
  simp at this

/-- The control `invSqrtControl` has no admissible pair from `(0, x)`, although its velocity is
integrable and `y(s) = x + 2 √s e` solves the integral equation. -/
theorem quadraticProblem_not_isAdmissiblePair (x : EuclideanSpace ℝ (Fin 1))
    (y : ℝ → EuclideanSpace ℝ (Fin 1)) :
    ¬ quadraticProblem.IsAdmissiblePair 0 x invSqrtControl y :=
  fun h ↦ quadraticProblem_not_integrableOn_L y h.integrableOn_L

/-- Without the integrability clause of admissibility, the control `invSqrtControl` would be
given a finite cost: Mathlib's integral of its running cost is the junk value `0`. -/
theorem quadraticProblem_cost_eq_zero (y : ℝ → EuclideanSpace ℝ (Fin 1)) :
    quadraticProblem.cost 0 invSqrtControl y = 0 := by
  rw [cost_def, quadraticProblem_T, intervalIntegral.integral_undef fun h ↦
    quadraticProblem_not_integrableOn_L y
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 h)]
  simp

end TauCeti.ControlledTrajectoryExample
