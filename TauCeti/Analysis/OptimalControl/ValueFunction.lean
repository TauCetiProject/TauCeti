/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OptimalControl.Trajectory

/-!
# The value function and the dynamic programming principle

Under the standing assumptions `TauCeti.ControlProblem.Assumptions` (a compact nonempty control
set, bounded continuous dynamics and running cost that are Lipschitz in the state uniformly over
the controls, and a bounded Lipschitz terminal cost), the set of costs of the admissible pairs from
`(t, x)` is nonempty and bounded, so the value function `v(t, x) = sInf (costs t x)` is its greatest
lower bound. We prove the dynamic programming principle and that `v` is bounded and Lipschitz on
`[0, T] × ℝⁿ`.

## Main definitions

* `TauCeti.ControlProblem.Assumptions`: the standing assumptions.
* `TauCeti.ControlProblem.valueFunction`: the infimum of the costs of the admissible pairs from
  `(t, x)`.

## Main results

* `TauCeti.ControlProblem.Assumptions.isGLB_valueFunction`,
  `TauCeti.ControlProblem.Assumptions.abs_valueFunction_le` and
  `TauCeti.ControlProblem.Assumptions.valueFunction_terminal`: `v(t, x)` is the greatest lower
  bound of the costs, `|v(t, x)| ≤ M_L |T - t| + M_g`, and `v(T, x) = g(x)`.
* `TauCeti.ControlProblem.valueFunction_eq_sInf`: the dynamic programming principle
  `v(t, x) = inf (∫ s in t..τ, L(y s, α s) + v(τ, y τ))` for `t ≤ τ ≤ T`.
* `TauCeti.ControlProblem.Assumptions.abs_valueFunction_sub_le`: `v(t, ·)` is Lipschitz with
  constant `(K_L (T - t) + K_g) e^(K_f (T - t))`.
* `TauCeti.ControlProblem.Assumptions.abs_valueFunction_sub_valueFunction_le`: for `t ≤ s ≤ T`,
  `|v(t, x) - v(s, x)| ≤ (M_L + C M_f) (s - t)` with `C = (K_L (T - s) + K_g) e^(K_f (T - s))`.
* `TauCeti.ControlProblem.valueFunction_bounded_lipschitz`: `v` is bounded and Lipschitz on
  `[0, T] × ℝⁿ`.
* `TauCeti.ControlProblem.continuousOn_valueFunction`: `v` is continuous on `[0, T] × ℝⁿ`.

## Provenance

Adapted to the terminal-value convention from PDEAtlas (https://github.com/lean-dojo/PDEAtlas),
commit `69b65dd`, `PDE/Hyperbolic/HamiltonJacobi/Control/{DynamicProgramming,ValueRegularity}.lean`,
Apache-2.0.

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §5.1.2 and §5.3.3.
-/

public section

open MeasureTheory Set Function Real
open scoped NNReal

namespace TauCeti.ControlProblem

variable {n m : ℕ} (P : ControlProblem n m)

/-- The standing assumptions: `U` is compact and nonempty; `f` and `L` are continuous on
`ℝⁿ × U`, bounded there and Lipschitz in the state uniformly over `U`; `g` is bounded and
Lipschitz. -/
structure Assumptions : Prop where
  isCompact_U : IsCompact P.U
  nonempty_U : P.U.Nonempty
  continuousOn_f : ContinuousOn (uncurry P.f) (univ ×ˢ P.U)
  continuousOn_L : ContinuousOn (uncurry P.L) (univ ×ˢ P.U)
  bounded_f : ∃ M, ∀ x, ∀ u ∈ P.U, ‖P.f x u‖ ≤ M
  bounded_L : ∃ M, ∀ x, ∀ u ∈ P.U, |P.L x u| ≤ M
  bounded_g : ∃ M, ∀ x, |P.g x| ≤ M
  lipschitz_f : ∃ K : ℝ≥0, ∀ u ∈ P.U, LipschitzWith K (fun x ↦ P.f x u)
  lipschitz_L : ∃ K : ℝ≥0, ∀ u ∈ P.U, LipschitzWith K (fun x ↦ P.L x u)
  lipschitz_g : ∃ K : ℝ≥0, LipschitzWith K P.g

/-- The value function: the infimum of the costs of the admissible pairs from `(t, x)`. -/
noncomputable def valueFunction (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf (P.costs t x)

/-- The value is the infimum of the attainable costs. -/
theorem valueFunction_def (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    P.valueFunction t x = sInf (P.costs t x) := (rfl)

variable {P} {t τ s : ℝ} {x x' : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin m)}
  {y y' : ℝ → EuclideanSpace ℝ (Fin n)} {ML Mg Mf : ℝ} {Kf KL Kg : ℝ≥0}

/-- If `|L| ≤ M_L` and the control takes values in `U`, the accumulated running cost between
`a` and `b` has absolute value at most `M_L |b - a|`. -/
theorem abs_integral_L_le (hML : ∀ x, ∀ u ∈ P.U, |P.L x u| ≤ ML) (hαU : ∀ s, α s ∈ P.U)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    |∫ s in a..b, P.L (y s) (α s)| ≤ ML * |b - a| :=
  (Real.norm_eq_abs _).symm.trans_le <| intervalIntegral.norm_integral_le_of_norm_le_const
    fun s _ ↦ (Real.norm_eq_abs _).trans_le (hML _ _ (hαU s))

/-- Bounds on the running and terminal costs give `|cost| ≤ M_L |T - t| + M_g`. -/
theorem abs_cost_le (hML : ∀ x, ∀ u ∈ P.U, |P.L x u| ≤ ML) (hMg : ∀ x, |P.g x| ≤ Mg)
    (hαU : ∀ s, α s ∈ P.U) (t : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    |P.cost t α y| ≤ ML * |P.T - t| + Mg := by
  rw [cost_def]
  exact (abs_add_le _ _).trans (add_le_add (abs_integral_L_le hML hαU y t P.T) (hMg _))

/-- Every cost from `(t, x)` lies in `[-(M_L |T - t| + M_g), M_L |T - t| + M_g]`. -/
theorem abs_le_of_mem_costs (hML : ∀ x, ∀ u ∈ P.U, |P.L x u| ≤ ML) (hMg : ∀ x, |P.g x| ≤ Mg)
    {c : ℝ} (hc : c ∈ P.costs t x) : |c| ≤ ML * |P.T - t| + Mg := by
  obtain ⟨α, y, h, rfl⟩ := mem_costs.mp hc
  exact abs_cost_le hML hMg h.mem t y

namespace Assumptions

variable (hP : P.Assumptions)
include hP

/-- Under the standing assumptions, every measurable control with values in `U` has a
trajectory from every initial time and state. -/
theorem exists_isAdmissiblePair (hα : Measurable α) (hαU : ∀ s, α s ∈ P.U) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ∃ y, P.IsAdmissiblePair t x α y :=
  have ⟨_, hK⟩ := hP.lipschitz_f
  ControlProblem.exists_isAdmissiblePair hP.isCompact_U hP.continuousOn_f hP.continuousOn_L hK hα
    hαU t x

/-- A constant control gives an attainable cost from every initial state. -/
theorem costs_nonempty (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : (P.costs t x).Nonempty := by
  obtain ⟨u, hu⟩ := hP.nonempty_U
  obtain ⟨y, hy⟩ := hP.exists_isAdmissiblePair measurable_const (fun _ ↦ hu) t x
  exact ⟨_, hy.cost_mem_costs⟩

/-- Uniform bounds on the running and terminal costs bound all attainable costs below. -/
theorem bddBelow_costs (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : BddBelow (P.costs t x) := by
  obtain ⟨ML, hML⟩ := hP.bounded_L
  obtain ⟨Mg, hMg⟩ := hP.bounded_g
  exact ⟨_, fun c hc ↦ neg_le_of_abs_le (abs_le_of_mem_costs hML hMg hc)⟩

/-- The value function is the greatest lower bound of the costs. -/
theorem isGLB_valueFunction (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsGLB (P.costs t x) (P.valueFunction t x) :=
  isGLB_csInf (hP.costs_nonempty t x) (hP.bddBelow_costs t x)

/-- The value at an initial state is at most the cost of each admissible pair from it. -/
theorem valueFunction_le_cost (h : P.IsAdmissiblePair t x α y) :
    P.valueFunction t x ≤ P.cost t α y :=
  csInf_le (hP.bddBelow_costs t x) h.cost_mem_costs

/-- If `|L| ≤ M_L` on `ℝⁿ × U` and `|g| ≤ M_g`, then `|v(t, x)| ≤ M_L |T - t| + M_g`. -/
theorem abs_valueFunction_le (hML : ∀ x, ∀ u ∈ P.U, |P.L x u| ≤ ML) (hMg : ∀ x, |P.g x| ≤ Mg)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : |P.valueFunction t x| ≤ ML * |P.T - t| + Mg := by
  obtain ⟨c, hc⟩ := hP.costs_nonempty t x
  exact abs_le.2 ⟨le_csInf ⟨c, hc⟩ fun c' hc' ↦ (abs_le.1 (abs_le_of_mem_costs hML hMg hc')).1,
    (csInf_le (hP.bddBelow_costs t x) hc).trans (abs_le.1 (abs_le_of_mem_costs hML hMg hc)).2⟩

/-- At the terminal time the value function is the terminal cost. -/
theorem valueFunction_terminal (x : EuclideanSpace ℝ (Fin n)) : P.valueFunction P.T x = P.g x := by
  have : P.costs P.T x = {P.g x} := (hP.costs_nonempty P.T x).subset_singleton_iff.1
    fun _ hc ↦ by
      obtain ⟨_, _, h, rfl⟩ := mem_costs.mp hc
      exact h.cost_terminal
  rw [valueFunction, this, csInf_singleton]

/-- One half of the dynamic programming principle: along an admissible pair, the value at `(t, x)`
is at most the running cost on `[t, τ]` plus the value at `(τ, y τ)`. -/
theorem valueFunction_le_integral_add (h : P.IsAdmissiblePair t x α y) (htτ : t ≤ τ)
    (hτ : τ ≤ P.T) :
    P.valueFunction t x ≤ (∫ s in t..τ, P.L (y s) (α s)) + P.valueFunction τ (y τ) := by
  rw [← sub_le_iff_le_add']
  refine le_csInf (hP.costs_nonempty τ (y τ)) fun c hmem ↦ ?_
  obtain ⟨β, z, hβz, hc⟩ := mem_costs.mp hmem
  rw [sub_le_iff_le_add', ← hc, ← h.cost_piecewise hβz htτ hτ]
  exact hP.valueFunction_le_cost (h.piecewise hβz htτ)

/-- The other half of the dynamic programming principle: some admissible pair from `(t, x)` has
running cost on `[t, τ]` plus value at `(τ, y τ)` within `ε` of the value at `(t, x)`. -/
theorem exists_integral_add_lt (htτ : t ≤ τ) (hτ : τ ≤ P.T) (x : EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α y, P.IsAdmissiblePair t x α y ∧
      (∫ s in t..τ, P.L (y s) (α s)) + P.valueFunction τ (y τ) < P.valueFunction t x + ε := by
  obtain ⟨_, hmem, hc⟩ := exists_lt_of_csInf_lt (hP.costs_nonempty t x)
    (lt_add_of_pos_right (P.valueFunction t x) hε)
  obtain ⟨α, y, h, rfl⟩ := mem_costs.mp hmem
  refine ⟨α, y, h, lt_of_le_of_lt ?_ hc⟩
  rw [h.cost_eq_integral_add_cost htτ hτ]
  gcongr
  exact hP.valueFunction_le_cost (h.restrict htτ)

end Assumptions

/-- The dynamic programming principle. Under the standing assumptions, for `t ≤ τ ≤ T`, the value
at `(t, x)` is the infimum, over the admissible pairs from `(t, x)`, of the running cost on
`[t, τ]` plus the value at `(τ, y τ)`. -/
theorem valueFunction_eq_sInf (hP : P.Assumptions) (htτ : t ≤ τ) (hτ : τ ≤ P.T)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.valueFunction t x =
      sInf {c | ∃ α y, P.IsAdmissiblePair t x α y ∧
        (∫ s in t..τ, P.L (y s) (α s)) + P.valueFunction τ (y τ) = c} := by
  symm
  refine IsGLB.sInf_eq ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨α, y, h, rfl⟩
    exact hP.valueFunction_le_integral_add h htτ hτ
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨α, y, h, hlt⟩ := hP.exists_integral_add_lt htτ hτ x hε
    exact (hb ⟨α, y, h, rfl⟩).trans_lt hlt

/-- Two admissible pairs with the same control from `(t, x)` and `(t, x')` have costs within
`(K_L (T - t) + K_g) e^(K_f (T - t)) ‖x - x'‖` of each other. -/
theorem abs_cost_sub_cost_le (hKf : ∀ u ∈ P.U, LipschitzWith Kf (fun x ↦ P.f x u))
    (hKL : ∀ u ∈ P.U, LipschitzWith KL (fun x ↦ P.L x u)) (hKg : LipschitzWith Kg P.g)
    (h : P.IsAdmissiblePair t x α y) (h' : P.IsAdmissiblePair t x' α y') (ht : t ≤ P.T) :
    |P.cost t α y - P.cost t α y'| ≤
      (KL * (P.T - t) + Kg) * exp (Kf * (P.T - t)) * ‖x - x'‖ := by
  have hT : P.T ∈ Icc t P.T := ⟨ht, le_rfl⟩
  have hy : ∀ s ∈ Icc t P.T, ‖y s - y' s‖ ≤ exp (Kf * (P.T - t)) * ‖x - x'‖ := fun s hs ↦
    (h.norm_sub_le_exp_mul hKf h' hs).trans (by gcongr; exact hs.2)
  have hL : |∫ s in t..P.T, (P.L (y s) (α s) - P.L (y' s) (α s))| ≤
      KL * (exp (Kf * (P.T - t)) * ‖x - x'‖) * |P.T - t| := by
    refine (Real.norm_eq_abs _).symm.trans_le
      (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_)
    rw [uIoc_of_le ht] at hs
    have := (hKL _ (h.mem s)).dist_le_mul (y s) (y' s)
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this.trans (by gcongr; exact hy s (Ioc_subset_Icc_self hs))
  have hg : |P.g (y P.T) - P.g (y' P.T)| ≤ Kg * (exp (Kf * (P.T - t)) * ‖x - x'‖) := by
    have := hKg.dist_le_mul (y P.T) (y' P.T)
    rw [Real.dist_eq, dist_eq_norm] at this
    exact this.trans (by gcongr; exact hy _ hT)
  have hsplit : P.cost t α y - P.cost t α y' = (∫ s in t..P.T,
      (P.L (y s) (α s) - P.L (y' s) (α s))) + (P.g (y P.T) - P.g (y' P.T)) := by
    rw [cost_def, cost_def, intervalIntegral.integral_sub (h.intervalIntegrable_L ⟨le_rfl, ht⟩ hT)
      (h'.intervalIntegrable_L ⟨le_rfl, ht⟩ hT)]
    ring
  rw [hsplit]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hL hg
    _ = _ := by rw [abs_of_nonneg (sub_nonneg.2 ht)]; ring

namespace Assumptions

variable (hP : P.Assumptions)
include hP

/-- Changing only the initial state increases the value by at most
`(K_L (T - t) + K_g) exp (K_f (T - t))` times the initial displacement. -/
theorem valueFunction_le_add_mul (hKf : ∀ u ∈ P.U, LipschitzWith Kf (fun x ↦ P.f x u))
    (hKL : ∀ u ∈ P.U, LipschitzWith KL (fun x ↦ P.L x u)) (hKg : LipschitzWith Kg P.g)
    (ht : t ≤ P.T) (x x' : EuclideanSpace ℝ (Fin n)) :
    P.valueFunction t x' ≤
      P.valueFunction t x + (KL * (P.T - t) + Kg) * exp (Kf * (P.T - t)) * ‖x - x'‖ := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (hP.costs_nonempty t x) fun c hmem ↦ ?_
  obtain ⟨α, y, h, hc⟩ := mem_costs.mp hmem
  obtain ⟨y', h'⟩ := hP.exists_isAdmissiblePair h.measurable h.mem t x'
  have := abs_cost_sub_cost_le hKf hKL hKg h h' ht
  have := neg_abs_le (P.cost t α y - P.cost t α y')
  linarith [hP.valueFunction_le_cost h']

/-- For `t ≤ T`, `v(t, ·)` is Lipschitz with constant `(K_L (T - t) + K_g) e^(K_f (T - t))`. -/
theorem abs_valueFunction_sub_le (hKf : ∀ u ∈ P.U, LipschitzWith Kf (fun x ↦ P.f x u))
    (hKL : ∀ u ∈ P.U, LipschitzWith KL (fun x ↦ P.L x u)) (hKg : LipschitzWith Kg P.g)
    (ht : t ≤ P.T) (x x' : EuclideanSpace ℝ (Fin n)) :
    |P.valueFunction t x - P.valueFunction t x'| ≤
      (KL * (P.T - t) + Kg) * exp (Kf * (P.T - t)) * ‖x - x'‖ := by
  have h₁ := hP.valueFunction_le_add_mul hKf hKL hKg ht x x'
  have h₂ := hP.valueFunction_le_add_mul hKf hKL hKg ht x' x
  rw [norm_sub_rev] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- For `t ≤ s ≤ T`, `|v(t, x) - v(s, x)| ≤ (M_L + C M_f) (s - t)` with
`C = (K_L (T - s) + K_g) e^(K_f (T - s))`. -/
theorem abs_valueFunction_sub_valueFunction_le (hML : ∀ x, ∀ u ∈ P.U, |P.L x u| ≤ ML)
    (hMf : ∀ x, ∀ u ∈ P.U, ‖P.f x u‖ ≤ Mf) (hKf : ∀ u ∈ P.U, LipschitzWith Kf (fun x ↦ P.f x u))
    (hKL : ∀ u ∈ P.U, LipschitzWith KL (fun x ↦ P.L x u)) (hKg : LipschitzWith Kg P.g)
    (hts : t ≤ s) (hs : s ≤ P.T) (x : EuclideanSpace ℝ (Fin n)) :
    |P.valueFunction t x - P.valueFunction s x| ≤
      (ML + (KL * (P.T - s) + Kg) * exp (Kf * (P.T - s)) * Mf) * (s - t) := by
  set C := (KL * (P.T - s) + Kg) * exp (Kf * (P.T - s))
  have hC : 0 ≤ C := by have := sub_nonneg.2 hs; positivity
  have key {α y} (h : P.IsAdmissiblePair t x α y) :
      |∫ r in t..s, P.L (y r) (α r)| ≤ ML * (s - t) ∧
        |P.valueFunction s (y s) - P.valueFunction s x| ≤ C * Mf * (s - t) := by
    refine ⟨(abs_integral_L_le hML h.mem y t s).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.2 hts)]), ?_⟩
    exact (hP.abs_valueFunction_sub_le hKf hKL hKg hs (y s) x).trans
      ((mul_le_mul_of_nonneg_left (h.norm_sub_le_mul hMf ⟨hts, hs⟩) hC).trans_eq
        (mul_assoc _ _ _).symm)
  obtain ⟨u, hu⟩ := hP.nonempty_U
  obtain ⟨y, h⟩ := hP.exists_isAdmissiblePair (α := fun _ ↦ u) measurable_const (fun _ ↦ hu) t x
  have h₁ := hP.valueFunction_le_integral_add h hts hs
  obtain ⟨hI, hv⟩ := key h
  refine abs_sub_le_iff.2 ⟨?_, le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  · linarith [le_abs_self (∫ r in t..s, P.L (y r) u),
      le_abs_self (P.valueFunction s (y s) - P.valueFunction s x)]
  · obtain ⟨α', y', h', hlt⟩ := hP.exists_integral_add_lt hts hs x hε
    obtain ⟨hI', hv'⟩ := key h'
    linarith [neg_abs_le (∫ r in t..s, P.L (y' r) (α' r)),
      neg_abs_le (P.valueFunction s (y' s) - P.valueFunction s x)]

end Assumptions

private theorem mul_exp_le_mul_exp {KL Kg Kf : ℝ≥0} {T s : ℝ} (hs : s ∈ Icc 0 T) :
    (KL * (T - s) + Kg) * exp (Kf * (T - s)) ≤ (KL * T + Kg) * exp (Kf * T) := by
  have := mul_nonneg KL.coe_nonneg hs.1
  have := mul_nonneg Kf.coe_nonneg hs.1
  have := mul_nonneg KL.coe_nonneg (hs.1.trans hs.2)
  exact mul_le_mul (by linarith) (exp_le_exp.2 (by linarith)) (exp_pos _).le
    (by linarith [Kg.coe_nonneg])

/-- Under the standing assumptions the value function is bounded and Lipschitz on
`[0, T] × ℝⁿ`. -/
theorem valueFunction_bounded_lipschitz (hP : P.Assumptions) :
    (∃ C, ∀ t ∈ Icc 0 P.T, ∀ x, |P.valueFunction t x| ≤ C) ∧
    ∃ C, ∀ t ∈ Icc 0 P.T, ∀ s ∈ Icc 0 P.T, ∀ x y,
      |P.valueFunction t x - P.valueFunction s y| ≤ C * (|t - s| + ‖x - y‖) := by
  obtain ⟨u, hu⟩ := hP.nonempty_U
  obtain ⟨Mf, hMf⟩ := hP.bounded_f
  obtain ⟨ML, hML⟩ := hP.bounded_L
  obtain ⟨Mg, hMg⟩ := hP.bounded_g
  obtain ⟨Kf, hKf⟩ := hP.lipschitz_f
  obtain ⟨KL, hKL⟩ := hP.lipschitz_L
  obtain ⟨Kg, hKg⟩ := hP.lipschitz_g
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf 0 u hu)
  have hML0 : 0 ≤ ML := (abs_nonneg _).trans (hML 0 u hu)
  set Cx := (KL * P.T + Kg) * exp (Kf * P.T)
  have htime {t s : ℝ} (hs : s ∈ Icc 0 P.T) (hts : t ≤ s) (x : EuclideanSpace ℝ (Fin n)) :
      |P.valueFunction t x - P.valueFunction s x| ≤ (ML + Cx * Mf) * (s - t) :=
    (hP.abs_valueFunction_sub_valueFunction_le hML hMf hKf hKL hKg hts hs.2 x).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_exp_le_mul_exp hs) hMf0)) (sub_nonneg.2 hts))
  refine ⟨⟨ML * P.T + Mg, fun t ht x ↦ (hP.abs_valueFunction_le hML hMg t x).trans ?_⟩,
    ⟨max (ML + Cx * Mf) Cx, fun t ht s hs x y ↦ ?_⟩⟩
  · rw [abs_of_nonneg (sub_nonneg.2 ht.2)]
    linarith [mul_nonneg hML0 ht.1]
  have ht' : |P.valueFunction t x - P.valueFunction s x| ≤ (ML + Cx * Mf) * |t - s| := by
    rcases le_total t s with hts | hst
    · rw [abs_sub_comm t s, abs_of_nonneg (sub_nonneg.2 hts)]
      exact htime hs hts x
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      exact htime ht hst x
  have hx : |P.valueFunction s x - P.valueFunction s y| ≤ Cx * ‖x - y‖ :=
    (hP.abs_valueFunction_sub_le hKf hKL hKg hs.2 x y).trans
      (mul_le_mul_of_nonneg_right (mul_exp_le_mul_exp hs) (norm_nonneg _))
  calc |P.valueFunction t x - P.valueFunction s y|
      ≤ |P.valueFunction t x - P.valueFunction s x| +
        |P.valueFunction s x - P.valueFunction s y| := abs_sub_le _ _ _
    _ ≤ (ML + Cx * Mf) * |t - s| + Cx * ‖x - y‖ := add_le_add ht' hx
    _ ≤ max (ML + Cx * Mf) Cx * |t - s| + max (ML + Cx * Mf) Cx * ‖x - y‖ := by
      gcongr
      exacts [le_max_left _ _, le_max_right _ _]
    _ = max (ML + Cx * Mf) Cx * (|t - s| + ‖x - y‖) := by ring

/-- Under the standing assumptions the value function is continuous on `[0, T] × ℝⁿ`. -/
theorem continuousOn_valueFunction (hP : P.Assumptions) :
    ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦ P.valueFunction z.1 z.2)
      (Icc 0 P.T ×ˢ univ) := by
  obtain ⟨-, L, hL⟩ := P.valueFunction_bounded_lipschitz hP
  refine (LipschitzOnWith.of_dist_le_mul (K := (2 * L).toNNReal) fun z hz z' hz' ↦ ?_).continuousOn
  have hd : |z.1 - z'.1| + ‖z.2 - z'.2‖ ≤ 2 * dist z z' := by
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    linarith [le_max_left |z.1 - z'.1| ‖z.2 - z'.2‖, le_max_right |z.1 - z'.1| ‖z.2 - z'.2‖]
  have hX : 0 ≤ |z.1 - z'.1| + ‖z.2 - z'.2‖ := by positivity
  rw [Real.dist_eq, Real.coe_toNNReal']
  linarith [hL z.1 hz.1 z'.1 hz'.1 z.2 z'.2,
    mul_nonneg (sub_nonneg.2 (le_max_left (2 * L) 0)) hX,
    mul_nonneg (le_max_right (2 * L) 0) (sub_nonneg.2 hd)]

end TauCeti.ControlProblem
