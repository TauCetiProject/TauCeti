/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OptimalControl.Basic
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Analysis.ODE.NonlinearCaratheodory.Basic

/-!
# Existence, uniqueness and Grönwall estimates for controlled trajectories

For a control problem `P` whose dynamics `f(·, u)` are `K`-Lipschitz uniformly in `u ∈ U`, a
measurable control `α` with values in a compact `U` has a trajectory from every initial time and
state, by the nonlinear Carathéodory theorem applied to `F(s, y) = f(y, α s)`, and two trajectories
of the same control satisfy the Grönwall estimate `‖y s - y' s‖ ≤ e^(K (s - t)) ‖x - x'‖`. In
particular a trajectory is determined by its control and its initial data.

## Main results

* `TauCeti.ControlProblem.exists_isAdmissiblePair`: if `U` is compact, `f` and `L` are continuous
  on `ℝⁿ × U` and `f(·, u)` is `K`-Lipschitz for every `u ∈ U`, every measurable control with
  values in `U` has a trajectory from every initial time and state.
* `TauCeti.ControlProblem.eqOn_of_isAdmissiblePair`: two admissible pairs from `(t, x)` with the
  same control have the same trajectory on `[t, T]`, assuming only the Lipschitz bound.
* `TauCeti.ControlProblem.IsAdmissiblePair.norm_sub_le_exp_mul`: the Grönwall estimate
  `‖y s - y' s‖ ≤ e^(K (s - t)) ‖x - x'‖` for two admissible pairs with the same control.
* `TauCeti.ControlProblem.IsAdmissiblePair.norm_sub_le_mul`: if `‖f‖ ≤ M` on `ℝⁿ × U`, then
  `‖y s - x‖ ≤ M (s - t)`.

Neither estimate, nor uniqueness, uses compactness of `U` or a growth bound.

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §3.3.1.
-/

public section

open MeasureTheory Set Function Real
open scoped NNReal

namespace TauCeti.ControlProblem

variable {n m : ℕ} {P : ControlProblem n m} {t : ℝ} {x x' : EuclideanSpace ℝ (Fin n)}
  {α : ℝ → EuclideanSpace ℝ (Fin m)} {y y' : ℝ → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}

/-- If `G` is continuous on `ℝⁿ × U` with `U` compact, then along a curve `y` continuous on
`[a, b]` and a measurable `α` with values in `U`, the function `s ↦ G (y s) (α s)` is integrable
on `[a, b]`. -/
private theorem integrableOn_Icc_apply_apply {E : Type*} [NormedAddCommGroup E]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsCompact U)
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → E}
    (hG : ContinuousOn (uncurry G) (univ ×ˢ U)) (hα : Measurable α) (hαU : ∀ s, α s ∈ U)
    {a b : ℝ} (hy : ContinuousOn y (Icc a b)) :
    IntegrableOn (fun s ↦ G (y s) (α s)) (Icc a b) := by
  have hΦ : Continuous fun p : EuclideanSpace ℝ (Fin n) × U ↦ G p.1 p.2 :=
    hG.comp_continuous (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
      fun p ↦ ⟨mem_univ _, p.2.property⟩
  obtain ⟨C, hC⟩ := ((isCompact_Icc.image_of_continuousOn hy).prod hU).exists_bound_of_continuousOn
    (hG.mono (prod_mono (subset_univ _) subset_rfl))
  refine Integrable.of_bound (hΦ.comp_aestronglyMeasurable
    ((hy.aestronglyMeasurable measurableSet_Icc).prodMk
      (hα.subtype_mk (h := hαU)).aestronglyMeasurable)) C ?_
  exact ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
    hC (y s, α s) ⟨mem_image_of_mem y hs, hαU s⟩

/-- Carathéodory existence for controlled equations: if `U` is compact, `f` and `L` are continuous
on `ℝⁿ × U` and `f(·, u)` is `K`-Lipschitz for every `u ∈ U`, then every measurable control with
values in `U` has, from every initial time `t` and state `x`, a trajectory making it an
admissible pair. -/
theorem exists_isAdmissiblePair (hU : IsCompact P.U)
    (hf : ContinuousOn (uncurry P.f) (univ ×ˢ P.U)) (hL : ContinuousOn (uncurry P.L) (univ ×ˢ P.U))
    (hK : ∀ u ∈ P.U, LipschitzWith K (fun x ↦ P.f x u)) (hα : Measurable α)
    (hαU : ∀ s, α s ∈ P.U) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ y, P.IsAdmissiblePair t x α y := by
  rcases le_or_gt t P.T with ht | ht
  · obtain ⟨y, hy, hyx⟩ := exists_continuousOn_forall_mem_Icc_eq_picard_of_lipschitzWith
      (F := fun s z ↦ P.f z (α s)) (L := fun _ ↦ K)
      (fun z ↦ integrableOn_Icc_apply_apply hU hf hα hαU (y := fun _ ↦ z) continuousOn_const)
      (integrableOn_const measure_Icc_lt_top.ne) (ae_of_all _ fun s ↦ hK _ (hαU s))
      ⟨le_rfl, ht⟩ x
    exact ⟨y, hα, hαU, hy, integrableOn_Icc_apply_apply hU hf hα hαU hy,
      integrableOn_Icc_apply_apply hU hL hα hαU hy, fun s hs ↦ (hyx s hs).trans ODE.picard_apply⟩
  · refine ⟨fun _ ↦ x, hα, hαU, ?_, ?_, ?_, ?_⟩ <;> simp [Icc_eq_empty_of_lt ht]

namespace IsAdmissiblePair

private theorem norm_sub_le_add_mul_integral (hK : ∀ u ∈ P.U, LipschitzWith K (fun x ↦ P.f x u))
    (h : P.IsAdmissiblePair t x α y) (h' : P.IsAdmissiblePair t x' α y') {s : ℝ}
    (hs : s ∈ Icc t P.T) : ‖y s - y' s‖ ≤ ‖x - x'‖ + K * ∫ r in t..s, ‖y r - y' r‖ := by
  have ht : t ∈ Icc t P.T := ⟨le_rfl, hs.1.trans hs.2⟩
  have hsub := intervalIntegral.integral_sub (h.intervalIntegrable_f ht hs)
    (h'.intervalIntegrable_f ht hs)
  have hint : IntervalIntegrable (fun r ↦ (K : ℝ) * ‖y r - y' r‖) volume t s :=
    (((h.continuousOn.sub h'.continuousOn).norm.mono
      (uIcc_subset_Icc ht hs)).intervalIntegrable).const_mul _
  calc ‖y s - y' s‖ = ‖(x - x') + ∫ r in t..s, (P.f (y r) (α r) - P.f (y' r) (α r))‖ := by
        rw [h.eq_integral s hs, h'.eq_integral s hs, hsub]
        congr 1
        abel
    _ ≤ ‖x - x'‖ + ∫ r in t..s, (K : ℝ) * ‖y r - y' r‖ := by
        refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        refine intervalIntegral.norm_integral_le_of_norm_le hs.1 (ae_of_all _ fun r _ ↦ ?_) hint
        simpa [dist_eq_norm] using (hK _ (h.mem r)).dist_le_mul (y r) (y' r)
    _ = ‖x - x'‖ + K * ∫ r in t..s, ‖y r - y' r‖ := by
        rw [intervalIntegral.integral_const_mul]

/-- The Grönwall estimate: if `f(·, u)` is `K`-Lipschitz for every `u ∈ U`, two admissible pairs
with the same control from `(t, x)` and `(t, x')` satisfy
`‖y s - y' s‖ ≤ e^(K (s - t)) ‖x - x'‖` on `[t, T]`. -/
theorem norm_sub_le_exp_mul (hK : ∀ u ∈ P.U, LipschitzWith K (fun x ↦ P.f x u))
    (h : P.IsAdmissiblePair t x α y) (h' : P.IsAdmissiblePair t x' α y') {s : ℝ}
    (hs : s ∈ Icc t P.T) : ‖y s - y' s‖ ≤ exp (K * (s - t)) * ‖x - x'‖ := by
  rw [mul_comm]
  exact le_mul_exp_of_le_add_mul_integral (h.continuousOn.sub h'.continuousOn).norm.integrableOn_Icc
    K.coe_nonneg (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦
      norm_sub_le_add_mul_integral hK h h' hr) hs (norm_sub_le_add_mul_integral hK h h' hs)

/-- If `‖f(x, u)‖ ≤ M` for all `x` and `u ∈ U`, an admissible pair from `(t, x)` satisfies
`‖y s - x‖ ≤ M (s - t)` on `[t, T]`. -/
theorem norm_sub_le_mul {M : ℝ} (hM : ∀ x, ∀ u ∈ P.U, ‖P.f x u‖ ≤ M)
    (h : P.IsAdmissiblePair t x α y) {s : ℝ} (hs : s ∈ Icc t P.T) : ‖y s - x‖ ≤ M * (s - t) := by
  rw [h.eq_integral s hs, add_sub_cancel_left, ← abs_of_nonneg (sub_nonneg.2 hs.1)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r _ ↦ hM _ _ (h.mem r)

end IsAdmissiblePair

/-- Uniqueness of trajectories: if `f(·, u)` is `K`-Lipschitz for every `u ∈ U`, two admissible
pairs with the same control and the same initial data have trajectories that agree on `[t, T]`. -/
theorem eqOn_of_isAdmissiblePair (hK : ∀ u ∈ P.U, LipschitzWith K (fun x ↦ P.f x u))
    (h : P.IsAdmissiblePair t x α y) (h' : P.IsAdmissiblePair t x α y') :
    EqOn y y' (Icc t P.T) := fun s hs ↦ by
  simpa [sub_eq_zero] using h.norm_sub_le_exp_mul hK h' hs

end TauCeti.ControlProblem
