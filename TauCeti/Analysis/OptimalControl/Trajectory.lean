/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.OptimalControl.Basic
import Mathlib.Analysis.ODE.PicardLindelof
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Analysis.ODE.NonlinearCaratheodory.Basic
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.MeasureTheory.Integral.CompactControl
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive.Basic

/-!
# Existence, uniqueness and Grönwall estimates for controlled trajectories

Suppose `f` and `L` are continuous on `ℝⁿ × U`, `U` is compact, and `f(·, u)` is `K`-Lipschitz
uniformly in `u ∈ U`. Every measurable control `α` with values in `U` has a trajectory from each
initial time and state, by the nonlinear Carathéodory theorem applied to `F(s, y) = f(y, α s)`.
Two trajectories of the same control satisfy `‖y s - y' s‖ ≤ e^(K (s - t)) ‖x - x'‖`.
In particular, a trajectory is determined on the time interval by its control and initial data.
Every trajectory, as an indefinite integral of its integrable velocity, is absolutely continuous on
`[t, T]` with derivative `f(y s, α s)` at almost every time.

## Main results

* `TauCeti.ControlProblem.exists_isAdmissiblePair`: if `U` is compact, `f` and `L` are continuous
  on `ℝⁿ × U` and `f(·, u)` is `K`-Lipschitz for every `u ∈ U`, every measurable control with
  values in `U` has a trajectory from every initial time and state.
* `TauCeti.ControlProblem.isAdmissiblePair_of_hasDeriv_right`: a continuous curve with right
  derivative `f(y s, α s)` at every interior time, and with integrable velocity and running cost,
  is a trajectory.
* `TauCeti.ControlProblem.eqOn_of_isAdmissiblePair`: two admissible pairs from `(t, x)` with the
  same control have the same trajectory on `[t, T]`, assuming only the Lipschitz bound;
  `TauCeti.ControlProblem.eqOn_of_isAdmissiblePair_of_ae_eq`: more generally, two trajectories
  from `(t, x)` agree on `[t, τ]` when their controls agree almost everywhere on `(t, τ]`.
* `TauCeti.ControlProblem.IsAdmissiblePair.norm_sub_le_exp_mul`: the Grönwall estimate
  `‖y s - y' s‖ ≤ e^(K (s - t)) ‖x - x'‖` for two admissible pairs with the same control;
  `TauCeti.ControlProblem.IsAdmissiblePair.norm_sub_le_exp_mul_of_ae_eq`: more generally, on
  `[t, τ]` when the controls agree almost everywhere on `(t, τ]`.
* `TauCeti.ControlProblem.IsAdmissiblePair.sub_eq_exp_smul_of_f_eq`: for dynamics
  `f(x, u) = a x + h(u)`, affine in the state, the exact difference
  `y s - y' s = e^(a (s - t)) (x - x')` of two admissible pairs with the same control.
* `TauCeti.ControlProblem.IsAdmissiblePair.norm_sub_le_mul`: if `‖f‖ ≤ M` on `ℝⁿ × U`, then
  `‖y s - x‖ ≤ M (s - t)`.
* `TauCeti.ControlProblem.IsAdmissiblePair.absolutelyContinuousOnInterval` and
  `TauCeti.ControlProblem.IsAdmissiblePair.ae_hasDerivAt`: a trajectory is absolutely continuous on
  `[t, T]`, with derivative `f(y s, α s)` at almost every `s ∈ (t, T)`.

None of the estimates, nor uniqueness, uses compactness of `U` or a growth bound.

## Provenance

Adapted to the terminal-value convention from PDEAtlas (https://github.com/lean-dojo/PDEAtlas),
commit `69b65dd`, `PDE/Hyperbolic/HamiltonJacobi/Control/{Response,ResponseStability}.lean`,
Apache-2.0.

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §3.3.1.
-/

public section

open MeasureTheory Set Function Real Filter
open scoped NNReal

namespace TauCeti.ControlProblem

variable {n m : ℕ} {P : ControlProblem n m} {t : ℝ} {x x' : EuclideanSpace ℝ (Fin n)}
  {α β : ℝ → EuclideanSpace ℝ (Fin m)} {y y' : ℝ → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}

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

/-- A pointwise solution is a trajectory: if `y` is continuous on `[t, T]`, starts at `x`, and has
right derivative `f(y s, α s)` at every `s ∈ (t, T)`, and if the velocity and the running cost
along it are integrable on `[t, T]`, then `(α, y)` is an admissible pair from `(t, x)` for every
measurable control `α` with values in `U`. Only the derivative from the right is needed, so `y`
may have corners where `α` switches. -/
theorem isAdmissiblePair_of_hasDeriv_right (hα : Measurable α) (hαU : ∀ s, α s ∈ P.U)
    (hy : ContinuousOn y (Icc t P.T)) (hyt : y t = x)
    (hderiv : ∀ s ∈ Ioo t P.T, HasDerivWithinAt y (P.f (y s) (α s)) (Ioi s) s)
    (hf : IntegrableOn (fun s ↦ P.f (y s) (α s)) (Icc t P.T))
    (hL : IntegrableOn (fun s ↦ P.L (y s) (α s)) (Icc t P.T)) :
    P.IsAdmissiblePair t x α y := by
  refine ⟨hα, hαU, hy, hf, hL, fun s hs ↦ ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
    (hy.mono (Icc_subset_Icc_right hs.2))
    (fun r hr ↦ hderiv r ⟨hr.1, hr.2.trans_le hs.2⟩)
    (hf.mono_set (uIcc_subset_Icc ⟨le_rfl, hs.1.trans hs.2⟩ hs)).intervalIntegrable, hyt,
    add_sub_cancel]

namespace IsAdmissiblePair

/-- The Grönwall estimate, up to a time `τ ≤ T`: if `f(·, u)` is `K`-Lipschitz for every `u ∈ U`,
two admissible pairs from `(t, x)` and `(t, x')` whose controls agree almost everywhere on `(t, τ]`
satisfy `‖y s - y' s‖ ≤ e^(K (s - t)) ‖x - x'‖` on `[t, τ]`. -/
theorem norm_sub_le_exp_mul_of_ae_eq (hK : ∀ u ∈ P.U, LipschitzWith K (fun x ↦ P.f x u))
    (h : P.IsAdmissiblePair t x α y) (h' : P.IsAdmissiblePair t x' β y') {τ : ℝ} (hτ : τ ≤ P.T)
    (hαβ : α =ᵐ[volume.restrict (Ioc t τ)] β) {s : ℝ} (hs : s ∈ Icc t τ) :
    ‖y s - y' s‖ ≤ exp (K * (s - t)) * ‖x - x'‖ := by
  have hsub : Icc t τ ⊆ Icc t P.T := Icc_subset_Icc_right hτ
  have ht : t ∈ Icc t P.T := ⟨le_rfl, hs.1.trans (hs.2.trans hτ)⟩
  have hy := h.apply_initial ht.2
  have hy' := h'.apply_initial ht.2
  -- Grönwall's inequality for `y - y'`, whose velocity is at most `K ‖y - y'‖` on `(t, τ]`.
  have key := norm_le_add_mul_mul_exp_of_eq_add_integral (e := fun r ↦ y r - y' r)
    (g := fun r ↦ P.f (y r) (α r) - P.f (y' r) (β r)) le_rfl K.coe_nonneg
    ((h.continuousOn.sub h'.continuousOn).mono hsub) (fun r hr ↦ by
      rw [h.eq_integral r (hsub hr), h'.eq_integral r (hsub hr), hy, hy',
        intervalIntegral.integral_sub (h.intervalIntegrable_f ht (hsub hr))
          (h'.intervalIntegrable_f ht (hsub hr)), add_sub_add_comm])
    (hαβ.mono fun r hr ↦ by
      rw [zero_add, ← hr]
      exact (hK _ (h.mem r)).norm_sub_le _ _) hs
  rwa [hy, hy', zero_mul, add_zero, mul_comm] at key

/-- The Grönwall estimate: if `f(·, u)` is `K`-Lipschitz for every `u ∈ U`, two admissible pairs
with the same control from `(t, x)` and `(t, x')` satisfy
`‖y s - y' s‖ ≤ e^(K (s - t)) ‖x - x'‖` on `[t, T]`. -/
theorem norm_sub_le_exp_mul (hK : ∀ u ∈ P.U, LipschitzWith K (fun x ↦ P.f x u))
    (h : P.IsAdmissiblePair t x α y) (h' : P.IsAdmissiblePair t x' α y') {s : ℝ}
    (hs : s ∈ Icc t P.T) : ‖y s - y' s‖ ≤ exp (K * (s - t)) * ‖x - x'‖ :=
  h.norm_sub_le_exp_mul_of_ae_eq hK h' le_rfl .rfl hs

/-- For dynamics `f(x, u) = a x + h(u)` on `ℝⁿ × U`, affine in the state, two admissible pairs with
the same control from `(t, x)` and `(t, x')` satisfy `y s - y' s = e^(a (s - t)) (x - x')` on
`[t, T]`. -/
theorem sub_eq_exp_smul_of_f_eq {a : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x, ∀ u ∈ P.U, P.f x u = a • x + h u)
    (hy : P.IsAdmissiblePair t x α y) (hy' : P.IsAdmissiblePair t x' α y') {s : ℝ}
    (hs : s ∈ Icc t P.T) : y s - y' s = exp (a * (s - t)) • (x - x') := by
  have ht : t ∈ Icc t P.T := ⟨le_rfl, hs.1.trans hs.2⟩
  have hsub : Icc t s ⊆ Icc t P.T := Icc_subset_Icc_right hs.2
  -- The difference `z = y - y'` solves the integral equation of `z' = a z` from `(t, x - x')`.
  have heq (r : ℝ) (hr : r ∈ Icc t s) :
      y r - y' r = ODE.picard (fun _ z ↦ a • z) t (x - x') (fun ρ ↦ y ρ - y' ρ) r := by
    rw [ODE.picard_apply, hy.eq_integral r (hsub hr), hy'.eq_integral r (hsub hr),
      add_sub_add_comm, ← intervalIntegral.integral_sub (hy.intervalIntegrable_f ht (hsub hr))
        (hy'.intervalIntegrable_f ht (hsub hr))]
    refine congrArg _ (intervalIntegral.integral_congr fun ρ _ ↦ ?_)
    simp only [hf _ _ (hy.mem ρ), smul_sub, add_sub_add_right_eq_sub]
  have hderiv : ∀ r ∈ uIcc t s,
      HasDerivWithinAt (fun ρ ↦ y ρ - y' ρ) (a • (y r - y' r)) (uIcc t s) r := by
    rw [uIcc_of_le hs.1]
    exact fun r hr ↦ (ODE.hasDerivWithinAt_picard_Icc (f := fun _ z ↦ a • z) (u := univ)
      ⟨le_rfl, hs.1⟩ (by fun_prop) ((hy.continuousOn.sub hy'.continuousOn).mono hsub)
      (fun _ _ ↦ mem_univ _) (x - x') hr).congr_of_mem heq hr
  rw [eq_exp_smul_of_hasDerivWithinAt_smul hderiv, hy.apply_initial ht.2, hy'.apply_initial ht.2]

/-- If `‖f(x, u)‖ ≤ M` for all `x` and `u ∈ U`, an admissible pair from `(t, x)` satisfies
`‖y s - x‖ ≤ M (s - t)` on `[t, T]`. -/
theorem norm_sub_le_mul {M : ℝ} (hM : ∀ x, ∀ u ∈ P.U, ‖P.f x u‖ ≤ M)
    (h : P.IsAdmissiblePair t x α y) {s : ℝ} (hs : s ∈ Icc t P.T) : ‖y s - x‖ ≤ M * (s - t) := by
  rw [h.eq_integral s hs, add_sub_cancel_left, ← abs_of_nonneg (sub_nonneg.2 hs.1)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r _ ↦ hM _ _ (h.mem r)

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
  · have hd := TauCeti.intervalIntegral.ae_hasDerivAt_of_forall_eq_add_integral ht y
      (h.intervalIntegrable_f ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩) fun s hs ↦ by
        rw [h.apply_initial ht]; exact h.eq_integral s hs
    rw [ae_restrict_iff' measurableSet_Icc] at hd
    filter_upwards [hd] with s hs hsI using hs (Ioo_subset_Icc_self hsI)
  · exact ae_of_all _ fun s hs ↦ absurd (hs.1.trans hs.2) ht.not_gt

end IsAdmissiblePair

/-- If `f(·, u)` is `K`-Lipschitz for every `u ∈ U`, two admissible pairs from `(t, x)` whose
controls agree almost everywhere on `(t, τ]`, with `τ ≤ T`, have trajectories that agree on
`[t, τ]`. -/
theorem eqOn_of_isAdmissiblePair_of_ae_eq (hK : ∀ u ∈ P.U, LipschitzWith K (fun x ↦ P.f x u))
    (h : P.IsAdmissiblePair t x α y) (h' : P.IsAdmissiblePair t x β y') {τ : ℝ} (hτ : τ ≤ P.T)
    (hαβ : α =ᵐ[volume.restrict (Ioc t τ)] β) : EqOn y y' (Icc t τ) := fun s hs ↦ by
  simpa [sub_eq_zero] using h.norm_sub_le_exp_mul_of_ae_eq hK h' hτ hαβ hs

/-- Uniqueness of trajectories: if `f(·, u)` is `K`-Lipschitz for every `u ∈ U`, two admissible
pairs with the same control and the same initial data have trajectories that agree on `[t, T]`. -/
theorem eqOn_of_isAdmissiblePair (hK : ∀ u ∈ P.U, LipschitzWith K (fun x ↦ P.f x u))
    (h : P.IsAdmissiblePair t x α y) (h' : P.IsAdmissiblePair t x α y') :
    EqOn y y' (Icc t P.T) :=
  eqOn_of_isAdmissiblePair_of_ae_eq hK h h' le_rfl .rfl

end TauCeti.ControlProblem
