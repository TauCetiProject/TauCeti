/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.ODE.PeriodicAveraging.BoundedCorrector
public import TauCeti.Analysis.ODE.PeriodicAveraging.Corrector
import Mathlib.Analysis.ODE.Transform
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.Gronwall.Discrete

/-!
# First-order periodic averaging

Let `f : ℝ → E → E` be a jointly continuous field on a real Banach space, `P`-periodic in time,
with `‖f‖ ≤ M` and a jointly continuous state derivative `Df` with `‖Df‖ ≤ L`. This file compares a
solution `x` of the fast equation `x′ = f (α + t / ε) x` with a solution `z` of the averaged
equation `z′ = averagedField P f z`: on every bounded time interval they stay within `O(ε)` of each
other, with an explicit constant that depends on neither the phase `α` nor the initial value.

The averaged solution is first moved to the corrected trajectory
`t ↦ z t + ε • U (t / ε) (z t)`, where `U` is `PeriodicAveraging.corrector` of the phase-shifted
field. The corrected trajectory solves the fast equation up to a residual `4 * ε * P * L * M`, and
Grönwall's inequality does the rest.

## Main results

* `PeriodicAveraging.hasDerivWithinAt_correctedTrajectory_corrector` and
  `PeriodicAveraging.norm_add_smul_sub_correctedTrajectory_corrector_le`: the velocity of the
  corrected trajectory, and the bound `4 * ε * P * L * M` for its residual in the fast equation.
* `PeriodicAveraging.norm_sub_le_mul_add_gronwallBound_of_averagedField`: the comparison
  `‖x t - z t‖ ≤ 2 * ε * P * M + gronwallBound δ L (4 * ε * P * L * M) |t|` on any interval
  containing `0`, where `δ` bounds the initial distance.
* `PeriodicAveraging.norm_sub_le_mul_exp_add_mul_of_averagedField`: the explicit bound
  `δ * exp (L * H) + ε * (2 * P * M + 4 * P * L * M * H * exp (L * H))` for `|t| ≤ H`.
* `PeriodicAveraging.norm_sub_le_mul_of_averagedField`: **the first-order averaging theorem**, the
  bound `ε * (2 * P * M + 4 * P * L * M * H * exp (L * H))` for equal initial values.
* `PeriodicAveraging.isBigO_sub_of_averagedField`: the resulting `O(ε)` statement, uniform over
  families of phases and initial values.

## References

* J. A. Sanders, F. Verhulst and J. Murdock, *Averaging Methods in Nonlinear Dynamical Systems*,
  second edition, Springer, 2007, §2.8 (Theorem 2.8.1 and Lemma 2.8.4). The constants here are
  computed from the global bounds `M` and `L`.
-/

public section

open Asymptotics Filter Set Real
open scoped NNReal Topology

namespace TauCeti.PeriodicAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P M : ℝ} {L : ℝ≥0} {f : ℝ → E → E} {Df : ℝ → E → E →L[ℝ] E}

/-- The state derivative of a time-periodic field is time-periodic. -/
private theorem periodic_of_hasFDerivAt (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) : Function.Periodic Df P := fun τ =>
  funext fun x => (hp τ ▸ hderiv (τ + P) x).unique (hderiv τ x)

/-- Let `z` solve the averaged equation `z′ = averagedField P f z`, and let `U` be the corrector of
the field `f` started at the phase `α`. The corrected trajectory `t ↦ z t + ε • U (t / ε) (z t)`
has velocity `f (α + t / ε) (z t) + ε • DU (t / ε) (z t) (averagedField P f (z t))`, where `DU` is
the corrector of the state derivative of `f` started at the phase `α`. -/
theorem hasDerivWithinAt_correctedTrajectory_corrector [CompleteSpace E]
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (α : ℝ) {ε : ℝ} (hε : ε ≠ 0) {z : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (averagedField P f (z t)) s t) :
    HasDerivWithinAt (correctedTrajectory (corrector P fun τ => f (α + τ)) ε z)
      (f (α + t / ε) (z t) +
        ε • corrector P (fun τ => Df (α + τ)) (t / ε) (z t) (averagedField P f (z t))) s t := by
  have hfα : Continuous (Function.uncurry fun τ => f (α + τ)) :=
    hf.comp (f := fun p : ℝ × E => (α + p.1, p.2)) (by fun_prop)
  have hDfα : Continuous (Function.uncurry fun τ => Df (α + τ)) :=
    hDf.comp (f := fun p : ℝ × E => (α + p.1, p.2)) (by fun_prop)
  refine hasDerivWithinAt_correctedTrajectory (f := fun τ => f (α + τ)) hfα
    (continuous_averagedField hf) (continuous_corrector P hDfα) (fun τ x => ?_)
    (hasFDerivAt_corrector P (fun x τ => (hfα.uncurry_right x).intervalIntegrable 0 τ)
      (fun τ => hderiv (α + τ)) hDfα) hε hz
  rw [← averagedField_comp_add_left hp α]
  exact hasDerivAt_corrector P (hfα.uncurry_right x) τ

/-- The corrected trajectory built from any curve `z` and the corrector of the field `f` started at
the phase `α` solves the fast equation `y′ = f (α + t / ε) y` up to a residual of norm at most
`4 * ε * P * L * M`, if its velocity is the one given by
`PeriodicAveraging.hasDerivWithinAt_correctedTrajectory_corrector`. -/
theorem norm_add_smul_sub_correctedTrajectory_corrector_le (hP : 0 < P)
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L) (α : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (z : ℝ → E) (t : ℝ) :
    ‖f (α + t / ε) (z t) +
        ε • corrector P (fun τ => Df (α + τ)) (t / ε) (z t) (averagedField P f (z t)) -
        f (α + t / ε) (correctedTrajectory (corrector P fun τ => f (α + τ)) ε z t)‖ ≤
      4 * ε * P * L * M := by
  have hfα : Continuous (Function.uncurry fun τ => f (α + τ)) :=
    hf.comp (f := fun p : ℝ × E => (α + p.1, p.2)) (by fun_prop)
  have hDfα : Continuous (Function.uncurry fun τ => Df (α + τ)) :=
    hDf.comp (f := fun p : ℝ × E => (α + p.1, p.2)) (by fun_prop)
  refine (norm_add_smul_sub_correctedTrajectory_le (f := fun τ => f (α + τ))
    (fun τ => lipschitzWith_of_norm_hasFDerivAt_le (hderiv (α + τ)) (hL (α + τ)))
    (fun x => norm_averagedField_le (hM · x))
    (fun τ x => norm_corrector_le hP (hp.const_add α) ((hfα.uncurry_right x).intervalIntegrable 0 P)
      (fun s => hM (α + s) x) τ)
    (fun τ x => norm_corrector_le hP ((periodic_of_hasFDerivAt hp hderiv).const_add α)
      ((hDfα.uncurry_right x).intervalIntegrable 0 P) (fun s => hL (α + s) x) τ)
    hε z t).trans_eq ?_
  ring

/-- The forward half of the comparison theorem, at phase zero. -/
private theorem norm_sub_le_forward [CompleteSpace E] (hP : 0 < P)
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L) {ε T δ : ℝ} (hε : 0 < ε) {x z : ℝ → E}
    (hx : IsIntegralCurveOn x (fun t => f (t / ε)) (Icc 0 T))
    (hz : IsIntegralCurveOn z (fun _ => averagedField P f) (Icc 0 T)) (hδ : ‖x 0 - z 0‖ ≤ δ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖x t - z t‖ ≤ 2 * ε * P * M + gronwallBound δ L (4 * ε * P * L * M) t := by
  have hright {y : ℝ → E} {v : ℝ → E → E} (hy : IsIntegralCurveOn y v (Icc 0 T)) :
      ∀ t ∈ Ico 0 T, HasDerivWithinAt y (v t (y t)) (Ici t) t := fun t ht =>
    (hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hint (x : E) := (hf.uncurry_right x).intervalIntegrable (μ := MeasureTheory.volume) 0
  have h := norm_sub_le_mul_add_gronwallBound_of_corrector hf (continuous_averagedField hf)
    (continuous_corrector P hDf) (fun τ x => hasDerivAt_corrector P (hf.uncurry_right x) τ)
    (hasFDerivAt_corrector P hint hderiv hDf) (corrector_zero P f)
    (fun τ => lipschitzWith_of_norm_hasFDerivAt_le (hderiv τ) (hL τ))
    (fun x => norm_averagedField_le (hM · x))
    (fun τ x => norm_corrector_le hP hp (hint x P) (hM · x) τ)
    (fun τ x => norm_corrector_le hP (periodic_of_hasFDerivAt hp hderiv)
      ((hDf.uncurry_right x).intervalIntegrable 0 P) (hL · x) τ)
    hε hx.continuousOn (hright hx) hz.continuousOn (hright hz) hδ t ht
  convert h using 2
  · ring
  · congr 1
    ring

/-- **Comparison with the averaged equation.** Let `f` be jointly continuous and `P`-periodic in
time, with `‖f‖ ≤ M` and a jointly continuous state derivative `Df` with `‖Df‖ ≤ L`. On an interval
`[a, b]` containing `0`, let `x` solve the fast equation `x′ = f (α + t / ε) x` and let `z` solve
the averaged equation `z′ = averagedField P f z`, with `‖x 0 - z 0‖ ≤ δ`. Then
`‖x t - z t‖ ≤ 2 * ε * P * M + gronwallBound δ L (4 * ε * P * L * M) |t|` on `[a, b]`, for every
`ε > 0` and every phase `α`. -/
theorem norm_sub_le_mul_add_gronwallBound_of_averagedField [CompleteSpace E] (hP : 0 < P)
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L) {α ε a b δ : ℝ} (hε : 0 < ε)
    (h₀ : 0 ∈ Icc a b) {x z : ℝ → E}
    (hx : IsIntegralCurveOn x (fun t => f (α + t / ε)) (Icc a b))
    (hz : IsIntegralCurveOn z (fun _ => averagedField P f) (Icc a b)) (hδ : ‖x 0 - z 0‖ ≤ δ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖x t - z t‖ ≤ 2 * ε * P * M + gronwallBound δ L (4 * ε * P * L * M) |t| := by
  have hfα : Continuous (Function.uncurry fun τ => f (α + τ)) :=
    hf.comp (f := fun p : ℝ × E => (α + p.1, p.2)) (by fun_prop)
  have hDfα : Continuous (Function.uncurry fun τ => Df (α + τ)) :=
    hDf.comp (f := fun p : ℝ × E => (α + p.1, p.2)) (by fun_prop)
  rcases le_total 0 t with ht₀ | ht₀
  · rw [abs_of_nonneg ht₀]
    refine norm_sub_le_forward hP hfα (hp.const_add α) (fun τ => hderiv (α + τ)) hDfα
      (fun τ => hM (α + τ)) (fun τ => hL (α + τ)) hε (hx.mono (Icc_subset_Icc_left h₀.1)) ?_ hδ
      ⟨ht₀, ht.2⟩
    rw [averagedField_comp_add_left hp α]
    exact hz.mono (Icc_subset_Icc_left h₀.1)
  -- Backward in time, reverse both curves: they solve the equations of the field
  -- `τ ↦ -f (α - τ)`, which satisfies the same hypotheses and has averaged field
  -- `-averagedField P f`.
  have hpα : Function.Periodic (fun τ => f (α + τ)) P := hp.const_add α
  have hneg : Continuous fun p : ℝ × E => (-p.1, p.2) := by fun_prop
  have hsub : Icc 0 (-a) ⊆ {s | s * -1 ∈ Icc a b} := fun s hs => by
    simp only [mem_ofPred_eq, mul_neg_one, mem_Icc]
    exact ⟨by linarith [hs.2], by linarith [hs.1, h₀.2]⟩
  have h := norm_sub_le_forward (f := -fun τ => f (α + -τ)) (Df := -fun τ => Df (α + -τ))
    (x := x ∘ (· * -1)) (z := z ∘ (· * -1)) (T := -a) (t := -t) (δ := δ) hP
    (hfα.comp hneg).neg (fun τ => by simpa [sub_eq_add_neg] using hp.const_sub α τ)
    (fun τ x => (hderiv (α + -τ) x).neg) (hDfα.comp hneg).neg
    (fun τ x => (norm_neg _).trans_le (hM (α + -τ) x))
    (fun τ x => (norm_neg _).trans_le (hL (α + -τ) x)) hε ?_ ?_ (by simpa using hδ)
    ⟨neg_nonneg.2 ht₀, neg_le_neg ht.1⟩
  · simpa [abs_of_nonpos ht₀] using h
  · convert (hx.comp_mul (-1)).mono hsub using 1
    funext s y
    simp [neg_div]
  · rw [averagedField_neg, averagedField_comp_neg hpα, averagedField_comp_add_left hp α]
    convert (hz.comp_mul (-1)).mono hsub using 1
    funext s y
    simp

/-- **Explicit averaging bound with initial mismatch.** Under the hypotheses of
`PeriodicAveraging.norm_sub_le_mul_add_gronwallBound_of_averagedField`, for `|t| ≤ H`,
`‖x t - z t‖ ≤ δ * exp (L * H) + ε * (2 * P * M + 4 * P * L * M * H * exp (L * H))`. -/
theorem norm_sub_le_mul_exp_add_mul_of_averagedField [CompleteSpace E] (hP : 0 < P)
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L) {α ε a b δ H : ℝ} (hε : 0 < ε)
    (h₀ : 0 ∈ Icc a b) {x z : ℝ → E}
    (hx : IsIntegralCurveOn x (fun t => f (α + t / ε)) (Icc a b))
    (hz : IsIntegralCurveOn z (fun _ => averagedField P f) (Icc a b)) (hδ : ‖x 0 - z 0‖ ≤ δ)
    {t : ℝ} (ht : t ∈ Icc a b) (htH : |t| ≤ H) :
    ‖x t - z t‖ ≤
      δ * exp (L * H) + ε * (2 * P * M + 4 * P * L * M * H * exp (L * H)) := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hH : 0 ≤ H := (abs_nonneg t).trans htH
  have hr : 0 ≤ 4 * ε * P * L * M := by positivity
  have hexp : exp (L * |t|) ≤ exp (L * H) := by gcongr
  have hg : gronwallBound δ L (4 * ε * P * L * M) |t| ≤
      4 * ε * P * L * M * H * exp (L * H) + δ * exp (L * H) := by
    rw [← zero_add δ, gronwallBound_add_δ, zero_add]
    refine add_le_add ((gronwallBound_zero_le_mul_exp L.coe_nonneg hr).trans ?_) ?_ <;> gcongr
  have h := norm_sub_le_mul_add_gronwallBound_of_averagedField hP hf hp hderiv hDf hM hL hε h₀
    hx hz hδ ht
  linarith

/-- **First-order averaging theorem.** Let `f` be jointly continuous and `P`-periodic in time, with
`‖f‖ ≤ M` and a jointly continuous state derivative `Df` with `‖Df‖ ≤ L`. On an interval `[a, b]`
containing `0`, let `x` solve `x′ = f (α + t / ε) x` and let `z` solve the averaged equation
`z′ = averagedField P f z`, with `x 0 = z 0`. Then
`‖x t - z t‖ ≤ ε * (2 * P * M + 4 * P * L * M * H * exp (L * H))` for `t ∈ [a, b]` with `|t| ≤ H`.
The constant is independent of `ε > 0`, of the phase `α` and of the initial value. -/
theorem norm_sub_le_mul_of_averagedField [CompleteSpace E] (hP : 0 < P)
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L) {α ε a b H : ℝ} (hε : 0 < ε)
    (h₀ : 0 ∈ Icc a b) {x z : ℝ → E}
    (hx : IsIntegralCurveOn x (fun t => f (α + t / ε)) (Icc a b))
    (hz : IsIntegralCurveOn z (fun _ => averagedField P f) (Icc a b)) (hxz : x 0 = z 0)
    {t : ℝ} (ht : t ∈ Icc a b) (htH : |t| ≤ H) :
    ‖x t - z t‖ ≤ ε * (2 * P * M + 4 * P * L * M * H * exp (L * H)) := by
  simpa using norm_sub_le_mul_exp_add_mul_of_averagedField hP hf hp hderiv hDf hM hL hε h₀ hx hz
    (δ := 0) (by rw [hxz, sub_self, norm_zero]) ht htH

/-- **Uniform `O(ε)` averaging.** Let `f` be jointly continuous and `P`-periodic in time, bounded,
with a bounded jointly continuous state derivative. For small `ε > 0` and every index `i`, let
`x ε i` solve the fast equation `x′ = f (α ε i + t / ε) x` and `z ε i` the averaged equation on
`[a, b]`, which contains `0`, with equal initial values. Then `x ε i t - z ε i t = O(ε)` as `ε`
tends to `0` from above, uniformly in `i` and in `t ∈ [a, b]`. Indexing by phases and initial
values gives uniformity in both. -/
theorem isBigO_sub_of_averagedField [CompleteSpace E] {ι : Type*} (hP : 0 < P)
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L) {α : ℝ → ι → ℝ} {a b : ℝ}
    (h₀ : 0 ∈ Icc a b) {x z : ℝ → ι → ℝ → E}
    (hx : ∀ᶠ ε in 𝓝[>] 0, ∀ i,
      IsIntegralCurveOn (x ε i) (fun t => f (α ε i + t / ε)) (Icc a b))
    (hz : ∀ᶠ ε in 𝓝[>] 0, ∀ i, IsIntegralCurveOn (z ε i) (fun _ => averagedField P f) (Icc a b))
    (hxz : ∀ᶠ ε in 𝓝[>] 0, ∀ i, x ε i 0 = z ε i 0) :
    (fun p : ℝ × ι × ℝ => x p.1 p.2.1 p.2.2 - z p.1 p.2.1 p.2.2)
      =O[𝓝[>] 0 ×ˢ (⊤ ×ˢ 𝓟 (Icc a b))] fun p => p.1 := by
  set H := max |a| |b|
  refine .of_bound (2 * P * M + 4 * P * L * M * H * exp (L * H)) ?_
  have hev := hx.and (hz.and (hxz.and self_mem_nhdsWithin))
  filter_upwards [hev.prod_mk (tendsto_snd.eventually (mem_principal_self (Icc a b)) :
    ∀ᶠ q : ι × ℝ in ⊤ ×ˢ 𝓟 (Icc a b), q.2 ∈ Icc a b)]
    with ⟨ε, i, t⟩ ⟨⟨hx, hz, hxz, hε⟩, ht⟩
  rw [Real.norm_of_nonneg (le_of_lt hε), mul_comm]
  exact norm_sub_le_mul_of_averagedField hP hf hp hderiv hDf hM hL hε h₀ (hx i) (hz i) (hxz i) ht
    (abs_le_max_abs_abs ht.1 ht.2)

end TauCeti.PeriodicAveraging
