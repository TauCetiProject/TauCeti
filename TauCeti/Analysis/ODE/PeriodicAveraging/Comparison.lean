/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicAveraging.BoundedCorrector
public import TauCeti.Analysis.ODE.PeriodicAveraging.Corrector
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Topology.Algebra.Monoid

/-!
# First-order periodic averaging

Let `f : ℝ → E → E` be a jointly continuous field on a real Banach space, `P`-periodic in time,
with `‖f‖ ≤ M` and a jointly continuous state derivative `Df` with `‖Df‖ ≤ L`. This file compares a
solution `x` of the fast equation `x′ = f (α + t / ε) x` with a solution `z` of the averaged
equation `z′ = averagedField P f z`. If `x 0 = z 0`, then on every bounded time interval they stay
within `O(ε)` of each other, with an explicit constant that depends on neither the phase `α` nor
the initial value. An initial mismatch `‖x 0 - z 0‖ ≤ δ` adds at most `δ * exp (L * H)` for
`|t| ≤ H`.

The averaged solution is first moved to the corrected trajectory
`t ↦ z t + ε • U (t / ε) (z t)`, where `U` is `PeriodicAveraging.corrector` of the phase-shifted
field. The corrected trajectory solves the fast equation up to a residual `4 * ε * P * L * M`. The
comparison is the case `K = 2 * P * M`, `J = 2 * P * L` of the bounds for an arbitrary bounded
corrector in `TauCeti.Analysis.ODE.PeriodicAveraging.BoundedCorrector`.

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

/-- A phase shift does not change the average of a periodic field, so the corrector of `f` started
at the phase `α` has time derivative `f (α + τ) x - averagedField P f x`. -/
private theorem hasDerivAt_corrector_comp_add_left [CompleteSpace E]
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P) (α τ : ℝ) (x : E) :
    HasDerivAt (corrector P (fun σ => f (α + σ)) · x) (f (α + τ) x - averagedField P f x) τ := by
  rw [← hp.averagedField_comp_add_left α]
  exact hasDerivAt_corrector P ((hf.uncurry_comp_add_left α).uncurry_right x) τ

/-- The corrector of `f` started at the phase `α` has as state derivative the corrector of `Df`
started at the phase `α`. -/
private theorem hasFDerivAt_corrector_comp_add_left (P : ℝ) (hf : Continuous (Function.uncurry f))
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (α τ : ℝ) (x : E) :
    HasFDerivAt (corrector P (fun σ => f (α + σ)) τ) (corrector P (fun σ => Df (α + σ)) τ x) x :=
  hasFDerivAt_corrector P
    (fun y s => ((hf.uncurry_comp_add_left α).uncurry_right y).intervalIntegrable 0 s)
    (fun σ => hderiv (α + σ)) (hDf.uncurry_comp_add_left α) τ x

/-- If `‖f‖ ≤ M`, the corrector of `f` started at the phase `α` is bounded by `2 * P * M`. -/
private theorem norm_corrector_comp_add_left_le (hP : 0 < P) (hf : Continuous (Function.uncurry f))
    (hp : Function.Periodic f P) (hM : ∀ τ x, ‖f τ x‖ ≤ M) (α τ : ℝ) (x : E) :
    ‖corrector P (fun σ => f (α + σ)) τ x‖ ≤ 2 * P * M :=
  norm_corrector_le hP (hp.const_add α)
    (((hf.uncurry_comp_add_left α).uncurry_right x).intervalIntegrable 0 P)
    (fun s => hM (α + s) x) τ

/-- If `‖Df‖ ≤ L`, the state derivative of the corrector of `f` started at the phase `α` is bounded
by `2 * P * L`. -/
private theorem norm_corrector_comp_add_left_le_of_hasFDerivAt (hP : 0 < P)
    (hp : Function.Periodic f P) (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x)
    (hDf : Continuous (Function.uncurry Df)) (hL : ∀ τ x, ‖Df τ x‖ ≤ L) (α τ : ℝ) (x : E) :
    ‖corrector P (fun σ => Df (α + σ)) τ x‖ ≤ 2 * P * L :=
  norm_corrector_le_of_hasFDerivAt hP (hp.const_add α) (fun σ => hderiv (α + σ))
    (((hDf.uncurry_comp_add_left α).uncurry_right x).intervalIntegrable 0 P)
    (fun s => hL (α + s) x) τ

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
        ε • corrector P (fun τ => Df (α + τ)) (t / ε) (z t) (averagedField P f (z t))) s t :=
  hasDerivWithinAt_correctedTrajectory (f := fun τ => f (α + τ))
    (hf.uncurry_comp_add_left α) (continuous_averagedField hf)
    (continuous_corrector P (hDf.uncurry_comp_add_left α))
    (hasDerivAt_corrector_comp_add_left hf hp α)
    (hasFDerivAt_corrector_comp_add_left P hf hderiv hDf α) hε hz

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
  refine (norm_add_smul_sub_correctedTrajectory_le (f := fun τ => f (α + τ))
    (fun τ => lipschitzWith_of_norm_hasFDerivAt_le (hderiv (α + τ)) (hL (α + τ)))
    (fun x => norm_averagedField_le (hM · x)) (norm_corrector_comp_add_left_le hP hf hp hM α)
    (norm_corrector_comp_add_left_le_of_hasFDerivAt hP hp hderiv hDf hL α) hε z t).trans_eq ?_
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
  have hres : ε * (L * (2 * P * M) + 2 * P * L * M) = 4 * ε * P * L * M := by ring
  rw [← hres]
  refine (norm_sub_le_mul_add_gronwallBound_abs_of_corrector (f := fun τ => f (α + τ))
    (hf.uncurry_comp_add_left α) (continuous_averagedField hf)
    (continuous_corrector P (hDf.uncurry_comp_add_left α))
    (hasDerivAt_corrector_comp_add_left hf hp α)
    (hasFDerivAt_corrector_comp_add_left P hf hderiv hDf α) (corrector_zero P _)
    (fun τ => lipschitzWith_of_norm_hasFDerivAt_le (hderiv (α + τ)) (hL (α + τ)))
    (fun x => norm_averagedField_le (hM · x)) (norm_corrector_comp_add_left_le hP hf hp hM α)
    (norm_corrector_comp_add_left_le_of_hasFDerivAt hP hp hderiv hDf hL α)
    hε h₀ hx hz hδ ht).trans_eq ?_
  ring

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
  refine (norm_sub_le_mul_exp_add_mul_of_corrector (f := fun τ => f (α + τ))
    (hf.uncurry_comp_add_left α) (continuous_averagedField hf)
    (continuous_corrector P (hDf.uncurry_comp_add_left α))
    (hasDerivAt_corrector_comp_add_left hf hp α)
    (hasFDerivAt_corrector_comp_add_left P hf hderiv hDf α) (corrector_zero P _)
    (fun τ => lipschitzWith_of_norm_hasFDerivAt_le (hderiv (α + τ)) (hL (α + τ)))
    (fun x => norm_averagedField_le (hM · x)) (norm_corrector_comp_add_left_le hP hf hp hM α)
    (norm_corrector_comp_add_left_le_of_hasFDerivAt hP hp hderiv hDf hL α)
    hε h₀ hx hz hδ ht htH).trans_eq ?_
  ring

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
