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

The comparison is stable under perturbations of the fast equation. It holds for every curve `x`
with a derivative on the interval whose residual `‖x′ t - f (α + t / ε) (x t)‖` is at most `r`, and
the residual adds at most `r * H * exp (L * H)`. Nothing else is asked of the residual: `x` may
solve a perturbed equation whose perturbation is neither continuous nor Lipschitz. As `ε` tends to
`0`, the error tends to `0` uniformly if the residual and the initial mismatch do, and is `O(ε)` if
both are. The initial mismatch has to be controlled as well: for `f = 0` the constant curves `1` and
`0` solve the fast and the averaged equation exactly, at distance `1`.

The bounds are the ones for an arbitrary bounded corrector,
`PeriodicAveraging.norm_sub_le_mul_add_gronwallBound_abs_of_corrector_of_norm_residual_le` and
`PeriodicAveraging.norm_sub_le_mul_exp_add_mul_of_corrector_of_norm_residual_le`, applied to the
field `τ ↦ f (α + τ)` started at the phase `α` and to its `PeriodicAveraging.corrector`, which is
bounded by `2 * P * M` and has state derivative bounded by `2 * P * L`. With these constants the
bound `ε * (L * K + J * M)` for the residual of the corrected trajectory in the fast equation is
`4 * ε * P * L * M`.

## Main results

* `PeriodicAveraging.norm_sub_le_mul_add_gronwallBound_of_averagedField_of_norm_residual_le`: the
  comparison `‖x t - z t‖ ≤ 2 * ε * P * M + gronwallBound δ L (4 * ε * P * L * M + r) |t|` for a
  curve `x` with residual at most `r` in the fast equation.
* `PeriodicAveraging.norm_sub_le_mul_exp_add_mul_of_averagedField_of_norm_residual_le`: the explicit
  bound `(δ + r * H) * exp (L * H) + ε * (2 * P * M + 4 * P * L * M * H * exp (L * H))` for
  `|t| ≤ H`.
* `PeriodicAveraging.norm_sub_le_mul_add_gronwallBound_of_averagedField`: the comparison
  `‖x t - z t‖ ≤ 2 * ε * P * M + gronwallBound δ L (4 * ε * P * L * M) |t|` on any interval
  containing `0`, where `δ` bounds the initial distance.
* `PeriodicAveraging.norm_sub_le_mul_exp_add_mul_of_averagedField`: the explicit bound
  `δ * exp (L * H) + ε * (2 * P * M + 4 * P * L * M * H * exp (L * H))` for `|t| ≤ H`.
* `PeriodicAveraging.norm_sub_le_mul_of_averagedField`: **the first-order averaging theorem**, the
  bound `ε * (2 * P * M + 4 * P * L * M * H * exp (L * H))` for equal initial values.
* `PeriodicAveraging.isBigO_sub_of_averagedField_of_norm_residual_le`: the error is
  `O(ε + r ε + δ ε)` for residuals `r ε` and initial mismatches `δ ε`, uniformly over families of
  phases and initial values.
* `PeriodicAveraging.tendsto_sub_of_averagedField_of_tendsto_residual` and
  `PeriodicAveraging.isBigO_sub_of_averagedField_of_isBigO_residual`: the error tends to `0`,
  respectively is `O(ε)`, if the residuals and the initial mismatches tend to `0`, respectively are
  `O(ε)`.
* `PeriodicAveraging.isBigO_sub_of_averagedField`: the `O(ε)` statement for exact solutions with
  equal initial values.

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

/-- The corrector `U` of the field `f` started at a phase `α`, whose state derivative `DU` is the
corrector of `Df` started at `α`, satisfies the hypotheses of the comparison theorems for a bounded
corrector, for the fast field `τ ↦ f (α + τ)` and the slow field `averagedField P f`, with the
bounds `‖U‖ ≤ 2 * P * M` and `‖DU‖ ≤ 2 * P * L`. -/
private theorem corrector_comp_add_left_spec [CompleteSpace E] (hP : 0 < P)
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L) (α : ℝ) :
    Continuous (Function.uncurry fun τ => f (α + τ)) ∧ Continuous (averagedField P f) ∧
      Continuous (Function.uncurry (corrector P fun τ => Df (α + τ))) ∧
      (∀ τ x, HasDerivAt (corrector P (fun s => f (α + s)) · x)
        (f (α + τ) x - averagedField P f x) τ) ∧
      (∀ τ x, HasFDerivAt (corrector P (fun s => f (α + s)) τ)
        (corrector P (fun s => Df (α + s)) τ x) x) ∧
      (∀ x, corrector P (fun s => f (α + s)) 0 x = 0) ∧
      (∀ τ, LipschitzWith L (f (α + τ))) ∧ (∀ x, ‖averagedField P f x‖ ≤ M) ∧
      (∀ τ x, ‖corrector P (fun s => f (α + s)) τ x‖ ≤ 2 * P * M) ∧
      ∀ τ x, ‖corrector P (fun s => Df (α + s)) τ x‖ ≤ 2 * P * L :=
  ⟨hf.uncurry_comp_add_left α, continuous_averagedField hf,
    continuous_corrector P (hDf.uncurry_comp_add_left α),
    fun τ x => hp.hasDerivAt_corrector_comp_add_left (hf.uncurry_right x) α τ,
    hasFDerivAt_corrector_comp_add_left P
      (fun x τ => (hf.uncurry_right x).intervalIntegrable α τ) hderiv hDf,
    corrector_zero P _,
    fun τ => lipschitzWith_of_norm_hasFDerivAt_le (hderiv (α + τ)) (hL (α + τ)),
    fun x => norm_averagedField_le (hM · x),
    fun τ x => norm_corrector_comp_add_left_le hP hp
      ((hf.uncurry_right x).intervalIntegrable 0 P) (hM · x) α τ,
    fun τ x => norm_corrector_comp_add_left_le_of_hasFDerivAt hP hp hderiv
      ((hDf.uncurry_right x).intervalIntegrable 0 P) (hL · x) α τ⟩

/-- **Comparison of an approximate solution with the averaged equation.** Let `f` be jointly
continuous and `P`-periodic in time, with `‖f‖ ≤ M` and a jointly continuous state derivative `Df`
with `‖Df‖ ≤ L`. On an interval `[a, b]` containing `0`, let `x` have velocity `x'` with
`‖x' t - f (α + t / ε) (x t)‖ ≤ r`, and let `z` solve the averaged equation
`z′ = averagedField P f z`, with `‖x 0 - z 0‖ ≤ δ`. Then
`‖x t - z t‖ ≤ 2 * ε * P * M + gronwallBound δ L (4 * ε * P * L * M + r) |t|` on `[a, b]`, for every
`ε > 0` and every phase `α`. -/
theorem norm_sub_le_mul_add_gronwallBound_of_averagedField_of_norm_residual_le [CompleteSpace E]
    (hP : 0 < P) (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L) {α ε a b δ r : ℝ}
    (hε : 0 < ε) (h₀ : 0 ∈ Icc a b) {x x' z : ℝ → E}
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t)
    (hr : ∀ t ∈ Icc a b, ‖x' t - f (α + t / ε) (x t)‖ ≤ r)
    (hz : IsIntegralCurveOn z (fun _ => averagedField P f) (Icc a b)) (hδ : ‖x 0 - z 0‖ ≤ δ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖x t - z t‖ ≤ 2 * ε * P * M + gronwallBound δ L (4 * ε * P * L * M + r) |t| := by
  obtain ⟨hfα, hF, hDU, hUt, hUx, hU₀, hfL, hFM, hUK, hUJ⟩ :=
    corrector_comp_add_left_spec hP hf hp hderiv hDf hM hL α
  have hres : ε * (L * (2 * P * M) + 2 * P * L * M) = 4 * ε * P * L * M := by ring
  rw [← hres]
  refine (norm_sub_le_mul_add_gronwallBound_abs_of_corrector_of_norm_residual_le
    (f := fun τ => f (α + τ)) (U := corrector P fun τ => f (α + τ)) hfα hF hDU hUt hUx hU₀ hfL hFM
    hUK hUJ hε h₀ hx hr hz hδ ht).trans_eq ?_
  ring

/-- **Explicit averaging bound for an approximate solution.** Under the hypotheses of
`PeriodicAveraging.norm_sub_le_mul_add_gronwallBound_of_averagedField_of_norm_residual_le`, for
`|t| ≤ H`, `‖x t - z t‖` is at most
`(δ + r * H) * exp (L * H) + ε * (2 * P * M + 4 * P * L * M * H * exp (L * H))`. -/
theorem norm_sub_le_mul_exp_add_mul_of_averagedField_of_norm_residual_le [CompleteSpace E]
    (hP : 0 < P) (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L) {α ε a b δ r H : ℝ}
    (hε : 0 < ε) (h₀ : 0 ∈ Icc a b) {x x' z : ℝ → E}
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t)
    (hr : ∀ t ∈ Icc a b, ‖x' t - f (α + t / ε) (x t)‖ ≤ r)
    (hz : IsIntegralCurveOn z (fun _ => averagedField P f) (Icc a b)) (hδ : ‖x 0 - z 0‖ ≤ δ)
    {t : ℝ} (ht : t ∈ Icc a b) (htH : |t| ≤ H) :
    ‖x t - z t‖ ≤
      (δ + r * H) * exp (L * H) + ε * (2 * P * M + 4 * P * L * M * H * exp (L * H)) := by
  obtain ⟨hfα, hF, hDU, hUt, hUx, hU₀, hfL, hFM, hUK, hUJ⟩ :=
    corrector_comp_add_left_spec hP hf hp hderiv hDf hM hL α
  refine (norm_sub_le_mul_exp_add_mul_of_corrector_of_norm_residual_le (f := fun τ => f (α + τ))
    (U := corrector P fun τ => f (α + τ)) hfα hF hDU hUt hUx hU₀ hfL hFM hUK hUJ hε h₀ hx hr hz hδ
    ht htH).trans_eq ?_
  ring

/-- **Comparison with the averaged equation.** Under the hypotheses of
`PeriodicAveraging.norm_sub_le_mul_add_gronwallBound_of_averagedField_of_norm_residual_le`, let `x`
solve the fast equation `x′ = f (α + t / ε) x` exactly. Then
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
  simpa only [add_zero] using
    norm_sub_le_mul_add_gronwallBound_of_averagedField_of_norm_residual_le hP hf hp hderiv hDf hM hL
      hε h₀ hx (r := 0) (fun s _ => by rw [sub_self, norm_zero]) hz hδ ht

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
  simpa only [zero_mul, add_zero] using
    norm_sub_le_mul_exp_add_mul_of_averagedField_of_norm_residual_le hP hf hp hderiv hDf hM hL hε h₀
      hx (r := 0) (fun s _ => by rw [sub_self, norm_zero]) hz hδ ht htH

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

/-- **Uniform averaging for approximate solutions.** Let `f` be jointly continuous and `P`-periodic
in time, bounded, with a bounded jointly continuous state derivative. For small `ε > 0` and every
index `i`, let `x ε i` have velocity `x' ε i` within `r ε` of the fast field `f (α ε i + t / ε)`
along `x ε i` on `[a, b]`, which contains `0`, and let `z ε i` solve the averaged equation there,
with initial values at distance at most `δ ε`. Then `x ε i t - z ε i t = O(ε + r ε + δ ε)` as `ε`
tends to `0` from above, uniformly in `i` and in `t ∈ [a, b]`. -/
theorem isBigO_sub_of_averagedField_of_norm_residual_le [CompleteSpace E] {ι : Type*} (hP : 0 < P)
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L) {α : ℝ → ι → ℝ} {r δ : ℝ → ℝ} {a b : ℝ}
    (h₀ : 0 ∈ Icc a b) {x x' z : ℝ → ι → ℝ → E}
    (hx : ∀ᶠ ε in 𝓝[>] 0, ∀ i, ∀ t ∈ Icc a b,
      HasDerivWithinAt (x ε i) (x' ε i t) (Icc a b) t)
    (hxr : ∀ᶠ ε in 𝓝[>] 0, ∀ i, ∀ t ∈ Icc a b, ‖x' ε i t - f (α ε i + t / ε) (x ε i t)‖ ≤ r ε)
    (hz : ∀ᶠ ε in 𝓝[>] 0, ∀ i, IsIntegralCurveOn (z ε i) (fun _ => averagedField P f) (Icc a b))
    (hxz : ∀ᶠ ε in 𝓝[>] 0, ∀ i, ‖x ε i 0 - z ε i 0‖ ≤ δ ε) :
    (fun p : ℝ × ι × ℝ => x p.1 p.2.1 p.2.2 - z p.1 p.2.1 p.2.2)
      =O[𝓝[>] 0 ×ˢ (⊤ ×ˢ 𝓟 (Icc a b))] fun p => p.1 + r p.1 + δ p.1 := by
  set H := max |a| |b|
  have : 0 ≤ H := (abs_nonneg a).trans (le_max_left _ _)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  set K := 2 * P * M + 4 * P * L * M * H * exp (L * H)
  have : 0 ≤ K := by positivity
  refine .of_bound (K + H * exp (L * H) + exp (L * H)) ?_
  have hev := hx.and (hxr.and (hz.and (hxz.and self_mem_nhdsWithin)))
  filter_upwards [hev.prod_mk (tendsto_snd.eventually (mem_principal_self (Icc a b)) :
    ∀ᶠ q : ι × ℝ in ⊤ ×ˢ 𝓟 (Icc a b), q.2 ∈ Icc a b)]
    with ⟨ε, i, t⟩ ⟨⟨hx, hxr, hz, hxz, hε⟩, ht⟩
  have hε₀ : 0 < ε := hε
  have hr₀ : 0 ≤ r ε := (norm_nonneg _).trans (hxr i 0 h₀)
  have hδ₀ : 0 ≤ δ ε := (norm_nonneg _).trans (hxz i)
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖x ε i t - z ε i t‖ ≤ (δ ε + r ε * H) * exp (L * H) + ε * K :=
        norm_sub_le_mul_exp_add_mul_of_averagedField_of_norm_residual_le hP hf hp hderiv hDf hM hL
          hε₀ h₀ (hx i) (hxr i) (hz i) (hxz i) ht (abs_le_max_abs_abs ht.1 ht.2)
    _ = K * ε + H * exp (L * H) * r ε + exp (L * H) * δ ε := by ring
    _ ≤ (K + H * exp (L * H) + exp (L * H)) * (ε + r ε + δ ε) := by
        have : 0 ≤ K * (r ε + δ ε) + H * exp (L * H) * (ε + δ ε) + exp (L * H) * (ε + r ε) := by
          positivity
        linarith

/-- **Uniform convergence for approximate solutions.** Under the hypotheses of
`PeriodicAveraging.isBigO_sub_of_averagedField_of_norm_residual_le`, if the residuals `r ε` and the
initial mismatches `δ ε` tend to `0` as `ε` tends to `0` from above, then so does
`x ε i t - z ε i t`, uniformly in `i` and in `t ∈ [a, b]`. -/
theorem tendsto_sub_of_averagedField_of_tendsto_residual [CompleteSpace E] {ι : Type*} (hP : 0 < P)
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L) {α : ℝ → ι → ℝ} {r δ : ℝ → ℝ} {a b : ℝ}
    (h₀ : 0 ∈ Icc a b) {x x' z : ℝ → ι → ℝ → E}
    (hx : ∀ᶠ ε in 𝓝[>] 0, ∀ i, ∀ t ∈ Icc a b,
      HasDerivWithinAt (x ε i) (x' ε i t) (Icc a b) t)
    (hxr : ∀ᶠ ε in 𝓝[>] 0, ∀ i, ∀ t ∈ Icc a b, ‖x' ε i t - f (α ε i + t / ε) (x ε i t)‖ ≤ r ε)
    (hz : ∀ᶠ ε in 𝓝[>] 0, ∀ i, IsIntegralCurveOn (z ε i) (fun _ => averagedField P f) (Icc a b))
    (hxz : ∀ᶠ ε in 𝓝[>] 0, ∀ i, ‖x ε i 0 - z ε i 0‖ ≤ δ ε)
    (hr : Tendsto r (𝓝[>] 0) (𝓝 0)) (hδ : Tendsto δ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun p : ℝ × ι × ℝ => x p.1 p.2.1 p.2.2 - z p.1 p.2.1 p.2.2)
      (𝓝[>] 0 ×ˢ (⊤ ×ˢ 𝓟 (Icc a b))) (𝓝 0) := by
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine (isBigO_sub_of_averagedField_of_norm_residual_le hP hf hp hderiv hDf hM hL h₀ hx hxr hz
    hxz).trans_tendsto ?_
  simpa only [add_zero, Function.comp_def] using ((hε.add hr).add hδ).comp tendsto_fst

/-- **Uniform `O(ε)` averaging for approximate solutions.** Under the hypotheses of
`PeriodicAveraging.isBigO_sub_of_averagedField_of_norm_residual_le`, if the residuals `r ε` and the
initial mismatches `δ ε` are `O(ε)` as `ε` tends to `0` from above, then so is
`x ε i t - z ε i t`, uniformly in `i` and in `t ∈ [a, b]`. -/
theorem isBigO_sub_of_averagedField_of_isBigO_residual [CompleteSpace E] {ι : Type*} (hP : 0 < P)
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L) {α : ℝ → ι → ℝ} {r δ : ℝ → ℝ} {a b : ℝ}
    (h₀ : 0 ∈ Icc a b) {x x' z : ℝ → ι → ℝ → E}
    (hx : ∀ᶠ ε in 𝓝[>] 0, ∀ i, ∀ t ∈ Icc a b,
      HasDerivWithinAt (x ε i) (x' ε i t) (Icc a b) t)
    (hxr : ∀ᶠ ε in 𝓝[>] 0, ∀ i, ∀ t ∈ Icc a b, ‖x' ε i t - f (α ε i + t / ε) (x ε i t)‖ ≤ r ε)
    (hz : ∀ᶠ ε in 𝓝[>] 0, ∀ i, IsIntegralCurveOn (z ε i) (fun _ => averagedField P f) (Icc a b))
    (hxz : ∀ᶠ ε in 𝓝[>] 0, ∀ i, ‖x ε i 0 - z ε i 0‖ ≤ δ ε)
    (hr : r =O[𝓝[>] 0] fun ε => ε) (hδ : δ =O[𝓝[>] 0] fun ε => ε) :
    (fun p : ℝ × ι × ℝ => x p.1 p.2.1 p.2.2 - z p.1 p.2.1 p.2.2)
      =O[𝓝[>] 0 ×ˢ (⊤ ×ˢ 𝓟 (Icc a b))] fun p => p.1 :=
  (isBigO_sub_of_averagedField_of_norm_residual_le hP hf hp hderiv hDf hM hL h₀ hx hxr hz hxz).trans
    ((((isBigO_refl _ _).add hr).add hδ).comp_tendsto tendsto_fst)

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
  refine isBigO_sub_of_averagedField_of_isBigO_residual hP hf hp hderiv hDf hM hL (α := α) (r := 0)
    (δ := 0) h₀ hx ?_ hz ?_ (isBigO_zero _ _) (isBigO_zero _ _)
  · exact .of_forall fun ε i t _ => by rw [sub_self, norm_zero, Pi.zero_apply]
  · filter_upwards [hxz] with ε h i
    rw [h i, sub_self, norm_zero, Pi.zero_apply]

end TauCeti.PeriodicAveraging
