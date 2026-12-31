/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Analysis.Calculus.FDeriv.Uncurry
public import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Analysis.Calculus.Deriv.RightDeriv
import TauCeti.Analysis.ODE.Gronwall.IntegralCurve
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Averaging through a bounded corrector

Let `f : ℝ → E → E` be a time-dependent field and `F : E → E` an autonomous field. A
*corrector* is a map `U : ℝ → E → E` with `U 0 x = 0`, time derivative `f τ x - F x` and state
derivative `DU τ x`, both jointly continuous. If `x` solves the fast equation
`x' t = f (t / ε) (x t)` and `z` solves the slow equation `z' t = F (z t)`, then the
*corrected trajectory* `t ↦ z t + ε • U (t / ε) (z t)` is an approximate solution of the fast
equation whose residual is `O(ε)` when `U` and `DU` are bounded. If `x` and `z` start at the same
point, or within `O(ε)` of each other, Grönwall's inequality then keeps `x` within `O(ε)` of `z`
on every bounded time interval, forward and backward in time. No periodicity is involved: for a
periodic field, the corrector is the primitive of the oscillatory part `f τ x - F x` with `F` the
period mean, but any bounded corrector gives the same estimate, such as the bounded primitive of
`sin τ + sin (√2 * τ)` treated below. The corrected trajectory is not inverted, so no invertibility
of the near-identity map `x ↦ x + ε • U τ x` is needed.

## Main definitions

* `PeriodicAveraging.correctedTrajectory U ε z`: the curve `t ↦ z t + ε • U (t / ε) (z t)`.

## Main results

* `PeriodicAveraging.continuousOn_correctedTrajectory`: the corrected trajectory of a continuous
  curve is continuous.
* `PeriodicAveraging.hasDerivWithinAt_correctedTrajectory` and
  `PeriodicAveraging.hasDerivAt_correctedTrajectory`: the corrected trajectory has derivative
  `f (t / ε) (z t) + ε • DU (t / ε) (z t) (F (z t))`.
* `PeriodicAveraging.norm_add_smul_sub_le`: the residual of the corrected trajectory in the fast
  equation is at most `ε * (L * K + J * M)`, for a field `L`-Lipschitz in the state, `‖U‖ ≤ K`,
  `‖DU‖ ≤ J` and `‖F‖ ≤ M`; `PeriodicAveraging.norm_add_smul_sub_correctedTrajectory_le` states
  it along the corrected trajectory.
* `PeriodicAveraging.norm_sub_le_mul_add_gronwallBound_of_correctedTrajectory`: the comparison
  `‖x t - z t‖ ≤ ε * K + gronwallBound δ L (ρ + r) |t|` of a curve `x` with residual at most `r` in
  the fast equation with a curve `z` whose corrected trajectory has residual at most `ρ`.
* `PeriodicAveraging.norm_sub_le_mul_add_gronwallBound_abs_of_corrector_of_norm_residual_le`: the
  comparison `‖x t - z t‖ ≤ ε * K + gronwallBound δ L (ε * (L * K + J * M) + r) |t|` of a curve `x`
  with residual at most `r` in the fast equation with a solution `z` of the slow equation.
* `PeriodicAveraging.norm_sub_le_mul_add_gronwallBound_abs_of_corrector`: the comparison
  `‖x t - z t‖ ≤ ε * K + gronwallBound δ L (ε * (L * K + J * M)) |t|` of exact solutions on any
  interval containing `0`, where `δ` bounds the initial distance.
* `PeriodicAveraging.norm_sub_le_mul_exp_add_mul_of_corrector_of_norm_residual_le`: the explicit
  bound `(δ + r * H) * exp (L * H) + ε * (K + (L * K + J * M) * H * exp (L * H))` for `|t| ≤ H`.
* `PeriodicAveraging.norm_sub_le_mul_exp_add_mul_of_corrector`: the explicit bound
  `δ * exp (L * H) + ε * (K + (L * K + J * M) * H * exp (L * H))` for exact solutions.
* `PeriodicAveraging.norm_sub_le_mul_add_gronwallBound_of_corrector` and
  `PeriodicAveraging.norm_sub_le_mul_of_corrector`: the two bounds on `[0, T]` for curves given by
  their right derivatives, the second one for equal initial values.
* `PeriodicAveraging.abs_sub_le_of_sin_add_sin_sqrt_two`: the field `sin τ + sin (√2 * τ)`, with
  incommensurable frequencies and hence no period, satisfies `|x t - x 0| ≤ ε * (2 + √2)`
  at every phase.

## References

* J. A. Sanders, F. Verhulst and J. Murdock, *Averaging Methods in Nonlinear Dynamical Systems*,
  second edition, Springer, 2007, §2.8 (Theorem 2.8.1 and Lemma 2.8.4). The comparison here
  follows their near-identity transformation argument, using the corrected trajectory as an
  approximate solution in place of the inverse transformation.
-/

public section

open Set Real
open scoped NNReal

namespace TauCeti.PeriodicAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The corrected trajectory `t ↦ z t + ε • U (t / ε) (z t)` built from a curve `z` and a
corrector `U` evaluated at the fast time `t / ε`. -/
noncomputable def correctedTrajectory (U : ℝ → E → E) (ε : ℝ) (z : ℝ → E) (t : ℝ) : E :=
  z t + ε • U (t / ε) (z t)

/-- The corrected trajectory at `t` is `z t + ε • U (t / ε) (z t)`. -/
theorem correctedTrajectory_def (U : ℝ → E → E) (ε : ℝ) (z : ℝ → E) (t : ℝ) :
    correctedTrajectory U ε z t = z t + ε • U (t / ε) (z t) := by
  rfl

/-- A corrector vanishing at time zero leaves the initial value unchanged. -/
theorem correctedTrajectory_zero {U : ℝ → E → E} (hU₀ : ∀ x, U 0 x = 0) (ε : ℝ) (z : ℝ → E) :
    correctedTrajectory U ε z 0 = z 0 := by
  rw [correctedTrajectory_def, zero_div, hU₀, smul_zero, add_zero]

/-- A corrector bounded by `K` keeps the corrected trajectory within `|ε| * K` of `z`. -/
theorem norm_correctedTrajectory_sub_le {U : ℝ → E → E} {K : ℝ} (hUK : ∀ τ x, ‖U τ x‖ ≤ K)
    (ε : ℝ) (z : ℝ → E) (t : ℝ) : ‖correctedTrajectory U ε z t - z t‖ ≤ |ε| * K := by
  rw [correctedTrajectory_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hUK _ _) (abs_nonneg ε)

/-- The corrected trajectory of a curve continuous on `s` is continuous on `s`, for a jointly
continuous corrector `U`. -/
theorem continuousOn_correctedTrajectory {U : ℝ → E → E} (hU : Continuous ↿U) (ε : ℝ)
    {z : ℝ → E} {s : Set ℝ} (hz : ContinuousOn z s) :
    ContinuousOn (correctedTrajectory U ε z) s :=
  hz.add (continuousOn_const.smul (hU.comp_continuousOn ((continuousOn_id.div_const ε).prodMk hz)))

/-- The corrected trajectory of a solution `z` of `z' = F z` has derivative
`f (t / ε) (z t) + ε • DU (t / ε) (z t) (F (z t))` when the corrector `U` has jointly continuous
time derivative `f τ x - F x` and state derivative `DU τ x`. The time derivative of `U` cancels
the slow drift `F (z t)` and the factor `ε⁻¹` of the fast time. -/
theorem hasDerivWithinAt_correctedTrajectory {f U : ℝ → E → E} {F : E → E}
    {DU : ℝ → E → E →L[ℝ] E} (hf : Continuous ↿f) (hF : Continuous F) (hDU : Continuous ↿DU)
    (hUt : ∀ τ x, HasDerivAt (U · x) (f τ x - F x) τ)
    (hUx : ∀ τ x, HasFDerivAt (U τ) (DU τ x) x) {ε : ℝ} (hε : ε ≠ 0) {z : ℝ → E} {s : Set ℝ}
    {t : ℝ} (hz : HasDerivWithinAt z (F (z t)) s t) :
    HasDerivWithinAt (correctedTrajectory U ε z)
      (f (t / ε) (z t) + ε • DU (t / ε) (z t) (F (z t))) s t := by
  have hp : HasDerivWithinAt (fun t ↦ (t / ε, z t)) (ε⁻¹, F (z t)) s t := by
    simpa only [one_div, id_eq] using
      HasDerivWithinAt.prodMk ((hasDerivWithinAt_id (s := s) (x := t)).div_const ε) hz
  have hU := (hasStrictFDerivAt_uncurry_of_hasDerivAt_of_hasFDerivAt (p := (t / ε, z t))
    (g := fun τ x ↦ f τ x - F x) (.of_forall fun q ↦ hUt q.1 q.2)
    (.of_forall fun q ↦ hUx q.1 q.2) (hf.sub (hF.comp continuous_snd)).continuousAt
    hDU.continuousAt).hasFDerivAt
    |>.comp_hasDerivWithinAt t hp
  convert hz.add (hU.const_smul ε) using 1
  · -- `↿U (τ, x)` is `U τ x` by the definition of the `HasUncurry` instance on functions.
    funext s
    rw [correctedTrajectory_def]
    rfl
  · simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_add, smul_smul, mul_inv_cancel₀ hε, one_smul]
    abel

/-- The corrected trajectory of a solution `z` of `z' = F z` has derivative
`f (t / ε) (z t) + ε • DU (t / ε) (z t) (F (z t))`; the two-sided form of
`PeriodicAveraging.hasDerivWithinAt_correctedTrajectory`. -/
theorem hasDerivAt_correctedTrajectory {f U : ℝ → E → E} {F : E → E}
    {DU : ℝ → E → E →L[ℝ] E} (hf : Continuous ↿f) (hF : Continuous F) (hDU : Continuous ↿DU)
    (hUt : ∀ τ x, HasDerivAt (U · x) (f τ x - F x) τ)
    (hUx : ∀ τ x, HasFDerivAt (U τ) (DU τ x) x) {ε : ℝ} (hε : ε ≠ 0) {z : ℝ → E} {t : ℝ}
    (hz : HasDerivAt z (F (z t)) t) :
    HasDerivAt (correctedTrajectory U ε z) (f (t / ε) (z t) + ε • DU (t / ε) (z t) (F (z t))) t :=
  hasDerivWithinAt_univ.1 <|
    hasDerivWithinAt_correctedTrajectory hf hF hDU hUt hUx hε hz.hasDerivWithinAt

/-- The residual of the corrected trajectory in the fast equation: if `f τ` is `L`-Lipschitz,
`‖U‖ ≤ K`, `‖DU‖ ≤ J` and `‖F‖ ≤ M`, then for `ε ≥ 0` the velocity
`f τ x + ε • DU τ x (F x)` of the corrected trajectory differs from the field
`f τ (x + ε • U τ x)` at its position by at most `ε * (L * K + J * M)`. -/
theorem norm_add_smul_sub_le {f U : ℝ → E → E} {F : E → E} {DU : ℝ → E → E →L[ℝ] E}
    {L : ℝ≥0} {M K J : ℝ} (hfL : ∀ τ, LipschitzWith L (f τ)) (hFM : ∀ x, ‖F x‖ ≤ M)
    (hUK : ∀ τ x, ‖U τ x‖ ≤ K) (hUJ : ∀ τ x, ‖DU τ x‖ ≤ J) {ε : ℝ} (hε : 0 ≤ ε) (τ : ℝ)
    (x : E) : ‖f τ x + ε • DU τ x (F x) - f τ (x + ε • U τ x)‖ ≤ ε * (L * K + J * M) := by
  have h₁ : ‖f τ x - f τ (x + ε • U τ x)‖ ≤ L * (ε * K) := by
    rw [← dist_eq_norm]
    refine ((hfL τ).dist_le_mul _ _).trans ?_
    rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg hε]
    gcongr
    exact hUK τ x
  have h₂ : ‖ε • DU τ x (F x)‖ ≤ ε * (J * M) := by
    rw [norm_smul, Real.norm_of_nonneg hε]
    have hJ : 0 ≤ J := (norm_nonneg _).trans (hUJ τ x)
    calc ε * ‖DU τ x (F x)‖ ≤ ε * (‖DU τ x‖ * ‖F x‖) := by gcongr; exact (DU τ x).le_opNorm _
      _ ≤ ε * (J * M) := by gcongr; exacts [hUJ τ x, hFM x]
  calc ‖f τ x + ε • DU τ x (F x) - f τ (x + ε • U τ x)‖
      = ‖(f τ x - f τ (x + ε • U τ x)) + ε • DU τ x (F x)‖ := by
        rw [add_sub_right_comm]
    _ ≤ L * (ε * K) + ε * (J * M) := (norm_add_le _ _).trans (add_le_add h₁ h₂)
    _ = ε * (L * K + J * M) := by ring

/-- The residual of the corrected trajectory `y = correctedTrajectory U ε z` in the fast equation:
under the bounds of `PeriodicAveraging.norm_add_smul_sub_le`, for `ε ≥ 0` its velocity
`f (t / ε) (z t) + ε • DU (t / ε) (z t) (F (z t))` differs from the fast field `f (t / ε) (y t)`
by at most `ε * (L * K + J * M)`. -/
theorem norm_add_smul_sub_correctedTrajectory_le {f U : ℝ → E → E} {F : E → E}
    {DU : ℝ → E → E →L[ℝ] E} {L : ℝ≥0} {M K J : ℝ} (hfL : ∀ τ, LipschitzWith L (f τ))
    (hFM : ∀ x, ‖F x‖ ≤ M) (hUK : ∀ τ x, ‖U τ x‖ ≤ K) (hUJ : ∀ τ x, ‖DU τ x‖ ≤ J) {ε : ℝ}
    (hε : 0 ≤ ε) (z : ℝ → E) (t : ℝ) :
    ‖f (t / ε) (z t) + ε • DU (t / ε) (z t) (F (z t)) - f (t / ε) (correctedTrajectory U ε z t)‖ ≤
      ε * (L * K + J * M) :=
  norm_add_smul_sub_le hfL hFM hUK hUJ hε _ _

/-- **Comparison through the corrected trajectory.** Let `U` vanish at time zero with `‖U‖ ≤ K`, let
`f τ` be `L`-Lipschitz, and let `x` be an approximate solution of the fast equation
`x' = f (t / ε) x` on an interval `[a, b]` containing `0`: it has velocity `x'` there, with
`‖x' t - f (t / ε) (x t)‖ ≤ r`. Suppose the corrected trajectory
`y t = z t + ε • U (t / ε) (z t)` of a curve `z` has velocity `y'` there, with
`‖y' t - f (t / ε) (y t)‖ ≤ ρ`. If `‖x 0 - z 0‖ ≤ δ`, then for `ε ≥ 0` and `t ∈ [a, b]`,
`‖x t - z t‖ ≤ ε * K + gronwallBound δ L (ρ + r) |t|`. -/
theorem norm_sub_le_mul_add_gronwallBound_of_correctedTrajectory {f U : ℝ → E → E} {L : ℝ≥0}
    {K r ρ : ℝ} (hfL : ∀ τ, LipschitzWith L (f τ)) (hU₀ : ∀ x, U 0 x = 0)
    (hUK : ∀ τ x, ‖U τ x‖ ≤ K) {ε a b δ : ℝ} (hε : 0 ≤ ε) (h₀ : 0 ∈ Icc a b) {x x' y' z : ℝ → E}
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t)
    (hr : ∀ t ∈ Icc a b, ‖x' t - f (t / ε) (x t)‖ ≤ r)
    (hy' : ∀ t ∈ Icc a b, HasDerivWithinAt (correctedTrajectory U ε z) (y' t) (Icc a b) t)
    (hρ : ∀ t ∈ Icc a b, ‖y' t - f (t / ε) (correctedTrajectory U ε z t)‖ ≤ ρ)
    (hδ : ‖x 0 - z 0‖ ≤ δ) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖x t - z t‖ ≤ ε * K + gronwallBound δ L (ρ + r) |t| := by
  set y := correctedTrajectory U ε z with hy
  have hinit : dist (y 0) (x 0) ≤ δ := by
    rwa [hy, correctedTrajectory_zero hU₀, dist_comm, dist_eq_norm]
  have hxy : ‖x t - y t‖ ≤ gronwallBound δ L (ρ + r) |t| := by
    simpa only [sub_zero, dist_comm (y t), dist_eq_norm] using
      dist_le_gronwallBound_of_approx_trajectories_of_mem (S := fun _ ↦ univ) h₀
        (fun s _ ↦ (hfL (s / ε)).lipschitzOnWith) hy' (by simpa only [dist_eq_norm] using hρ)
        (fun _ _ ↦ mem_univ _) hx (by simpa only [dist_eq_norm] using hr)
        (fun _ _ ↦ mem_univ _) hinit ht
  have hyz : ‖y t - z t‖ ≤ ε * K := by
    simpa only [hy, abs_of_nonneg hε] using norm_correctedTrajectory_sub_le hUK ε z t
  linarith [norm_sub_le_norm_sub_add_norm_sub (x t) (y t) (z t)]

/-- **Comparison of an approximate solution through a bounded corrector.** Let `U` be a corrector
for the fast field `f (t / ε)` and the slow field `F`: `U 0 = 0`, `U` has jointly continuous time
derivative `f τ x - F x` and state derivative `DU τ x`, and `‖U‖ ≤ K`, `‖DU‖ ≤ J`. Suppose `f τ` is
`L`-Lipschitz and `F` is continuous with `‖F‖ ≤ M`. On an interval `[a, b]` containing `0`, let `x`
have velocity `x'` with `‖x' t - f (t / ε) (x t)‖ ≤ r` and let `z` solve the slow equation
`z' = F z`, with `‖x 0 - z 0‖ ≤ δ`. Then for `ε > 0` and `t ∈ [a, b]`,
`‖x t - z t‖ ≤ ε * K + gronwallBound δ L (ε * (L * K + J * M) + r) |t|`. -/
theorem norm_sub_le_mul_add_gronwallBound_abs_of_corrector_of_norm_residual_le
    {f U : ℝ → E → E} {F : E → E} {DU : ℝ → E → E →L[ℝ] E} (hf : Continuous ↿f)
    (hF : Continuous F) (hDU : Continuous ↿DU) (hUt : ∀ τ x, HasDerivAt (U · x) (f τ x - F x) τ)
    (hUx : ∀ τ x, HasFDerivAt (U τ) (DU τ x) x) (hU₀ : ∀ x, U 0 x = 0) {L : ℝ≥0} {M K J : ℝ}
    (hfL : ∀ τ, LipschitzWith L (f τ)) (hFM : ∀ x, ‖F x‖ ≤ M) (hUK : ∀ τ x, ‖U τ x‖ ≤ K)
    (hUJ : ∀ τ x, ‖DU τ x‖ ≤ J) {ε a b δ r : ℝ} (hε : 0 < ε) (h₀ : 0 ∈ Icc a b) {x x' z : ℝ → E}
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t)
    (hr : ∀ t ∈ Icc a b, ‖x' t - f (t / ε) (x t)‖ ≤ r)
    (hz : IsIntegralCurveOn z (fun _ ↦ F) (Icc a b)) (hδ : ‖x 0 - z 0‖ ≤ δ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖x t - z t‖ ≤ ε * K + gronwallBound δ L (ε * (L * K + J * M) + r) |t| :=
  norm_sub_le_mul_add_gronwallBound_of_correctedTrajectory hfL hU₀ hUK hε.le h₀ hx hr
    (fun s hs ↦ hasDerivWithinAt_correctedTrajectory hf hF hDU hUt hUx hε.ne' (hz s hs))
    (fun s _ ↦ norm_add_smul_sub_correctedTrajectory_le hfL hFM hUK hUJ hε.le z s) hδ ht

/-- **Comparison through a bounded corrector, in both time directions.** Under the hypotheses of
`PeriodicAveraging.norm_sub_le_mul_add_gronwallBound_abs_of_corrector_of_norm_residual_le`, let `x`
solve the fast equation `x' = f (t / ε) x` exactly. Then for `ε > 0` and `t ∈ [a, b]`,
`‖x t - z t‖ ≤ ε * K + gronwallBound δ L (ε * (L * K + J * M)) |t|`. -/
theorem norm_sub_le_mul_add_gronwallBound_abs_of_corrector {f U : ℝ → E → E} {F : E → E}
    {DU : ℝ → E → E →L[ℝ] E} (hf : Continuous ↿f) (hF : Continuous F) (hDU : Continuous ↿DU)
    (hUt : ∀ τ x, HasDerivAt (U · x) (f τ x - F x) τ)
    (hUx : ∀ τ x, HasFDerivAt (U τ) (DU τ x) x) (hU₀ : ∀ x, U 0 x = 0) {L : ℝ≥0} {M K J : ℝ}
    (hfL : ∀ τ, LipschitzWith L (f τ)) (hFM : ∀ x, ‖F x‖ ≤ M) (hUK : ∀ τ x, ‖U τ x‖ ≤ K)
    (hUJ : ∀ τ x, ‖DU τ x‖ ≤ J) {ε a b δ : ℝ} (hε : 0 < ε) (h₀ : 0 ∈ Icc a b) {x z : ℝ → E}
    (hx : IsIntegralCurveOn x (fun t ↦ f (t / ε)) (Icc a b))
    (hz : IsIntegralCurveOn z (fun _ ↦ F) (Icc a b)) (hδ : ‖x 0 - z 0‖ ≤ δ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖x t - z t‖ ≤ ε * K + gronwallBound δ L (ε * (L * K + J * M)) |t| := by
  simpa only [add_zero] using
    norm_sub_le_mul_add_gronwallBound_abs_of_corrector_of_norm_residual_le hf hF hDU hUt hUx hU₀
      hfL hFM hUK hUJ hε h₀ hx (r := 0) (fun s _ ↦ by rw [sub_self, norm_zero]) hz hδ ht

/-- **Explicit averaging bound for an approximate solution through a bounded corrector.** Under the
hypotheses of
`PeriodicAveraging.norm_sub_le_mul_add_gronwallBound_abs_of_corrector_of_norm_residual_le`, for
`|t| ≤ H`, `‖x t - z t‖` is at most
`(δ + r * H) * exp (L * H) + ε * (K + (L * K + J * M) * H * exp (L * H))`. -/
theorem norm_sub_le_mul_exp_add_mul_of_corrector_of_norm_residual_le
    {f U : ℝ → E → E} {F : E → E} {DU : ℝ → E → E →L[ℝ] E} (hf : Continuous ↿f)
    (hF : Continuous F) (hDU : Continuous ↿DU) (hUt : ∀ τ x, HasDerivAt (U · x) (f τ x - F x) τ)
    (hUx : ∀ τ x, HasFDerivAt (U τ) (DU τ x) x) (hU₀ : ∀ x, U 0 x = 0) {L : ℝ≥0} {M K J : ℝ}
    (hfL : ∀ τ, LipschitzWith L (f τ)) (hFM : ∀ x, ‖F x‖ ≤ M) (hUK : ∀ τ x, ‖U τ x‖ ≤ K)
    (hUJ : ∀ τ x, ‖DU τ x‖ ≤ J) {ε a b δ r H : ℝ} (hε : 0 < ε) (h₀ : 0 ∈ Icc a b)
    {x x' z : ℝ → E} (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t)
    (hr : ∀ t ∈ Icc a b, ‖x' t - f (t / ε) (x t)‖ ≤ r)
    (hz : IsIntegralCurveOn z (fun _ ↦ F) (Icc a b)) (hδ : ‖x 0 - z 0‖ ≤ δ) {t : ℝ}
    (ht : t ∈ Icc a b) (htH : |t| ≤ H) :
    ‖x t - z t‖ ≤
      (δ + r * H) * exp (L * H) + ε * (K + (L * K + J * M) * H * exp (L * H)) := by
  have hρ := (norm_nonneg _).trans (norm_add_smul_sub_le hfL hFM hUK hUJ hε.le 0 0)
  have hg := gronwallBound_le_mul_exp_add_mul_exp ((norm_nonneg _).trans hδ) L.coe_nonneg
    (add_nonneg hρ ((norm_nonneg _).trans (hr 0 h₀))) htH
  have h := norm_sub_le_mul_add_gronwallBound_abs_of_corrector_of_norm_residual_le hf hF hDU hUt
    hUx hU₀ hfL hFM hUK hUJ hε h₀ hx hr hz hδ ht
  linarith

/-- **Explicit averaging bound through a bounded corrector, with initial mismatch.** Under the
hypotheses of `PeriodicAveraging.norm_sub_le_mul_add_gronwallBound_abs_of_corrector`, for `|t| ≤ H`,
`‖x t - z t‖ ≤ δ * exp (L * H) + ε * (K + (L * K + J * M) * H * exp (L * H))`. The constants depend
only on the bounds `L, M, K, J` and the horizon `H`. -/
theorem norm_sub_le_mul_exp_add_mul_of_corrector {f U : ℝ → E → E} {F : E → E}
    {DU : ℝ → E → E →L[ℝ] E} (hf : Continuous ↿f) (hF : Continuous F) (hDU : Continuous ↿DU)
    (hUt : ∀ τ x, HasDerivAt (U · x) (f τ x - F x) τ)
    (hUx : ∀ τ x, HasFDerivAt (U τ) (DU τ x) x) (hU₀ : ∀ x, U 0 x = 0) {L : ℝ≥0} {M K J : ℝ}
    (hfL : ∀ τ, LipschitzWith L (f τ)) (hFM : ∀ x, ‖F x‖ ≤ M) (hUK : ∀ τ x, ‖U τ x‖ ≤ K)
    (hUJ : ∀ τ x, ‖DU τ x‖ ≤ J) {ε a b δ H : ℝ} (hε : 0 < ε) (h₀ : 0 ∈ Icc a b) {x z : ℝ → E}
    (hx : IsIntegralCurveOn x (fun t ↦ f (t / ε)) (Icc a b))
    (hz : IsIntegralCurveOn z (fun _ ↦ F) (Icc a b)) (hδ : ‖x 0 - z 0‖ ≤ δ) {t : ℝ}
    (ht : t ∈ Icc a b) (htH : |t| ≤ H) :
    ‖x t - z t‖ ≤ δ * exp (L * H) + ε * (K + (L * K + J * M) * H * exp (L * H)) := by
  simpa only [zero_mul, add_zero] using
    norm_sub_le_mul_exp_add_mul_of_corrector_of_norm_residual_le hf hF hDU hUt hUx hU₀ hfL hFM hUK
      hUJ hε h₀ hx (r := 0) (fun s _ ↦ by rw [sub_self, norm_zero]) hz hδ ht htH

/-- Curves `x` and `z` that are continuous on `[0, T]`, with right derivatives `f (t / ε) (x t)` and
`F (z t)` on `[0, T)` for continuous fields `f` and `F`, are integral curves of the fast and of the
slow equation within `[0, T]`. -/
private theorem isIntegralCurveOn_of_hasDerivWithinAt_Ici {f : ℝ → E → E} {F : E → E}
    (hf : Continuous ↿f) (hF : Continuous F) {ε T : ℝ} {x z : ℝ → E}
    (hx : ContinuousOn x (Icc 0 T))
    (hx' : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (f (t / ε) (x t)) (Ici t) t)
    (hz : ContinuousOn z (Icc 0 T))
    (hz' : ∀ t ∈ Ico 0 T, HasDerivWithinAt z (F (z t)) (Ici t) t) :
    IsIntegralCurveOn x (fun t ↦ f (t / ε)) (Icc 0 T) ∧
      IsIntegralCurveOn z (fun _ ↦ F) (Icc 0 T) := by
  have hfx : ContinuousOn (fun t ↦ f (t / ε) (x t)) (Icc 0 T) :=
    hf.comp_continuousOn ((continuousOn_id.div_const ε).prodMk hx)
  have hFz : ContinuousOn (fun t ↦ F (z t)) (Icc 0 T) := hF.comp_continuousOn hz
  exact ⟨fun t ht ↦ hasDerivWithinAt_Icc_of_hasDerivWithinAt_Ici hx (hfx t ht) hx' ht,
    fun t ht ↦ hasDerivWithinAt_Icc_of_hasDerivWithinAt_Ici hz (hFz t ht) hz' ht⟩

/-- **Comparison through a bounded corrector.** Let `U` be a corrector for the fast field
`f (t / ε)` and the slow field `F`: `U 0 = 0`, `U` has jointly continuous time derivative
`f τ x - F x` and state derivative `DU τ x`, and `‖U‖ ≤ K`, `‖DU‖ ≤ J`. Suppose `f τ` is
`L`-Lipschitz, `F` is continuous with `‖F‖ ≤ M`, and on `[0, T]` the curves `x` and `z` are
continuous with right derivatives `f (t / ε) (x t)` and `F (z t)`. If `‖x 0 - z 0‖ ≤ δ`, then for
`ε > 0` and `t ∈ [0, T]`,
`‖x t - z t‖ ≤ ε * K + gronwallBound δ L (ε * (L * K + J * M)) t`. -/
theorem norm_sub_le_mul_add_gronwallBound_of_corrector {f U : ℝ → E → E} {F : E → E}
    {DU : ℝ → E → E →L[ℝ] E} (hf : Continuous ↿f) (hF : Continuous F) (hDU : Continuous ↿DU)
    (hUt : ∀ τ x, HasDerivAt (U · x) (f τ x - F x) τ)
    (hUx : ∀ τ x, HasFDerivAt (U τ) (DU τ x) x) (hU₀ : ∀ x, U 0 x = 0) {L : ℝ≥0} {M K J : ℝ}
    (hfL : ∀ τ, LipschitzWith L (f τ)) (hFM : ∀ x, ‖F x‖ ≤ M) (hUK : ∀ τ x, ‖U τ x‖ ≤ K)
    (hUJ : ∀ τ x, ‖DU τ x‖ ≤ J) {ε T δ : ℝ} (hε : 0 < ε) {x z : ℝ → E}
    (hx : ContinuousOn x (Icc 0 T))
    (hx' : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (f (t / ε) (x t)) (Ici t) t)
    (hz : ContinuousOn z (Icc 0 T))
    (hz' : ∀ t ∈ Ico 0 T, HasDerivWithinAt z (F (z t)) (Ici t) t) (hδ : ‖x 0 - z 0‖ ≤ δ) :
    ∀ t ∈ Icc 0 T,
      ‖x t - z t‖ ≤ ε * K + gronwallBound δ L (ε * (L * K + J * M)) t := by
  intro t ht
  obtain ⟨hxI, hzI⟩ := isIntegralCurveOn_of_hasDerivWithinAt_Ici hf hF hx hx' hz hz'
  have h := norm_sub_le_mul_add_gronwallBound_abs_of_corrector hf hF hDU hUt hUx hU₀ hfL hFM hUK
    hUJ hε (left_mem_Icc.2 (ht.1.trans ht.2)) hxI hzI hδ ht
  rwa [abs_of_nonneg ht.1] at h

/-- **Explicit averaging bound through a bounded corrector.** Under the hypotheses of
`PeriodicAveraging.norm_sub_le_mul_add_gronwallBound_of_corrector` with equal initial values
`x 0 = z 0`, for `ε > 0` and `0 ≤ t ≤ H`,
`‖x t - z t‖ ≤ ε * (K + (L * K + J * M) * H * exp (L * H))`. The constant depends only on the
bounds `L, M, K, J` and the horizon `H`. -/
theorem norm_sub_le_mul_of_corrector {f U : ℝ → E → E} {F : E → E}
    {DU : ℝ → E → E →L[ℝ] E} (hf : Continuous ↿f) (hF : Continuous F) (hDU : Continuous ↿DU)
    (hUt : ∀ τ x, HasDerivAt (U · x) (f τ x - F x) τ)
    (hUx : ∀ τ x, HasFDerivAt (U τ) (DU τ x) x) (hU₀ : ∀ x, U 0 x = 0) {L : ℝ≥0} {M K J : ℝ}
    (hfL : ∀ τ, LipschitzWith L (f τ)) (hFM : ∀ x, ‖F x‖ ≤ M) (hUK : ∀ τ x, ‖U τ x‖ ≤ K)
    (hUJ : ∀ τ x, ‖DU τ x‖ ≤ J) {ε H : ℝ} (hε : 0 < ε) {x z : ℝ → E}
    (hx : ContinuousOn x (Icc 0 H))
    (hx' : ∀ t ∈ Ico 0 H, HasDerivWithinAt x (f (t / ε) (x t)) (Ici t) t)
    (hz : ContinuousOn z (Icc 0 H))
    (hz' : ∀ t ∈ Ico 0 H, HasDerivWithinAt z (F (z t)) (Ici t) t) (hx₀ : x 0 = z 0) :
    ∀ t ∈ Icc 0 H,
      ‖x t - z t‖ ≤ ε * (K + (L * K + J * M) * H * exp (L * H)) := by
  intro t ht
  obtain ⟨hxI, hzI⟩ := isIntegralCurveOn_of_hasDerivWithinAt_Ici hf hF hx hx' hz hz'
  have h := norm_sub_le_mul_exp_add_mul_of_corrector hf hF hDU hUt hUx hU₀ hfL hFM hUK hUJ hε
    (left_mem_Icc.2 (ht.1.trans ht.2)) hxI hzI (δ := 0) (by rw [hx₀, sub_self, norm_zero]) ht
    ((abs_of_nonneg ht.1).trans_le ht.2)
  simpa only [zero_mul, zero_add] using h

/-! ### A field without a common period -/

/-- The phase-shifted primitive `cos α - cos (α + τ) + (cos (√2 * α) - cos (√2 * (α + τ))) / √2`
of `sin (α + τ) + sin (√2 * (α + τ))` is bounded by `2 + √2`, uniformly in the phase `α`. -/
private theorem abs_cos_sub_cos_add_le (α τ : ℝ) :
    |cos α - cos (α + τ) + (cos (√2 * α) - cos (√2 * (α + τ))) / √2| ≤ 2 + √2 := by
  have h₃ : |(cos (√2 * α) - cos (√2 * (α + τ))) / √2| ≤ √2 := by
    have hs : (0 : ℝ) < √2 := by positivity
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, mul_self_sqrt zero_le_two]
    exact abs_cos_sub_cos_le_two _ _
  exact (abs_add_le _ _).trans (add_le_add (abs_cos_sub_cos_le_two _ _) h₃)

/-- **Averaging without a common period.** A solution of
`x' t = sin (α + t / ε) + sin (√2 * (α + t / ε))` on `[0, H]` stays within `ε * (2 + √2)` of its
initial value, for every phase `α` and every `ε > 0`. The field has mean zero but, as `1` and `√2`
are incommensurable, no period; the bound comes from
`PeriodicAveraging.norm_sub_le_mul_of_corrector` with slow field `0` and the phase-shifted
primitive as bounded corrector. -/
theorem abs_sub_le_of_sin_add_sin_sqrt_two {x : ℝ → ℝ} {ε H : ℝ} (α : ℝ) (hε : 0 < ε)
    (hx : ContinuousOn x (Icc 0 H))
    (hx' : ∀ t ∈ Ico 0 H,
      HasDerivWithinAt x (sin (α + t / ε) + sin (√2 * (α + t / ε))) (Ici t) t) :
    ∀ t ∈ Icc 0 H, |x t - x 0| ≤ ε * (2 + √2) := by
  have hUt : ∀ τ (_ : ℝ), HasDerivAt
      (fun τ ↦ cos α - cos (α + τ) + (cos (√2 * α) - cos (√2 * (α + τ))) / √2)
      (sin (α + τ) + sin (√2 * (α + τ)) - 0) τ := fun τ _ ↦ by
    have h₁ := ((hasDerivAt_id τ).const_add α).cos
    have h₂ := (((hasDerivAt_id τ).const_add α).const_mul √2).cos
    have hs : √2 ≠ 0 := by positivity
    refine (((hasDerivAt_const τ (cos α)).sub h₁).add
      (((hasDerivAt_const τ (cos (√2 * α))).sub h₂).div_const √2)).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  intro t ht
  have h := norm_sub_le_mul_of_corrector (E := ℝ) (L := 0) (M := 0) (J := 0) (F := fun _ ↦ 0)
    (f := fun τ _ ↦ sin (α + τ) + sin (√2 * (α + τ)))
    (U := fun τ _ ↦ cos α - cos (α + τ) + (cos (√2 * α) - cos (√2 * (α + τ))) / √2)
    (DU := fun _ _ ↦ 0) (z := fun _ ↦ x 0) (by fun_prop) continuous_const continuous_const
    hUt (fun _ _ ↦ hasFDerivAt_const _ _) (fun _ ↦ by simp)
    (fun _ ↦ LipschitzWith.const _) (fun _ ↦ by simp) (fun τ _ ↦ abs_cos_sub_cos_add_le α τ)
    (fun _ _ ↦ by simp) hε hx hx' continuousOn_const (fun _ _ ↦ hasDerivWithinAt_const _ _ _)
    rfl t ht
  simpa using h

end TauCeti.PeriodicAveraging
