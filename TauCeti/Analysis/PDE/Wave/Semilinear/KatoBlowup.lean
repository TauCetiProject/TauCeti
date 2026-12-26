/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.PDE.Wave.Operator
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.ParametricIntegral.ConeSupport
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.ODE.KatoInequality
import TauCeti.MeasureTheory.Integral.Average.Rpow.ClosedBall

/-!
# Kato's blow-up theorem for `waveOp u ≥ A |u|^q`

On a finite-dimensional real inner product space `E` of dimension `d`, let `u : ℝ → E → ℝ` be
jointly `C²` on `U × E` for an open set `U ⊇ [0, ∞)` and satisfy `A |u|^q ≤ waveOp u` (with
`A > 0` and `q > 1`) for all `t > 0`, vanishing outside the cone `{‖x‖ ≤ R + t}` for `t ≥ 0`. If
`∫ timeDeriv u 0 x dx > 0` and `(d - 1)(q - 1) ≤ 2`, no such global solution exists. For `d ≥ 2`
the condition on `q` is `q ≤ (d + 1)/(d - 1)`, with Kato's critical endpoint included; in one space
dimension it holds for every `q > 1`. The same holds when `∫ timeDeriv u 0 x dx ≥ 0` and the data
`(u 0, timeDeriv u 0)` are not both zero, which contains Kato's second condition
`∫ timeDeriv u 0 x dx = 0`, `∫ u 0 x dx ≠ 0`. The equality case `waveOp u = |u|^q` follows by
taking `A = 1`.

## Main statements

* `TauCeti.not_forall_mul_abs_rpow_le_waveOp`: Kato's blow-up theorem for
  `A * |u|^q ≤ waveOp u` (`A > 0`) when `(d - 1)(q - 1) ≤ 2`, for any additive Haar measure on `E`.
* `TauCeti.not_forall_waveOp_eq_abs_rpow`: the equality case `waveOp u = |u|^q` when
  `(d - 1)(q - 1) ≤ 2`.
* `TauCeti.not_forall_mul_abs_rpow_le_waveOp_of_finrank_eq_one`: in one space dimension every
  `q > 1` is allowed for `A * |u|^q ≤ waveOp u`.
* `TauCeti.not_forall_waveOp_eq_abs_rpow_of_finrank_eq_one`: the equality case in one space
  dimension for every `q > 1`.
* `TauCeti.not_forall_mul_abs_rpow_le_waveOp_of_integral_nonneg`: the inequality form when
  `∫ timeDeriv u 0 x dx ≥ 0` and the data are not both zero.
* `TauCeti.not_forall_waveOp_eq_abs_rpow_of_integral_nonneg`: its equality case.

## The argument

Let `F(t) = ∫ u(t, x) dx`, `P(t) = ∫ timeDeriv u t x dx` and `Q(t) = ∫ ∂ₜ²u(t, x) dx`. On the
fixed compact balls containing the supports, differentiation under the integral sign
(`TauCeti.hasDerivAt_integral_of_cone_support`) gives `F' = P` and `P' = Q`. Since `∫ Δu(t) = 0`,
integrating `A |u|^q ≤ waveOp u` yields `A ∫ |u|^q ≤ Q`, so `Q ≥ 0`, `P ≥ P(0) > 0` and `F` grows
at least linearly (`TauCeti.add_mul_sub_le_of_hasDerivAt_of_hasDerivAt_nonneg`). Jensen's inequality
on the closed ball of radius `R + t` (`TauCeti.mul_norm_integral_rpow_le_integral_norm_rpow`) gives
`Q(t) ≥ C (R + t)^(-d(q - 1)) F(t)^q` with `C = A * μ.real (ball 0 1) ^ (1 - q)`. The exponent
`k = d(q - 1)` is at most `q + 1` exactly when `(d - 1)(q - 1) ≤ 2`, contradicting Kato's
ordinary differential inequality (`TauCeti.not_forall_mul_rpow_le_of_linear_growth`).

When only `P(0) ≥ 0` is known, `P` is still nondecreasing on `[0, ∞)`. If it stayed `≤ 0` at
positive times it would vanish there, and so would `Q = P'` and with it `∫ |u(t)|^q`; then `u`
would vanish at positive times and, by continuity, so would its data. So `P(t₁) > 0` at some
`t₁ > 0`, and the first case applies to the translate `(t, x) ↦ u(t₁ + t, x)`, which is supported
in the cone `{‖x‖ ≤ (R + t₁) + t}`.

## Provenance

Adapted from `not_global_cauchy_solution` of PDEAtlas (https://github.com/lean-dojo/PDEAtlas),
commit `3109340`, `PDE/Hyperbolic/NonlinearWave/SmallData/` (`Mass.lean`, `Growth.lean`,
`Inequality.lean`, `Nonexistence.lean`), Apache-2.0. The ordinary differential inequality and
Jensen's inequality on a closed ball are factored into `TauCeti.Analysis.ODE.KatoInequality` and
`TauCeti.MeasureTheory.Integral.Average.Rpow.ClosedBall`. PDEAtlas works on `ℝ^(n + 1)` with
Lebesgue measure and coordinate derivatives; here space is any finite-dimensional inner product
space with any additive Haar measure, the solution satisfies the inequality `A * |u|^q ≤ waveOp u`,
and the radius `R` may have any sign.

## References

* T. Kato, *Blow-up of solutions of some nonlinear hyperbolic equations*, Comm. Pure Appl. Math.
  33 (1980), 501–505, the Theorem, p. 502, with its condition (3) on the data, and Lemma 2,
  pp. 504–505.
* F. John, *Blow-up of solutions of nonlinear wave equations in three space dimensions*,
  Manuscripta Math. 28 (1979), 235–268, p. 241, for Kato's result with data whose two integrals
  are nonnegative and not both zero.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010, §12.5.2, Theorem 2 and its proof.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set Function Module
open scoped Laplacian Topology ContDiff

/-- On a proper space, a function vanishing outside the closed ball `{‖x‖ ≤ r}` has compact
support. -/
private theorem hasCompactSupport_of_forall_lt_norm {E M : Type*} [SeminormedAddCommGroup E]
    [ProperSpace E] [Zero M] {f : E → M} {r : ℝ} (hf : ∀ x, r < ‖x‖ → f x = 0) :
    HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall 0 r) fun x hx ↦
    hf x (not_le.1 (mt mem_closedBall_zero_iff.2 hx))

section Blowup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- For a function jointly `C²` on `U ×ˢ univ` (with `U` open) and supported in the forward cone
`{‖x‖ ≤ R + s}` (`s ≥ 0`) satisfying `A |u|^q ≤ waveOp u` at time `t ∈ U` with `t ≥ 0`, integrating
removes the Laplacian and gives `A ∫ |u(t)|^q ≤ ∫ ∂ₜ²u(t)`. -/
private theorem mul_integral_abs_rpow_le {u : ℝ → E → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 (uncurry u) (U ×ˢ univ)) {A q R t : ℝ} (hq : 0 < q) (ht : 0 ≤ t)
    (htU : t ∈ U) (hs : ∀ s, 0 ≤ s → ∀ x, R + s < ‖x‖ → u s x = 0)
    (hwave : ∀ x, A * |u t x| ^ q ≤ waveOp u t x) :
    A * ∫ x, |u t x| ^ q ∂μ ≤ ∫ x, deriv (fun s ↦ timeDeriv u s x) t ∂μ := by
  have hc : HasCompactSupport (u t) := hasCompactSupport_of_forall_lt_norm (hs t ht)
  have hU_at (x : E) : ContDiffAt ℝ 2 (uncurry u) (t, x) :=
    hu.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨htU, mem_univ x⟩)
  have hut : ContDiff ℝ 2 (u t) := contDiff_iff_contDiffAt.2 fun x ↦ (hU_at x).uncurry_left
  have hΔ : Integrable (Δ (u t)) μ :=
    hut.continuous_laplacian.integrable_of_hasCompactSupport hc.laplacian
  have hpow : Integrable (fun x ↦ |u t x| ^ q) μ :=
    (hut.continuous.abs.rpow_const fun _ ↦ Or.inr hq.le).integrable_of_hasCompactSupport
      (hc.comp_left (g := fun y : ℝ ↦ |y| ^ q) (by simp [Real.zero_rpow hq.ne']))
  have hu₂ : Continuous fun x ↦ deriv (fun r ↦ deriv (fun v ↦ u v x) r) t :=
    continuous_iff_continuousAt.2 fun x ↦
      (ContDiffAt.uncurry_left (f := fun s y ↦ deriv (fun r ↦ deriv (fun v ↦ u v y) r) s)
        (((hU_at x).contDiffAt_deriv_fst (m := 1) (by norm_num)).contDiffAt_deriv_fst (m := 0)
          (by simp))).continuousAt
  have hs₂ : ∀ s, 0 ≤ s → ∀ x, R + s < ‖x‖ → deriv (fun r ↦ deriv (fun v ↦ u v x) r) s = 0 :=
    fun s hs' x hx ↦ deriv_eq_zero_of_cone_support
      (fun r hr y hy ↦ deriv_eq_zero_of_cone_support hs hr hy) hs' hx
  have hutt : Integrable (fun x ↦ deriv (fun s ↦ timeDeriv u s x) t) μ := by
    simp only [timeDeriv_def]
    exact hu₂.integrable_of_hasCompactSupport (hasCompactSupport_of_forall_lt_norm (hs₂ t ht))
  calc A * ∫ x, |u t x| ^ q ∂μ
      = ∫ x, (A * |u t x| ^ q + Δ (u t) x) ∂μ := by
        rw [integral_add (hpow.const_mul A) hΔ, integral_const_mul,
          integral_laplacian_eq_zero_of_hasCompactSupport hut hc, add_zero]
    _ ≤ ∫ x, deriv (fun s ↦ timeDeriv u s x) t ∂μ :=
        integral_mono ((hpow.const_mul A).add hΔ) hutt fun x ↦ by
          have := hwave x
          rw [waveOp_def] at this
          simp only [timeDeriv_def]
          linarith

/-- For a function jointly `C²` on `U ×ˢ univ` for an open set `U ⊇ [0, ∞)` and supported in the
forward cone `{‖x‖ ≤ R + t}`, the velocity integral `P(t) = ∫ timeDeriv u t x dx` is continuous on
every `[0, T]`. If moreover `A |u|^q ≤ waveOp u` at positive times (`A ≥ 0`, `q > 0`), then at each
`t > 0` the function `P` has derivative `Q(t) = ∫ ∂ₜ²u(t)`, with `A ∫ |u(t)|^q ≤ Q(t)` and
`0 ≤ Q(t)`. -/
private theorem integral_timeDeriv_cone {u : ℝ → E → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hU0 : Ici 0 ⊆ U) (hu : ContDiffOn ℝ 2 (uncurry u) (U ×ˢ univ)) {A q R : ℝ} (hA : 0 ≤ A)
    (hq : 0 < q) (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → u t x = 0)
    (hwave : ∀ t, 0 < t → ∀ x, A * |u t x| ^ q ≤ waveOp u t x) :
    (∀ T, ContinuousOn (fun s ↦ ∫ x, timeDeriv u s x ∂μ) (Icc 0 T)) ∧
      ∀ t, 0 < t → HasDerivAt (fun s ↦ ∫ x, timeDeriv u s x ∂μ)
          (∫ x, deriv (fun s ↦ timeDeriv u s x) t ∂μ) t ∧
        A * ∫ x, |u t x| ^ q ∂μ ≤ ∫ x, deriv (fun s ↦ timeDeriv u s x) t ∂μ ∧
        0 ≤ ∫ x, deriv (fun s ↦ timeDeriv u s x) t ∂μ := by
  have hu₁ : ContDiffOn ℝ 1 (uncurry fun s x ↦ deriv (fun r ↦ u r x) s) (U ×ˢ univ) := fun p hp ↦
    ((hu.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp.1, mem_univ p.2⟩)).contDiffAt_deriv_fst
      (m := 1) (by norm_num)).contDiffWithinAt
  have hs₁ : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → deriv (fun r ↦ u r x) t = 0 :=
    fun t ht x hx ↦ deriv_eq_zero_of_cone_support hs ht hx
  simp only [timeDeriv_def]
  refine ⟨fun T ↦ continuousOn_integral_of_cone_support
    (hu₁.continuousOn.mono (prod_mono (Icc_subset_Ici_self.trans hU0) Subset.rfl)) hs₁,
    fun t ht ↦ ?_⟩
  have hQ : A * ∫ x, |u t x| ^ q ∂μ ≤ ∫ x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t ∂μ := by
    simpa only [timeDeriv_def] using
      mul_integral_abs_rpow_le hU hu hq ht.le (hU0 ht.le) hs (hwave t ht)
  exact ⟨hasDerivAt_integral_of_cone_support ht (hU.mem_nhds (hU0 ht.le)) hu₁ hs₁, hQ,
    (mul_nonneg hA (integral_nonneg fun _ ↦ by positivity)).trans hQ⟩

/-- **Kato's blow-up theorem (inequality form).** On a finite-dimensional real inner product space
`E` of dimension `d`, let `A > 0` and `q > 1` with `(d - 1)(q - 1) ≤ 2`. A function
`u : ℝ → E → ℝ` jointly `C²` on `U ×ˢ univ` for an open set `U ⊇ [0, ∞)` that vanishes outside the
forward cone `{‖x‖ ≤ R + t}` for `t ≥ 0` and has `∫ timeDeriv u 0 x dx > 0` cannot satisfy
`A * |u t x| ^ q ≤ waveOp u t x` at all positive times. The integral is against any additive Haar
measure on `E`. For `d ≥ 2` the condition on `q` is `q ≤ (d + 1)/(d - 1)`. -/
theorem not_forall_mul_abs_rpow_le_waveOp {u : ℝ → E → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hU0 : Ici 0 ⊆ U) (hu : ContDiffOn ℝ 2 (uncurry u) (U ×ˢ univ))
    {A q R : ℝ} (hA : 0 < A) (hq : 1 < q) (hcrit : ((finrank ℝ E : ℝ) - 1) * (q - 1) ≤ 2)
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → u t x = 0)
    (hg : 0 < ∫ x, timeDeriv u 0 x ∂μ) :
    ¬ ∀ t, 0 < t → ∀ x, A * |u t x| ^ q ≤ waveOp u t x := by
  intro hwave
  obtain ⟨hPc, hPQ⟩ := integral_timeDeriv_cone (μ := μ) hU hU0 hu hA.le (by linarith) hs hwave
  set F : ℝ → ℝ := fun t ↦ ∫ x, u t x ∂μ
  set P : ℝ → ℝ := fun t ↦ ∫ x, timeDeriv u t x ∂μ
  set Q : ℝ → ℝ := fun t ↦ ∫ x, deriv (fun s ↦ timeDeriv u s x) t ∂μ
  have hF (t : ℝ) (ht : 0 < t) : HasDerivAt F (P t) t := by
    simpa only [P, timeDeriv_def] using hasDerivAt_integral_of_cone_support (μ := μ) ht
      (hU.mem_nhds (hU0 ht.le)) (hu.of_le one_le_two) hs
  have hP (t : ℝ) (ht : 0 < t) : HasDerivAt P (Q t) t := (hPQ t ht).1
  have hQ_ge (t : ℝ) (ht : 0 < t) : A * ∫ x, |u t x| ^ q ∂μ ≤ Q t := (hPQ t ht).2.1
  have hFlin (t : ℝ) (ht : 0 ≤ t) : F 0 + P 0 * t ≤ F t := by
    simpa only [sub_zero] using add_mul_sub_le_of_hasDerivAt_of_hasDerivAt_nonneg ht
      (continuousOn_integral_of_cone_support
        (hu.continuousOn.mono (prod_mono (Icc_subset_Ici_self.trans hU0) Subset.rfl)) hs)
      (hPc t) (fun s hs' ↦ hF s hs'.1) (fun s hs' ↦ hP s hs'.1) fun s hs' ↦ (hPQ s hs'.1).2.2
  have hH : 0 < P 0 := hg
  obtain ⟨a, ha₀, haR, ha⟩ : ∃ a : ℝ, 0 < a ∧ 0 < R + a ∧ R + 2 * |F 0| / P 0 ≤ a :=
    ⟨max (max 1 (1 - R)) (R + 2 * |F 0| / P 0), by positivity, by
      linarith [le_max_left (max 1 (1 - R)) (R + 2 * |F 0| / P 0), le_max_right 1 (1 - R)],
      le_max_right _ _⟩
  have hlin (t : ℝ) (ht : a ≤ t) : P 0 / 2 * (R + t) ≤ F t := by
    have hta : R + 2 * |F 0| / P 0 ≤ t := ha.trans ht
    have h2 : P 0 * (2 * |F 0| / P 0) = 2 * |F 0| := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hta hH.le, neg_abs_le (F 0), hFlin t (by linarith)]
  have hC : 0 < A * μ.real (ball (0 : E) 1) ^ (1 - q) :=
    mul_pos hA (Real.rpow_pos_of_pos
      (ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne) _)
  refine not_forall_mul_rpow_le_of_linear_growth (F := F) (P := P) (Q := Q) (R := R) (a := a)
    (k := (finrank ℝ E : ℝ) * (q - 1)) hC hq (by nlinarith) (half_pos hH)
    (fun t ht ↦ hF t (by linarith)) (fun t ht ↦ hP t (by linarith)) hlin fun t ht ↦ ?_
  have ht₀ : 0 < t := by linarith
  have hFt : 0 < F t := (mul_pos (half_pos hH) (by linarith)).trans_le (hlin t ht)
  have hfp : IntegrableOn (fun x ↦ ‖u t x‖ ^ q) (closedBall (0 : E) (R + t)) μ :=
    ((continuousOn_univ.1 (hu.continuousOn.uncurry_left t (hU0 ht₀.le))).norm.rpow_const
      fun _ ↦ Or.inr (by linarith)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hj := mul_norm_integral_rpow_le_integral_norm_rpow (μ := μ) (x₀ := 0) hq.le hfp
    (ae_of_all _ fun x hx ↦ hs t ht₀.le x (not_le.1 (mt mem_closedBall_zero_iff.2 hx)))
  simp only [Real.norm_eq_abs] at hj
  rw [abs_of_pos hFt] at hj
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hj hA.le).trans (hQ_ge t ht₀)

/-- **Kato's blow-up theorem.** On a finite-dimensional real inner product space `E` of dimension
`d`, let `q > 1` with `(d - 1)(q - 1) ≤ 2`. A function
`u : ℝ → E → ℝ` jointly `C²` on `U ×ˢ univ` for an open set `U ⊇ [0, ∞)` that vanishes outside the
forward cone `{‖x‖ ≤ R + t}` for `t ≥ 0` and has `∫ timeDeriv u 0 x dx > 0` does not solve
`waveOp u = |u|^q` at all positive times. The integral is against any additive Haar measure on `E`.
For `d ≥ 2` the condition on `q` is `q ≤ (d + 1)/(d - 1)`. -/
theorem not_forall_waveOp_eq_abs_rpow {u : ℝ → E → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hU0 : Ici 0 ⊆ U) (hu : ContDiffOn ℝ 2 (uncurry u) (U ×ˢ univ)) {q R : ℝ}
    (hq : 1 < q) (hcrit : ((finrank ℝ E : ℝ) - 1) * (q - 1) ≤ 2)
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → u t x = 0)
    (hg : 0 < ∫ x, timeDeriv u 0 x ∂μ) :
    ¬ ∀ t, 0 < t → ∀ x, waveOp u t x = |u t x| ^ q :=
  fun h ↦ not_forall_mul_abs_rpow_le_waveOp hU hU0 hu one_pos hq hcrit hs hg
    fun t ht x ↦ by rw [one_mul, h t ht x]

/-- **Kato's blow-up theorem in one space dimension (inequality form).** If `E` has dimension one,
`A > 0` and `q > 1`, a function `u : ℝ → E → ℝ` jointly `C²` on `U ×ˢ univ` for an open set
`U ⊇ [0, ∞)` that vanishes outside the forward cone `{‖x‖ ≤ R + t}` for `t ≥ 0` and has
`∫ timeDeriv u 0 x dx > 0` cannot satisfy `A * |u t x| ^ q ≤ waveOp u t x` at all positive
times. -/
theorem not_forall_mul_abs_rpow_le_waveOp_of_finrank_eq_one (hE : finrank ℝ E = 1)
    {u : ℝ → E → ℝ} {U : Set ℝ} (hU : IsOpen U) (hU0 : Ici 0 ⊆ U)
    (hu : ContDiffOn ℝ 2 (uncurry u) (U ×ˢ univ)) {A q R : ℝ} (hA : 0 < A) (hq : 1 < q)
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → u t x = 0)
    (hg : 0 < ∫ x, timeDeriv u 0 x ∂μ) :
    ¬ ∀ t, 0 < t → ∀ x, A * |u t x| ^ q ≤ waveOp u t x :=
  not_forall_mul_abs_rpow_le_waveOp hU hU0 hu hA hq (by simp [hE]) hs hg

/-- **Kato's blow-up theorem in one space dimension.** If `E` has dimension one and `q > 1`, a
function `u : ℝ → E → ℝ` jointly `C²` on `U ×ˢ univ` for an open set `U ⊇ [0, ∞)` that vanishes
outside the forward cone `{‖x‖ ≤ R + t}` for `t ≥ 0` and has `∫ timeDeriv u 0 x dx > 0` does not
solve `waveOp u = |u|^q` at all positive times. -/
theorem not_forall_waveOp_eq_abs_rpow_of_finrank_eq_one (hE : finrank ℝ E = 1) {u : ℝ → E → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hU0 : Ici 0 ⊆ U) (hu : ContDiffOn ℝ 2 (uncurry u) (U ×ˢ univ))
    {q R : ℝ} (hq : 1 < q)
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → u t x = 0)
    (hg : 0 < ∫ x, timeDeriv u 0 x ∂μ) :
    ¬ ∀ t, 0 < t → ∀ x, waveOp u t x = |u t x| ^ q :=
  not_forall_waveOp_eq_abs_rpow hU hU0 hu hq (by simp [hE]) hs hg

/-- Under `A |u|^q ≤ waveOp u` at positive times (`A, q > 0`), a function jointly `C²` on
`U ×ˢ univ` for an open set `U ⊇ [0, ∞)` and supported in the forward cone `{‖x‖ ≤ R + t}`,
whose velocity integral `P(t) = ∫ timeDeriv u t x dx` is `≥ 0` at `t = 0` and `≤ 0` at positive
times, vanishes at positive times. Indeed `P` is nondecreasing on `[0, ∞)`, so it vanishes on
`(0, ∞)`, and so does its derivative `∫ ∂ₜ²u(t)`, which bounds `A ∫ |u(t)|^q`. -/
private theorem eq_zero_of_integral_timeDeriv_nonpos {u : ℝ → E → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hU0 : Ici 0 ⊆ U) (hu : ContDiffOn ℝ 2 (uncurry u) (U ×ˢ univ))
    {A q R : ℝ} (hA : 0 < A) (hq : 0 < q) (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → u t x = 0)
    (hg : 0 ≤ ∫ x, timeDeriv u 0 x ∂μ) (hneg : ∀ t, 0 < t → ∫ x, timeDeriv u t x ∂μ ≤ 0)
    (hwave : ∀ t, 0 < t → ∀ x, A * |u t x| ^ q ≤ waveOp u t x) {t : ℝ} (ht : 0 < t) (x : E) :
    u t x = 0 := by
  obtain ⟨hPc, hPQ⟩ := integral_timeDeriv_cone (μ := μ) hU hU0 hu hA.le hq hs hwave
  set P : ℝ → ℝ := fun t ↦ ∫ x, timeDeriv u t x ∂μ
  set Q : ℝ → ℝ := fun t ↦ ∫ x, deriv (fun s ↦ timeDeriv u s x) t ∂μ
  have hP (t : ℝ) (ht : 0 < t) : HasDerivAt P (Q t) t := (hPQ t ht).1
  have hQ (t : ℝ) (ht : 0 < t) : A * ∫ x, |u t x| ^ q ∂μ ≤ Q t := (hPQ t ht).2.1
  -- `P` is nondecreasing on `[0, ∞)`, so it vanishes on `(0, ∞)`.
  have hP0 (t : ℝ) (ht : 0 < t) : P t = 0 := by
    have hmono : MonotoneOn P (Icc 0 t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) (hPc t)
        (fun s hs' ↦ by
          rw [interior_Icc] at hs'
          exact (hP s hs'.1).hasDerivWithinAt)
        (fun s hs' ↦ by
          rw [interior_Icc] at hs'
          exact (hPQ s hs'.1).2.2)
    exact le_antisymm (hneg t ht)
      (hg.trans (hmono (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht.le))
  -- Hence `Q = P' = 0` on `(0, ∞)`, which forces `∫ |u(t)|^q = 0`.
  by_contra hx
  have hQ0 : Q t = 0 := (hP t ht).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds ht) hP0))
  have hpos : 0 < ∫ y, |u t y| ^ q ∂μ :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      ((continuousOn_univ.1 (hu.continuousOn.uncurry_left t (hU0 ht.le))).abs.rpow_const
        fun _ ↦ Or.inr hq.le)
      (hasCompactSupport_of_forall_lt_norm fun y hy ↦ by
        rw [hs t ht.le y hy, abs_zero, Real.zero_rpow hq.ne'])
      (fun _ ↦ by positivity) (Real.rpow_pos_of_pos (abs_pos.2 hx) q).ne'
  nlinarith [hQ t ht]

/-- Under `A |u|^q ≤ waveOp u` at positive times (`A, q > 0`), a function jointly `C²` on
`U ×ˢ univ` for an open set `U ⊇ [0, ∞)`, supported in the forward cone `{‖x‖ ≤ R + t}`, with
`∫ timeDeriv u 0 x dx ≥ 0` and data `(u 0, timeDeriv u 0)` not both zero, has
`∫ timeDeriv u t x dx > 0` at some positive time `t`: otherwise `u` vanishes at positive times
(`eq_zero_of_integral_timeDeriv_nonpos`), and then so do its data, by continuity. -/
private theorem exists_pos_integral_timeDeriv_pos {u : ℝ → E → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hU0 : Ici 0 ⊆ U) (hu : ContDiffOn ℝ 2 (uncurry u) (U ×ˢ univ)) {A q R : ℝ} (hA : 0 < A)
    (hq : 0 < q) (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → u t x = 0)
    (hg : 0 ≤ ∫ x, timeDeriv u 0 x ∂μ) (hdata : u 0 ≠ 0 ∨ timeDeriv u 0 ≠ 0)
    (hwave : ∀ t, 0 < t → ∀ x, A * |u t x| ^ q ≤ waveOp u t x) :
    ∃ t, 0 < t ∧ 0 < ∫ x, timeDeriv u t x ∂μ := by
  by_contra! hneg
  have hzero (t : ℝ) (ht : 0 ≤ t) (x : E) : u t x = 0 := by
    rcases ht.lt_or_eq with ht | rfl
    · exact eq_zero_of_integral_timeDeriv_nonpos hU hU0 hu hA hq hs hg hneg hwave ht x
    have hc : ContinuousAt (fun s ↦ u s x) 0 :=
      (hu.continuousOn.continuousAt ((hU.prod isOpen_univ).mem_nhds
        ⟨hU0 self_mem_Ici, mem_univ x⟩)).comp (f := fun s : ℝ ↦ (s, x))
        (continuousAt_id.prodMk continuousAt_const)
    exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall (s := Ioi 0) fun s hs' ↦
        (eq_zero_of_integral_timeDeriv_nonpos hU hU0 hu hA hq hs hg hneg hwave hs' x).symm))
  rcases hdata with h | h
  · exact h (funext (hzero 0 le_rfl))
  · refine h (funext fun x ↦ ?_)
    rw [timeDeriv_def, Pi.zero_apply]
    exact ((hasDerivWithinAt_const 0 (Ici 0) (0 : ℝ)).congr (fun s hs' ↦ hzero s hs' x)
      (hzero 0 le_rfl x)).deriv_eq_zero (uniqueDiffOn_Ici 0 0 self_mem_Ici)

/-- **Kato's blow-up theorem for data with nonnegative velocity integral (inequality form).** On a
finite-dimensional real inner product space `E` of dimension `d`, let `A > 0` and `q > 1` with
`(d - 1)(q - 1) ≤ 2`. A function `u : ℝ → E → ℝ` jointly `C²` on `U ×ˢ univ` for an open set
`U ⊇ [0, ∞)` that vanishes outside the forward cone `{‖x‖ ≤ R + t}` for `t ≥ 0`, with
`∫ timeDeriv u 0 x dx ≥ 0` and data `(u 0, timeDeriv u 0)` not both zero, cannot satisfy
`A * |u t x| ^ q ≤ waveOp u t x` at all positive times. The integral is against any additive Haar
measure on `E`.

This contains Kato's second condition, `∫ timeDeriv u 0 x dx = 0` and `∫ u 0 x dx ≠ 0`, and the
condition that both integrals are nonnegative and not both zero. -/
theorem not_forall_mul_abs_rpow_le_waveOp_of_integral_nonneg {u : ℝ → E → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hU0 : Ici 0 ⊆ U) (hu : ContDiffOn ℝ 2 (uncurry u) (U ×ˢ univ))
    {A q R : ℝ} (hA : 0 < A) (hq : 1 < q) (hcrit : ((finrank ℝ E : ℝ) - 1) * (q - 1) ≤ 2)
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → u t x = 0)
    (hg : 0 ≤ ∫ x, timeDeriv u 0 x ∂μ) (hdata : u 0 ≠ 0 ∨ timeDeriv u 0 ≠ 0) :
    ¬ ∀ t, 0 < t → ∀ x, A * |u t x| ^ q ≤ waveOp u t x := by
  intro hwave
  obtain ⟨t₁, ht₁, hP₁⟩ := exists_pos_integral_timeDeriv_pos (μ := μ) hU hU0 hu hA
    (zero_lt_one.trans hq) hs hg hdata hwave
  -- Restart at the time `t₁`, where the velocity integral is positive.
  refine not_forall_mul_abs_rpow_le_waveOp (μ := μ) (u := fun s ↦ u (t₁ + s))
    (U := (t₁ + ·) ⁻¹' U) (R := R + t₁) (hU.preimage (continuous_const.add continuous_id))
    (fun s hs' ↦ hU0 (mem_Ici.2 (add_nonneg ht₁.le hs')))
    (hu.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun p hp ↦ ⟨hp.1, mem_univ _⟩) hA hq hcrit
    (fun s hs' x hx ↦ hs (t₁ + s) (by linarith) x (by linarith)) ?_ fun s hs' x ↦ ?_
  · simpa only [timeDeriv_comp_const_add, add_zero] using hP₁
  · rw [waveOp_comp_const_add]
    exact hwave (t₁ + s) (by linarith) x

/-- **Kato's blow-up theorem for data with nonnegative velocity integral.** On a
finite-dimensional real inner product space `E` of dimension `d`, let `q > 1` with
`(d - 1)(q - 1) ≤ 2`. A function `u : ℝ → E → ℝ` jointly `C²` on `U ×ˢ univ` for an open set
`U ⊇ [0, ∞)` that vanishes outside the forward cone `{‖x‖ ≤ R + t}` for `t ≥ 0`, with
`∫ timeDeriv u 0 x dx ≥ 0` and data `(u 0, timeDeriv u 0)` not both zero, does not solve
`waveOp u = |u|^q` at all positive times. The integral is against any additive Haar measure on
`E`. -/
theorem not_forall_waveOp_eq_abs_rpow_of_integral_nonneg {u : ℝ → E → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hU0 : Ici 0 ⊆ U) (hu : ContDiffOn ℝ 2 (uncurry u) (U ×ˢ univ)) {q R : ℝ}
    (hq : 1 < q) (hcrit : ((finrank ℝ E : ℝ) - 1) * (q - 1) ≤ 2)
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → u t x = 0)
    (hg : 0 ≤ ∫ x, timeDeriv u 0 x ∂μ) (hdata : u 0 ≠ 0 ∨ timeDeriv u 0 ≠ 0) :
    ¬ ∀ t, 0 < t → ∀ x, waveOp u t x = |u t x| ^ q :=
  fun h ↦ not_forall_mul_abs_rpow_le_waveOp_of_integral_nonneg hU hU0 hu one_pos hq hcrit hs hg
    hdata fun t ht x ↦ by rw [one_mul, h t ht x]

end Blowup

end TauCeti
