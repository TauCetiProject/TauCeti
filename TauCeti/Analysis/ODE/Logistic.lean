/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ExistUnique

/-!
# Logistic growth

The logistic equation `x' = r x (1 - x / K)` models a population growing at the intrinsic rate
`r` in an environment of carrying capacity `K`. It is solved in closed form by

  `x t = K x₀ / (x₀ + (K - x₀) exp (-r t))`.

This file states the equation as the scalar vector field `TauCeti.logisticField r K`, whose
solutions on `[0, ∞)` (in the sense of Mathlib's `IsIntegralCurveOn`, with a one-sided derivative
at `0`) enter the statements as hypotheses, and proves that for `r ≥ 0`, `K > 0` and a
nonnegative initial value the solutions on `[0, ∞)` are exactly the curves that agree there with
the closed form. More generally, the same characterisation holds for all real parameters as long
as the denominator of the closed form does not vanish on `[0, ∞)`. Consequently, for `r > 0`,
every solution starting at a positive value tends to `K`, nondecreasing when it starts in `[0, K]`
and nonincreasing when it starts above `K`, and the solution starting at `0` is identically `0`.

## Main definitions

* `TauCeti.logisticField r K`: the field `x ↦ r x (1 - x / K)`.
* `TauCeti.logisticSolution r K x₀`: the curve `t ↦ K x₀ / (x₀ + (K - x₀) exp (-r t))`.

## Main results

* `TauCeti.hasDerivAt_logisticSolution`: the closed form solves the logistic equation wherever
  its denominator does not vanish, for all real parameters.
* `TauCeti.isIntegralCurveOn_logisticField_iff`: for `r ≥ 0`, `K > 0` and `x 0 ≥ 0`, a curve
  solves the logistic equation on `[0, ∞)` if and only if it agrees there with
  `logisticSolution r K (x 0)`.
* `TauCeti.isIntegralCurveOn_logisticField_iff_of_denom_ne_zero`: the same characterisation for
  all real parameters, provided the denominator of `logisticSolution r K (x 0)` does not vanish
  on `[0, ∞)`.
* `TauCeti.tendsto_atTop_of_isIntegralCurveOn_logisticField`: for `r, K > 0`, a solution with
  `x 0 > 0` tends to the carrying capacity `K`.
* `TauCeti.tendsto_logisticSolution_atTop_zero_of_neg`: for `r < 0` and `x₀ ≠ K` the logistic
  solution tends to `0`.
* `TauCeti.tendsto_atTop_zero_of_isIntegralCurveOn_logisticField`: for `r < 0`, a solution with
  `x 0 / K < 1` tends to `0`.
* `TauCeti.monotoneOn_of_isIntegralCurveOn_logisticField`,
  `TauCeti.antitoneOn_of_isIntegralCurveOn_logisticField`: for `r ≥ 0` a solution is
  nondecreasing on `[0, ∞)` when `0 ≤ x 0 ≤ K`, and for `K > 0` nonincreasing when `K ≤ x 0`.
* `TauCeti.eqOn_zero_of_isIntegralCurveOn_logisticField`: the solution with `x 0 = 0` vanishes.

## References

* P.-F. Verhulst, *Notice sur la loi que la population suit dans son accroissement*,
  Correspondance mathématique et physique 10 (1838), 113–121.
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, AMS 2012, Problem 1.15.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- The logistic vector field `x ↦ r x (1 - x / K)`, with intrinsic growth rate `r` and carrying
capacity `K`. -/
noncomputable def logisticField (r K x : ℝ) : ℝ :=
  r * x * (1 - x / K)

/-- Unfolding lemma for `logisticField`. -/
theorem logisticField_def (r K x : ℝ) : logisticField r K x = r * x * (1 - x / K) := (rfl)

/-- The empty population is an equilibrium of the logistic field. -/
@[simp]
theorem logisticField_zero (r K : ℝ) : logisticField r K 0 = 0 := by
  simp [logisticField_def]

/-- The carrying capacity is an equilibrium of the logistic field. -/
@[simp]
theorem logisticField_self (r K : ℝ) : logisticField r K K = 0 := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  · simp [logisticField_def, hK]

/-- The logistic field is a polynomial in `x`, hence smooth. -/
theorem contDiff_logisticField (r K : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (logisticField r K) := by
  unfold logisticField
  fun_prop

/-- The explicit solution `t ↦ K x₀ / (x₀ + (K - x₀) exp (-r t))` of the logistic equation with
initial value `x₀`. Its denominator equals `K` at `t = 0`; it is positive for all `t ≥ 0` when
`r ≥ 0`, `K > 0` and `x₀ ≥ 0`, and when `r ≤ 0`, `K > 0` and `x₀ ≤ K`. -/
noncomputable def logisticSolution (r K x₀ t : ℝ) : ℝ :=
  K * x₀ / (x₀ + (K - x₀) * Real.exp (-(r * t)))

/-- Unfolding lemma for `logisticSolution`, as a curve. -/
theorem logisticSolution_def (r K x₀ : ℝ) :
    logisticSolution r K x₀ = fun t ↦ K * x₀ / (x₀ + (K - x₀) * Real.exp (-(r * t))) := (rfl)

/-- The logistic solution takes its initial value at time `0`. -/
theorem logisticSolution_apply_zero (r : ℝ) {K : ℝ} (hK : K ≠ 0) (x₀ : ℝ) :
    logisticSolution r K x₀ 0 = x₀ := by
  simp [logisticSolution_def, hK]

/-- The logistic solution from `0` is identically `0`. -/
@[simp]
theorem logisticSolution_zero (r K : ℝ) : logisticSolution r K 0 = 0 := by
  ext t
  simp [logisticSolution_def]

/-- With carrying capacity `0` the logistic solution is identically `0`. -/
@[simp]
theorem logisticSolution_capacity_zero (r x₀ : ℝ) : logisticSolution r 0 x₀ = 0 := by
  ext t
  simp [logisticSolution_def]

/-- The logistic solution from the carrying capacity is constant. -/
@[simp]
theorem logisticSolution_self (r K : ℝ) : logisticSolution r K K = fun _ ↦ K := by
  ext t
  rcases eq_or_ne K 0 with rfl | hK
  · simp [logisticSolution_def]
  · simp [logisticSolution_def, hK]

/-- For `r ≥ 0`, `K > 0` and `x₀ ≥ 0` the denominator of the logistic solution is positive at
every `t ≥ 0`: it is `x₀ (1 - exp (-r t)) + K exp (-r t)` with `exp (-r t) ∈ (0, 1]`. -/
theorem logisticSolution_denom_pos {r K x₀ t : ℝ} (hr : 0 ≤ r) (hK : 0 < K)
    (hx₀ : 0 ≤ x₀) (ht : 0 ≤ t) : 0 < x₀ + (K - x₀) * Real.exp (-(r * t)) := by
  have hexp : Real.exp (-(r * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have := Real.exp_pos (-(r * t))
  nlinarith

/-- For `r ≥ 0`, `K > 0` and `x₀ > 0` the logistic solution is positive at every `t ≥ 0`. -/
theorem logisticSolution_pos {r K x₀ t : ℝ} (hr : 0 ≤ r) (hK : 0 < K) (hx₀ : 0 < x₀)
    (ht : 0 ≤ t) : 0 < logisticSolution r K x₀ t :=
  div_pos (mul_pos hK hx₀) (logisticSolution_denom_pos hr hK hx₀.le ht)

/-- For `r ≤ 0`, `K > 0` and `x₀ ≤ K` the denominator of the logistic solution is positive at
every `t ≥ 0`: it is at least `K`, because `K - x₀ ≥ 0` and `exp (-r t) ≥ 1`. -/
theorem logisticSolution_denom_pos_of_nonpos {r K x₀ t : ℝ} (hr : r ≤ 0) (hK : 0 < K)
    (hx₀ : x₀ ≤ K) (ht : 0 ≤ t) : 0 < x₀ + (K - x₀) * Real.exp (-(r * t)) := by
  have hexp : 1 ≤ Real.exp (-(r * t)) := Real.one_le_exp (by nlinarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hx₀) (sub_nonneg.2 hexp)]

/-- For `r ≤ 0`, `K < 0` and `K ≤ x₀` the denominator of the logistic solution is negative at
every `t ≥ 0`: it is at most `K`, because `K - x₀ ≤ 0` and `exp (-r t) ≥ 1`. -/
private theorem logisticSolution_denom_neg {r K x₀ t : ℝ} (hr : r ≤ 0) (hK : K < 0)
    (hx₀ : K ≤ x₀) (ht : 0 ≤ t) : x₀ + (K - x₀) * Real.exp (-(r * t)) < 0 := by
  linarith [logisticSolution_denom_pos_of_nonpos hr (neg_pos.2 hK) (neg_le_neg hx₀) ht]

/-- For `r ≥ 0` and `x₀ ≤ K` the denominator of the logistic solution is nonincreasing in time. -/
private theorem logisticSolution_denom_anti {r K x₀ s t : ℝ} (hr : 0 ≤ r) (hx₀K : x₀ ≤ K)
    (hst : s ≤ t) :
    x₀ + (K - x₀) * Real.exp (-(r * t)) ≤ x₀ + (K - x₀) * Real.exp (-(r * s)) := by
  gcongr

/-- For `r ≥ 0` and `K ≤ x₀` the denominator of the logistic solution is nondecreasing in time. -/
private theorem logisticSolution_denom_mono {r K x₀ s t : ℝ} (hr : 0 ≤ r) (hKx₀ : K ≤ x₀)
    (hst : s ≤ t) :
    x₀ + (K - x₀) * Real.exp (-(r * s)) ≤ x₀ + (K - x₀) * Real.exp (-(r * t)) := by
  have := logisticSolution_denom_anti (K := x₀) (x₀ := K) hr hKx₀ hst
  linarith

/-- **The closed form solves the logistic equation.** At every time where its denominator does
not vanish, the logistic solution has derivative `logisticField r K` of its value. This holds for
all real parameters. -/
theorem hasDerivAt_logisticSolution {r K x₀ t : ℝ}
    (h : x₀ + (K - x₀) * Real.exp (-(r * t)) ≠ 0) :
    HasDerivAt (logisticSolution r K x₀) (logisticField r K (logisticSolution r K x₀ t)) t := by
  have hD : HasDerivAt (fun u ↦ x₀ + (K - x₀) * Real.exp (-(r * u)))
      ((K - x₀) * (Real.exp (-(r * t)) * -r)) t := by
    have := ((hasDerivAt_id t).const_mul r).neg.exp.const_mul (K - x₀) |>.const_add x₀
    simpa using this
  rw [logisticSolution_def]
  refine ((hasDerivAt_const t (K * x₀)).div hD h).congr_deriv ?_
  beta_reduce
  rw [logisticField_def]
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  · field_simp
    ring

/-- For all real parameters, the logistic solution solves the logistic equation on `[0, ∞)` as
long as its denominator does not vanish there. -/
theorem isIntegralCurveOn_logisticSolution_of_denom_ne_zero {r K x₀ : ℝ}
    (hD : ∀ t ∈ Ici (0 : ℝ), x₀ + (K - x₀) * Real.exp (-(r * t)) ≠ 0) :
    IsIntegralCurveOn (logisticSolution r K x₀) (fun _ ↦ logisticField r K) (Ici 0) :=
  fun t ht ↦ (hasDerivAt_logisticSolution (hD t ht)).hasDerivWithinAt

/-- For `r ≥ 0`, `K ≥ 0` and `x₀ ≥ 0` the logistic solution solves the logistic equation on
`[0, ∞)`. (For `K = 0` it is identically `0`.) -/
theorem isIntegralCurveOn_logisticSolution {r K x₀ : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hx₀ : 0 ≤ x₀) :
    IsIntegralCurveOn (logisticSolution r K x₀) (fun _ ↦ logisticField r K) (Ici 0) := by
  rcases hK.eq_or_lt with rfl | hK
  · rw [logisticSolution_capacity_zero]
    exact (isIntegralCurve_const fun _ ↦ logisticField_zero r _).isIntegralCurveOn _
  · exact isIntegralCurveOn_logisticSolution_of_denom_ne_zero fun _ ht ↦
      (logisticSolution_denom_pos hr hK hx₀ ht).ne'

/-- **Solutions of the logistic equation, general parameters.** For all real `r`, `K` and a curve
`x` such that the denominator of the logistic solution from `x 0` does not vanish on `[0, ∞)`,
`x` solves the logistic equation on `[0, ∞)` if and only if it agrees there with the logistic
solution from `x 0`. -/
theorem isIntegralCurveOn_logisticField_iff_of_denom_ne_zero {r K : ℝ} {x : ℝ → ℝ}
    (hD : ∀ t ∈ Ici (0 : ℝ), x 0 + (K - x 0) * Real.exp (-(r * t)) ≠ 0) :
    IsIntegralCurveOn x (fun _ ↦ logisticField r K) (Ici 0) ↔
      EqOn x (logisticSolution r K (x 0)) (Ici 0) := by
  have hsol := isIntegralCurveOn_logisticSolution_of_denom_ne_zero hD
  have hK : K ≠ 0 := by simpa using hD 0 (mem_Ici.2 le_rfl)
  refine ⟨fun hx ↦ ?_, fun h t ht ↦ ?_⟩
  · exact hx.eqOn_of_contDiffAt hsol isPreconnected_Ici
      (fun _ _ ↦ (contDiff_logisticField r K).contDiffAt) (mem_Ici.2 le_rfl)
      (logisticSolution_apply_zero r hK (x 0)).symm
  · rw [h ht]
    exact (hsol t ht).congr h (h ht)

/-- **Solutions of the logistic equation.** For `r ≥ 0`, `K > 0` and a curve `x` with
`x 0 ≥ 0`, `x` solves the logistic equation on `[0, ∞)` if and only if it agrees there with the
logistic solution from `x 0`. -/
theorem isIntegralCurveOn_logisticField_iff {r K : ℝ} (hr : 0 ≤ r) (hK : 0 < K) {x : ℝ → ℝ}
    (h0 : 0 ≤ x 0) :
    IsIntegralCurveOn x (fun _ ↦ logisticField r K) (Ici 0) ↔
      EqOn x (logisticSolution r K (x 0)) (Ici 0) :=
  isIntegralCurveOn_logisticField_iff_of_denom_ne_zero fun _ ht ↦
    (logisticSolution_denom_pos hr hK h0 ht).ne'

/-- For `r > 0` and `x₀ ≠ 0` the logistic solution tends to the carrying capacity `K`. -/
theorem tendsto_logisticSolution_atTop {r : ℝ} (hr : 0 < r) (K : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    Tendsto (logisticSolution r K x₀) atTop (𝓝 K) := by
  have hexp : Tendsto (fun t ↦ Real.exp (-(r * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
  have h := (tendsto_const_nhds (x := K * x₀)).div
    ((hexp.const_mul (K - x₀)).const_add x₀) (by simpa using hx₀)
  rw [logisticSolution_def]
  convert h using 2
  simp [hx₀]

/-- For `r < 0` and `x₀ ≠ K` the logistic solution tends to `0`. -/
theorem tendsto_logisticSolution_atTop_zero_of_neg {r : ℝ} (hr : r < 0) {K x₀ : ℝ}
    (hK : K ≠ x₀) : Tendsto (logisticSolution r K x₀) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t ↦ Real.exp (r * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr)
  have h := (hexp.const_mul (K * x₀)).div ((hexp.const_mul x₀).add_const (K - x₀))
    (by simpa [sub_eq_zero] using hK)
  simp only [mul_zero, zero_add, zero_div] at h
  refine h.congr fun t ↦ ?_
  have hu := (Real.exp_pos (r * t)).ne'
  simp only [Pi.div_apply, logisticSolution_def, Real.exp_neg]
  rw [← mul_div_mul_right (K * x₀) _ hu]
  congr 1
  field_simp

/-- For `r ≥ 0` and an initial value in `[0, K]`, the logistic solution is nondecreasing on
`[0, ∞)`. -/
theorem monotoneOn_logisticSolution {r K x₀ : ℝ} (hr : 0 ≤ r) (hx₀ : 0 ≤ x₀)
    (hx₀K : x₀ ≤ K) : MonotoneOn (logisticSolution r K x₀) (Ici 0) := by
  rcases (hx₀.trans hx₀K).eq_or_lt with rfl | hK
  · rw [le_antisymm hx₀K hx₀, logisticSolution_zero]
    exact monotoneOn_const
  intro s _ t ht hst
  simp only [logisticSolution_def]
  exact div_le_div_of_nonneg_left (by positivity) (logisticSolution_denom_pos hr hK hx₀ ht)
    (logisticSolution_denom_anti hr hx₀K hst)

/-- For `r ≥ 0`, `K ≥ 0` and an initial value at least `K`, the logistic solution is
nonincreasing on `[0, ∞)`. (For `K = 0` it is identically `0`.) -/
theorem antitoneOn_logisticSolution {r K x₀ : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hKx₀ : K ≤ x₀) :
    AntitoneOn (logisticSolution r K x₀) (Ici 0) := by
  rcases hK.eq_or_lt with rfl | hK
  · rw [logisticSolution_capacity_zero]
    exact antitoneOn_const
  intro s hs t _ hst
  have hx₀ : 0 ≤ x₀ := hK.le.trans hKx₀
  simp only [logisticSolution_def]
  exact div_le_div_of_nonneg_left (by positivity) (logisticSolution_denom_pos hr hK hx₀ hs)
    (logisticSolution_denom_mono hr hKx₀ hst)

/-- **Convergence to the carrying capacity.** For `r, K > 0`, a solution of the logistic equation
on `[0, ∞)` that starts at a positive value tends to `K`. -/
theorem tendsto_atTop_of_isIntegralCurveOn_logisticField {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    {x : ℝ → ℝ} (hx : IsIntegralCurveOn x (fun _ ↦ logisticField r K) (Ici 0)) (h0 : 0 < x 0) :
    Tendsto x atTop (𝓝 K) := by
  have h := (isIntegralCurveOn_logisticField_iff hr.le hK h0.le).1 hx
  exact (tendsto_logisticSolution_atTop hr K h0.ne').congr'
    (eventually_ge_atTop 0 |>.mono fun _ ht ↦ (h ht).symm)

/-- **Extinction for a negative rate.** For `r < 0`, a solution `x` of the logistic equation on
`[0, ∞)` with `x 0 / K < 1` tends to `0`. The condition says that `x 0 < K` when `K > 0` and that
`K < x 0` when `K < 0`; it always holds for `K = 0`, where the field is `x ↦ r x`. -/
theorem tendsto_atTop_zero_of_isIntegralCurveOn_logisticField {r K : ℝ} (hr : r < 0)
    {x : ℝ → ℝ} (hx : IsIntegralCurveOn x (fun _ ↦ logisticField r K) (Ici 0))
    (h0 : x 0 / K < 1) : Tendsto x atTop (𝓝 0) := by
  rcases eq_or_ne K 0 with rfl | hK
  · -- The field is linear and the solution is `t ↦ x 0 * exp (r t)`.
    have hexp : IsIntegralCurveOn (fun t ↦ x 0 * Real.exp (r * t))
        (fun _ ↦ logisticField r 0) (Ici 0) := fun t _ ↦
      ((hasDerivAt_const_mul r).exp.const_mul (x 0)).hasDerivWithinAt.congr_deriv (by
        simp only [logisticField_def, div_zero]
        ring)
    have h := hx.eqOn_of_contDiffAt hexp isPreconnected_Ici
      (fun _ _ ↦ (contDiff_logisticField r 0).contDiffAt) (mem_Ici.2 le_rfl) (by simp)
    have hlim := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg hr)).const_mul (x 0)
    rw [mul_zero] at hlim
    exact hlim.congr' (eventually_ge_atTop 0 |>.mono fun _ ht ↦ (h ht).symm)
  · have hD (t : ℝ) (ht : 0 ≤ t) : x 0 + (K - x 0) * Real.exp (-(r * t)) ≠ 0 := by
      rcases hK.lt_or_gt with hK | hK
      · exact (logisticSolution_denom_neg hr.le hK ((div_lt_one_of_neg hK).1 h0).le ht).ne
      · exact (logisticSolution_denom_pos_of_nonpos hr.le hK ((div_lt_one hK).1 h0).le ht).ne'
    have h := (isIntegralCurveOn_logisticField_iff_of_denom_ne_zero hD).1 hx
    have hne : K ≠ x 0 := fun h ↦ h0.ne (by rw [← h, div_self hK])
    exact (tendsto_logisticSolution_atTop_zero_of_neg hr hne).congr'
      (eventually_ge_atTop 0 |>.mono fun _ ht ↦ (h ht).symm)

/-- **The extinct population stays extinct.** For all real parameters, a solution of the
logistic equation on `[0, ∞)` starting at `0` vanishes on `[0, ∞)`, because `0` is an equilibrium
of the field. -/
theorem eqOn_zero_of_isIntegralCurveOn_logisticField {r K : ℝ} {x : ℝ → ℝ}
    (hx : IsIntegralCurveOn x (fun _ ↦ logisticField r K) (Ici 0)) (h0 : x 0 = 0) :
    EqOn x 0 (Ici 0) := by
  have hzero : IsIntegralCurveOn (fun _ ↦ (0 : ℝ)) (fun _ ↦ logisticField r K) (Ici 0) :=
    (isIntegralCurve_const fun _ ↦ logisticField_zero r K).isIntegralCurveOn _
  have h := hx.eqOn_of_contDiffAt hzero isPreconnected_Ici
    (fun _ _ ↦ (contDiff_logisticField r K).contDiffAt) (mem_Ici.2 le_rfl) h0
  exact fun t ht ↦ by simpa using h ht

/-- For `r ≥ 0`, a solution of the logistic equation on `[0, ∞)` starting in `[0, K]` is
nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_of_isIntegralCurveOn_logisticField {r K : ℝ} (hr : 0 ≤ r) {x : ℝ → ℝ}
    (hx : IsIntegralCurveOn x (fun _ ↦ logisticField r K) (Ici 0)) (h0 : 0 ≤ x 0)
    (h0K : x 0 ≤ K) : MonotoneOn x (Ici 0) := by
  rcases h0.eq_or_lt with h0' | h0'
  · exact monotoneOn_const.congr (eqOn_zero_of_isIntegralCurveOn_logisticField hx h0'.symm).symm
  · have hK : 0 < K := h0'.trans_le h0K
    exact (monotoneOn_logisticSolution hr h0 h0K).congr
      ((isIntegralCurveOn_logisticField_iff hr hK h0).1 hx).symm

/-- For `r ≥ 0` and `K > 0`, a solution of the logistic equation on `[0, ∞)` starting at a value
at least `K` is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn_of_isIntegralCurveOn_logisticField {r K : ℝ} (hr : 0 ≤ r) (hK : 0 < K)
    {x : ℝ → ℝ} (hx : IsIntegralCurveOn x (fun _ ↦ logisticField r K) (Ici 0))
    (hK0 : K ≤ x 0) : AntitoneOn x (Ici 0) :=
  (antitoneOn_logisticSolution hr hK.le hK0).congr
    ((isIntegralCurveOn_logisticField_iff hr hK (hK.le.trans hK0)).1 hx).symm

end TauCeti
