/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Improper.Abscissa
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Asymptotics.SuperexponentialDecay
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.IntegralEqImproper.DirichletTest
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Antiperiodic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A Laplace integral that converges everywhere and absolutely nowhere

Doetsch's example is the real function that vanishes for `t < log log 3` and equals
`(-1)ⁿ exp(eᵗ / 2)` for `log log n ≤ t < log log (n + 1)`, `n ≥ 3`. Its Laplace integral converges
as an improper integral at every point of the plane, and converges absolutely at no point: the
abscissa of convergence is `-∞` and the abscissa of absolute convergence is `+∞`. So the two
abscissae of a Laplace integral can be as far apart as possible, whereas those of an ordinary
Dirichlet series differ by at most `1`.

## Main definitions

* `TauCeti.doetschExample`: the function.

## Main results

* `TauCeti.doetschExample_of_mem_Ico`: its value on `[log log n, log log (n + 1))`, `n ≥ 3`.
* `TauCeti.laplaceAbscissaOfConv_doetschExample`,
  `TauCeti.laplaceAbscissaOfAbsConv_doetschExample`: the abscissa of convergence is `-∞` and that of
  absolute convergence is `+∞`; `TauCeti.abscissae_doetschExample` states both.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), §3, p. 18.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-- Doetsch's example: `0` for `t < log log 3`, and `(-1)ⁿ exp(eᵗ / 2)` for
`log log n ≤ t < log log (n + 1)` and `n ≥ 3`, where `n = ⌊exp (exp t)⌋`. -/
def doetschExample (t : ℝ) : ℝ :=
  if t < Real.log (Real.log 3) then 0
  else (-1) ^ ⌊Real.exp (Real.exp t)⌋₊ * Real.exp (Real.exp t / 2)

/-- The defining formula of `TauCeti.doetschExample`. -/
theorem doetschExample_def (t : ℝ) : doetschExample t = if t < Real.log (Real.log 3) then 0
    else (-1) ^ ⌊Real.exp (Real.exp t)⌋₊ * Real.exp (Real.exp t / 2) := (rfl)

/-- Doetsch's example vanishes on `(-∞, log log 3)`. -/
theorem doetschExample_of_lt {t : ℝ} (ht : t < Real.log (Real.log 3)) : doetschExample t = 0 := by
  rw [doetschExample_def, ite_eq_left ht]

/-- The value of Doetsch's example on `[log log 3, ∞)`. -/
theorem doetschExample_of_le {t : ℝ} (ht : Real.log (Real.log 3) ≤ t) :
    doetschExample t = (-1) ^ ⌊Real.exp (Real.exp t)⌋₊ * Real.exp (Real.exp t / 2) := by
  rw [doetschExample_def, ite_eq_right ht.not_gt]

/-- The value of Doetsch's example on the block `[log log n, log log (n + 1))` is
`(-1)ⁿ exp(eᵗ / 2)`, for `n ≥ 3`. -/
theorem doetschExample_of_mem_Ico {n : ℕ} (hn : 3 ≤ n) {t : ℝ}
    (ht : t ∈ Ico (Real.log (Real.log n)) (Real.log (Real.log (n + 1)))) :
    doetschExample t = (-1) ^ n * Real.exp (Real.exp t / 2) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hlogn' : 0 < Real.log (n + 1) := Real.log_pos (by linarith)
  have hfloor : ⌊Real.exp (Real.exp t)⌋₊ = n := by
    rw [Nat.floor_eq_iff (Real.exp_pos _).le]
    constructor
    · rw [← Real.log_le_iff_le_exp (by linarith), ← Real.log_le_iff_le_exp hlogn]
      exact ht.1
    · rw [← Real.lt_log_iff_exp_lt (by linarith), ← Real.lt_log_iff_exp_lt hlogn']
      exact ht.2
  rw [doetschExample_of_le ((by gcongr : Real.log (Real.log 3) ≤ _).trans ht.1), hfloor]

/-- The absolute value of Doetsch's example on `[log log 3, ∞)`. -/
theorem abs_doetschExample_of_le {t : ℝ} (ht : Real.log (Real.log 3) ≤ t) :
    |doetschExample t| = Real.exp (Real.exp t / 2) := by
  simp [doetschExample_of_le ht, abs_mul]

private theorem measurable_neg_one_pow_floor_exp_exp :
    Measurable fun t : ℝ ↦ (-1 : ℝ) ^ ⌊Real.exp (Real.exp t)⌋₊ :=
  measurable_from_nat.comp (by fun_prop : Measurable fun t ↦ Real.exp (Real.exp t)).nat_floor

/-- Doetsch's example is measurable. -/
@[fun_prop]
theorem measurable_doetschExample : Measurable doetschExample := by
  unfold doetschExample
  exact .ite measurableSet_Iio measurable_const
    (measurable_neg_one_pow_floor_exp_exp.mul (by fun_prop))

/-- The sign `(-1)^⌊exp (exp t)⌋` times the derivative of `exp (exp t)`. Its primitive is bounded,
because the substitution `v = exp (exp t)` turns it into a primitive of `(-1)^⌊v⌋`. -/
private def signedDeriv (t : ℝ) : ℝ :=
  Real.exp (Real.exp t) * Real.exp t * (-1) ^ ⌊Real.exp (Real.exp t)⌋₊

private theorem locallyIntegrable_signedDeriv : LocallyIntegrable signedDeriv := by
  have hcont : Continuous fun t : ℝ ↦ Real.exp (Real.exp t) * Real.exp t := by fun_prop
  refine (hcont.locallyIntegrable (μ := volume)).mono
    (hcont.measurable.mul measurable_neg_one_pow_floor_exp_exp).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  simp [signedDeriv]

private theorem abs_intervalIntegral_signedDeriv_le (a b : ℝ) :
    |∫ t in a..b, signedDeriv t| ≤ 1 := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, abs_neg]
    exact this b a (le_of_not_ge hab)
  have hanti : Function.Antiperiodic (fun v : ℝ ↦ (-1 : ℝ) ^ ⌊v⌋) 1 := fun v ↦ by
    simp [Int.floor_add_one, zpow_add_one₀]
  have hsub : ∫ t in a..b, signedDeriv t =
      ∫ v in Real.exp (Real.exp a)..Real.exp (Real.exp b), (-1 : ℝ) ^ ⌊v⌋ := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le (by gcongr),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_deriv_smul_of_deriv_nonneg (f := fun t ↦ Real.exp (Real.exp t))
        (by fun_prop) (fun t _ ↦ (Real.hasDerivAt_exp t).exp) (fun t _ ↦ (by positivity)) hab]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [signedDeriv, smul_eq_mul]
    rw [← Int.natCast_floor_eq_floor (Real.exp_pos _).le, zpow_natCast]
  rw [hsub]
  simpa using hanti.norm_intervalIntegral_le (C := 1) (.of_forall fun v ↦ by simp) _ _

private theorem locallyIntegrable_doetschExample : LocallyIntegrable doetschExample := by
  have hcont : Continuous fun t : ℝ ↦ Real.exp (Real.exp t / 2) := by fun_prop
  refine (hcont.locallyIntegrable (μ := volume)).mono
    measurable_doetschExample.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases lt_or_ge t (Real.log (Real.log 3)) with ht | ht
  · rw [doetschExample_of_lt ht, abs_zero]
    positivity
  · exact (abs_doetschExample_of_le ht).le

/-- The truncated integrals of `e^{-xt} f(t)`, started at `log log 3`, converge for Doetsch's
example `f` and every real `x`. -/
private theorem exists_tendsto_intervalIntegral_doetschExample (x : ℝ) :
    ∃ L : ℝ, Tendsto (fun T : ℝ ↦ ∫ t in Real.log (Real.log 3)..T,
      Real.exp (-x * t) * doetschExample t) atTop (𝓝 L) := by
  -- on `[log log 3, ∞)` the integrand is `φ(t) = exp(-(x + 1) t - eᵗ / 2)` times `signedDeriv`
  set φ : ℝ → ℝ := fun t ↦ Real.exp (-(x + 1) * t - 1 / 2 * Real.exp t)
  have hφ := superexponentialDecay_exp_mul_sub_mul_exp (-(x + 1)) one_half_pos
  have hderiv : deriv φ = fun t ↦ -(x + 1) * φ t -
      1 / 2 * Real.exp (-x * t - 1 / 2 * Real.exp t) := by
    ext t
    have h : HasDerivAt φ (φ t * (-(x + 1) * 1 - 1 / 2 * Real.exp t)) t :=
      (((hasDerivAt_id t).const_mul _).sub ((Real.hasDerivAt_exp t).const_mul _)).exp
    have hexp : Real.exp (-x * t - 1 / 2 * Real.exp t) = φ t * Real.exp t := by
      rw [← Real.exp_add]
      ring_nf
    rw [h.deriv, hexp]
    ring
  have hφ' : IntegrableOn (deriv φ) (Ioi (Real.log (Real.log 3))) := by
    rw [hderiv]
    exact ((hφ.const_smul (-(x + 1))).sub
      ((superexponentialDecay_exp_mul_sub_mul_exp (-x) one_half_pos).const_smul
        (1 / 2 : ℝ))).integrableOn_Ioi _
  have hbdd : (fun T : ℝ ↦ ∫ t in Real.log (Real.log 3)..T, signedDeriv t) =O[atTop]
      (1 : ℝ → ℝ) :=
    .of_bound 1 <| .of_forall fun T ↦ by simpa using abs_intervalIntegral_signedDeriv_le _ T
  refine ⟨_, ((locallyIntegrable_signedDeriv.locallyIntegrableOn
    _).tendsto_intervalIntegral_smul_of_isBigO_one hbdd (by fun_prop) hφ'
      hφ.tendsto_zero).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (Real.log (Real.log 3))] with T hT
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht
  have hexp : φ t * (Real.exp (Real.exp t) * Real.exp t) =
      Real.exp (-x * t) * Real.exp (Real.exp t / 2) := by
    simp only [φ, ← Real.exp_add]
    ring_nf
  simp only [smul_eq_mul, signedDeriv, doetschExample_of_le ht.1, ← mul_assoc] at hexp ⊢
  rw [hexp]
  ring

/-- The improper Laplace integral of Doetsch's example converges at every real point. -/
private theorem improperLaplaceConvergent_doetschExample (x : ℝ) :
    ImproperLaplaceConvergent (fun t : ℝ ↦ (doetschExample t : ℂ)) x := by
  obtain ⟨L, hL⟩ := exists_tendsto_intervalIntegral_doetschExample x
  have hint (a b : ℝ) :
      IntervalIntegrable (fun t ↦ Real.exp (-x * t) * doetschExample t) volume a b :=
    (locallyIntegrable_doetschExample.intervalIntegrable a b).continuousOn_mul (by fun_prop)
  have hlim := (hL.const_add (∫ t in (0 : ℝ)..Real.log (Real.log 3),
    Real.exp (-x * t) * doetschExample t)).ofReal
  have hloc : LocallyIntegrable fun t : ℝ ↦ (doetschExample t : ℂ) :=
    locallyIntegrable_doetschExample.mono
      measurable_doetschExample.complex_ofReal.aestronglyMeasurable (.of_forall fun t ↦ by simp)
  refine HasImproperLaplace.improperLaplaceConvergent
    ⟨hloc.locallyIntegrableOn _, hlim.congr fun T ↦ ?_⟩
  rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
    ← intervalIntegral.integral_ofReal]
  simp

/-- **The abscissa of convergence of Doetsch's example is `-∞`**: its Laplace integral converges at
every point of the plane. -/
@[simp]
theorem laplaceAbscissaOfConv_doetschExample :
    laplaceAbscissaOfConv (fun t : ℝ ↦ (doetschExample t : ℂ)) = ⊥ :=
  (EReal.eq_bot_iff_forall_lt _).mpr fun y ↦ laplaceAbscissaOfConv_lt_iff.mpr
    ⟨y - 1, improperLaplaceConvergent_doetschExample _, EReal.coe_lt_coe_iff.mpr (sub_one_lt y)⟩

/-- **The abscissa of absolute convergence of Doetsch's example is `+∞`**: its Laplace integral
converges absolutely at no point of the plane. -/
@[simp]
theorem laplaceAbscissaOfAbsConv_doetschExample :
    laplaceAbscissaOfAbsConv (fun t : ℝ ↦ (doetschExample t : ℂ)) = ⊤ := by
  refine top_le_iff.mp (le_laplaceAbscissaOfAbsConv_iff.mpr fun x hx ↦ ?_)
  refine absurd hx (MeasureTheory.not_integrableOn_Ioi_of_eventually_le_norm one_pos 0 ?_)
  have hlim := (superexponentialDecay_exp_mul_sub_mul_exp x one_half_pos).tendsto_zero
  filter_upwards [hlim.eventually_le_const one_pos, eventually_ge_atTop (Real.log (Real.log 3))]
    with t ht ht'
  have hnorm : ‖cexp (-(x : ℂ) * t) • (doetschExample t : ℂ)‖ =
      (Real.exp (x * t - 1 / 2 * Real.exp t))⁻¹ := by
    have hre : (-(x : ℂ) * t).re = -x * t := by simp
    rw [norm_smul, Complex.norm_exp, hre, norm_real, Real.norm_eq_abs,
      abs_doetschExample_of_le ht', ← Real.exp_neg, ← Real.exp_add]
    ring_nf
  rw [hnorm]
  exact (one_le_inv₀ (Real.exp_pos _)).mpr ht

/-- **Doetsch's example**: the abscissa of convergence is `-∞` and the abscissa of absolute
convergence is `+∞`. -/
theorem abscissae_doetschExample :
    laplaceAbscissaOfConv (fun t : ℝ ↦ (doetschExample t : ℂ)) = ⊥ ∧
      laplaceAbscissaOfAbsConv (fun t : ℝ ↦ (doetschExample t : ℂ)) = ⊤ :=
  ⟨laplaceAbscissaOfConv_doetschExample, laplaceAbscissaOfAbsConv_doetschExample⟩

end TauCeti
