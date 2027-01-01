/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Distributions.Gamma

/-!
# Density API for the Gamma distribution

This file connects the Gamma law to `HasPDF`, `pdf`, and the Radon--Nikodym derivative, allowing
consumers to pass between distributional and density formulations. It also records that the Gamma
measure is the zero measure when its shape or its rate is zero.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TauCeti.Probability

/-- The `ℝ≥0∞`-valued Gamma density is measurable. -/
theorem measurable_gammaPDF (a r : ℝ) : Measurable (gammaPDF a r) := by
  unfold gammaPDF
  exact (measurable_gammaPDFReal a r).ennreal_ofReal

/-- The Gamma measure of shape `0` is the zero measure: the normalizing factor `1 / Γ 0` is `0`. -/
@[simp]
theorem gammaMeasure_zero_left (r : ℝ) : gammaMeasure 0 r = 0 := by
  have h : gammaPDF 0 r = 0 := by ext; simp [gammaPDF, gammaPDFReal]
  rw [gammaMeasure, h, withDensity_zero]

/-- The Gamma measure of rate `0` is the zero measure, for every shape. -/
@[simp]
theorem gammaMeasure_zero_right (a : ℝ) : gammaMeasure a 0 = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact gammaMeasure_zero_left 0
  have h : gammaPDF a 0 = 0 := by ext; simp [gammaPDF, gammaPDFReal, ha]
  rw [gammaMeasure, h, withDensity_zero]

/-- The real Gamma density is continuous on the positive half-line for all shape and rate
parameters. -/
@[fun_prop]
theorem continuousOn_gammaPDFReal (a r : ℝ) :
    ContinuousOn (gammaPDFReal a r) (Set.Ioi 0) := by
  apply ContinuousOn.congr (f := fun x ↦ r ^ a / Real.Gamma a * x ^ (a - 1) *
    Real.exp (-(r * x)))
  · exact (continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦
      Or.inl (ne_of_gt hx))).mul (by fun_prop)
  · intro x hx
    rw [gammaPDFReal, ite_eq_left (le_of_lt hx)]

/-- For shape `a > 1` the real Gamma density is continuous on the whole line: it vanishes at the
origin. -/
@[fun_prop]
theorem continuous_gammaPDFReal {a : ℝ} (ha : 1 < a) (r : ℝ) : Continuous (gammaPDFReal a r) := by
  have := Real.continuous_rpow_const (sub_nonneg.2 ha.le)
  refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id
    fun x hx ↦ ?_
  simp [← hx, Real.zero_rpow (sub_pos.2 ha).ne']

/-- The Gamma density at a natural shape is the corresponding Erlang density formula. -/
theorem gammaPDFReal_nat_eq {k : ℕ} (hk : 1 ≤ k) {r x : ℝ} (hx : 0 ≤ x) :
    gammaPDFReal k r x = r ^ k / (k - 1).factorial * x ^ (k - 1) * Real.exp (-(r * x)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpow : x ^ ((↑(j + 1) : ℝ) - 1) = x ^ j := by
    rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast]
  rw [gammaPDFReal, ite_eq_left hx, Real.rpow_natCast, hpow,
    Nat.cast_succ, Real.Gamma_nat_eq_factorial, Nat.add_sub_cancel]

/-- Dividing the Erlang density of shape `k` and rate `r` by `r ^ k` leaves
`x ^ (k - 1) * exp (-(r * x)) / (k - 1)!`. -/
theorem gammaPDFReal_nat_div_pow {k : ℕ} (hk : 1 ≤ k) {r x : ℝ} (hr : r ≠ 0) (hx : 0 ≤ x) :
    gammaPDFReal k r x / r ^ k = x ^ (k - 1) * Real.exp (-(r * x)) / (k - 1).factorial := by
  rw [gammaPDFReal_nat_eq hk hx]
  have := Nat.factorial_pos (k - 1)
  field_simp

/-- The gamma density is integrable: it is a nonnegative function whose Lebesgue integral is `1`. -/
theorem integrable_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) := by
  refine ⟨(measurable_gammaPDFReal a r).aestronglyMeasurable, ?_⟩
  have h : ∫⁻ y, ENNReal.ofReal (gammaPDFReal a r y) = 1 := lintegral_gammaPDF_eq_one ha hr
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (gammaPDFReal_nonneg ha hr)), h]
  exact ENNReal.one_lt_top

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- A variable with a Gamma law has a density. -/
theorem hasPDF_of_hasLaw_gammaMeasure {a r : ℝ} (hX : HasLaw X (gammaMeasure a r) P) :
    HasPDF X P :=
  HasLaw.hasPDF (by simpa only [gammaMeasure] using hX)
    (measurable_gammaPDF a r).aemeasurable

/-- The density of a Gamma law is `gammaPDF`. -/
theorem pdf_eq_gammaPDF_of_hasLaw_gammaMeasure {a r : ℝ} (hX : HasLaw X (gammaMeasure a r) P) :
    pdf X P =ᵐ[volume] gammaPDF a r :=
  HasLaw.pdf_eq (by simpa only [gammaMeasure] using hX)
    (measurable_gammaPDF a r).aemeasurable

/-- The Radon--Nikodym derivative of a Gamma law is `gammaPDF`. -/
theorem rnDeriv_gammaMeasure (a r : ℝ) :
    (gammaMeasure a r).rnDeriv volume =ᵐ[volume] gammaPDF a r := by
  unfold gammaMeasure
  exact Measure.rnDeriv_withDensity volume (measurable_gammaPDF a r)

/-- The Gamma density of shape `n + 1` and rate one, with its tilt `exp (-s)` removed, is the
density `s^n / n!` on `[0, ∞)`. -/
theorem gammaPDF_mul_ofReal_exp (n : ℕ) (s : ℝ) :
    gammaPDF (n + 1) 1 s * ENNReal.ofReal (Real.exp s) =
      (Set.Ici (0 : ℝ)).indicator (fun s ↦ ENNReal.ofReal (s ^ n / n.factorial)) s := by
  by_cases hs : 0 ≤ s
  · have h := gammaPDFReal_nat_eq (k := n + 1) (r := 1) (Nat.le_add_left 1 n) hs
    push_cast at h
    rw [gammaPDF, h, Set.indicator_of_mem (Set.mem_Ici.mpr hs), ← ENNReal.ofReal_mul
      (by positivity)]
    congr 1
    rw [one_pow, one_mul, Real.exp_neg]
    field_simp
  · rw [gammaPDF_of_neg (not_le.mp hs), zero_mul,
      Set.indicator_of_notMem (show s ∉ Set.Ici 0 by simpa using hs)]

end TauCeti.Probability
