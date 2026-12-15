/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ModularForms.Terry.ResonantLogFreeObstruction.Analytic
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Instances.Matrix

/-! ### Strict-width cusp coordinates -/
@[expose] public noncomputable section

open Complex Finset Polynomial Set
open UpperHalfPlane
open scoped BigOperators Manifold Topology

namespace TauCeti
namespace ResonantLogFree

/-- The logarithmic coordinate associated to the strict-width parameter
`q_w = exp (2πiτ / w)`. -/
def strictWidthLogCoordinate (w : ℕ) (τ : ℂ) : ℂ :=
  2 * (Real.pi : ℂ) * I * τ / w

/-- The actual cusp solution obtained by evaluating a logarithmic-cover solution in the
strict-width coordinate.  The exponent is allowed to be any complex number. -/
def strictWidthSolution (w : ℕ) (ρ : ℂ) (c : ℕ → ℂ) (τ : ℂ) : ℂ :=
  logarithmicSolution ρ c (strictWidthLogCoordinate w τ)

/-- The `j`-th normalized derivative value in strict width `w`.  The factor `w⁻ʲ` is the
exact conversion from the Euler derivative in `q_w` to `(2πi)⁻¹ d/dτ`. -/
def strictWidthNormalizedDerivativeValue (w : ℕ) (ρ : ℂ) (j : ℕ)
    (c : ℕ → ℂ) (τ : ℂ) : ℂ :=
  (w : ℂ)⁻¹ ^ j *
    logarithmicDerivativeValue ρ j c (strictWidthLogCoordinate w τ)

/-- Translating by the strict width adds one turn on the logarithmic cover. -/
theorem strictWidthLogCoordinate_add_width {w : ℕ} (hw : 0 < w) (τ : ℂ) :
    strictWidthLogCoordinate w (τ + w) =
      strictWidthLogCoordinate w τ + 2 * (Real.pi : ℂ) * I := by
  unfold strictWidthLogCoordinate
  have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hw)
  field_simp

/-- The cusp realization has the expected scalar width monodromy, with no reality assumption
on the exponent. -/
theorem strictWidthSolution_add_width {w : ℕ} (hw : 0 < w) (ρ : ℂ)
    (c : ℕ → ℂ) (τ : ℂ) :
    strictWidthSolution w ρ c (τ + w) =
      Complex.exp (2 * (Real.pi : ℂ) * I * ρ) * strictWidthSolution w ρ c τ := by
  rw [strictWidthSolution, strictWidthSolution, strictWidthLogCoordinate_add_width hw,
    logarithmicSolution_add_two_pi_mul_I]

/-- The logarithmic coordinate has its displayed constant derivative. -/
theorem strictWidthLogCoordinate_hasDerivAt (w : ℕ) (τ : ℂ) :
    HasDerivAt (strictWidthLogCoordinate w)
      (2 * (Real.pi : ℂ) * I / w) τ := by
  unfold strictWidthLogCoordinate
  convert (hasDerivAt_id τ).const_mul (2 * (Real.pi : ℂ) * I / w) using 1
  · funext z
    dsimp
    ring
  · simp

/-- Successive strict-width normalized values are genuine successive normalized derivatives. -/
theorem strictWidthNormalizedDerivativeValue_hasDerivAt {s : ℕ} (hs : 1 ≤ s)
    {R : ℝ} {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ τ : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (c : FormalSolution s u ρ)
    {r : NNReal} {w : ℕ} (hr : (r : ℝ) < R)
    (hτ : ‖Complex.exp (strictWidthLogCoordinate w τ)‖ₑ < (r : ENNReal))
    (hw : 0 < w) (j : ℕ) :
    HasDerivAt (strictWidthNormalizedDerivativeValue w ρ j (c : ℕ → ℂ))
      (2 * (Real.pi : ℂ) * I *
        strictWidthNormalizedDerivativeValue w ρ (j + 1) (c : ℕ → ℂ) τ) τ := by
  have hlog := (logarithmicDerivativeValue_hasDerivAt hs hU c hr hτ j).comp τ
    (strictWidthLogCoordinate_hasDerivAt w τ)
  have hscaled := hlog.const_mul ((w : ℂ)⁻¹ ^ j)
  convert hscaled using 1
  · ext z
    rfl
  · have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hw)
    simp only [strictWidthNormalizedDerivativeValue, pow_succ]
    field_simp

/-- The actual monic Euler equation transported to strict width.  This is the elementary
coefficient identity consumed by an independently supplied Serre-to-Euler transport. -/
theorem strictWidthEquation_of_formalSolution {s : ℕ} (hs : 1 ≤ s)
    {R : ℝ} {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ τ : ℂ} {w : ℕ}
    (hU : HasExactTaylorCoefficients R U u)
    (hτ : Complex.exp (strictWidthLogCoordinate w τ) ∈ Metric.ball (0 : ℂ) R)
    (c : FormalSolution s u ρ) (hw : 0 < w) :
    (w : ℂ) ^ s * strictWidthNormalizedDerivativeValue w ρ s (c : ℕ → ℂ) τ +
      ∑ j : Fin s, U j (Complex.exp (strictWidthLogCoordinate w τ)) *
        (w : ℂ) ^ (j : ℕ) *
          strictWidthNormalizedDerivativeValue w ρ (j : ℕ) (c : ℕ → ℂ) τ = 0 := by
  have heq := logarithmicEquation_of_formalSolution hs hU hτ c
  have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hw)
  have hcancel (n : ℕ) : (w : ℂ) ^ n * (w : ℂ)⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
  simp only [strictWidthNormalizedDerivativeValue]
  calc
    (w : ℂ) ^ s * ((w : ℂ)⁻¹ ^ s *
        logarithmicDerivativeValue ρ s (c : ℕ → ℂ) (strictWidthLogCoordinate w τ)) +
        ∑ j : Fin s, U j (Complex.exp (strictWidthLogCoordinate w τ)) *
          (w : ℂ) ^ (j : ℕ) * ((w : ℂ)⁻¹ ^ (j : ℕ) *
            logarithmicDerivativeValue ρ (j : ℕ) (c : ℕ → ℂ)
              (strictWidthLogCoordinate w τ)) =
      logarithmicDerivativeValue ρ s (c : ℕ → ℂ) (strictWidthLogCoordinate w τ) +
        ∑ j : Fin s, U j (Complex.exp (strictWidthLogCoordinate w τ)) *
          logarithmicDerivativeValue ρ (j : ℕ) (c : ℕ → ℂ)
            (strictWidthLogCoordinate w τ) := by
      congr 1
      · rw [← mul_assoc, hcancel, one_mul]
      · apply Finset.sum_congr rfl
        intro j _hj
        rw [mul_assoc (U j _) ((w : ℂ) ^ (j : ℕ)),
          ← mul_assoc ((w : ℂ) ^ (j : ℕ)) ((w : ℂ)⁻¹ ^ (j : ℕ)),
          hcancel, one_mul]
    _ = 0 := heq

/-! ### Exact Serre-to-Euler transport -/

/-- Evaluation of a monic arbitrary-order Serre differential operator. -/
def serreMLDEValue (k : ℂ) (s : ℕ) (A : Fin s → UpperHalfPlane → ℂ)
    (F : UpperHalfPlane → ℂ) (τ : UpperHalfPlane) : ℂ :=
  let step : ℂ × (UpperHalfPlane → ℂ) → ℂ × (UpperHalfPlane → ℂ) :=
    fun state ↦ (state.1 + 2, Derivative.serreDerivative state.1 state.2)
  ((step^[s]) (k, F)).2 τ +
    ∑ j : Fin s, A j τ * ((step^[(j : ℕ)]) (k, F)).2 τ

/-- Restriction of the constructed strict-width cusp solution to the upper half-plane. -/
def strictWidthSolutionOnH (w : ℕ) (ρ : ℂ) (c : ℕ → ℂ)
    (τ : UpperHalfPlane) : ℂ :=
  strictWidthSolution w ρ c (τ : ℂ)

/-- The strict-width realization of any convergent gauge has its actual first derivative;
this statement does not assume that the gauge solves the Euler or Serre equation. -/
theorem strictWidthSolution_hasDerivAt_of_radius {c : ℕ → ℂ} {r : NNReal}
    (hrad : (r : ENNReal) ≤ (gaugeSeries c).radius) (hr0 : 0 < r)
    {w : ℕ} (hw : 0 < w) (ρ : ℂ) {τ : ℂ}
    (hτ : ‖Complex.exp (strictWidthLogCoordinate w τ)‖ₑ < (r : ENNReal)) :
    HasDerivAt (strictWidthSolution w ρ c)
      (2 * (Real.pi : ℂ) * I * strictWidthNormalizedDerivativeValue w ρ 1 c τ) τ := by
  have h := (logarithmicSolution_hasDerivAt_of_radius hrad hr0 ρ hτ).comp τ
    (strictWidthLogCoordinate_hasDerivAt w τ)
  convert h using 1
  · rfl
  · have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hw)
    simp only [strictWidthNormalizedDerivativeValue, pow_one]
    field_simp [hw0]

/-- The normalized derivative on the upper half-plane is exactly the displayed
strict-width value for every convergent gauge. -/
theorem normalizedDeriv_strictWidthSolutionOnH_of_radius {c : ℕ → ℂ} {r : NNReal}
    (hrad : (r : ENNReal) ≤ (gaugeSeries c).radius) (hr0 : 0 < r)
    {w : ℕ} (hw : 0 < w) (ρ : ℂ) (τ : UpperHalfPlane)
    (hτ : ‖Complex.exp (strictWidthLogCoordinate w (τ : ℂ))‖ₑ < (r : ENNReal)) :
    Derivative.normalizedDerivOfComplex (strictWidthSolutionOnH w ρ c) τ =
      strictWidthNormalizedDerivativeValue w ρ 1 c (τ : ℂ) := by
  have hraw := strictWidthSolution_hasDerivAt_of_radius hrad hr0 hw ρ hτ
  have hpositive : ∀ᶠ z : ℂ in nhds (τ : ℂ), 0 < z.im :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos
  have hevent : (strictWidthSolutionOnH w ρ c) ∘ UpperHalfPlane.ofComplex =ᶠ[
      nhds (τ : ℂ)] strictWidthSolution w ρ c := by
    filter_upwards [hpositive] with z hz
    simp [Function.comp_apply, strictWidthSolutionOnH,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  have hcompose : HasDerivAt
      ((strictWidthSolutionOnH w ρ c) ∘ UpperHalfPlane.ofComplex)
      (2 * (Real.pi : ℂ) * I * strictWidthNormalizedDerivativeValue w ρ 1 c (τ : ℂ))
      (τ : ℂ) := hraw.congr_of_eventuallyEq hevent
  unfold Derivative.normalizedDerivOfComplex
  rw [hcompose.deriv]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hconst : 2 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hconst, one_mul]

/-- An independently supplied exact Serre-to-Euler transport on the common coefficient and
gauge convergence domain.  Its datum does not assume that a gauge solves either equation.
The original monic Serre operator is multiplied by the exact strict-width factor `w^s`. -/
structure ExactSerreToEulerTransport (s w : ℕ) (k : ℂ)
    (A : Fin s → UpperHalfPlane → ℂ) (U : Fin s → ℂ → ℂ) (R : ℝ) : Prop where
  operator_identity : ∀ (ρ : ℂ) (c : ℕ → ℂ) (τ : UpperHalfPlane) (r : NNReal),
    0 < r → (r : ℝ) < R → (r : ENNReal) ≤ (gaugeSeries c).radius →
    ‖Complex.exp (strictWidthLogCoordinate w (τ : ℂ))‖ₑ < (r : ENNReal) →
    (w : ℂ) ^ s * serreMLDEValue k s A (strictWidthSolutionOnH w ρ c) τ =
      (w : ℂ) ^ s * strictWidthNormalizedDerivativeValue w ρ s c (τ : ℂ) +
        ∑ j : Fin s, U j (Complex.exp (strictWidthLogCoordinate w (τ : ℂ))) *
          (w : ℂ) ^ (j : ℕ) *
            strictWidthNormalizedDerivativeValue w ρ (j : ℕ) c (τ : ℂ)

/-- A genuine first-order transport in every positive strict width, with zero weight and
zero lower coefficient.  Its identity is proved for all convergent gauges, not just solutions. -/
theorem firstOrderZeroSerreTransport (w : ℕ) (hw : 0 < w) (R : ℝ) :
    ExactSerreToEulerTransport 1 w 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) R := by
  refine ⟨?_⟩
  intro ρ c τ r hr0 _hrR hrad hτ
  have hderiv := normalizedDeriv_strictWidthSolutionOnH_of_radius hrad hr0 hw ρ τ hτ
  simpa [serreMLDEValue, Derivative.serreDerivative_apply] using
    congrArg (fun z : ℂ ↦ (w : ℂ) * z) hderiv

/-- The width-one first-order transport is an actual instance of the independent datum. -/
theorem firstOrderWidthOneZeroSerreTransport (R : ℝ) :
    ExactSerreToEulerTransport 1 1 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) R :=
  firstOrderZeroSerreTransport 1 (by decide) R

/-- The width-two first-order transport uses the correct scaling of the monic Serre side. -/
theorem firstOrderWidthTwoZeroSerreTransport (R : ℝ) :
    ExactSerreToEulerTransport 1 2 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) R :=
  firstOrderZeroSerreTransport 2 (by decide) R

/-- The nonzero constant gauge used to test a transport independently of solution membership. -/
def constantOneGauge (n : ℕ) : ℂ := if n = 0 then 1 else 0

theorem constantOneGauge_radius_one :
    (1 : ENNReal) ≤ (gaugeSeries constantOneGauge).radius := by
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  have hs : Summable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq 0 (1 : ℝ)).summable
  have hn : Summable (fun n : ℕ ↦ ‖constantOneGauge n‖) := by
    apply hs.congr
    intro n
    by_cases h : n = 0 <;> simp [constantOneGauge, h]
  simpa [gaugeSeries, FormalMultilinearSeries.ofScalars_norm] using hn

theorem gaugeFunction_constantOneGauge (q : ℂ) : gaugeFunction constantOneGauge q = 1 := by
  rw [gaugeFunction_eq_tsum]
  simp [constantOneGauge]

theorem strictWidthSolution_constantOneGauge_ne_zero (w : ℕ) (ρ τ : ℂ) :
    strictWidthSolution w ρ constantOneGauge τ ≠ 0 := by
  simp [strictWidthSolution, logarithmicSolution, gaugeFunction_constantOneGauge]

/-- The constant gauge at the point `i` lies in a genuine positive convergence domain in
every positive strict width. -/
theorem strictWidth_at_I_norm_lt_one {w : ℕ} (hw : 0 < w) :
    ‖Complex.exp (strictWidthLogCoordinate w (UpperHalfPlane.I : ℂ))‖ₑ <
      (1 : ENNReal) := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hlog : strictWidthLogCoordinate w (UpperHalfPlane.I : ℂ) =
      (((-2 * Real.pi) / (w : ℝ) : ℝ) : ℂ) := by
    simp [strictWidthLogCoordinate, Complex.ofReal_div, Complex.ofReal_mul, mul_assoc]
  have hnorm : ‖Complex.exp (strictWidthLogCoordinate w (UpperHalfPlane.I : ℂ))‖ < 1 := by
    rw [Complex.norm_exp, hlog, Complex.ofReal_re]
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hwR
  have hnn : ‖Complex.exp (strictWidthLogCoordinate w (UpperHalfPlane.I : ℂ))‖₊ <
      (1 : NNReal) := by
    change ‖Complex.exp (strictWidthLogCoordinate w (UpperHalfPlane.I : ℂ))‖ < (1 : ℝ)
    exact hnorm
  exact (eNorm_lt_coe (r := (1 : NNReal))).2 hnn

/-- The first-order transport has a nonzero, convergent test gauge.  In particular, the
width-one and width-two instances do not rely on contradictory or empty-domain hypotheses. -/
theorem firstOrderZeroSerreTransport_nontrivial_test {w : ℕ} (hw : 0 < w) :
    (w : ℂ) * serreMLDEValue 0 1 (fun _ _ ↦ 0)
        (strictWidthSolutionOnH w 1 constantOneGauge) UpperHalfPlane.I =
      strictWidthSolution w 1 constantOneGauge (UpperHalfPlane.I : ℂ) ∧
    strictWidthSolution w 1 constantOneGauge (UpperHalfPlane.I : ℂ) ≠ 0 := by
  have htransport := (firstOrderZeroSerreTransport w hw 2).operator_identity
    1 constantOneGauge UpperHalfPlane.I 1 (by norm_num) (by norm_num)
    constantOneGauge_radius_one (strictWidth_at_I_norm_lt_one hw)
  have hvalue : logarithmicDerivativeValue 1 1 constantOneGauge
      (strictWidthLogCoordinate w (UpperHalfPlane.I : ℂ)) =
      strictWidthSolution w 1 constantOneGauge (UpperHalfPlane.I : ℂ) := by
    simp [logarithmicDerivativeValue, shiftedEulerValue, constantOneGauge,
      strictWidthSolution, logarithmicSolution, gaugeFunction_constantOneGauge]
  have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hw)
  have hscale : (w : ℂ) * strictWidthNormalizedDerivativeValue w 1 1 constantOneGauge
      (UpperHalfPlane.I : ℂ) = strictWidthSolution w 1 constantOneGauge
      (UpperHalfPlane.I : ℂ) := by
    rw [strictWidthNormalizedDerivativeValue, pow_one, hvalue,
      ← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
  have heq : (w : ℂ) * serreMLDEValue 0 1 (fun _ _ ↦ 0)
      (strictWidthSolutionOnH w 1 constantOneGauge) UpperHalfPlane.I =
      (w : ℂ) * strictWidthNormalizedDerivativeValue w 1 1 constantOneGauge
        (UpperHalfPlane.I : ℂ) := by
    simpa only [pow_one, zero_mul, Finset.sum_const_zero, add_zero] using htransport
  exact ⟨heq.trans hscale, strictWidthSolution_constantOneGauge_ne_zero w 1 _⟩

/-- A nonzero test of the independent width-one monic Serre transport. -/
theorem firstOrderWidthOne_nontrivial_test :
    serreMLDEValue 0 1 (fun _ _ ↦ 0)
        (strictWidthSolutionOnH 1 1 constantOneGauge) UpperHalfPlane.I =
      strictWidthSolution 1 1 constantOneGauge (UpperHalfPlane.I : ℂ) ∧
    strictWidthSolution 1 1 constantOneGauge (UpperHalfPlane.I : ℂ) ≠ 0 := by
  simpa using firstOrderZeroSerreTransport_nontrivial_test (w := 1) (by decide)

/-- A nonzero test of the independent width-two transport with the exact factor two. -/
theorem firstOrderWidthTwo_nontrivial_test :
    (2 : ℂ) * serreMLDEValue 0 1 (fun _ _ ↦ 0)
        (strictWidthSolutionOnH 2 1 constantOneGauge) UpperHalfPlane.I =
      strictWidthSolution 2 1 constantOneGauge (UpperHalfPlane.I : ℂ) ∧
    strictWidthSolution 2 1 constantOneGauge (UpperHalfPlane.I : ℂ) ≠ 0 := by
  simpa using firstOrderZeroSerreTransport_nontrivial_test (w := 2) (by decide)

/-! ### Coefficients of the changing-weight Serre iterate on an exponential -/

/-- The pure exponential is the actual strict-width realization of the constant gauge. -/
def strictWidthExponential (w : ℕ) (ρ : ℂ) (τ : UpperHalfPlane) : ℂ :=
  Complex.exp (ρ * strictWidthLogCoordinate w (τ : ℂ))

theorem strictWidthSolutionOnH_constantOneGauge (w : ℕ) (ρ : ℂ) :
    strictWidthSolutionOnH w ρ constantOneGauge = strictWidthExponential w ρ := by
  funext τ
  simp [strictWidthSolutionOnH, strictWidthSolution, logarithmicSolution,
    gaugeFunction_constantOneGauge, strictWidthExponential]

/-- Holomorphy of the pure exponential uses the actual entire function on the complex
plane and its restriction to the upper half-plane. -/
theorem strictWidthExponential_mdifferentiable (w : ℕ) (ρ : ℂ) :
    MDiff (strictWidthExponential w ρ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hwhole : Differentiable ℂ (fun z : ℂ ↦
      Complex.exp (ρ * strictWidthLogCoordinate w z)) := by
    intro z
    exact ((strictWidthLogCoordinate_hasDerivAt w z).const_mul ρ).cexp.differentiableAt
  apply hwhole.differentiableOn.congr
  intro z hz
  simp [strictWidthExponential, Function.comp_apply,
    UpperHalfPlane.ofComplex_apply_of_im_pos hz]

/-- The first normalized derivative of the actual exponential has factor `ρ/w`.
This identity holds throughout the upper half-plane, independently of a gauge radius. -/
theorem normalizedDeriv_strictWidthExponential {w : ℕ} (hw : 0 < w)
    (ρ : ℂ) (τ : UpperHalfPlane) :
    Derivative.normalizedDerivOfComplex (strictWidthExponential w ρ) τ =
      (ρ / (w : ℂ)) * strictWidthExponential w ρ τ := by
  have hraw := ((strictWidthLogCoordinate_hasDerivAt w (τ : ℂ)).const_mul ρ).cexp
  have hpositive : ∀ᶠ z : ℂ in nhds (τ : ℂ), 0 < z.im :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos
  have hevent : (strictWidthExponential w ρ) ∘ UpperHalfPlane.ofComplex =ᶠ[
      nhds (τ : ℂ)] (fun z : ℂ ↦ Complex.exp (ρ * strictWidthLogCoordinate w z)) := by
    filter_upwards [hpositive] with z hz
    simp [Function.comp_apply, strictWidthExponential,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  have hcompose := hraw.congr_of_eventuallyEq hevent
  unfold Derivative.normalizedDerivOfComplex
  rw [hcompose.deriv]
  have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hw)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [strictWidthExponential]
  field_simp [hw0, hpi, Complex.I_ne_zero]

/-- Product differentiation after removing the pure exponential gives the coefficient
derivative and the exact factor `ρ/w`, before any cusp limit is taken. -/
theorem normalizedDeriv_mul_strictWidthExponential {w : ℕ} (hw : 0 < w)
    (ρ : ℂ) {G : UpperHalfPlane → ℂ} (hG : MDiff G) (τ : UpperHalfPlane) :
    Derivative.normalizedDerivOfComplex (G * strictWidthExponential w ρ) τ =
      (Derivative.normalizedDerivOfComplex G τ + (ρ / (w : ℂ)) * G τ) *
        strictWidthExponential w ρ τ := by
  rw [Derivative.normalizedDerivOfComplex_mul G (strictWidthExponential w ρ) hG
    (strictWidthExponential_mdifferentiable w ρ)]
  simp only [Pi.add_apply, Pi.mul_apply, normalizedDeriv_strictWidthExponential hw]
  ring

/-- Removing the nonzero strict-width exponential from a Serre iterate leaves this
coefficient.  The recursion retains the weight shift at every step and the derivative
of the preceding coefficient; neither term can be dropped before taking the cusp limit. -/
def serreExponentialFactor (w : ℕ) (k ρ : ℂ) : ℕ → UpperHalfPlane → ℂ
  | 0 => fun _ ↦ 1
  | n + 1 => fun τ ↦
      Derivative.normalizedDerivOfComplex (serreExponentialFactor w k ρ n) τ +
        (ρ / (w : ℂ) - (k + 2 * (n : ℂ)) / 12 * EisensteinSeries.E2 τ) *
          serreExponentialFactor w k ρ n τ

/-- Every coefficient in the exponential recursion is holomorphic and bounded at the
cusp.  This uses the native Cauchy estimate for normalized derivatives and the actual
boundedness of `E2`, without an assumption about any lower MLDE coefficient. -/
theorem serreExponentialFactor_mdifferentiable_bounded (w : ℕ) (k ρ : ℂ) (n : ℕ) :
    MDiff (serreExponentialFactor w k ρ n) ∧
      IsBoundedAtImInfty (serreExponentialFactor w k ρ n) := by
  induction n with
  | zero =>
    exact ⟨mdifferentiable_const, Filter.const_boundedAtFilter atImInfty (1 : ℂ)⟩
  | succ n ih =>
    have hd := Derivative.normalizedDerivOfComplex_mdifferentiable ih.1
    have hbd := Derivative.isBoundedAtImInfty_normalizedDerivOfComplex ih.1 ih.2
    have hconstant : MDiff (fun _ : UpperHalfPlane ↦ ρ / (w : ℂ)) :=
      mdifferentiable_const
    have hweight : MDiff (fun _ : UpperHalfPlane ↦ (k + 2 * (n : ℂ)) / 12) :=
      mdifferentiable_const
    have hstep : MDiff (fun τ : UpperHalfPlane ↦
        ρ / (w : ℂ) - (k + 2 * (n : ℂ)) / 12 * EisensteinSeries.E2 τ) :=
      hconstant.sub (hweight.mul E2_mdifferentiable)
    have hbstep : IsBoundedAtImInfty (fun τ : UpperHalfPlane ↦
        ρ / (w : ℂ) - (k + 2 * (n : ℂ)) / 12 * EisensteinSeries.E2 τ) :=
      (Filter.const_boundedAtFilter atImInfty (ρ / (w : ℂ))).sub
        ((Filter.const_boundedAtFilter atImInfty ((k + 2 * (n : ℂ)) / 12)).mul
          EisensteinSeries.isBoundedAtImInfty_E2)
    exact ⟨hd.add (hstep.mul ih.1), hbd.add (hbstep.mul ih.2)⟩

/-- The derivative of each coefficient in the changing-weight recursion tends to zero
at the cusp.  It is a conclusion of holomorphy and boundedness, rather than a new
transport hypothesis. -/
theorem serreExponentialFactor_derivative_zero_atImInfty
    (w : ℕ) (k ρ : ℂ) (n : ℕ) :
    IsZeroAtImInfty
      (Derivative.normalizedDerivOfComplex (serreExponentialFactor w k ρ n)) := by
  obtain ⟨hd, hb⟩ := serreExponentialFactor_mdifferentiable_bounded w k ρ n
  exact Derivative.isZeroAtImInfty_normalizedDerivOfComplex hd hb

/-- The actual coefficient recursion has the changing-weight Serre product as its cusp
limit.  The coefficient derivative tends to zero by the native Cauchy estimate and
`E2` tends to one; the derivative term is not discarded by definition. -/
theorem serreExponentialFactor_tendsto (w : ℕ) (k ρ : ℂ) (n : ℕ) :
    Filter.Tendsto (serreExponentialFactor w k ρ n) atImInfty
      (nhds (∏ j ∈ Finset.range n, (ρ / (w : ℂ) - (k + 2 * (j : ℂ)) / 12))) := by
  induction n with
  | zero => simp [serreExponentialFactor]
  | succ n ih =>
    have hd : Filter.Tendsto
        (Derivative.normalizedDerivOfComplex (serreExponentialFactor w k ρ n))
        atImInfty (nhds 0) := serreExponentialFactor_derivative_zero_atImInfty w k ρ n
    have hc : Filter.Tendsto (fun _ : UpperHalfPlane ↦ ρ / (w : ℂ))
        atImInfty (nhds (ρ / (w : ℂ))) := tendsto_const_nhds
    have hk : Filter.Tendsto (fun _ : UpperHalfPlane ↦ (k + 2 * (n : ℂ)) / 12)
        atImInfty (nhds ((k + 2 * (n : ℂ)) / 12)) := tendsto_const_nhds
    have hstep := hc.sub (hk.mul EisensteinSeries.tendsto_E2_atImInfty)
    have hlimit := hd.add (hstep.mul ih)
    simpa [serreExponentialFactor, Finset.prod_range_succ, mul_comm] using hlimit

/-- The changing-weight iterate used by the actual monic Serre operator. -/
def serreChangingWeightIterate (k : ℂ) : ℕ →
    (UpperHalfPlane → ℂ) → (UpperHalfPlane → ℂ)
  | 0, F => F
  | n + 1, F =>
      Derivative.serreDerivative (k + 2 * (n : ℂ)) (serreChangingWeightIterate k n F)

/-- The original pair-state iteration is exactly the changing-weight recursion, including
its first component.  The step is applied after the preceding `n` steps. -/
theorem serreStateIteration_eq (k : ℂ) (F : UpperHalfPlane → ℂ) (n : ℕ) :
    let step : ℂ × (UpperHalfPlane → ℂ) → ℂ × (UpperHalfPlane → ℂ) :=
      fun state ↦ (state.1 + 2, Derivative.serreDerivative state.1 state.2)
    (step^[n]) (k, F) = (k + 2 * (n : ℂ), serreChangingWeightIterate k n F) := by
  let step : ℂ × (UpperHalfPlane → ℂ) → ℂ × (UpperHalfPlane → ℂ) :=
    fun state ↦ (state.1 + 2, Derivative.serreDerivative state.1 state.2)
  change (step^[n]) (k, F) = (k + 2 * (n : ℂ), serreChangingWeightIterate k n F)
  induction n with
  | zero => simp [serreChangingWeightIterate]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change (k + 2 * (n : ℂ) + 2,
        Derivative.serreDerivative (k + 2 * (n : ℂ)) (serreChangingWeightIterate k n F)) =
      (k + 2 * ((n + 1 : ℕ) : ℂ),
        Derivative.serreDerivative (k + 2 * (n : ℂ)) (serreChangingWeightIterate k n F))
    congr 1
    push_cast
    ring

/-- The factor recursion is derived from the original Serre iteration on the actual pure
exponential.  Its identification is an exact function identity, rather than a limit ansatz. -/
theorem serreChangingWeightIterate_strictWidthExponential {w : ℕ} (hw : 0 < w)
    (k ρ : ℂ) (n : ℕ) :
    serreChangingWeightIterate k n (strictWidthExponential w ρ) =
      serreExponentialFactor w k ρ n * strictWidthExponential w ρ := by
  induction n with
  | zero =>
    funext τ
    simp [serreChangingWeightIterate, serreExponentialFactor, Pi.mul_apply]
  | succ n ih =>
    simp only [serreChangingWeightIterate]
    rw [ih]
    funext τ
    have hG := (serreExponentialFactor_mdifferentiable_bounded w k ρ n).1
    have hD := normalizedDeriv_mul_strictWidthExponential hw ρ hG τ
    simp only [Derivative.serreDerivative_apply, Pi.mul_apply,
      serreExponentialFactor]
    rw [hD]
    simp only [div_eq_mul_inv]
    ring

/-- On the nonzero constant gauge, the original monic Serre operator equals the displayed
combination of its actual exponential factors.  In particular, the lower functions in
this expression are the original `A`, not independently chosen cusp constants. -/
theorem serreMLDEValue_strictWidthExponential {w : ℕ} (hw : 0 < w)
    (k ρ : ℂ) (s : ℕ) (A : Fin s → UpperHalfPlane → ℂ) (τ : UpperHalfPlane) :
    serreMLDEValue k s A (strictWidthExponential w ρ) τ =
      (serreExponentialFactor w k ρ s τ +
        ∑ j : Fin s, A j τ * serreExponentialFactor w k ρ (j : ℕ) τ) *
          strictWidthExponential w ρ τ := by
  unfold serreMLDEValue
  simp only [serreStateIteration_eq, serreChangingWeightIterate_strictWidthExponential hw,
    Pi.mul_apply]
  rw [add_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _hj
  ring

/-- The constant gauge gives the genuine monomial in every shifted Euler value. -/
theorem shiftedEulerValue_constantOneGauge (ρ : ℂ) (j : ℕ) (q : ℂ) :
    shiftedEulerValue ρ j constantOneGauge q = ρ ^ j := by
  simp [shiftedEulerValue, constantOneGauge]

/-- Canceling the normalized width factor on the actual constant gauge gives the
displayed monomial times its nonzero exponential. -/
theorem strictWidthNormalizedDerivativeValue_constantOneGauge {w : ℕ} (hw : 0 < w)
    (ρ : ℂ) (n : ℕ) (τ : UpperHalfPlane) :
    (w : ℂ) ^ n * strictWidthNormalizedDerivativeValue w ρ n constantOneGauge (τ : ℂ) =
      ρ ^ n * strictWidthExponential w ρ τ := by
  have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hw)
  have hcancel : (w : ℂ) ^ n * (w : ℂ)⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
  simp only [strictWidthNormalizedDerivativeValue, logarithmicDerivativeValue,
    shiftedEulerValue_constantOneGauge, strictWidthExponential]
  rw [← mul_assoc, hcancel, one_mul]
  ring

/-- Testing the independent transport on the nonzero constant gauge gives an exact
identity involving the original `A` and all exponents.  Its domain is precisely the
positive common convergence domain of the transport; no cusp-constant relation is assumed. -/
theorem ExactSerreToEulerTransport.constantGauge_identity {s w : ℕ} {k : ℂ}
    {A : Fin s → UpperHalfPlane → ℂ} {U : Fin s → ℂ → ℂ} {R : ℝ}
    (transport : ExactSerreToEulerTransport s w k A U R) (hw : 0 < w)
    (ρ : ℂ) (τ : UpperHalfPlane) (r : NNReal) (hr0 : 0 < r) (hrR : (r : ℝ) < R)
    (hr1 : (r : ENNReal) ≤ 1)
    (hτ : ‖Complex.exp (strictWidthLogCoordinate w (τ : ℂ))‖ₑ < (r : ENNReal)) :
    (w : ℂ) ^ s * (serreExponentialFactor w k ρ s τ +
        ∑ j : Fin s, A j τ * serreExponentialFactor w k ρ (j : ℕ) τ) =
      ρ ^ s + ∑ j : Fin s,
        U j (Complex.exp (strictWidthLogCoordinate w (τ : ℂ))) * ρ ^ (j : ℕ) := by
  have hrad := hr1.trans constantOneGauge_radius_one
  have ht := transport.operator_identity ρ constantOneGauge τ r hr0 hrR hrad hτ
  rw [strictWidthSolutionOnH_constantOneGauge] at ht
  apply mul_right_cancel₀ (show strictWidthExponential w ρ τ ≠ 0 from
    Complex.exp_ne_zero _)
  calc
    ((w : ℂ) ^ s * (serreExponentialFactor w k ρ s τ +
        ∑ j : Fin s, A j τ * serreExponentialFactor w k ρ (j : ℕ) τ)) *
        strictWidthExponential w ρ τ =
        (w : ℂ) ^ s * serreMLDEValue k s A (strictWidthExponential w ρ) τ := by
          rw [serreMLDEValue_strictWidthExponential hw]
          ring
    _ = (w : ℂ) ^ s * strictWidthNormalizedDerivativeValue w ρ s
          constantOneGauge (τ : ℂ) +
        ∑ j : Fin s, U j (Complex.exp (strictWidthLogCoordinate w (τ : ℂ))) *
          (w : ℂ) ^ (j : ℕ) *
          strictWidthNormalizedDerivativeValue w ρ (j : ℕ) constantOneGauge (τ : ℂ) := ht
    _ = (ρ ^ s + ∑ j : Fin s,
        U j (Complex.exp (strictWidthLogCoordinate w (τ : ℂ))) * ρ ^ (j : ℕ)) *
        strictWidthExponential w ρ τ := by
          rw [add_mul, Finset.sum_mul]
          congr 1
          · exact strictWidthNormalizedDerivativeValue_constantOneGauge hw ρ s τ
          · apply Finset.sum_congr rfl
            intro j _hj
            rw [mul_assoc,
              strictWidthNormalizedDerivativeValue_constantOneGauge hw ρ (j : ℕ) τ]
            ring

/-- The actual strict-width parameter tends to zero at the upper half-plane cusp. -/
theorem strictWidthQParam_tendsto_atImInfty {w : ℕ} (hw : 0 < w) :
    Filter.Tendsto (fun τ : UpperHalfPlane ↦
      Complex.exp (strictWidthLogCoordinate w (τ : ℂ))) atImInfty (nhds 0) := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  simpa [Function.Periodic.qParam, strictWidthLogCoordinate] using
    (UpperHalfPlane.qParam_tendsto_atImInfty hwR)

/-- Exact analytic coefficient data gives the actual coefficient values `U j 0` as
limits along the strict-width cusp, without a separate continuity assumption. -/
theorem strictWidthEulerCoefficient_tendsto {s : ℕ} {w : ℕ} (hw : 0 < w)
    {R : ℝ} {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ}
    (hU : HasExactTaylorCoefficients R U u) (j : Fin s) :
    Filter.Tendsto (fun τ : UpperHalfPlane ↦
      U j (Complex.exp (strictWidthLogCoordinate w (τ : ℂ))))
      atImInfty (nhds (U j 0)) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simp [hU.1]
  have hd : DifferentiableAt ℂ (U j) 0 :=
    ((hU.2 j).1 0 h0).differentiableAt (Metric.ball_mem_nhds 0 hU.1)
  exact hd.continuousAt.tendsto.comp (strictWidthQParam_tendsto_atImInfty hw)

/-- The exact original-coefficient identity holds on one common cusp tail for all
exponents.  The tail is derived from positive `R` and the actual `q_w → 0`; the final
indicial argument therefore needs no extra convergence-domain hypothesis. -/
theorem ExactSerreToEulerTransport.eventually_constantGauge_identity
    {s w : ℕ} {k : ℂ} {A : Fin s → UpperHalfPlane → ℂ}
    {U : Fin s → ℂ → ℂ} {R : ℝ}
    (transport : ExactSerreToEulerTransport s w k A U R) (hw : 0 < w) (hR : 0 < R) :
    ∀ᶠ τ : UpperHalfPlane in atImInfty, ∀ ρ : ℂ,
      (w : ℂ) ^ s * (serreExponentialFactor w k ρ s τ +
          ∑ j : Fin s, A j τ * serreExponentialFactor w k ρ (j : ℕ) τ) =
        ρ ^ s + ∑ j : Fin s,
          U j (Complex.exp (strictWidthLogCoordinate w (τ : ℂ))) * ρ ^ (j : ℕ) := by
  have hm : 0 < min R 1 := lt_min hR (by norm_num)
  let r : NNReal := ⟨min R 1 / 2, (half_pos hm).le⟩
  have hr0 : 0 < r := half_pos hm
  have hrR : (r : ℝ) < R := by
    change min R 1 / 2 < R
    linarith [min_le_left R (1 : ℝ)]
  have hr1 : (r : ENNReal) ≤ 1 := by
    have h : (r : ℝ) ≤ 1 := by
      change min R 1 / 2 ≤ 1
      linarith [min_le_right R (1 : ℝ)]
    exact_mod_cast h
  have htail := (strictWidthQParam_tendsto_atImInfty hw).eventually
    (Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < r from hr0))
  filter_upwards [htail] with τ hτ
  intro ρ
  have hnorm : ‖Complex.exp (strictWidthLogCoordinate w (τ : ℂ))‖ₑ <
      (r : ENNReal) := by
    have hnorm' : ‖Complex.exp (strictWidthLogCoordinate w (τ : ℂ))‖ < (r : ℝ) :=
      by simpa [Metric.mem_ball] using hτ
    exact_mod_cast hnorm'
  exact transport.constantGauge_identity hw ρ τ r hr0 hrR hr1 hnorm

/-! ### Finite polynomial coefficients for the original Serre exponential factors -/

/-- Coefficients of the Serre exponential factor as a polynomial in the strict-width
exponent.  Multiplication by `ρ/w` shifts the preceding coefficient, while the normalized
derivative acts on its actual upper half-plane coefficient function. -/
def serreExponentialCoefficient (w : ℕ) (k : ℂ) : ℕ → ℕ → UpperHalfPlane → ℂ
  | 0, j => fun _ ↦ if j = 0 then 1 else 0
  | n + 1, j => fun τ ↦
      Derivative.normalizedDerivOfComplex (serreExponentialCoefficient w k n j) τ +
        (w : ℂ)⁻¹ *
          (if j = 0 then 0 else serreExponentialCoefficient w k n (j - 1) τ) -
        (k + 2 * (n : ℂ)) / 12 * EisensteinSeries.E2 τ *
          serreExponentialCoefficient w k n j τ

/-- The polynomial coefficient support is bounded by the number of Serre steps. -/
theorem serreExponentialCoefficient_eq_zero_of_lt (w : ℕ) (k : ℂ)
    {n j : ℕ} (h : n < j) :
    serreExponentialCoefficient w k n j = 0 := by
  induction n generalizing j with
  | zero =>
    have hj : j ≠ 0 := by omega
    funext τ
    simp [serreExponentialCoefficient, hj]
  | succ n ih =>
    have hj : j ≠ 0 := by omega
    have hcur := ih (show n < j by omega)
    have hprev := ih (show n < j - 1 by omega)
    funext τ
    simp [serreExponentialCoefficient, hj, hcur, hprev,
      Derivative.normalizedDerivOfComplex]

/-- The diagonal polynomial coefficient is the exact normalized width factor `w⁻ⁿ`.
It is independent of the weight and nonzero when the width is positive. -/
theorem serreExponentialCoefficient_diagonal (w : ℕ) (k : ℂ) (n : ℕ) :
    serreExponentialCoefficient w k n n = fun _ ↦ (w : ℂ)⁻¹ ^ n := by
  induction n with
  | zero => simp [serreExponentialCoefficient]
  | succ n ih =>
    have hcur := serreExponentialCoefficient_eq_zero_of_lt w k
      (show n < n + 1 by omega)
    funext τ
    simp [serreExponentialCoefficient, hcur, ih, pow_succ, mul_comm,
      Derivative.normalizedDerivOfComplex]

/-- Each polynomial coefficient function is holomorphic and bounded at the cusp.
Its proof retains the derivative term and uses no assumption about `A` or its limits. -/
theorem serreExponentialCoefficient_mdifferentiable_bounded
    (w : ℕ) (k : ℂ) (n j : ℕ) :
    MDiff (serreExponentialCoefficient w k n j) ∧
      IsBoundedAtImInfty (serreExponentialCoefficient w k n j) := by
  induction n generalizing j with
  | zero =>
    exact ⟨mdifferentiable_const,
      Filter.const_boundedAtFilter atImInfty (if j = 0 then (1 : ℂ) else 0)⟩
  | succ n ih =>
    obtain ⟨hF, hbF⟩ := ih j
    have hprev : MDiff (fun τ : UpperHalfPlane ↦
        if j = 0 then (0 : ℂ) else serreExponentialCoefficient w k n (j - 1) τ) ∧
        IsBoundedAtImInfty (fun τ : UpperHalfPlane ↦
          if j = 0 then (0 : ℂ) else serreExponentialCoefficient w k n (j - 1) τ) := by
      by_cases hj : j = 0
      · simpa [hj] using
          (show MDiff (fun _ : UpperHalfPlane ↦ (0 : ℂ)) ∧
            IsBoundedAtImInfty (fun _ : UpperHalfPlane ↦ (0 : ℂ)) from
            ⟨mdifferentiable_const, Filter.const_boundedAtFilter atImInfty (0 : ℂ)⟩)
      · simpa [hj] using ih (j - 1)
    have hD := Derivative.normalizedDerivOfComplex_mdifferentiable hF
    have hbD := Derivative.isBoundedAtImInfty_normalizedDerivOfComplex hF hbF
    have hc : MDiff (fun _ : UpperHalfPlane ↦ (w : ℂ)⁻¹) := mdifferentiable_const
    have hk : MDiff (fun _ : UpperHalfPlane ↦ (k + 2 * (n : ℂ)) / 12) :=
      mdifferentiable_const
    have hmul := (hk.mul E2_mdifferentiable).mul hF
    have hbmul := ((Filter.const_boundedAtFilter atImInfty ((k + 2 * (n : ℂ)) / 12)).mul
      EisensteinSeries.isBoundedAtImInfty_E2).mul hbF
    exact ⟨(hD.add (hc.mul hprev.1)).sub hmul,
      (hbD.add ((Filter.const_boundedAtFilter atImInfty ((w : ℂ)⁻¹)).mul hprev.2)).sub
        hbmul⟩

/-- Each actual polynomial coefficient derivative has zero cusp limit by the native
Cauchy estimate, without assuming a coefficient limit in the independent transport. -/
theorem serreExponentialCoefficient_derivative_zero_atImInfty
    (w : ℕ) (k : ℂ) (n j : ℕ) :
    IsZeroAtImInfty
      (Derivative.normalizedDerivOfComplex (serreExponentialCoefficient w k n j)) := by
  obtain ⟨hF, hbF⟩ := serreExponentialCoefficient_mdifferentiable_bounded w k n j
  exact Derivative.isZeroAtImInfty_normalizedDerivOfComplex hF hbF

/-- Under an exact transport, every constructed formal solution is an actual solution of the
original Serre MLDE wherever the coefficient expansions are valid. -/
theorem serreMLDEValue_strictWidthSolution_eq_zero {s : ℕ} (hs : 1 ≤ s)
    {R : ℝ} {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    {w : ℕ} (hw : 0 < w) {k : ℂ} {A : Fin s → UpperHalfPlane → ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (transport : ExactSerreToEulerTransport s w k A U R)
    (c : FormalSolution s u ρ) (τ : UpperHalfPlane)
    (hτ : Complex.exp (strictWidthLogCoordinate w (τ : ℂ)) ∈ Metric.ball (0 : ℂ) R) :
    serreMLDEValue k s A (strictWidthSolutionOnH w ρ (c : ℕ → ℂ)) τ = 0 := by
  let q : ℂ := Complex.exp (strictWidthLogCoordinate w (τ : ℂ))
  have hqR : ‖q‖ < R := by simpa [q, Metric.mem_ball] using hτ
  let r : NNReal := ⟨(‖q‖ + R) / 2, by linarith [norm_nonneg q, hU.1]⟩
  have hr0 : 0 < r := by
    change 0 < (‖q‖ + R) / 2
    linarith [norm_nonneg q, hU.1]
  have hrR : (r : ℝ) < R := by
    change (‖q‖ + R) / 2 < R
    linarith
  have hqr : ‖q‖ₑ < (r : ENNReal) := by
    have hqr' : ‖q‖ < (r : ℝ) := by
      change ‖q‖ < (‖q‖ + R) / 2
      linarith
    exact_mod_cast hqr'
  have hrad : (r : ENNReal) ≤ (gaugeSeries (c : ℕ → ℂ)).radius :=
    formalSolution_le_radius hs hU c hrR
  have hscaled : (w : ℂ) ^ s *
      serreMLDEValue k s A (strictWidthSolutionOnH w ρ (c : ℕ → ℂ)) τ = 0 :=
    (transport.operator_identity ρ (c : ℕ → ℂ) τ r hr0 hrR hrad hqr).trans
      (strictWidthEquation_of_formalSolution hs hU hτ c hw)
  have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hw)
  exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero s hw0)

/-- The indicial polynomial read directly from the actual Euler coefficient functions. -/
def analyticIndicialPolynomial (s : ℕ) (U : Fin s → ℂ → ℂ) : ℂ[X] :=
  X ^ s + ∑ j : Fin s, C (U j 0) * X ^ (j : ℕ)

/-- Exact Taylor data preserves the original monic indicial convention under transport. -/
theorem analyticIndicialPolynomial_eq {s : ℕ} {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ}
    (hU : HasExactTaylorCoefficients R U u) :
    analyticIndicialPolynomial s U = indicialPolynomial s u := by
  unfold analyticIndicialPolynomial indicialPolynomial
  congr 1
  apply Finset.sum_congr rfl
  intro j _hj
  rw [value_zero_eq_coefficient_zero hU]

/-- The leading cusp polynomial of the actual changing-weight Serre iterate.  Its `j`-th
factor uses weight `k + 2j`, rather than the unshifted Euler monomial. -/
def serreIteratedIndicialPolynomial (k : ℂ) (n : ℕ) : ℂ[X] :=
  ∏ j ∈ Finset.range n, (X - C ((k + 2 * (j : ℂ)) / 12))

/-- The Serre indicial polynomial built from the original lower coefficients' cusp
constants.  The analytic identification of those constants is separate from this algebra. -/
def serreCuspIndicialPolynomial (k : ℂ) (s : ℕ) (a : Fin s → ℂ) : ℂ[X] :=
  serreIteratedIndicialPolynomial k s +
    ∑ j : Fin s, C (a j) * serreIteratedIndicialPolynomial k (j : ℕ)

/-- The monic strict-width indicial convention is `w^s P(X/w)` for the original Serre
polynomial `P`.  Thus its exponent is the exponent of the actual strict-width parameter. -/
def strictWidthSerreIndicialPolynomial (w : ℕ) (k : ℂ) (s : ℕ)
    (a : Fin s → ℂ) : ℂ[X] :=
  C ((w : ℂ) ^ s) * (serreCuspIndicialPolynomial k s a).comp (C ((w : ℂ)⁻¹) * X)

theorem serreIteratedIndicialPolynomial_succ (k : ℂ) (n : ℕ) :
    serreIteratedIndicialPolynomial k (n + 1) =
      serreIteratedIndicialPolynomial k n * (X - C ((k + 2 * (n : ℂ)) / 12)) := by
  simp only [serreIteratedIndicialPolynomial, Finset.prod_range_succ]

theorem serreIteratedIndicialPolynomial_monic (k : ℂ) (n : ℕ) :
    (serreIteratedIndicialPolynomial k n).Monic := by
  induction n with
  | zero => simp [serreIteratedIndicialPolynomial]
  | succ n ih =>
    rw [serreIteratedIndicialPolynomial_succ]
    exact ih.mul (Polynomial.monic_X_sub_C _)

theorem serreIteratedIndicialPolynomial_natDegree (k : ℂ) (n : ℕ) :
    (serreIteratedIndicialPolynomial k n).natDegree = n := by
  induction n with
  | zero => simp [serreIteratedIndicialPolynomial]
  | succ n ih =>
    rw [serreIteratedIndicialPolynomial_succ,
      (serreIteratedIndicialPolynomial_monic k n).natDegree_mul
        (Polynomial.monic_X_sub_C _), ih, Polynomial.natDegree_X_sub_C]

theorem serreIteratedIndicialPolynomial_eval (k μ : ℂ) (n : ℕ) :
    (serreIteratedIndicialPolynomial k n).eval μ =
      ∏ j ∈ Finset.range n, (μ - (k + 2 * (j : ℂ)) / 12) := by
  unfold serreIteratedIndicialPolynomial
  change (Polynomial.evalRingHom μ) (∏ j ∈ Finset.range n,
    (X - C ((k + 2 * (j : ℂ)) / 12))) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _hj
  simp

theorem serreCuspIndicialPolynomial_eval (k μ : ℂ) (s : ℕ) (a : Fin s → ℂ) :
    (serreCuspIndicialPolynomial k s a).eval μ =
      (∏ j ∈ Finset.range s, (μ - (k + 2 * (j : ℂ)) / 12)) +
        ∑ j : Fin s, a j *
          ∏ i ∈ Finset.range (j : ℕ), (μ - (k + 2 * (i : ℂ)) / 12) := by
  unfold serreCuspIndicialPolynomial
  change (Polynomial.evalRingHom μ) (serreIteratedIndicialPolynomial k s +
    ∑ j : Fin s, C (a j) * serreIteratedIndicialPolynomial k (j : ℕ)) = _
  rw [map_add, map_sum]
  simp [serreIteratedIndicialPolynomial_eval]

/-- The limiting evaluation matrix of the actual changing-weight Serre factors, sampled
at distinct integer exponents.  Its determinant is a Vandermonde determinant. -/
def serreCuspSampleMatrix (k : ℂ) (s : ℕ) : Matrix (Fin s) (Fin s) ℂ :=
  Matrix.of (fun i j ↦ (serreIteratedIndicialPolynomial k (j : ℕ)).eval (i : ℂ))

/-- The limiting sample matrix is invertible for every complex weight.  This is derived
from the monic changing-weight polynomial basis and distinct sample points. -/
theorem serreCuspSampleMatrix_det_ne_zero (k : ℂ) (s : ℕ) :
    (serreCuspSampleMatrix k s).det ≠ 0 := by
  have hdet := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i : Fin s ↦ (i : ℂ))
    (fun j : Fin s ↦ serreIteratedIndicialPolynomial k (j : ℕ))
    (fun j ↦ serreIteratedIndicialPolynomial_natDegree k (j : ℕ))
    (fun j ↦ serreIteratedIndicialPolynomial_monic k (j : ℕ))
  rw [serreCuspSampleMatrix, ← hdet]
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j hij
  apply Fin.ext
  change ((i.val : ℕ) : ℂ) = ((j.val : ℕ) : ℂ) at hij
  exact_mod_cast hij

/-- The actual evaluation matrix before taking the cusp limit, using strict-width
exponents `w i` so that the original normalized exponent tends to `i`. -/
def serreSampleMatrix (w : ℕ) (k : ℂ) (s : ℕ) (τ : UpperHalfPlane) :
    Matrix (Fin s) (Fin s) ℂ :=
  Matrix.of (fun i j ↦ serreExponentialFactor w k ((w : ℂ) * (i : ℂ)) (j : ℕ) τ)

/-- The actual sample matrix tends to its invertible changing-weight limit. -/
theorem serreSampleMatrix_tendsto {w : ℕ} (hw : 0 < w) (k : ℂ) (s : ℕ) :
    Filter.Tendsto (serreSampleMatrix w k s) atImInfty
      (nhds (serreCuspSampleMatrix k s)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have h := serreExponentialFactor_tendsto w k ((w : ℂ) * (i : ℂ)) (j : ℕ)
  have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hw)
  have hsample : ((w : ℂ) * (i : ℂ)) / (w : ℂ) = (i : ℂ) := by
    field_simp [hw0]
  simpa [serreSampleMatrix, serreCuspSampleMatrix,
    serreIteratedIndicialPolynomial_eval, hsample] using h

/-- The right-hand side of the actual finite sample system derived from the transport. -/
def serreSampleRHS (w : ℕ) (k : ℂ) (s : ℕ) (U : Fin s → ℂ → ℂ)
    (τ : UpperHalfPlane) (i : Fin s) : ℂ :=
  (((w : ℂ) * (i : ℂ)) ^ s + ∑ j : Fin s,
    U j (Complex.exp (strictWidthLogCoordinate w (τ : ℂ))) *
      ((w : ℂ) * (i : ℂ)) ^ (j : ℕ)) / (w : ℂ) ^ s -
    serreExponentialFactor w k ((w : ℂ) * (i : ℂ)) s τ

/-- Its cusp value is computed from the actual `U j 0` and original Serre polynomial. -/
def serreCuspSampleRHS (w : ℕ) (k : ℂ) (s : ℕ) (U : Fin s → ℂ → ℂ)
    (i : Fin s) : ℂ :=
  (((w : ℂ) * (i : ℂ)) ^ s + ∑ j : Fin s,
    U j 0 * ((w : ℂ) * (i : ℂ)) ^ (j : ℕ)) / (w : ℂ) ^ s -
    (serreIteratedIndicialPolynomial k s).eval (i : ℂ)

/-- The constants are constructed by Cramer's rule from the derived invertible cusp
system.  No existence or value of a limit of `A` is assumed in this definition. -/
def serreTransportCuspConstants (w : ℕ) (k : ℂ) (s : ℕ) (U : Fin s → ℂ → ℂ)
    (j : Fin s) : ℂ :=
  Matrix.cramer (serreCuspSampleMatrix k s) (serreCuspSampleRHS w k s U) j /
    (serreCuspSampleMatrix k s).det

/-- The actual sample right-hand side tends to its displayed cusp value. -/
theorem serreSampleRHS_tendsto {s w : ℕ} (hw : 0 < w) {k : ℂ}
    {R : ℝ} {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ}
    (hU : HasExactTaylorCoefficients R U u) :
    Filter.Tendsto (serreSampleRHS w k s U) atImInfty
      (nhds (serreCuspSampleRHS w k s U)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hw)
  have hsample : ((w : ℂ) * (i : ℂ)) / (w : ℂ) = (i : ℂ) := by
    field_simp [hw0]
  have hG : Filter.Tendsto (serreExponentialFactor w k ((w : ℂ) * (i : ℂ)) s)
      atImInfty (nhds ((serreIteratedIndicialPolynomial k s).eval (i : ℂ))) := by
    simpa [serreIteratedIndicialPolynomial_eval, hsample] using
      serreExponentialFactor_tendsto w k ((w : ℂ) * (i : ℂ)) s
  have hsum := tendsto_finsetSum Finset.univ (fun j _hj ↦
    (strictWidthEulerCoefficient_tendsto hw hU j).mul
      (show Filter.Tendsto (fun _ : UpperHalfPlane ↦
        ((w : ℂ) * (i : ℂ)) ^ (j : ℕ)) atImInfty
        (nhds (((w : ℂ) * (i : ℂ)) ^ (j : ℕ))) from tendsto_const_nhds))
  have hc : Filter.Tendsto (fun _ : UpperHalfPlane ↦ ((w : ℂ) * (i : ℂ)) ^ s)
      atImInfty (nhds (((w : ℂ) * (i : ℂ)) ^ s)) := tendsto_const_nhds
  have hd : Filter.Tendsto (fun _ : UpperHalfPlane ↦ (w : ℂ) ^ s)
      atImInfty (nhds ((w : ℂ) ^ s)) := tendsto_const_nhds
  exact ((hc.add hsum).div hd (pow_ne_zero s hw0)).sub hG

/-- The original lower coefficient vector solves the actual sample system on a common
cusp tail.  This follows from the transport tested on nonzero constant gauges. -/
theorem ExactSerreToEulerTransport.eventually_sampleSystem
    {s w : ℕ} {k : ℂ} {A : Fin s → UpperHalfPlane → ℂ}
    {U : Fin s → ℂ → ℂ} {R : ℝ}
    (transport : ExactSerreToEulerTransport s w k A U R) (hw : 0 < w) (hR : 0 < R) :
    ∀ᶠ τ : UpperHalfPlane in atImInfty,
      (serreSampleMatrix w k s τ).mulVec (fun j ↦ A j τ) = serreSampleRHS w k s U τ := by
  have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hw)
  filter_upwards [transport.eventually_constantGauge_identity hw hR] with τ hτ
  funext i
  change (∑ j : Fin s, serreExponentialFactor w k ((w : ℂ) * (i : ℂ)) (j : ℕ) τ *
      A j τ) = serreSampleRHS w k s U τ i
  have hsum : (∑ j : Fin s, serreExponentialFactor w k ((w : ℂ) * (i : ℂ)) (j : ℕ) τ *
      A j τ) = ∑ j : Fin s,
      A j τ * serreExponentialFactor w k ((w : ℂ) * (i : ℂ)) (j : ℕ) τ := by
    apply Finset.sum_congr rfl
    intro j _hj
    exact mul_comm _ _
  rw [hsum]
  unfold serreSampleRHS
  apply eq_sub_iff_add_eq.mpr
  apply (eq_div_iff (pow_ne_zero s hw0)).mpr
  simpa [mul_comm, add_comm] using hτ ((w : ℂ) * (i : ℂ))

/-- Cramer's expression is the determinant times the actual solution vector of a
finite matrix equation.  This algebra introduces no invertibility hypothesis. -/
theorem cramer_eq_det_smul_of_mulVec_eq {s : ℕ}
    (M : Matrix (Fin s) (Fin s) ℂ) (a b : Fin s → ℂ) (h : M.mulVec a = b) :
    Matrix.cramer M b = M.det • a := by
  rw [Matrix.cramer_eq_adjugate_mulVec, ← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply, smul_eq_mul]

/-- The original `A j` really tends to the constructed constant.  Invertibility is
derived from the monic changing-weight basis, and the actual transport supplies the
matrix equation; neither assertion is added as an assumption on the original operator. -/
theorem ExactSerreToEulerTransport.originalCoefficient_tendsto
    {s w : ℕ} {k : ℂ} {A : Fin s → UpperHalfPlane → ℂ}
    {U : Fin s → ℂ → ℂ} {R : ℝ} {u : Fin s → ℕ → ℂ}
    (transport : ExactSerreToEulerTransport s w k A U R) (hw : 0 < w)
    (hU : HasExactTaylorCoefficients R U u) (j : Fin s) :
    Filter.Tendsto (A j) atImInfty (nhds (serreTransportCuspConstants w k s U j)) := by
  have hM := serreSampleMatrix_tendsto hw k s
  have hb := serreSampleRHS_tendsto hw hU (k := k)
  have hdetcont : Continuous (fun M : Matrix (Fin s) (Fin s) ℂ ↦ M.det) :=
    continuous_id.matrix_det
  have hdet := hdetcont.continuousAt.tendsto.comp hM
  have hccont : Continuous (fun p : Matrix (Fin s) (Fin s) ℂ × (Fin s → ℂ) ↦
      Matrix.cramer p.1 p.2) := continuous_fst.matrix_cramer continuous_snd
  have hc := hccont.continuousAt.tendsto.comp (hM.prodMk_nhds hb)
  have hcn := (tendsto_pi_nhds.mp hc) j
  have hdet0 := serreCuspSampleMatrix_det_ne_zero k s
  have hquot := hcn.div hdet hdet0
  have hevent : (fun τ : UpperHalfPlane ↦
      Matrix.cramer (serreSampleMatrix w k s τ) (serreSampleRHS w k s U τ) j /
        (serreSampleMatrix w k s τ).det) =ᶠ[atImInfty] A j := by
    filter_upwards [transport.eventually_sampleSystem hw hU.1,
      hdet.eventually_ne hdet0] with τ hsys hnonzero
    have h := congrFun (cramer_eq_det_smul_of_mulVec_eq
      (serreSampleMatrix w k s τ) (fun i ↦ A i τ) (serreSampleRHS w k s U τ) hsys) j
    rw [h]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_cancel_left₀ _ hnonzero
  exact hquot.congr' hevent

theorem strictWidthSerreIndicialPolynomial_eval (w : ℕ) (k ρ : ℂ)
    (s : ℕ) (a : Fin s → ℂ) :
    (strictWidthSerreIndicialPolynomial w k s a).eval ρ =
      (w : ℂ) ^ s * (serreCuspIndicialPolynomial k s a).eval (ρ / (w : ℂ)) := by
  simp only [strictWidthSerreIndicialPolynomial, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
  congr 1
  congr 1
  simp only [div_eq_mul_inv, mul_comm]

/-- Positive width preserves the original Serre root under the exact width substitution;
no Euler-coefficient polynomial is renamed as an original Serre polynomial. -/
theorem strictWidthSerreIndicialPolynomial_root_iff {w : ℕ} (hw : 0 < w)
    (k ρ : ℂ) (s : ℕ) (a : Fin s → ℂ) :
    (strictWidthSerreIndicialPolynomial w k s a).eval ρ = 0 ↔
      (serreCuspIndicialPolynomial k s a).eval (ρ / (w : ℂ)) = 0 := by
  rw [strictWidthSerreIndicialPolynomial_eval]
  have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hw)
  simp only [mul_eq_zero, pow_ne_zero s hw0, false_or]

/-- Taking the limit of the actual operator identity identifies its original changing-
weight cusp polynomial.  The constants here are the proved limits of the original
`A j`, rather than additional data assumed in the transport. -/
theorem ExactSerreToEulerTransport.originalIndicialPolynomial_eq
    {s w : ℕ} {k : ℂ} {A : Fin s → UpperHalfPlane → ℂ}
    {U : Fin s → ℂ → ℂ} {R : ℝ} {u : Fin s → ℕ → ℂ}
    (transport : ExactSerreToEulerTransport s w k A U R) (hw : 0 < w)
    (hU : HasExactTaylorCoefficients R U u) :
    analyticIndicialPolynomial s U = strictWidthSerreIndicialPolynomial w k s
      (serreTransportCuspConstants w k s U) := by
  apply Polynomial.funext
  intro ρ
  let a := serreTransportCuspConstants w k s U
  have hsumA := tendsto_finsetSum Finset.univ (fun j _hj ↦
    (transport.originalCoefficient_tendsto hw hU j).mul
      (serreExponentialFactor_tendsto w k ρ (j : ℕ)))
  have hwc : Filter.Tendsto (fun _ : UpperHalfPlane ↦ (w : ℂ) ^ s)
      atImInfty (nhds ((w : ℂ) ^ s)) := tendsto_const_nhds
  have hleft := hwc.mul ((serreExponentialFactor_tendsto w k ρ s).add hsumA)
  have hsumU := tendsto_finsetSum Finset.univ (fun j _hj ↦
    (strictWidthEulerCoefficient_tendsto hw hU j).mul
      (show Filter.Tendsto (fun _ : UpperHalfPlane ↦ ρ ^ (j : ℕ))
        atImInfty (nhds (ρ ^ (j : ℕ))) from tendsto_const_nhds))
  have hρc : Filter.Tendsto (fun _ : UpperHalfPlane ↦ ρ ^ s)
      atImInfty (nhds (ρ ^ s)) := tendsto_const_nhds
  have hright := hρc.add hsumU
  have heq : (fun τ : UpperHalfPlane ↦ (w : ℂ) ^ s *
      (serreExponentialFactor w k ρ s τ +
        ∑ j : Fin s, A j τ * serreExponentialFactor w k ρ (j : ℕ) τ))
      =ᶠ[atImInfty] (fun τ ↦ ρ ^ s + ∑ j : Fin s,
        U j (Complex.exp (strictWidthLogCoordinate w (τ : ℂ))) * ρ ^ (j : ℕ)) := by
    filter_upwards [transport.eventually_constantGauge_identity hw hU.1] with τ hτ
    exact hτ ρ
  have hlimit := tendsto_nhds_unique (hleft.congr' heq) hright
  rw [strictWidthSerreIndicialPolynomial_eval, serreCuspIndicialPolynomial_eval]
  have heval : (∑ j : Fin s, C (U j 0) * X ^ (j : ℕ)).eval ρ =
      ∑ j : Fin s, U j 0 * ρ ^ (j : ℕ) := by
    change (Polynomial.evalRingHom ρ) (∑ j : Fin s, C (U j 0) * X ^ (j : ℕ)) = _
    rw [map_sum]
    simp
  simpa [analyticIndicialPolynomial, heval, a] using hlimit.symm

/-- The original Euler exponent gives a root of the original Serre polynomial at
`ρ / w`, after deriving its actual lower-coefficient cusp limits. -/
theorem ExactSerreToEulerTransport.originalIndicialPolynomial_root
    {s w : ℕ} {k ρ : ℂ} {A : Fin s → UpperHalfPlane → ℂ}
    {U : Fin s → ℂ → ℂ} {R : ℝ} {u : Fin s → ℕ → ℂ}
    (transport : ExactSerreToEulerTransport s w k A U R) (hw : 0 < w)
    (hU : HasExactTaylorCoefficients R U u)
    (hρ : (indicialPolynomial s u).eval ρ = 0) :
    (serreCuspIndicialPolynomial k s (serreTransportCuspConstants w k s U)).eval
      (ρ / (w : ℂ)) = 0 := by
  apply (strictWidthSerreIndicialPolynomial_root_iff hw k ρ s _).mp
  rw [← transport.originalIndicialPolynomial_eq hw hU, analyticIndicialPolynomial_eq hU]
  exact hρ

/-- Every compatible finite head therefore gives an actual strict-width Serre solution. -/
theorem serreMLDEValue_compatibleHead_eq_zero {s : ℕ} (hs : 1 ≤ s)
    {R : ℝ} {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hρ : (indicialPolynomial s u).eval ρ = 0)
    {w : ℕ} (hw : 0 < w) {k : ℂ} {A : Fin s → UpperHalfPlane → ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (transport : ExactSerreToEulerTransport s w k A U R)
    (head : CompatibleHead s u ρ (resonanceCutoff s u ρ hρ))
    (τ : UpperHalfPlane)
    (hτ : Complex.exp (strictWidthLogCoordinate w (τ : ℂ)) ∈ Metric.ball (0 : ℂ) R) :
    serreMLDEValue k s A
      (strictWidthSolutionOnH w ρ
        ((resonantFormalEquiv u ρ hρ).symm head : ℕ → ℂ)) τ = 0 :=
  serreMLDEValue_strictWidthSolution_eq_zero hs hw hU transport
    ((resonantFormalEquiv u ρ hρ).symm head) τ hτ

/-! ### Finite principal cutoff -/

/-- The integer-indexed gauge coefficient convention at a cusp. -/
def strictWidthGaugeCoefficient (c : ℕ → ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n then c n.toNat else 0

/-- Every constructed gauge has the explicit finite principal cutoff zero. -/
theorem strictWidthGaugeCoefficient_eq_zero_of_neg (c : ℕ → ℂ) {n : ℤ} (hn : n < 0) :
    strictWidthGaugeCoefficient c n = 0 := by
  simp [strictWidthGaugeCoefficient, not_le.mpr hn]

/-- At nonnegative indices the cusp coefficient is exactly the constructed gauge coefficient. -/
theorem strictWidthGaugeCoefficient_of_nonneg (c : ℕ → ℂ) {n : ℤ} (hn : 0 ≤ n) :
    strictWidthGaugeCoefficient c n = c n.toNat := by
  simp [strictWidthGaugeCoefficient, hn]

/-- The normalized finite obstruction endpoint simultaneously records the actual Serre
equation, normalized leading coefficient, finite principal cutoff, and the unchanged original
indicial-root convention. -/
theorem normalizedHead_strictWidthSerre_endpoint {s : ℕ} (hs : 1 ≤ s)
    {R : ℝ} {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hρ : (indicialPolynomial s u).eval ρ = 0)
    {w : ℕ} (hw : 0 < w) {k : ℂ} {A : Fin s → UpperHalfPlane → ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (transport : ExactSerreToEulerTransport s w k A U R)
    (head : NormalizedHead s u ρ (resonanceCutoff s u ρ hρ))
    (τ : UpperHalfPlane)
    (hτ : Complex.exp (strictWidthLogCoordinate w (τ : ℂ)) ∈ Metric.ball (0 : ℂ) R) :
    let c := (resonantFormalEquiv u ρ hρ).symm head.val
    serreMLDEValue k s A (strictWidthSolutionOnH w ρ (c : ℕ → ℂ)) τ = 0 ∧
      strictWidthGaugeCoefficient (c : ℕ → ℂ) 0 = 1 ∧
      (∀ n : ℤ, n < 0 → strictWidthGaugeCoefficient (c : ℕ → ℂ) n = 0) ∧
      (analyticIndicialPolynomial s U).eval ρ = 0 ∧
      (∀ j : Fin s, Filter.Tendsto (A j) atImInfty
        (nhds (serreTransportCuspConstants w k s U j))) ∧
      (serreCuspIndicialPolynomial k s (serreTransportCuspConstants w k s U)).eval
        (ρ / (w : ℂ)) = 0 := by
  let c := (resonantFormalEquiv u ρ hρ).symm head.val
  have hsolve : serreMLDEValue k s A
      (strictWidthSolutionOnH w ρ (c : ℕ → ℂ)) τ = 0 :=
    serreMLDEValue_compatibleHead_eq_zero hs hρ hw hU transport head.val τ hτ
  have hlead := actualGaugeLeadingCoefficient_compatibleHead hs hU hρ head.val
  rw [compatibleHeadEquivActualGaugeSolution, LinearEquiv.trans_apply,
    actualGaugeLeadingCoefficient_realization] at hlead
  have hc0 : (c : ℕ → ℂ) 0 = 1 := by
    exact hlead.trans head.property
  refine ⟨hsolve, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [strictWidthGaugeCoefficient] using hc0
  · intro n hn
    exact strictWidthGaugeCoefficient_eq_zero_of_neg (c : ℕ → ℂ) hn
  · rw [analyticIndicialPolynomial_eq hU]
    exact hρ
  · exact transport.originalCoefficient_tendsto hw hU
  · exact transport.originalIndicialPolynomial_root hw hU hρ

end ResonantLogFree
end TauCeti
