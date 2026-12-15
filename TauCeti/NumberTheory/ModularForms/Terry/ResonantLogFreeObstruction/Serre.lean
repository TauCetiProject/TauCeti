/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ModularForms.Terry.ResonantLogFreeObstruction.Analytic
public import Mathlib.NumberTheory.ModularForms.Derivative

/-! ### Strict-width cusp coordinates -/
@[expose] public noncomputable section

open Complex Finset Polynomial Set
open scoped BigOperators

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

/-- An independently supplied exact Serre-to-Euler transport.  Its datum is an operator
identity for every exponent and gauge sequence; it does not assume that any candidate solves
either equation. -/
structure ExactSerreToEulerTransport (s w : ℕ) (k : ℂ)
    (A : Fin s → UpperHalfPlane → ℂ) (U : Fin s → ℂ → ℂ) : Prop where
  operator_identity : ∀ (ρ : ℂ) (c : ℕ → ℂ) (τ : UpperHalfPlane),
    serreMLDEValue k s A (strictWidthSolutionOnH w ρ c) τ =
      (w : ℂ) ^ s * strictWidthNormalizedDerivativeValue w ρ s c (τ : ℂ) +
        ∑ j : Fin s, U j (Complex.exp (strictWidthLogCoordinate w (τ : ℂ))) *
          (w : ℂ) ^ (j : ℕ) *
            strictWidthNormalizedDerivativeValue w ρ (j : ℕ) c (τ : ℂ)

/-- Under an exact transport, every constructed formal solution is an actual solution of the
original Serre MLDE wherever the coefficient expansions are valid. -/
theorem serreMLDEValue_strictWidthSolution_eq_zero {s : ℕ} (hs : 1 ≤ s)
    {R : ℝ} {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    {w : ℕ} (hw : 0 < w) {k : ℂ} {A : Fin s → UpperHalfPlane → ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (transport : ExactSerreToEulerTransport s w k A U)
    (c : FormalSolution s u ρ) (τ : UpperHalfPlane)
    (hτ : Complex.exp (strictWidthLogCoordinate w (τ : ℂ)) ∈ Metric.ball (0 : ℂ) R) :
    serreMLDEValue k s A (strictWidthSolutionOnH w ρ (c : ℕ → ℂ)) τ = 0 := by
  rw [transport.operator_identity]
  exact strictWidthEquation_of_formalSolution hs hU hτ c hw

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

/-- Every compatible finite head therefore gives an actual strict-width Serre solution. -/
theorem serreMLDEValue_compatibleHead_eq_zero {s : ℕ} (hs : 1 ≤ s)
    {R : ℝ} {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hρ : (indicialPolynomial s u).eval ρ = 0)
    {w : ℕ} (hw : 0 < w) {k : ℂ} {A : Fin s → UpperHalfPlane → ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (transport : ExactSerreToEulerTransport s w k A U)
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
    (transport : ExactSerreToEulerTransport s w k A U)
    (head : NormalizedHead s u ρ (resonanceCutoff s u ρ hρ))
    (τ : UpperHalfPlane)
    (hτ : Complex.exp (strictWidthLogCoordinate w (τ : ℂ)) ∈ Metric.ball (0 : ℂ) R) :
    let c := (resonantFormalEquiv u ρ hρ).symm head.val
    serreMLDEValue k s A (strictWidthSolutionOnH w ρ (c : ℕ → ℂ)) τ = 0 ∧
      strictWidthGaugeCoefficient (c : ℕ → ℂ) 0 = 1 ∧
      (∀ n : ℤ, n < 0 → strictWidthGaugeCoefficient (c : ℕ → ℂ) n = 0) ∧
      (analyticIndicialPolynomial s U).eval ρ = 0 := by
  let c := (resonantFormalEquiv u ρ hρ).symm head.val
  have hsolve : serreMLDEValue k s A
      (strictWidthSolutionOnH w ρ (c : ℕ → ℂ)) τ = 0 :=
    serreMLDEValue_compatibleHead_eq_zero hs hρ hw hU transport head.val τ hτ
  have hlead := actualGaugeLeadingCoefficient_compatibleHead hs hU hρ head.val
  rw [compatibleHeadEquivActualGaugeSolution, LinearEquiv.trans_apply,
    actualGaugeLeadingCoefficient_realization] at hlead
  have hc0 : (c : ℕ → ℂ) 0 = 1 := by
    exact hlead.trans head.property
  refine ⟨hsolve, ?_, ?_, ?_⟩
  · simpa [strictWidthGaugeCoefficient] using hc0
  · intro n hn
    exact strictWidthGaugeCoefficient_eq_zero_of_neg (c : ℕ → ℂ) hn
  · rw [analyticIndicialPolynomial_eq hU]
    exact hρ

end ResonantLogFree
end TauCeti
