/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.AllOrderFrobenius.LogCover
public import TauCeti.NumberTheory.ModularForms.Derivative.Basic
public import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.CuspIndicial

/-!
# First-order Serre transport and Frobenius cusp solutions

The fixed-weight first-order Serre operator is transported through width-one cusp coordinates.
Convergent Frobenius branches at a single indicial root solve the resulting first-order Serre
equation on the small-`q` cusp region. Arbitrary-order Serre-to-Euler conversion is not asserted
here. For scalar all-order logarithmic-cover solutions and their deck-translation law, see
`TauCeti.Analysis.ODE.Complex.AllOrderFrobenius.LogCover`.
-/

public noncomputable section

open Complex Filter Finset FormalMultilinearSeries Topology UpperHalfPlane
open scoped BigOperators ENNReal NNReal

namespace TauCeti

open ModularCovariantDifferentialEquations

/-- The lower coefficient of the fixed-weight first-order Serre equation corresponding to
the scalar Euler coefficient `β`. -/
def firstOrderSerreCoeff (k : ℂ) (β : ℂ → ℂ) (_ : Fin 1) (τ : ℍ) : ℂ :=
  β (Function.Periodic.qParam 1 τ) + k / 12 * EisensteinSeries.E2 τ

/-- A first-order scalar Euler coefficient family. -/
def firstOrderEulerCoeff (β : ℂ → ℂ) (_ : Fin 1) : ℂ → ℂ := β

/-- Evaluation of the first-order Serre coefficient. -/
@[simp] theorem firstOrderSerreCoeff_apply (k : ℂ) (β : ℂ → ℂ) (j : Fin 1) (τ : ℍ) :
    firstOrderSerreCoeff k β j τ =
      β (Function.Periodic.qParam 1 τ) + k / 12 * EisensteinSeries.E2 τ := by
  simp only [firstOrderSerreCoeff]

/-- Evaluation of the first-order Euler coefficient. -/
@[simp] theorem firstOrderEulerCoeff_apply (β : ℂ → ℂ) (j : Fin 1) (q : ℂ) :
    firstOrderEulerCoeff β j q = β q := by
  simp only [firstOrderEulerCoeff]

/-- The fixed-weight first-order Serre operator becomes a scalar Euler operator after the
width-one cusp substitution. -/
theorem monicSerreOperator_firstOrder_comp_qParam (k : ℂ) (β : ℂ → ℂ)
    (f : ℂ → ℂ) (τ : ℍ) (hf : DifferentiableAt ℂ f (Function.Periodic.qParam 1 τ)) :
    monicSerreOperator 1 (firstOrderSerreCoeff k β)
      (fun j ↦ serreIter k j (fun z ↦ f (Function.Periodic.qParam 1 z))) τ =
        scalarEulerOperator 1 (firstOrderEulerCoeff β) f (Function.Periodic.qParam 1 τ) := by
  simp only [monicSerreOperator_apply, Fin.sum_univ_one, serreIter_one, serreIter_zero,
    firstOrderSerreCoeff_apply, firstOrderEulerCoeff_apply, Fin.isValue, Fin.val_zero,
    Derivative.serreDerivative_apply, scalarEulerOperator_apply]
  rw [hf.normalizedDerivOfComplex_comp_qParam]
  simp only [Function.iterate_one, Function.iterate_zero_apply, TauCeti.eulerDeriv_apply,
    smul_eq_mul]
  ring

/-- The same first-order transport in the logarithmic covering coordinate. -/
theorem monicSerreOperator_firstOrder_comp_cuspLogCoordinate (k : ℂ) (β : ℂ → ℂ)
    (g : ℂ → ℂ) (τ : ℍ) (hg : DifferentiableAt ℂ g (τ.cuspLogCoordinate)) :
    monicSerreOperator 1 (firstOrderSerreCoeff k β)
      (fun j ↦ serreIter k j (fun z ↦ g (z.cuspLogCoordinate))) τ =
        scalarLogCoverOperator 1 (firstOrderEulerCoeff β) g (τ.cuspLogCoordinate) := by
  rw [scalarLogCoverOperator_apply, exp_cuspLogCoordinate]
  simp only [monicSerreOperator_apply, Fin.sum_univ_one, serreIter_one, serreIter_zero,
    firstOrderSerreCoeff_apply, firstOrderEulerCoeff_apply, Fin.isValue, Fin.val_zero,
    Derivative.serreDerivative_apply, iteratedDeriv_zero, iteratedDeriv_one]
  rw [hg.normalizedDerivOfComplex_comp_cuspLogCoordinate]
  ring

/-- The totalized coefficient-series expression lifted to the upper half-plane.
It is a solution only under the convergence and indicial hypotheses of the equation theorem. -/
def frobeniusCuspSolution (s : ℕ) (u : Fin s → ℕ → ℂ) (a : ℂ) (τ : ℍ) : ℂ :=
  Complex.exp (τ.cuspLogCoordinate * a) *
    frobeniusHolomorphicFactor s u a (Function.Periodic.qParam 1 τ)

/-- Evaluation of the lifted normalized coefficient-series expression. -/
@[simp] theorem frobeniusCuspSolution_apply
    (s : ℕ) (u : Fin s → ℕ → ℂ) (a : ℂ) (τ : ℍ) :
    frobeniusCuspSolution s u a τ = Complex.exp (τ.cuspLogCoordinate * a) *
      frobeniusHolomorphicFactor s u a (Function.Periodic.qParam 1 τ) := by
  simp only [frobeniusCuspSolution]

/-- A normalized width-one Frobenius expansion is a positive-radius, actually summable series
representation with constant coefficient one. Thus the asserted leading term is supported by
convergence data rather than by a totalized `tsum` identity alone. -/
def HasNormalizedFrobeniusExpansion (a : ℂ) (c : ℕ → ℂ) (f : ℍ → ℂ) : Prop :=
  c 0 = 1 ∧ ∃ r : ℝ≥0∞, 0 < r ∧ ∀ τ : ℍ,
    ‖Function.Periodic.qParam 1 τ‖ₑ < r →
      HasSum (fun n : ℕ ↦ c n * (Function.Periodic.qParam 1 τ) ^ n)
        (∑' n : ℕ, c n * (Function.Periodic.qParam 1 τ) ^ n) ∧
      f τ = Complex.exp (τ.cuspLogCoordinate * a) *
        ∑' n : ℕ, c n * (Function.Periodic.qParam 1 τ) ^ n

/-- Introduce a normalized Frobenius expansion from a positive-radius summable expansion. -/
theorem HasNormalizedFrobeniusExpansion.intro {a : ℂ} {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hc : c 0 = 1) (r : ℝ≥0∞) (hr : 0 < r)
    (h : ∀ τ : ℍ, ‖Function.Periodic.qParam 1 τ‖ₑ < r →
      HasSum (fun n : ℕ ↦ c n * (Function.Periodic.qParam 1 τ) ^ n)
          (∑' n : ℕ, c n * (Function.Periodic.qParam 1 τ) ^ n) ∧
        f τ = Complex.exp (τ.cuspLogCoordinate * a) *
          ∑' n : ℕ, c n * (Function.Periodic.qParam 1 τ) ^ n) :
    HasNormalizedFrobeniusExpansion a c f := ⟨hc, r, hr, h⟩

/-- A normalized Frobenius expansion has unit constant coefficient. -/
theorem HasNormalizedFrobeniusExpansion.coeff_zero {a : ℂ} {c : ℕ → ℂ} {f : ℍ → ℂ}
    (h : HasNormalizedFrobeniusExpansion a c f) : c 0 = 1 := h.1

/-- Eliminate a normalized Frobenius expansion to its positive-radius summable expansion. -/
theorem HasNormalizedFrobeniusExpansion.exists_radius {a : ℂ} {c : ℕ → ℂ} {f : ℍ → ℂ}
    (h : HasNormalizedFrobeniusExpansion a c f) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ τ : ℍ, ‖Function.Periodic.qParam 1 τ‖ₑ < r →
      HasSum (fun n : ℕ ↦ c n * (Function.Periodic.qParam 1 τ) ^ n)
          (∑' n : ℕ, c n * (Function.Periodic.qParam 1 τ) ^ n) ∧
        f τ = Complex.exp (τ.cuspLogCoordinate * a) *
          ∑' n : ℕ, c n * (Function.Periodic.qParam 1 τ) ^ n := h.2

/-- The defining data of a normalized Frobenius expansion. -/
theorem hasNormalizedFrobeniusExpansion_iff (a : ℂ) (c : ℕ → ℂ) (f : ℍ → ℂ) :
    HasNormalizedFrobeniusExpansion a c f ↔
      c 0 = 1 ∧ ∃ r : ℝ≥0∞, 0 < r ∧ ∀ τ : ℍ,
        ‖Function.Periodic.qParam 1 τ‖ₑ < r →
          HasSum (fun n : ℕ ↦ c n * (Function.Periodic.qParam 1 τ) ^ n)
            (∑' n : ℕ, c n * (Function.Periodic.qParam 1 τ) ^ n) ∧
          f τ = Complex.exp (τ.cuspLogCoordinate * a) *
            ∑' n : ℕ, c n * (Function.Periodic.qParam 1 τ) ^ n :=
  Iff.rfl

/-- Convergent coefficient series give the lifted Frobenius solution its normalized Frobenius
expansion. -/
theorem hasNormalizedFrobeniusExpansion_frobeniusCuspSolution
    {s : ℕ} {u : Fin s → ℕ → ℂ} {r : ℝ≥0∞}
    (hr : 0 < r)
    (hu : ∀ j, r ≤ (ofScalars ℂ (u j)).radius)
    (a : ℂ) :
    HasNormalizedFrobeniusExpansion a (normalizedFrobeniusCoeff s u a)
      (frobeniusCuspSolution s u a) := by
  have hf := hasFPowerSeriesOnBall_frobeniusHolomorphicFactor hr
    hu a
  refine ⟨normalizedFrobeniusCoeff_zero s u a, r, hf.r_pos, fun τ hτ ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · simpa only [frobeniusHolomorphicFactor_apply] using hf.hasSum_ofScalars hτ
  · rw [frobeniusCuspSolution_apply, frobeniusHolomorphicFactor_apply]

/-- The upper-half-plane expression is the restriction of the logarithmic-cover expression,
including on vertical lines whose cusp coordinate lies on the principal `cpow` cut. -/
theorem frobeniusCuspSolution_eq_logCoverSolution
    (s : ℕ) (u : Fin s → ℕ → ℂ) (a : ℂ) (τ : ℍ) :
    frobeniusCuspSolution s u a τ =
      frobeniusLogCoverSolution s u a (τ.cuspLogCoordinate) := by
  rw [frobeniusCuspSolution_apply, frobeniusLogCoverSolution_apply, exp_cuspLogCoordinate]

/-- If `β` has a power series on the disc of radius `r` and `α` is its first-order indicial
root, the lifted Frobenius branch solves the Serre equation with coefficient
`β(q) + (k/12) E₂` at every cusp point with `‖q‖ₑ < r`. -/
theorem firstOrder_monicSerreOperator_frobeniusCuspSolution_eq_zero
    {k : ℂ} {u : Fin 1 → ℕ → ℂ} {β : ℂ → ℂ} {r : ℝ≥0∞} {α : ℂ}
    (hroot : eulerIndicial 1 u α = 0)
    (hβ : HasFPowerSeriesOnBall β (ofScalars ℂ (u 0)) 0 r)
    {τ : ℍ} (hqr : ‖Function.Periodic.qParam 1 τ‖ₑ < r) :
    monicSerreOperator 1 (firstOrderSerreCoeff k β)
      (fun j ↦ serreIter k j (frobeniusCuspSolution 1 u α)) τ = 0 := by
  have hU : ∀ j : Fin 1,
      HasFPowerSeriesOnBall (firstOrderEulerCoeff β j) (ofScalars ℂ (u j)) 0 r := by
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [funext fun q ↦ firstOrderEulerCoeff_apply β 0 q]
    exact hβ
  have hqr' : ‖Complex.exp (τ.cuspLogCoordinate)‖ₑ < r := by
    rwa [exp_cuspLogCoordinate]
  rw [funext fun z ↦ frobeniusCuspSolution_eq_logCoverSolution 1 u α z]
  rw [monicSerreOperator_firstOrder_comp_cuspLogCoordinate k β _ τ
    (analyticAt_frobeniusLogCoverSolution (fun j ↦ (hU j).r_le) hqr').differentiableAt]
  exact scalarLogCoverOperator_frobeniusLogCoverSolution_eq_zero_of_isNonresonantIndicialExponent
    (isNonresonantIndicialExponent_one hroot) hU hqr'

end TauCeti
