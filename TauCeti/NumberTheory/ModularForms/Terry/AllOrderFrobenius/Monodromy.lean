/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.AllOrderFrobenius.LogCover
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate
public import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.CuspIndicial
public import TauCeti.NumberTheory.ModularForms.QExpansion.Derivative

/-!
# Serre coordinate adapters and logarithmic-cover monodromy

This file proves coordinate derivative adapters for Mathlib's changing-weight Serre derivative
and states exact operator-transport contracts on analytic test functions. Under coefficient
convergence, indicial-root, nonresonance, and transport hypotheses, the resulting Frobenius
branches solve the Serre MLDE on the upper-half-plane cusp region.

The branches live on the native exponential cover of the punctured plane. Positive deck
translation by `2πi` acts by `exp (2πi a)`; this local deck law supplies no global modular S-law.
-/

public noncomputable section

open Complex Filter Finset FormalMultilinearSeries Topology UpperHalfPlane
open scoped BigOperators ENNReal NNReal

namespace TauCeti

open ModularCovariantDifferentialEquations

/-- The canonical logarithmic covering coordinate of the upper half-plane. -/
def cuspLogCoordinate (τ : ℍ) : ℂ := 2 * Real.pi * I * (τ : ℂ)

@[simp]
theorem exp_cuspLogCoordinate (τ : ℍ) :
    Complex.exp (cuspLogCoordinate τ) = Function.Periodic.qParam 1 τ := by
  simp [cuspLogCoordinate, Function.Periodic.qParam]

end TauCeti

namespace DifferentiableAt

/-- Mathlib's normalized derivative becomes the Euler derivative after the width-one cusp
coordinate change. -/
theorem normalizedDerivOfComplex_comp_qParam {f : ℂ → ℂ} {τ : ℍ}
    (hf : DifferentiableAt ℂ f (Function.Periodic.qParam 1 τ)) :
    Derivative.normalizedDerivOfComplex
        (fun z : ℍ ↦ f (Function.Periodic.qParam 1 z)) τ =
      Function.Periodic.qParam 1 τ * deriv f (Function.Periodic.qParam 1 τ) := by
  have hlocal :
      ((fun z : ℍ ↦ f (Function.Periodic.qParam 1 z)) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        f ∘ Function.Periodic.qParam 1 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp [Function.Periodic.qParam, ofComplex_apply_of_im_pos hz]
  have hq := TauCeti.Periodic.hasDerivAt_qParam 1 (τ : ℂ)
  rw [Derivative.normalizedDerivOfComplex, hlocal.deriv_eq,
    (hf.hasDerivAt.comp (τ : ℂ) hq).deriv]
  field_simp
  simp

/-- In the canonical logarithmic coordinate, Mathlib's normalized derivative is the ordinary
complex derivative. -/
theorem normalizedDerivOfComplex_comp_cuspLogCoordinate {g : ℂ → ℂ} {τ : ℍ}
    (hg : DifferentiableAt ℂ g (TauCeti.cuspLogCoordinate τ)) :
    Derivative.normalizedDerivOfComplex (fun z : ℍ ↦ g (TauCeti.cuspLogCoordinate z)) τ =
      deriv g (TauCeti.cuspLogCoordinate τ) := by
  have hlocal : ((fun z : ℍ ↦ g (TauCeti.cuspLogCoordinate z)) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      g ∘ fun z : ℂ ↦ 2 * Real.pi * I * z := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp [TauCeti.cuspLogCoordinate, ofComplex_apply_of_im_pos hz]
  have hc : HasDerivAt (fun z : ℂ ↦ 2 * Real.pi * I * z) (2 * Real.pi * I) τ := by
    convert (hasDerivAt_id (τ : ℂ)).const_mul (2 * Real.pi * I) using 1 <;> simp
  rw [Derivative.normalizedDerivOfComplex, hlocal.deriv_eq,
    (hg.hasDerivAt.comp (τ : ℂ) hc).deriv]
  field_simp

end DifferentiableAt

namespace TauCeti

open ModularCovariantDifferentialEquations

/-- An independently supplied exact transport from the native changing-weight Serre MLDE to the
scalar Euler operator, tested on functions analytic at the evaluation point. This records an
operator identity on analytic germs at Mathlib's derivative convention. -/
def IsExactSerreEulerTransport (s : ℕ) (k : ℤ) (b : Fin s → ℍ → ℂ)
    (U : Fin s → ℂ → ℂ) : Prop :=
  ∀ (f : ℂ → ℂ) (τ : ℍ), AnalyticAt ℂ f (Function.Periodic.qParam 1 τ) →
    monicSerreOperator s b
        (fun j ↦ serreIter k j (fun z ↦ f (Function.Periodic.qParam 1 z))) τ =
      scalarEulerOperator s U f (Function.Periodic.qParam 1 τ)

/-- Introduce an exact Serre-to-Euler transport from its pointwise identity. -/
theorem IsExactSerreEulerTransport.intro {s : ℕ} {k : ℤ} {b : Fin s → ℍ → ℂ}
    {U : Fin s → ℂ → ℂ}
    (h : ∀ (f : ℂ → ℂ) (τ : ℍ), AnalyticAt ℂ f (Function.Periodic.qParam 1 τ) →
      monicSerreOperator s b
          (fun j ↦ serreIter k j (fun z ↦ f (Function.Periodic.qParam 1 z))) τ =
        scalarEulerOperator s U f (Function.Periodic.qParam 1 τ)) :
    IsExactSerreEulerTransport s k b U := h

/-- Apply an exact Serre-to-Euler transport to one analytic germ. -/
theorem IsExactSerreEulerTransport.elim {s : ℕ} {k : ℤ} {b : Fin s → ℍ → ℂ}
    {U : Fin s → ℂ → ℂ} (h : IsExactSerreEulerTransport s k b U)
    (f : ℂ → ℂ) (τ : ℍ) (hf : AnalyticAt ℂ f (Function.Periodic.qParam 1 τ)) :
    monicSerreOperator s b
        (fun j ↦ serreIter k j (fun z ↦ f (Function.Periodic.qParam 1 z))) τ =
      scalarEulerOperator s U f (Function.Periodic.qParam 1 τ) :=
  h f τ hf

/-- Exact transport of the native changing-weight Serre MLDE to the canonical logarithmic
covering coordinate, tested on functions analytic at the evaluation point. The identity is
supplied independently of the desired Frobenius family. -/
def IsExactSerreLogCoverTransport (s : ℕ) (k : ℤ) (b : Fin s → ℍ → ℂ)
    (U : Fin s → ℂ → ℂ) : Prop :=
  ∀ (g : ℂ → ℂ) (τ : ℍ), AnalyticAt ℂ g (cuspLogCoordinate τ) →
    monicSerreOperator s b
        (fun j ↦ serreIter k j (fun z ↦ g (cuspLogCoordinate z))) τ =
      iteratedDeriv s g (cuspLogCoordinate τ) +
        ∑ j : Fin s, U j (Function.Periodic.qParam 1 τ) * iteratedDeriv j g (cuspLogCoordinate τ)

/-- Introduce an exact Serre-to-log-cover transport from its pointwise identity. -/
theorem IsExactSerreLogCoverTransport.intro {s : ℕ} {k : ℤ} {b : Fin s → ℍ → ℂ}
    {U : Fin s → ℂ → ℂ}
    (h : ∀ (g : ℂ → ℂ) (τ : ℍ), AnalyticAt ℂ g (cuspLogCoordinate τ) →
      monicSerreOperator s b
          (fun j ↦ serreIter k j (fun z ↦ g (cuspLogCoordinate z))) τ =
        iteratedDeriv s g (cuspLogCoordinate τ) +
          ∑ j : Fin s, U j (Function.Periodic.qParam 1 τ) *
            iteratedDeriv j g (cuspLogCoordinate τ)) :
    IsExactSerreLogCoverTransport s k b U := h

/-- Apply an exact Serre-to-log-cover transport to one analytic germ. -/
theorem IsExactSerreLogCoverTransport.elim {s : ℕ} {k : ℤ} {b : Fin s → ℍ → ℂ}
    {U : Fin s → ℂ → ℂ} (h : IsExactSerreLogCoverTransport s k b U)
    (g : ℂ → ℂ) (τ : ℍ) (hg : AnalyticAt ℂ g (cuspLogCoordinate τ)) :
    monicSerreOperator s b
        (fun j ↦ serreIter k j (fun z ↦ g (cuspLogCoordinate z))) τ =
      iteratedDeriv s g (cuspLogCoordinate τ) +
        ∑ j : Fin s, U j (Function.Periodic.qParam 1 τ) *
          iteratedDeriv j g (cuspLogCoordinate τ) :=
  h g τ hg

/-- The lower coefficient of the first-order changing-weight Serre equation corresponding to
the scalar Euler coefficient `β`. -/
def firstOrderSerreCoeff (k : ℤ) (β : ℂ → ℂ) (_ : Fin 1) (τ : ℍ) : ℂ :=
  β (Function.Periodic.qParam 1 τ) + (k : ℂ) / 12 * EisensteinSeries.E2 τ

/-- A first-order scalar Euler coefficient family. -/
def firstOrderEulerCoeff (β : ℂ → ℂ) (_ : Fin 1) : ℂ → ℂ := β

/-- Native changing-weight Serre differentiation gives an actual, nontrivial first-order Euler
transport after the width-one cusp substitution. -/
theorem isExactSerreEulerTransport_firstOrder (k : ℤ) (β : ℂ → ℂ) :
    IsExactSerreEulerTransport 1 k (firstOrderSerreCoeff k β)
      (firstOrderEulerCoeff β) := by
  intro f τ hf
  simp only [monicSerreOperator_apply, Fin.sum_univ_one, serreIter_one, serreIter_zero,
    firstOrderSerreCoeff, firstOrderEulerCoeff, Fin.isValue, Fin.val_zero,
    Derivative.serreDerivative_apply, scalarEulerOperator_apply]
  rw [hf.differentiableAt.normalizedDerivOfComplex_comp_qParam]
  simp only [Function.iterate_one, Function.iterate_zero_apply, TauCeti.eulerDeriv_apply,
    smul_eq_mul]
  ring

/-- The same first-order transport in the logarithmic covering coordinate. -/
theorem isExactSerreLogCoverTransport_firstOrder (k : ℤ) (β : ℂ → ℂ) :
    IsExactSerreLogCoverTransport 1 k (firstOrderSerreCoeff k β)
      (firstOrderEulerCoeff β) := by
  intro g τ hg
  simp only [monicSerreOperator_apply, Fin.sum_univ_one, serreIter_one, serreIter_zero,
    firstOrderSerreCoeff, firstOrderEulerCoeff, Fin.isValue, Fin.val_zero,
    Derivative.serreDerivative_apply, iteratedDeriv_zero, iteratedDeriv_one]
  rw [hg.differentiableAt.normalizedDerivOfComplex_comp_cuspLogCoordinate]
  ring

/-- The actual upper-half-plane lift of a slit-plane Frobenius solution. -/
def frobeniusCuspSolution (s : ℕ) (u : Fin s → ℕ → ℂ) (a : ℂ) (τ : ℍ) : ℂ :=
  Complex.exp (cuspLogCoordinate τ * a) *
    frobeniusHolomorphicFactor s u a (Function.Periodic.qParam 1 τ)

/-- A normalized width-one principal cutoff is a positive-radius, actually summable series
representation with constant coefficient one. Thus the asserted leading term is supported by
convergence data rather than by a totalized `tsum` identity alone. -/
def HasNormalizedPrincipalCutoff (a : ℂ) (c : ℕ → ℂ) (f : ℍ → ℂ) : Prop :=
  c 0 = 1 ∧ ∃ r : ℝ≥0∞, 0 < r ∧ ∀ τ : ℍ,
    ‖Function.Periodic.qParam 1 τ‖ₑ < r →
      HasSum (fun n : ℕ ↦ c n * (Function.Periodic.qParam 1 τ) ^ n)
        (∑' n : ℕ, c n * (Function.Periodic.qParam 1 τ) ^ n) ∧
      f τ = Complex.exp (cuspLogCoordinate τ * a) *
        ∑' n : ℕ, c n * (Function.Periodic.qParam 1 τ) ^ n

/-- Introduce a normalized principal cutoff from a positive-radius summable expansion. -/
theorem HasNormalizedPrincipalCutoff.intro {a : ℂ} {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hc : c 0 = 1) (r : ℝ≥0∞) (hr : 0 < r)
    (h : ∀ τ : ℍ, ‖Function.Periodic.qParam 1 τ‖ₑ < r →
      HasSum (fun n : ℕ ↦ c n * (Function.Periodic.qParam 1 τ) ^ n)
          (∑' n : ℕ, c n * (Function.Periodic.qParam 1 τ) ^ n) ∧
        f τ = Complex.exp (cuspLogCoordinate τ * a) *
          ∑' n : ℕ, c n * (Function.Periodic.qParam 1 τ) ^ n) :
    HasNormalizedPrincipalCutoff a c f := ⟨hc, r, hr, h⟩

/-- A normalized principal cutoff has unit constant coefficient. -/
theorem HasNormalizedPrincipalCutoff.coeff_zero {a : ℂ} {c : ℕ → ℂ} {f : ℍ → ℂ}
    (h : HasNormalizedPrincipalCutoff a c f) : c 0 = 1 := h.1

/-- Eliminate a normalized principal cutoff to its positive-radius summable expansion. -/
theorem HasNormalizedPrincipalCutoff.exists_radius {a : ℂ} {c : ℕ → ℂ} {f : ℍ → ℂ}
    (h : HasNormalizedPrincipalCutoff a c f) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ τ : ℍ, ‖Function.Periodic.qParam 1 τ‖ₑ < r →
      HasSum (fun n : ℕ ↦ c n * (Function.Periodic.qParam 1 τ) ^ n)
          (∑' n : ℕ, c n * (Function.Periodic.qParam 1 τ) ^ n) ∧
        f τ = Complex.exp (cuspLogCoordinate τ * a) *
          ∑' n : ℕ, c n * (Function.Periodic.qParam 1 τ) ^ n := h.2

/-- The defining data of a normalized principal cutoff. -/
theorem hasNormalizedPrincipalCutoff_iff (a : ℂ) (c : ℕ → ℂ) (f : ℍ → ℂ) :
    HasNormalizedPrincipalCutoff a c f ↔
      c 0 = 1 ∧ ∃ r : ℝ≥0∞, 0 < r ∧ ∀ τ : ℍ,
        ‖Function.Periodic.qParam 1 τ‖ₑ < r →
          HasSum (fun n : ℕ ↦ c n * (Function.Periodic.qParam 1 τ) ^ n)
            (∑' n : ℕ, c n * (Function.Periodic.qParam 1 τ) ^ n) ∧
          f τ = Complex.exp (cuspLogCoordinate τ * a) *
            ∑' n : ℕ, c n * (Function.Periodic.qParam 1 τ) ^ n :=
  Iff.rfl

/-- Convergent coefficient series give the lifted Frobenius solution its normalized principal
cutoff. -/
theorem hasNormalizedPrincipalCutoff_frobeniusCuspSolution
    {s : ℕ} {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞}
    (hr : 0 < r)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    (a : ℂ) :
    HasNormalizedPrincipalCutoff a (normalizedFrobeniusCoeff s u a)
      (frobeniusCuspSolution s u a) := by
  have hf := hasFPowerSeriesOnBall_frobeniusHolomorphicFactor hr
    (fun j ↦ (hU j).r_le) a
  refine ⟨normalizedFrobeniusCoeff_zero s u a, r, hf.r_pos, fun τ hτ ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · simpa only [frobeniusHolomorphicFactor_apply] using hf.hasSum_ofScalars hτ
  · rw [frobeniusCuspSolution, frobeniusHolomorphicFactor_apply]

/-- The upper-half-plane expression is the restriction of the logarithmic-cover expression,
including on vertical lines whose cusp coordinate lies on the principal `cpow` cut. -/
theorem frobeniusCuspSolution_eq_logCoverSolution
    (s : ℕ) (u : Fin s → ℕ → ℂ) (a : ℂ) (τ : ℍ) :
    frobeniusCuspSolution s u a τ =
      frobeniusLogCoverSolution s u a (cuspLogCoordinate τ) := by
  rw [frobeniusCuspSolution, frobeniusLogCoverSolution_apply, exp_cuspLogCoordinate]

/-- Exact native Serre-to-log-cover transport sends every convergent Frobenius branch to an
actual solution on the entire small-`q` upper-half-plane cusp region.  No slit-plane condition is
needed: the upper-half-plane itself supplies the analytic logarithmic branch. -/
theorem monicSerreOperator_frobeniusCuspSolution_eq_zero {s : ℕ}
    {k : ℤ} {b : Fin s → ℍ → ℂ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (htransport : IsExactSerreLogCoverTransport s k b U)
    (hroots : IsIndicialRootFamily s u a) (hnr : PairwiseNonintegral a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    (i : Fin s) {τ : ℍ} (hqr : ‖Function.Periodic.qParam 1 τ‖ₑ < r) :
    monicSerreOperator s b
      (fun j ↦ serreIter k j (frobeniusCuspSolution s u (a i))) τ = 0 := by
  have hqr' : ‖Complex.exp (cuspLogCoordinate τ)‖ₑ < r := by
    rw [exp_cuspLogCoordinate]
    exact hqr
  rw [funext fun z ↦ frobeniusCuspSolution_eq_logCoverSolution s u (a i) z]
  rw [htransport _ τ (analyticAt_frobeniusLogCoverSolution hU i hqr')]
  rw [← exp_cuspLogCoordinate]
  rw [← scalarLogCoverOperator_apply]
  exact scalarLogCoverOperator_frobeniusLogCoverSolution_eq_zero
    hroots hnr hU i hqr'

/-- The constructed first-order transport is exercised by an actual convergent Frobenius
consumer; no whole-operator transport hypothesis is supplied by the caller. -/
theorem firstOrder_monicSerreOperator_frobeniusCuspSolution_eq_zero
    {k : ℤ} {u : Fin 1 → ℕ → ℂ} {β : ℂ → ℂ} {r : ℝ≥0∞} {a : Fin 1 → ℂ}
    (hroots : IsIndicialRootFamily 1 u a) (hnr : PairwiseNonintegral a)
    (hβ : HasFPowerSeriesOnBall β (ofScalars ℂ (u 0)) 0 r)
    {τ : ℍ} (hqr : ‖Function.Periodic.qParam 1 τ‖ₑ < r) :
    monicSerreOperator 1 (firstOrderSerreCoeff k β)
      (fun j ↦ serreIter k j (frobeniusCuspSolution 1 u (a 0))) τ = 0 := by
  have hU : ∀ j : Fin 1,
      HasFPowerSeriesOnBall (firstOrderEulerCoeff β j) (ofScalars ℂ (u j)) 0 r := by
    intro j
    fin_cases j
    exact hβ
  exact monicSerreOperator_frobeniusCuspSolution_eq_zero
    (isExactSerreLogCoverTransport_firstOrder k β) hroots hnr hU 0 hqr

end TauCeti
