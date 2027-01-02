/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.Eta.Basic
public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.Multiplier.Injectivity

/-!
# Concrete eta-character termination inputs

The actual gauged even eta power tends to one by the native eta asymptotic formula. Its regular
nonzero Laurent series supplies initial surjectivity. Eta never vanishes on the upper half-plane,
so the independently proved scalar multiplier theorem supplies high-decay injectivity. Both
hypotheses hold on the same actual native weak-form carrier.
-/

noncomputable section
public section

open Function UpperHalfPlane
open TauCeti.PrincipalPartsOfVectorValuedModularForms
open scoped MatrixGroups Manifold ModularForm Real Topology

namespace TauCeti.ModularForm.VectorValued

/-- The actual eta gauge is the corresponding even power of its normalized asymptotic quotient. -/
theorem etaWeak_gauge_eq (k : ℕ) :
    gaugeComponent (etaExponent k).value (etaWeak k).val 0 =
      fun (τ : ℍ) ↦ (η τ / Complex.exp (2 * Real.pi * Complex.I * τ / 24)) ^ (2 * (k : ℤ)) := by
  funext τ
  simp only [gaugeComponent_apply, etaExponent, etaWeak]
  rw [div_zpow, ← Complex.exp_intCast_mul]
  simp only [div_eq_mul_inv]
  rw [← Complex.exp_neg]
  rw [mul_comm (η τ ^ (2 * (k : ℤ)))]
  congr 1
  congr 1
  push_cast
  ring

/-- The actual gauged eta power has nonzero limit one at the cusp. -/
theorem etaWeak_gauge_tendsto_one (k : ℕ) :
    Filter.Tendsto (gaugeComponent (etaExponent k).value (etaWeak k).val 0)
      atImInfty (𝓝 1) := by
  rw [etaWeak_gauge_eq]
  simpa using (TauCeti.ModularForm.tendsto_eta_div_exp.comp
    UpperHalfPlane.tendsto_coe_atImInfty).zpow₀ (2 * (k : ℤ)) (Or.inl one_ne_zero)

/-- The actual eta gauge is analytic at the cusp. -/
theorem etaWeak_gauge_analyticAt (k : ℕ) :
    AnalyticAt ℂ (cuspFunction 1 (gaugeComponent (etaExponent k).value (etaWeak k).val 0)) 0 := by
  have hw : IsVectorWeakForm (k : ℤ) (etaRepresentation k) (etaWeak k).val :=
    ((actualPrincipalFamily (k : ℤ) (etaRepresentation k)).exact_weakSpace _).mp (etaWeak k).property
  apply _root_.UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (hw.periodic_gaugeComponent (etaExponent k).translation_eq 0)
  · rw [gaugeComponent_def]
    exact TauCeti.UpperHalfPlane.mdifferentiable_exponentGauge (hw.mdifferentiable 0)
  · exact (etaWeak_gauge_tendsto_one k).isBigO_one ℝ

/-- The actual gauged eta Laurent series has nonnegative order. -/
theorem etaWeak_gauge_order_nonneg (k : ℕ) : 0 ≤
    (UpperHalfPlane.laurentQExpansion 1
      (gaugeComponent (etaExponent k).value (etaWeak k).val 0)).orderTop := by
  rw [UpperHalfPlane.orderTop_laurentQExpansion (etaWeak_gauge_analyticAt k).meromorphicAt]
  exact (etaWeak_gauge_analyticAt k).meromorphicOrderAt_nonneg

/-- The actual eta gauge has Laurent constant coefficient one. -/
theorem etaWeak_gauge_coeff_zero (k : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1
      (gaugeComponent (etaExponent k).value (etaWeak k).val 0)).coeff 0 = 1 := by
  have hw : IsVectorWeakForm (k : ℤ) (etaRepresentation k) (etaWeak k).val :=
    ((actualPrincipalFamily (k : ℤ) (etaRepresentation k)).exact_weakSpace _).mp (etaWeak k).property
  exact tendsto_nhds_unique
    (TauCeti.UpperHalfPlane.tendsto_laurentQExpansion_coeff_zero one_pos
      (hw.periodic_gaugeComponent (etaExponent k).translation_eq 0)
      (hw.meromorphicAt_cuspFunction_gaugeComponent (etaExponent k).translation_eq 0)
      (etaWeak_gauge_order_nonneg k)) (etaWeak_gauge_tendsto_one k)

/-- The actual eta multiplier realizes every principal part at its compatible exponent. -/
theorem eta_principalMap_surjective (k : ℕ) :
    Surjective ((actualPrincipalFamily (k : ℤ) (etaRepresentation k)).principalMap (etaExponent k)) := by
  apply principalMap_surjective_of_scalar_multiplier (etaExponent k) (etaWeak k)
  · intro h
    have hc := etaWeak_gauge_coeff_zero k
    rw [h] at hc
    simp at hc
  · exact etaWeak_gauge_order_nonneg k

/-- Independent concrete termination inputs for the honest even eta character. -/
def etaConditionalInputs (k : ℕ) :
    (actualPrincipalFamily (k : ℤ) (etaRepresentation k)).ConditionalInputs (etaExponent k) where
  initial_surjective := eta_principalMap_surjective k
  highDecayBound := (k : ℝ) / 12
  high_decay_injective μ hμ := by
    apply principalMap_high_injective_of_nonvanishing_multiplier (etaExponent k) (etaWeak k)
      (fun τ ↦ zpow_ne_zero _ (_root_.ModularForm.eta_ne_zero τ.im_pos)) 1 one_ne_zero
      (etaWeak_gauge_tendsto_one k) μ
    simpa [etaExponent] using hμ

/-- The actual eta principal map at its natural compatible exponent is injective. -/
theorem eta_principalMap_initial_injective (k : ℕ) :
    Injective ((actualPrincipalFamily (k : ℤ) (etaRepresentation k)).principalMap (etaExponent k)) := by
  apply (etaConditionalInputs k).high_decay_injective (etaExponent k)
  intro j
  simp [etaConditionalInputs, etaExponent]

end TauCeti.ModularForm.VectorValued
