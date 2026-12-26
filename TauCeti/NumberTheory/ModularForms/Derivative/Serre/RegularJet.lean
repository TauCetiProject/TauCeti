/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.NormalizedJet
public import Mathlib.Analysis.Calculus.Deriv.Prod

import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.OrdinaryEquation

/-!
# Regular-point comparison for Serre jets

The normalized ordinary jet of an analytic complex germ is carried to its changing-weight Serre
jet by the unit triangular normalized covariant-jet matrix. Both comparisons hold at every size,
including size zero, at a point with positive imaginary part.

For a positive-order scalar equation, the companion operator assembles the successive jet
derivative identities and the final monic relation into a homogeneous first-order system.
The operator is defined for arbitrary scale, drift and scalar equation coefficients.

AI assistance: aided by Muse Spark and Codex, with Claude review assistance.

## References

* Native changing-weight iterate and normalized-jet APIs:
  `TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate`,
  `TauCeti.NumberTheory.ModularForms.Derivative.Serre.OrdinaryIterate`, and
  `TauCeti.NumberTheory.ModularForms.Derivative.Serre.NormalizedJet`.
* Terry Gannon, _The theory of vector-valued modular forms for the modular group_,
  arXiv:1310.4458, §2.4, as cited by those suppliers.
-/

public noncomputable section

open Complex Finset Metric Set
open scoped BigOperators Matrix Topology

namespace TauCeti

/-- The ordinary jet normalized by powers of `(2πi)⁻¹`.  This is the normalization in which a
Serre derivative has leading coefficient one. -/
def normalizedOrdinaryJet {s : ℕ} (y : ℂ → ℂ) (z : ℂ) : Fin s → ℂ :=
  fun j ↦ (2 * (Real.pi : ℂ) * I)⁻¹ ^ j.val * iteratedDeriv j.val y z

/-- Evaluation of the normalized ordinary jet at a coordinate. -/
@[simp] theorem normalizedOrdinaryJet_apply {s : ℕ} (y : ℂ → ℂ) (z : ℂ) (j : Fin s) :
    normalizedOrdinaryJet y z j = (2 * (Real.pi : ℂ) * I)⁻¹ ^ j.val * iteratedDeriv j.val y z :=
  (rfl)

/-- The rows of the covariant companion operator. -/
private def covariantCompanionRows {n : ℕ} (scale : ℂ)
    (drift coeff : ℂ → Fin (n + 1) → ℂ) (z : ℂ) :
    Fin (n + 1) → ((Fin (n + 1) → ℂ) →L[ℂ] ℂ) :=
  Fin.lastCases
    ((scale * drift z (Fin.last n)) • ContinuousLinearMap.proj (R := ℂ) (Fin.last n) -
      ∑ j, (scale * coeff z j) • ContinuousLinearMap.proj (R := ℂ) j)
    (fun j ↦ scale • ContinuousLinearMap.proj (R := ℂ) j.succ +
      (scale * drift z j.castSucc) • ContinuousLinearMap.proj (R := ℂ) j.castSucc)

/-- The first-order companion operator for arbitrary scale, drift and equation coefficients.
In the Serre application, `scale = 2πi` and `drift j = (k + 2j) E₂ / 12`. -/
def covariantCompanion {n : ℕ} (scale : ℂ) (drift coeff : ℂ → Fin (n + 1) → ℂ) (z : ℂ) :
    (Fin (n + 1) → ℂ) →L[ℂ] Fin (n + 1) → ℂ :=
  ContinuousLinearMap.pi (covariantCompanionRows scale drift coeff z)

/-- Evaluation of the companion operator on its last coordinate. -/
@[simp] theorem covariantCompanion_apply_last {n : ℕ} (scale : ℂ)
    (drift coeff : ℂ → Fin (n + 1) → ℂ) (z : ℂ) (v : Fin (n + 1) → ℂ) :
    covariantCompanion scale drift coeff z v (Fin.last n) =
      scale * drift z (Fin.last n) * v (Fin.last n) - ∑ j, scale * coeff z j * v j := by
  simp [covariantCompanion, covariantCompanionRows]

/-- Evaluation of the companion operator on an earlier coordinate. -/
@[simp] theorem covariantCompanion_apply_castSucc {n : ℕ} (scale : ℂ)
    (drift coeff : ℂ → Fin (n + 1) → ℂ) (z : ℂ) (v : Fin (n + 1) → ℂ) (j : Fin n) :
    covariantCompanion scale drift coeff z v j.castSucc =
      scale * (v j.succ + drift z j.castSucc * v j.castSucc) := by
  simp [covariantCompanion, covariantCompanionRows, mul_add, mul_assoc]

/-- Holomorphic scalar coefficients give an analytic first-order companion system. -/
theorem analyticAt_covariantCompanion {n : ℕ} {scale : ℂ}
    {drift coeff : ℂ → Fin (n + 1) → ℂ} {z₀ : ℂ}
    (hdrift : ∀ j, AnalyticAt ℂ (fun z ↦ drift z j) z₀)
    (hcoeff : ∀ j, AnalyticAt ℂ (fun z ↦ coeff z j) z₀) :
    AnalyticAt ℂ (covariantCompanion scale drift coeff) z₀ := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [Filter.eventually_all.2 fun j ↦ (hdrift j).eventually_analyticAt,
    Filter.eventually_all.2 fun j ↦ (hcoeff j).eventually_analyticAt] with z hd hc
  have hd' (j : Fin (n + 1)) := (hd j).differentiableAt
  have hc' (j : Fin (n + 1)) := (hc j).differentiableAt
  refine differentiableAt_clm_apply.2 fun v ↦ differentiableAt_pi.2 <|
    Fin.lastCases ?_ fun j ↦ ?_
  · simp only [covariantCompanion_apply_last]
    fun_prop
  · simp only [covariantCompanion_apply_castSucc]
    fun_prop

/-- The scalar covariant-jet derivative identities and the exact monic relation assemble into the
native first-order companion system. -/
theorem hasDerivAt_covariantJet {n : ℕ} {scale : ℂ}
    {drift coeff : ℂ → Fin (n + 1) → ℂ} {J : Fin (n + 1) → ℂ → ℂ} {z : ℂ}
    (hstep : ∀ j : Fin n, HasDerivAt (J j.castSucc)
      (scale * (J j.succ z + drift z j.castSucc * J j.castSucc z)) z)
    (hlast : HasDerivAt (J (Fin.last n))
      (scale * drift z (Fin.last n) * J (Fin.last n) z -
        ∑ j, scale * coeff z j * J j z) z) :
    HasDerivAt (fun z j ↦ J j z)
      (covariantCompanion scale drift coeff z (fun j ↦ J j z)) z := by
  rw [hasDerivAt_pi]
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [covariantCompanion_apply_last] using hlast
  · simpa only [covariantCompanion_apply_castSucc] using hstep j

/-- The proved unit triangular change matrix sends normalized ordinary jets of an analytic
complex germ to its actual changing-weight Serre jets. Positive imaginary part identifies the
complex germ with its restriction to the upper half-plane near the evaluation point. -/
theorem covariantJet_eq_normalizedCovariantJetMatrix_mulVec {s : ℕ} (k : ℤ) (y : ℂ → ℂ)
    {z : ℂ} (hz : 0 < z.im) (hy : AnalyticAt ℂ y z) :
    (fun j : Fin s ↦ serreIter k j (fun τ ↦ y τ) (UpperHalfPlane.ofComplex z)) =
      normalizedCovariantJetMatrix k s (UpperHalfPlane.ofComplex z) *ᵥ
        normalizedOrdinaryJet y z := by
  have hmatrix : normalizedCovariantJetMatrix k s (UpperHalfPlane.ofComplex z) =
      covariantJetMatrix k s (UpperHalfPlane.ofComplex z) *
        Matrix.diagonal (fun j : Fin s ↦ (2 * (Real.pi : ℂ) * I) ^ j.val) := by
    ext i j
    simp only [normalizedCovariantJetMatrix_apply, Matrix.mul_diagonal,
      covariantJetMatrix_apply]
  rw [hmatrix, ← Matrix.mulVec_mulVec]
  have hv : (Matrix.diagonal (fun j : Fin s ↦ (2 * (Real.pi : ℂ) * I) ^ j.val)) *ᵥ
      normalizedOrdinaryJet y z = fun j : Fin s ↦ iteratedDeriv j.val y z := by
    ext j
    simp only [Matrix.mulVec_diagonal, normalizedOrdinaryJet_apply, inv_pow]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ Complex.two_pi_I_ne_zero), one_mul]
  rw [hv, ← covariantJetEquiv_apply]
  exact (covariantJetEquiv_apply_ofComplex k s y hz hy).symm

/-- The inverse normalized coordinate change recovers ordinary initial jets from Serre jets
when the scalar function is analytic at a point with positive imaginary part. -/
theorem normalizedOrdinaryJet_eq_inv_mulVec {s : ℕ} (k : ℤ) (y : ℂ → ℂ)
    {z : ℂ} (hz : 0 < z.im) (hy : AnalyticAt ℂ y z) :
    normalizedOrdinaryJet y z =
      (normalizedCovariantJetMatrix k s (UpperHalfPlane.ofComplex z))⁻¹ *ᵥ
        (fun j : Fin s ↦ serreIter k j (fun τ ↦ y τ) (UpperHalfPlane.ofComplex z)) := by
  let T := normalizedCovariantJetMatrix k s (UpperHalfPlane.ofComplex z)
  have hunit : IsUnit T.det := by
    dsimp [T]
    rw [normalizedCovariantJetMatrix_det]
    exact isUnit_one
  rw [covariantJet_eq_normalizedCovariantJetMatrix_mulVec k y hz hy,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

end TauCeti

end
