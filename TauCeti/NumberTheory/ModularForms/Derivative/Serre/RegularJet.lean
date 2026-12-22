/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.NormalizedJet
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Regular-point comparison for Serre jets

The normalized ordinary jet of an analytic complex germ is carried to its changing-weight Serre
jet by the unit triangular normalized covariant-jet matrix. Both comparisons hold at every size,
including size zero, at a point with positive imaginary part.

For a positive-order scalar equation, the companion operator assembles the successive jet
derivative identities and the final monic relation into a homogeneous first-order system.
The operator is defined for arbitrary scale, drift and scalar equation coefficients.

AI assistance: aided by Muse Spark and Codex. The reused normalized-jet suppliers and the original
Claude review are credited.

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

/-- The entries of an actual covariant-jet family of arbitrary size. -/
def covariantJet {s : ℕ} (J : Fin s → ℂ → ℂ) (z : ℂ) : Fin s → ℂ :=
  fun j ↦ J j z

/-- The coordinate of an actual covariant jet is the corresponding scalar function. -/
@[simp] theorem covariantJet_apply {s : ℕ} (J : Fin s → ℂ → ℂ) (z : ℂ)
    (j : Fin s) : covariantJet J z j = J j z :=
  (rfl)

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
  have hscale : AnalyticAt ℂ (fun _ : ℂ ↦ scale) z₀ := analyticAt_const
  have hproj (j : Fin (n + 1)) : AnalyticAt ℂ
      (fun _ : ℂ ↦ (ContinuousLinearMap.proj (R := ℂ) j :
        (Fin (n + 1) → ℂ) →L[ℂ] ℂ)) z₀ := analyticAt_const
  have hdriftRow (j : Fin (n + 1)) : AnalyticAt ℂ
      (fun z ↦ (scale * drift z j) • (ContinuousLinearMap.proj (R := ℂ) j :
        (Fin (n + 1) → ℂ) →L[ℂ] ℂ)) z₀ := by
    apply ((hscale.mul <| hdrift j).smul <| hproj j).congr
    exact Filter.Eventually.of_forall fun z ↦ by rfl
  have hcoeffRow (j : Fin (n + 1)) : AnalyticAt ℂ
      (fun z ↦ (scale * coeff z j) • (ContinuousLinearMap.proj (R := ℂ) j :
        (Fin (n + 1) → ℂ) →L[ℂ] ℂ)) z₀ := by
    apply ((hscale.mul <| hcoeff j).smul <| hproj j).congr
    exact Filter.Eventually.of_forall fun z ↦ by rfl
  have hlast : AnalyticAt ℂ
      (fun z ↦ (scale * drift z (Fin.last n)) •
          (ContinuousLinearMap.proj (R := ℂ) (Fin.last n) :
            (Fin (n + 1) → ℂ) →L[ℂ] ℂ) -
        ∑ j, (scale * coeff z j) • (ContinuousLinearMap.proj (R := ℂ) j :
          (Fin (n + 1) → ℂ) →L[ℂ] ℂ)) z₀ :=
    (hdriftRow (Fin.last n)).sub <| Finset.analyticAt_fun_sum _ fun j _ ↦ hcoeffRow j
  have hstep (j : Fin n) : AnalyticAt ℂ
      (fun z ↦ scale • (ContinuousLinearMap.proj (R := ℂ) j.succ :
          (Fin (n + 1) → ℂ) →L[ℂ] ℂ) +
        (scale * drift z j.castSucc) • (ContinuousLinearMap.proj (R := ℂ) j.castSucc :
          (Fin (n + 1) → ℂ) →L[ℂ] ℂ)) z₀ :=
    analyticAt_const.add <| hdriftRow j.castSucc
  have hrows : AnalyticAt ℂ (covariantCompanionRows scale drift coeff) z₀ :=
    AnalyticAt.pi <| Fin.lastCases
      (by
        apply hlast.congr
        exact Filter.Eventually.of_forall fun z ↦ by
          simp [covariantCompanionRows])
      fun j ↦ by
        apply (hstep j).congr
        exact Filter.Eventually.of_forall fun z ↦ by
          simp [covariantCompanionRows]
  have hpi := (ContinuousLinearMap.piEquivL ℂ (Fin (n + 1) → ℂ) (fun _ ↦ ℂ)).toContinuousLinearMap
    |>.analyticAt (covariantCompanionRows scale drift coeff z₀)
  -- `piEquivL` has `toFun := pi`, so its application agrees definitionally with `pi`.
  exact hpi.comp_of_eq hrows (by ext z v; rfl)

/-- The scalar covariant-jet derivative identities and the exact monic relation assemble into the
native first-order companion system. -/
theorem hasDerivAt_covariantJet {n : ℕ} {scale : ℂ}
    {drift coeff : ℂ → Fin (n + 1) → ℂ} {J : Fin (n + 1) → ℂ → ℂ} {z : ℂ}
    (hstep : ∀ j : Fin n, HasDerivAt (J j.castSucc)
      (scale * (J j.succ z + drift z j.castSucc * J j.castSucc z)) z)
    (hlast : HasDerivAt (J (Fin.last n))
      (scale * drift z (Fin.last n) * J (Fin.last n) z -
        ∑ j, scale * coeff z j * J j z) z) :
    HasDerivAt (covariantJet J)
      (covariantCompanion scale drift coeff z (covariantJet J z)) z := by
  rw [hasDerivAt_pi]
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa [covariantJet, covariantCompanion, covariantCompanionRows] using hlast
  · simpa [covariantJet, covariantCompanion, covariantCompanionRows, mul_add, mul_assoc]
      using hstep j

/-- The proved unit triangular change matrix sends normalized ordinary jets of an analytic
complex germ to its actual changing-weight Serre jets. Positive imaginary part identifies the
complex germ with its restriction to the upper half-plane near the evaluation point. -/
theorem covariantJet_eq_normalizedCovariantJetMatrix_mulVec {s : ℕ} (k : ℤ) (y : ℂ → ℂ)
    {z : ℂ} (hz : 0 < z.im) (hy : AnalyticAt ℂ y z) :
    covariantJet (fun j z ↦ serreIter k j (fun τ ↦ y τ) (UpperHalfPlane.ofComplex z)) z =
      normalizedCovariantJetMatrix k s (UpperHalfPlane.ofComplex z) *ᵥ
        normalizedOrdinaryJet y z := by
  have he : ((fun τ : UpperHalfPlane ↦ y τ) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 z] y :=
    (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex hz).fun_comp y
  have hf := UpperHalfPlane.analyticAt_comp_ofComplex_of_im_pos y hz hy
  have h := normalizedCovariantJetEquiv_apply_normalizedJet k s
    (fun τ ↦ y τ) (UpperHalfPlane.ofComplex z) hf
  rw [normalizedCovariantJetEquiv_apply] at h
  have hjet : normalizedOrdinaryJet (s := s) y z =
      fun j : Fin s ↦ (2 * (Real.pi : ℂ) * I)⁻¹ ^ j.val * iteratedDeriv j.val y z := by
    ext j
    rw [normalizedOrdinaryJet_apply]
  rw [hjet]
  ext j
  rw [covariantJet_apply]
  simpa only [iterate_normalizedDerivOfComplex_apply,
    UpperHalfPlane.ofComplex_apply_of_im_pos hz, he.iteratedDeriv_eq] using congrFun h.symm j

/-- The inverse normalized coordinate change recovers ordinary initial jets from Serre jets
when the scalar function is analytic at a point with positive imaginary part. -/
theorem normalizedOrdinaryJet_eq_inv_mulVec {s : ℕ} (k : ℤ) (y : ℂ → ℂ)
    {z : ℂ} (hz : 0 < z.im) (hy : AnalyticAt ℂ y z) :
    normalizedOrdinaryJet y z =
      (normalizedCovariantJetMatrix k s (UpperHalfPlane.ofComplex z))⁻¹ *ᵥ
        covariantJet (fun j z ↦ serreIter k j (fun τ ↦ y τ) (UpperHalfPlane.ofComplex z)) z := by
  let T := normalizedCovariantJetMatrix k s (UpperHalfPlane.ofComplex z)
  have hunit : IsUnit T.det := by
    dsimp [T]
    rw [normalizedCovariantJetMatrix_det]
    exact isUnit_one
  rw [covariantJet_eq_normalizedCovariantJetMatrix_mulVec k y hz hy,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

end TauCeti

end
