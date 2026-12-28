/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.Companion
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.NormalizedJet

/-!
# Regular-point comparison for Serre jets

The normalized ordinary jet of an analytic complex germ is carried to its changing-weight Serre
jet by the unit triangular normalized covariant-jet matrix. Both comparisons hold at every size,
including size zero, at a point with positive imaginary part.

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

/-- The proved unit triangular change matrix sends normalized ordinary jets of an analytic
complex germ to its actual changing-weight Serre jets. Positive imaginary part identifies the
complex germ with its restriction to the upper half-plane near the evaluation point. -/
theorem covariantJet_eq_normalizedCovariantJetMatrix_mulVec {s : ℕ} (k : ℂ) (y : ℂ → ℂ)
    {z : ℂ} (hz : 0 < z.im) (hy : AnalyticAt ℂ y z) :
    (fun j : Fin s ↦ serreIter k j (fun τ ↦ y τ) (UpperHalfPlane.ofComplex z)) =
      normalizedCovariantJetMatrix k s (UpperHalfPlane.ofComplex z) *ᵥ
        normalizedOrdinaryJet y z := by
  rw [funext (normalizedOrdinaryJet_apply (s := s) y z),
    normalizedCovariantJetMatrix_mulVec_rescale]
  exact (covariantJetEquiv_apply_ofComplex k s y hz hy).symm

/-- The inverse normalized coordinate change recovers ordinary initial jets from Serre jets
when the scalar function is analytic at a point with positive imaginary part. -/
theorem normalizedOrdinaryJet_eq_inv_mulVec {s : ℕ} (k : ℂ) (y : ℂ → ℂ)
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
