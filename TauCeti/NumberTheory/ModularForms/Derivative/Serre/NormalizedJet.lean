/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.OrdinaryIterate
public import TauCeti.NumberTheory.ModularForms.Derivative.NormalizedWronskian
public import TauCeti.NumberTheory.ModularForms.Derivative.Wronskian

/-!
# Normalized initial jets and Serre initial jets

The ordinary-to-covariant matrix has diagonal `(2πi)⁻ʲ`. Rescaling its columns by
`(2πi)ʲ` gives a unit triangular coordinate change that sends normalized derivative
jets to changing-weight Serre jets. For an analytic family, its modular Wronskian
equals the determinant of its normalized derivative jets and is `(2πi)⁻ᵉ` times
its ordinary Wronskian, where `e = s(s - 1) / 2`. By the Wronskian criterion on `ℍ`, the
modular Wronskian of a holomorphic family is therefore not identically zero exactly when the
family is linearly independent over `ℂ`; it may still vanish at individual points.

The normalization and determinant convention match Terry Gannon, The theory of
vector-valued modular forms for the modular group, arXiv:1310.4458v1, printed p.7,
§2.4, equation (15) and Lemma 2.2(a). The identities concern analytic germs on `ℍ`.

This work was aided by Muse Spark, Codex, Claude.
-/

public noncomputable section

open UpperHalfPlane Filter
open scoped Topology
open scoped Manifold

namespace TauCeti

/-- The matrix from normalized initial jets to covariant initial jets. -/
def normalizedCovariantJetMatrix (k : ℂ) (s : ℕ) (τ : ℍ) : Matrix (Fin s) (Fin s) ℂ :=
  covariantJetMatrix k s τ *
    Matrix.diagonal (fun j : Fin s ↦ (2 * Real.pi * Complex.I : ℂ) ^ (j : ℕ))

/-- The normalized matrix rescales column `j` by `(2πi)ʲ`. -/
theorem normalizedCovariantJetMatrix_apply (k : ℂ) (s : ℕ) (τ : ℍ)
    (i j : Fin s) :
    normalizedCovariantJetMatrix k s τ i j =
      serreOrdinaryCoeff k i j τ * (2 * Real.pi * Complex.I : ℂ) ^ (j : ℕ) := by
  simp only [normalizedCovariantJetMatrix, Matrix.mul_diagonal, covariantJetMatrix_apply]

/-- Entries strictly above the diagonal vanish. -/
theorem normalizedCovariantJetMatrix_apply_eq_zero_of_lt (k : ℂ) (s : ℕ) (τ : ℍ)
    (i j : Fin s) (h : i < j) : normalizedCovariantJetMatrix k s τ i j = 0 := by
  rw [normalizedCovariantJetMatrix_apply]
  simp only [congrFun (serreOrdinaryCoeff_eq_zero k (Fin.lt_def.mp h)) τ,
    Pi.zero_apply, zero_mul]

/-- Every diagonal entry of the normalized coordinate change equals one. -/
@[simp] theorem normalizedCovariantJetMatrix_apply_eq (k : ℂ) (s : ℕ) (τ : ℍ)
    (i : Fin s) : normalizedCovariantJetMatrix k s τ i i = 1 := by
  rw [normalizedCovariantJetMatrix_apply, congrFun (serreOrdinaryCoeff_self k i) τ,
    inv_pow, inv_mul_cancel₀ (pow_ne_zero _ Complex.two_pi_I_ne_zero)]

/-- The normalized jet coordinate change has determinant one. -/
@[simp] theorem normalizedCovariantJetMatrix_det (k : ℂ) (s : ℕ) (τ : ℍ) :
    (normalizedCovariantJetMatrix k s τ).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _
    (fun i j h ↦ normalizedCovariantJetMatrix_apply_eq_zero_of_lt k s τ i j h)]
  simp only [normalizedCovariantJetMatrix_apply_eq, Finset.prod_const_one]

/-- The normalized-to-covariant initial jet coordinate equivalence. -/
def normalizedCovariantJetEquiv (k : ℂ) (s : ℕ) (τ : ℍ) :
    (Fin s → ℂ) ≃ₗ[ℂ] (Fin s → ℂ) :=
  Matrix.toLinearEquiv (Pi.basisFun ℂ (Fin s)) (normalizedCovariantJetMatrix k s τ)
    (by rw [normalizedCovariantJetMatrix_det]; exact isUnit_one)

/-- Application of the normalized initial jet equivalence. -/
@[simp] theorem normalizedCovariantJetEquiv_apply (k : ℂ) (s : ℕ) (τ : ℍ)
    (v : Fin s → ℂ) :
    normalizedCovariantJetEquiv k s τ v = (normalizedCovariantJetMatrix k s τ).mulVec v := by
  rw [normalizedCovariantJetEquiv, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin',
    Matrix.toLin'_apply', Matrix.mulVecLin_apply]

/-- The normalized covariant-jet matrix cancels the inverse powers of `2πi` in a rescaled
ordinary jet, leaving the ordinary-to-covariant coordinate equivalence. -/
theorem normalizedCovariantJetMatrix_mulVec_rescale (k : ℂ) (s : ℕ) (τ : ℍ)
    (v : Fin s → ℂ) :
    (normalizedCovariantJetMatrix k s τ).mulVec
        (fun j ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ (j : ℕ) * v j) =
      covariantJetEquiv k s τ v := by
  rw [normalizedCovariantJetMatrix, ← Matrix.mulVec_mulVec, ← covariantJetEquiv_apply]
  congr 1
  ext j
  simp only [Matrix.mulVec_diagonal, inv_pow]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ Complex.two_pi_I_ne_zero), one_mul]

/-- For an analytic function, the unit triangular coordinate change takes normalized
derivative initial data to the changing-weight Serre initial data. -/
theorem normalizedCovariantJetEquiv_apply_normalizedJet (k : ℂ) (s : ℕ)
    (f : ℍ → ℂ) (τ : ℍ) (hf : AnalyticAt ℂ (f ∘ ofComplex) (τ : ℂ)) :
    normalizedCovariantJetEquiv k s τ
      (fun j ↦ (Derivative.normalizedDerivOfComplex^[(j : ℕ)] f) τ) =
        fun (j : Fin s) ↦ serreIter k j f τ := by
  rw [normalizedCovariantJetEquiv_apply]
  simpa only [iterate_normalizedDerivOfComplex_apply] using
    (normalizedCovariantJetMatrix_mulVec_rescale k s τ
      (fun j ↦ iteratedDeriv j (f ∘ ofComplex) (τ : ℂ))).trans
        (covariantJetEquiv_apply_ordinaryJet k s f τ hf)

/-- The modular Wronskian equals the determinant of the normalized derivative jets.
Only analyticity of each function at the evaluation point is required. -/
theorem modularWronskian_eq_det_iterate_normalizedDerivOfComplex (k : ℂ) (s : ℕ)
    (F : Fin s → ℍ → ℂ) (τ : ℍ) (hF : ∀ j, AnalyticAt ℂ (F j ∘ ofComplex) (τ : ℂ)) :
    modularWronskian k F τ =
      (Matrix.of fun i j : Fin s ↦
        (Derivative.normalizedDerivOfComplex^[(j : ℕ)] (F i)) τ).det := by
  rw [modularWronskian_apply]
  have hmatrix : (Matrix.of fun i j : Fin s ↦ serreIter k j (F i) τ).transpose =
      normalizedCovariantJetMatrix k s τ *
        (Matrix.of fun i j : Fin s ↦
          (Derivative.normalizedDerivOfComplex^[(j : ℕ)] (F i)) τ).transpose := by
    simp only [Matrix.transpose_of]
    ext i j
    have h := normalizedCovariantJetEquiv_apply_normalizedJet k s (F j) τ (hF j)
    rw [normalizedCovariantJetEquiv_apply] at h
    simpa only [Matrix.of_apply, Function.swap, Matrix.mul_apply', Matrix.mulVec] using
      (congrFun h i).symm
  rw [← Matrix.det_transpose (Matrix.of fun i j : Fin s ↦ serreIter k j (F i) τ),
    hmatrix, Matrix.det_mul, normalizedCovariantJetMatrix_det, one_mul, Matrix.det_transpose]

/-- The modular Wronskian of an analytic family is `(2πi)⁻ᵉ` times the ordinary Wronskian
of the complex representatives `F i ∘ ofComplex`, where `e = s(s - 1) / 2`. -/
theorem modularWronskian_eq_scaled_derivWronskian (k : ℂ) (s : ℕ) (F : Fin s → ℍ → ℂ)
    (τ : ℍ) (hF : ∀ j, AnalyticAt ℂ (F j ∘ ofComplex) (τ : ℂ)) :
    modularWronskian k F τ =
      ((2 * Real.pi * Complex.I)⁻¹ : ℂ) ^ (s * (s - 1) / 2) *
        derivWronskian (fun i ↦ F i ∘ ofComplex) (τ : ℂ) := by
  rw [modularWronskian_eq_det_iterate_normalizedDerivOfComplex k s F τ hF]
  exact det_iterate_normalizedDerivOfComplex F τ

/-- **Wronskian criterion for the modular Wronskian.** A finite family of holomorphic functions
on `ℍ` is linearly independent over `ℂ` if and only if its modular Wronskian, in any weight `k`,
is not identically zero. -/
theorem linearIndependent_iff_modularWronskian_ne_zero {s : ℕ} {F : Fin s → ℍ → ℂ}
    (hF : ∀ i, MDiff (F i)) (k : ℂ) :
    LinearIndependent ℂ F ↔ modularWronskian k F ≠ 0 := by
  rw [linearIndependent_iff_det_iterate_normalizedDerivOfComplex_ne_zero hF,
    funext fun τ ↦ modularWronskian_eq_det_iterate_normalizedDerivOfComplex k s F τ
      fun j ↦ (UpperHalfPlane.mdifferentiable_iff.mp (hF j)).analyticAt
        (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)]

/-- The modular Wronskian of a linearly independent holomorphic family is not identically zero.
It may still vanish at individual points of `ℍ`. -/
theorem modularWronskian_ne_zero {s : ℕ} {F : Fin s → ℍ → ℂ} (hF : ∀ i, MDiff (F i))
    (hli : LinearIndependent ℂ F) (k : ℂ) : modularWronskian k F ≠ 0 :=
  (linearIndependent_iff_modularWronskian_ne_zero hF k).mp hli

end TauCeti
