/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Index

/-!
# The Hessian matrix in coordinates and the coefficients of Laplace's method

On `ℝ^m = Fin m → ℝ`, the **Hessian matrix** `TauCeti.hessianMatrix φ x` of `φ : ℝ^m → ℝ` at `x`
is the matrix `(∂ᵢ∂ⱼφ(x))` of the second derivative `fderiv ℝ (fderiv ℝ φ) x` in the standard
basis; it carries no factor `½`, so that `φ(x) = x₁² − x₂²` has Hessian matrix `diag(2, −2)`.
It is `LinearMap.BilinForm.toMatrix'` of the second derivative, and thus the matrix of Tau Ceti's
Hessian quadratic form `TauCeti.hessianQuadraticForm φ x` in the standard basis.

For a complex matrix `B`, `TauCeti.quadDiffOp B` is the constant-coefficient second-order operator
`F ↦ ∑ᵢⱼ Bᵢⱼ ∂ᵢ∂ⱼF` on complex-valued functions. With `H` the Hessian matrix of `φ` at `x₀`,
`Q = quadDiffOp (H⁻¹)` and `g(x) = φ(x) − φ(x₀) − ½ (x − x₀)ᵀ H (x − x₀)`, the coefficients
`TauCeti.criticalPointCoeff ζ φ A x₀ j` are

`(−ζ)^{−j} ∑_{μ=0}^{2j} (−1)^μ (2^{j+μ} μ! (j+μ)!)⁻¹ · Q^{j+μ}(g^μ A)(x₀)`,

the operators `L_j` of Hörmander, Theorem 7.7.5, for the phase `−iζφ`: `ζ = −1` gives the
coefficients of Laplace's method and `ζ = i` those of stationary phase.

## Main declarations

* `TauCeti.hessianMatrix`, `TauCeti.quadDiffOp`, `TauCeti.criticalPointCoeff`: the definitions.
* `TauCeti.hessianMatrix_eq_toMatrix'`: the Hessian matrix is the matrix of the second derivative
  in the standard basis.
* `TauCeti.dotProduct_mulVec_hessianMatrix`: `vᵀHv` is the Hessian quadratic form at `v`.
* `TauCeti.isNondegenerateCriticalPoint_iff_det_hessianMatrix_ne_zero`: a `C²` critical point is
  nondegenerate exactly when the Hessian matrix has nonzero determinant.
* `TauCeti.signature_hessianMatrix`: the signature of the Hessian matrix is the positive index of
  the Hessian quadratic form minus the Morse index.
* `TauCeti.hessianMatrix_spec`: these facts and the symmetry of the Hessian matrix at a `C²`
  critical point, in one statement.
* `TauCeti.criticalPointCoeff_zero`: the coefficient of order zero is `A(x₀)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer,
  1990, Theorem 7.7.5, p. 220.
-/

public section

open Finset Matrix

open scoped Nat

namespace TauCeti

variable {m : ℕ}

/-- The Hessian matrix of `phi` at `x`, in the standard basis of `Fin m → ℝ`: the matrix
`(∂ᵢ∂ⱼφ(x))` of the second derivative, with no factor `½`. It is
`LinearMap.BilinForm.toMatrix'` of the second derivative (`hessianMatrix_eq_toMatrix'`). -/
noncomputable def hessianMatrix (phi : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => fderiv ℝ (fderiv ℝ phi) x (Pi.single i 1) (Pi.single j 1)

/-- The constant-coefficient second-order operator `F ↦ ∑ᵢⱼ Bᵢⱼ ∂ᵢ∂ⱼ F`, with the second
derivatives taken in the standard basis of `Fin m → ℝ`. -/
noncomputable def quadDiffOp (B : Matrix (Fin m) (Fin m) ℂ) (F : (Fin m → ℝ) → ℂ)
    (x : Fin m → ℝ) : ℂ :=
  ∑ i, ∑ j, B i j * fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1)

/-- The coefficients of Laplace's method (`ζ = −1`) and of stationary phase (`ζ = i`) at a
nondegenerate critical point `x₀` of `phi` (Hörmander's operator `L_j` of Theorem 7.7.5, with
`f = −iζphi`): with `H` the Hessian matrix, `Q = ∑ᵢⱼ (H⁻¹)ᵢⱼ ∂ᵢ∂ⱼ` and
`g x = phi x − phi x₀ − (x − x₀)ᵀ H (x − x₀) / 2`,
`c_j = (−ζ)^{−j} ∑_{μ ≤ 2j} (−1)^μ Q^{j+μ}(g^μ A)(x₀) / (2^{j+μ} μ! (j+μ)!)`. -/
noncomputable def criticalPointCoeff (ζ : ℂ) (phi : (Fin m → ℝ) → ℝ) (A : (Fin m → ℝ) → ℂ)
    (x₀ : Fin m → ℝ) (j : ℕ) : ℂ :=
  (-ζ)⁻¹ ^ j * ∑ μ ∈ range (2 * j + 1),
    (-1) ^ μ / ((2 : ℂ) ^ (j + μ) * (μ ! : ℂ) * ((j + μ)! : ℂ)) *
      (quadDiffOp ((hessianMatrix phi x₀)⁻¹.map ((↑) : ℝ → ℂ)))^[j + μ]
        (fun x => (((phi x - phi x₀ - (x - x₀) ⬝ᵥ (hessianMatrix phi x₀ *ᵥ (x - x₀)) / 2 : ℝ))
          : ℂ) ^ μ * A x) x₀

/-- The entries of the Hessian matrix are the second partial derivatives. -/
@[simp]
theorem hessianMatrix_apply (phi : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (i j : Fin m) :
    hessianMatrix phi x i j = fderiv ℝ (fderiv ℝ phi) x (Pi.single i 1) (Pi.single j 1) :=
  (rfl)

/-- The Hessian matrix is the matrix of the second derivative in the standard basis. -/
theorem hessianMatrix_eq_toMatrix' (phi : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    hessianMatrix phi x =
      LinearMap.BilinForm.toMatrix' (fderiv ℝ (fderiv ℝ phi) x).toBilinForm := by
  ext i j
  simp

/-- The Hessian matrix is the matrix of the second derivative in the basis `Pi.basisFun`. -/
theorem hessianMatrix_eq_toMatrix_basisFun (phi : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    hessianMatrix phi x = LinearMap.BilinForm.toMatrix (Pi.basisFun ℝ (Fin m))
      (fderiv ℝ (fderiv ℝ phi) x).toBilinForm := by
  rw [LinearMap.BilinForm.toMatrix_basisFun, hessianMatrix_eq_toMatrix']

/-- The quadratic form `v ↦ vᵀHv` of the Hessian matrix is the Hessian quadratic form. -/
theorem dotProduct_mulVec_hessianMatrix (phi : (Fin m → ℝ) → ℝ) (x v : Fin m → ℝ) :
    v ⬝ᵥ (hessianMatrix phi x *ᵥ v) = hessianQuadraticForm phi x v := by
  rw [← Matrix.toBilin'_apply', hessianMatrix_eq_toMatrix', Matrix.toBilin'_toMatrix',
    hessianQuadraticForm_apply, ContinuousLinearMap.toBilinForm_apply]

/-- A point at which `phi` is `C²` and critical is a nondegenerate critical point exactly when the
Hessian matrix there has nonzero determinant. -/
theorem isNondegenerateCriticalPoint_iff_det_hessianMatrix_ne_zero {phi : (Fin m → ℝ) → ℝ}
    {x : Fin m → ℝ} (hphi : ContDiffAt ℝ 2 phi x) (hcrit : fderiv ℝ phi x = 0) :
    IsNondegenerateCriticalPoint phi x ↔ (hessianMatrix phi x).det ≠ 0 := by
  rw [isNondegenerateCriticalPoint_iff_separatingLeft, hessianMatrix_eq_toMatrix',
    ← Matrix.separatingLeft_iff_det_ne_zero, LinearMap.BilinForm.separatingLeft_toMatrix'_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨hphi, hcrit, h⟩⟩

/-- The signature of the Hessian matrix is the positive index of the Hessian quadratic form minus
the Morse index. -/
theorem signature_hessianMatrix (phi : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    Matrix.signature (hessianMatrix phi x) =
      (sigPos (hessianQuadraticForm phi x) : ℤ) - morseIndex phi x := by
  rw [hessianMatrix_eq_toMatrix_basisFun, LinearMap.BilinForm.signature_toMatrix,
    ← hessianQuadraticForm_def, ← morseIndex_def]

/-- **The Hessian matrix in the Morse vocabulary.** At a critical point where `phi` is `C²`, the
Hessian matrix is symmetric, its quadratic form is the Hessian quadratic form, its determinant is
nonzero exactly at a nondegenerate critical point, and its signature is the positive index of the
Hessian quadratic form minus the Morse index. -/
theorem hessianMatrix_spec {phi : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hphi : ContDiffAt ℝ 2 phi x)
    (hcrit : fderiv ℝ phi x = 0) :
    (hessianMatrix phi x).IsSymm ∧
      (∀ v, hessianQuadraticForm phi x v = v ⬝ᵥ (hessianMatrix phi x *ᵥ v)) ∧
      (IsNondegenerateCriticalPoint phi x ↔ (hessianMatrix phi x).det ≠ 0) ∧
      Matrix.signature (hessianMatrix phi x) =
        (sigPos (hessianQuadraticForm phi x) : ℤ) - morseIndex phi x := by
  refine ⟨?_, fun v => (dotProduct_mulVec_hessianMatrix phi x v).symm,
    isNondegenerateCriticalPoint_iff_det_hessianMatrix_ne_zero hphi hcrit,
    signature_hessianMatrix phi x⟩
  rw [hessianMatrix_eq_toMatrix_basisFun]
  exact Matrix.isHermitian_iff_isSymm.1
    (isHermitian_toMatrix_toBilinForm_fderiv_fderiv (Pi.basisFun ℝ (Fin m)) hphi)

/-- The coefficient of order zero is the value of the amplitude at the critical point. -/
@[simp]
theorem criticalPointCoeff_zero (ζ : ℂ) (phi : (Fin m → ℝ) → ℝ) (A : (Fin m → ℝ) → ℂ)
    (x₀ : Fin m → ℝ) : criticalPointCoeff ζ phi A x₀ 0 = A x₀ := by
  simp [criticalPointCoeff]

end TauCeti
