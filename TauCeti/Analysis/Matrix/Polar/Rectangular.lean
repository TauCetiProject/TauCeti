/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.Finite
public import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Polar.Isometry
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The canonical polar factor of a rectangular matrix

For a real or complex matrix `A`, `Matrix.polarFactor` represents the canonical
partial isometry `LinearMap.polarFactor` in Euclidean coordinates. It vanishes on the
kernel of `A` and preserves norms on the orthogonal complement of that kernel.

The simp lemma `Matrix.toEuclideanLin_polarFactor` lets one apply the polar
decomposition of linear maps directly to rectangular matrices of any rank.
For a matrix of full column rank, the polar factor `U` has orthonormal columns
(`Uᴴ * U = 1`) and preserves norms on the whole domain.

Functions of the Gram matrix `Aᴴ * A` are functions of the modulus of the Euclidean linear map:
`Matrix.toEuclideanLin_cfc_conjTranspose_mul_self` identifies `cfc f (Aᴴ * A)` with
`s ↦ f (s²)` applied to `|A|`, and `Matrix.toEuclideanLin_cfc_comp_sqrt_conjTranspose_mul_self`
identifies `cfc (fun t ↦ g √t) (Aᴴ * A)` with `g` applied to `|A|`. This is how statements about
the modulus, such as the spectral form of the Newton–Schulz iterations, are read in matrix
coordinates.
-/

public section

namespace Matrix

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The canonical polar factor of `A`, acting by zero on the kernel of `A`. -/
noncomputable def polarFactor (A : Matrix m n 𝕜) : Matrix m n 𝕜 :=
  toEuclideanLin.symm (toEuclideanLin A).polarFactor

/-- The polar factor in matrix coordinates. -/
theorem polarFactor_def (A : Matrix m n 𝕜) :
    A.polarFactor = toEuclideanLin.symm (toEuclideanLin A).polarFactor :=
  (rfl)

/-- Taking the polar factor commutes with passing to the Euclidean linear map. -/
@[simp]
theorem toEuclideanLin_polarFactor (A : Matrix m n 𝕜) :
    toEuclideanLin A.polarFactor = (toEuclideanLin A).polarFactor := by
  rw [polarFactor_def, LinearEquiv.apply_symm_apply]

/-- The canonical polar factor of the zero matrix is zero. -/
@[simp]
theorem polarFactor_zero : (0 : Matrix m n 𝕜).polarFactor = 0 :=
  toEuclideanLin.injective <| by simp

/-- A function of the Gram matrix `Aᴴ * A` acts as the function `s ↦ f (s²)` of the modulus of
the Euclidean linear map of `A`. -/
theorem toEuclideanLin_cfc_conjTranspose_mul_self (A : Matrix m n 𝕜) (f : ℝ → ℝ) :
    toEuclideanLin (cfc f (Aᴴ * A)) =
      (toEuclideanLin A).isSymmetric_operatorAbs.cfc (fun s ↦ f (s ^ 2)) := by
  simp only [(isHermitian_conjTranspose_mul_self A).toEuclideanLin_cfc,
    toEuclideanLin_conjTranspose_mul, LinearMap.cfc_adjoint_comp_self_eq_cfc_operatorAbs]

/-- The function `t ↦ g (√t)` of the Gram matrix `Aᴴ * A` acts as the function `g` of the modulus
of the Euclidean linear map of `A`. -/
theorem toEuclideanLin_cfc_comp_sqrt_conjTranspose_mul_self (A : Matrix m n 𝕜) (g : ℝ → ℝ) :
    toEuclideanLin (cfc (fun t ↦ g √t) (Aᴴ * A)) =
      (toEuclideanLin A).isSymmetric_operatorAbs.cfc g := by
  rw [toEuclideanLin_cfc_conjTranspose_mul_self]
  -- The modulus has the nonnegative singular values as eigenvalues, where `√(s²) = s`.
  refine LinearMap.IsSymmetric.cfc_congr _ fun μ hμ ↦ ?_
  obtain ⟨j, rfl⟩ := (toEuclideanLin A).exists_singularValues_eq_of_hasEigenvalue_operatorAbs hμ
  rw [Real.sqrt_sq (LinearMap.singularValues_nonneg _ _)]

/-- The polar factor of a matrix with full column rank has orthonormal columns. -/
theorem conjTranspose_polarFactor_mul_self_eq_one_of_mulVec_injective (A : Matrix m n 𝕜)
    (hA : Function.Injective A.mulVec) : A.polarFactorᴴ * A.polarFactor = 1 := by
  apply toEuclideanLin.injective
  rw [toEuclideanLin_conjTranspose_mul, toEuclideanLin_polarFactor,
    ← LinearMap.polarIsometry_toLinearMap _ ((injective_toEuclideanLin_iff A).2 hA),
    LinearIsometry.adjoint_comp_self', toLpLin_one]

/-- The polar factor of a matrix with full column rank preserves the Euclidean norm. -/
theorem norm_toEuclideanLin_polarFactor_apply_of_mulVec_injective (A : Matrix m n 𝕜)
    (hA : Function.Injective A.mulVec) (v : EuclideanSpace 𝕜 n) :
    ‖toEuclideanLin A.polarFactor v‖ = ‖v‖ := by
  rw [toLpLin_apply, norm_toLp_mulVec_of_conjTranspose_mul_self
    (A.conjTranspose_polarFactor_mul_self_eq_one_of_mulVec_injective hA), WithLp.toLp_ofLp]

end Matrix
