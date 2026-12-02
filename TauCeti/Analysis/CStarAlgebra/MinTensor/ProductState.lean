/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Functional
public import TauCeti.Analysis.CStarAlgebra.PositiveLinearFunctional.Gram
public import TauCeti.Analysis.CStarAlgebra.State.Space
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Product states on the minimal tensor product

The Gram matrix `[φ (aᵢ⋆ aⱼ)]` of a positive functional is positive semidefinite
(`TauCeti.posSemidef_map_star_mul`). For `z = Σ aᵢ ⊗ bᵢ` in the algebraic tensor
product, `(φ ⊗ ψ)(z⋆ z) = Σᵢⱼ φ (aᵢ⋆ aⱼ) ψ (bᵢ⋆ bⱼ)` is the sum of the entries of the Hadamard
product of two such Gram matrices, which is positive semidefinite by the Schur product theorem,
so it is nonnegative. By density and continuity the tensor product `φ ⊗ ψ` of completely positive
functionals is positive on `A ⊗min B` (`TauCeti.MinTensorProduct.tensorFunctionalCP_nonneg`,
bundled as `TauCeti.MinTensorProduct.tensorPositiveFunctional`). With
`TauCeti.MinTensorProduct.norm_tensorFunctionalCP` this shows that the tensor product of two
states is a state
(`TauCeti.MinTensorProduct.tensorFunctionalCP_mem_stateSpace`).

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*, II.9.7.
* M. Takesaki, *Theory of Operator Algebras I*, Chapter IV, §4.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix TensorProduct

namespace TauCeti.MinTensorProduct

open CStarTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder A]
  [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- `(φ ⊗ ψ)(z⋆ z) ≥ 0` for `z` in the algebraic tensor product `A ⊗[ℂ] B`, viewed in
`A ⊗min B`. -/
private theorem tensorFunctionalCP_of_star_mul_self_nonneg (φ : A →CP ℂ) (ψ : B →CP ℂ)
    (z : A ⊗[ℂ] B) :
    0 ≤ tensorFunctionalCP φ ψ (of (minCStarTensorNorm A B) (star z * z)) := by
  classical
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  have hP := posSemidef_map_star_mul φ fun p : S ↦ p.val.1
  have hQ := posSemidef_map_star_mul ψ fun p : S ↦ p.val.2
  have h := (hP.hadamard hQ).dotProduct_mulVec_nonneg fun _ ↦ 1
  convert h using 1
  rw [← Finset.sum_coe_sort S]
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum, TensorProduct.star_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, map_sum, tensorFunctionalCP_of_tmul, dotProduct,
    Matrix.mulVec, Matrix.hadamard_apply, Matrix.of_apply, Pi.star_apply, star_one, one_mul,
    mul_one]
  exact Finset.sum_comm

/-- **The tensor product of completely positive functionals is positive** on `A ⊗min B`. -/
theorem tensorFunctionalCP_nonneg [PartialOrder (MinTensorProduct A B)]
    [StarOrderedRing (MinTensorProduct A B)] (φ : A →CP ℂ) (ψ : B →CP ℂ)
    {x : MinTensorProduct A B} (hx : 0 ≤ x) : 0 ≤ tensorFunctionalCP φ ψ x := by
  obtain ⟨w, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  clear hx
  induction w using CStarTensorProduct.induction_on with
  | hp =>
    have hc : Continuous fun w : MinTensorProduct A B ↦ star w * w :=
      continuous_star.mul continuous_id
    exact isClosed_le continuous_const ((tensorFunctionalCP φ ψ).continuous.comp hc)
  | ih z => simpa [← map_star, ← map_mul] using tensorFunctionalCP_of_star_mul_self_nonneg φ ψ z

variable [PartialOrder (MinTensorProduct A B)] [StarOrderedRing (MinTensorProduct A B)]

/-- The tensor product `φ ⊗ ψ` of completely positive functionals, as a positive continuous
functional on `A ⊗min B`. -/
def tensorPositiveFunctional (φ : A →CP ℂ) (ψ : B →CP ℂ) : MinTensorProduct A B →P[ℂ] ℂ :=
  .mk₀ (tensorFunctionalCP φ ψ) fun _ ↦ tensorFunctionalCP_nonneg φ ψ

@[simp]
theorem tensorPositiveFunctional_apply (φ : A →CP ℂ) (ψ : B →CP ℂ) (x : MinTensorProduct A B) :
    tensorPositiveFunctional φ ψ x = tensorFunctionalCP φ ψ x :=
  (rfl)

@[simp]
theorem toContinuousLinearMap_tensorPositiveFunctional (φ : A →CP ℂ) (ψ : B →CP ℂ) :
    (tensorPositiveFunctional φ ψ).toContinuousLinearMap = tensorFunctionalCP φ ψ :=
  PositiveContinuousLinearMap.toContinuousLinearMap_mk₀ _ _

/-- **Product states**: the tensor product of two states is a state of `A ⊗min B`. -/
theorem tensorFunctionalCP_mem_stateSpace (φ : A →CP ℂ) (ψ : B →CP ℂ)
    (hφ : ‖φ.toContinuousLinearMap‖ = 1) (hψ : ‖ψ.toContinuousLinearMap‖ = 1) :
    StrongDual.toWeakDual (tensorFunctionalCP φ ψ) ∈ stateSpace (MinTensorProduct A B) :=
  (tensorPositiveFunctional φ ψ).toWeakDual_mem_stateSpace_iff.2 <| by
    rw [toContinuousLinearMap_tensorPositiveFunctional, norm_tensorFunctionalCP, hφ, hψ, mul_one]

end TauCeti.MinTensorProduct
