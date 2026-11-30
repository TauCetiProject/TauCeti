/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Functional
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
`TauCeti.MinTensorProduct.norm_tensorFunctionalCP` this gives the first check of C5.2 in the
`CStarAlgebras` roadmap: the tensor product of two states is a state
(`TauCeti.MinTensorProduct.tensorFunctionalCP_mem_stateSpace`).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix TensorProduct

namespace TauCeti

variable {A F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FunLike F A ℂ] [LinearMapClass F ℂ A ℂ] [OrderHomClass F A ℂ]

/-- **The Gram matrix of a positive functional is positive semidefinite**:
`[f (aᵢ⋆ aⱼ)]ᵢⱼ ≥ 0`. -/
theorem posSemidef_map_star_mul {ι : Type*} [Finite ι] (f : F) (a : ι → A) :
    (Matrix.of fun i j ↦ f (star (a i) * a j)).PosSemidef := by
  have := Fintype.ofFinite ι
  refine .of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, ← map_star f]
  · have h : star x ⬝ᵥ (Matrix.of (fun i j ↦ f (star (a i) * a j)) *ᵥ x) =
        f (star (∑ i, x i • a i) * ∑ j, x j • a j) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_sum, star_smul,
        Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul, smul_eq_mul,
        Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h]
    exact map_nonneg f (star_mul_self_nonneg _)

end TauCeti

namespace TauCeti.MinTensorProduct

open CStarTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder A]
  [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- `(φ ⊗ ψ)(z⋆ z) ≥ 0` for `z` in the algebraic tensor product: it is the sum of the entries of
the Hadamard product of the Gram matrices of `φ` and `ψ`. -/
theorem tensorFunctionalCP_of_star_mul_self_nonneg (φ : A →CP ℂ) (ψ : B →CP ℂ)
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
@[expose] def tensorPositiveFunctional (φ : A →CP ℂ) (ψ : B →CP ℂ) : MinTensorProduct A B →P[ℂ] ℂ :=
  .mk₀ (tensorFunctionalCP φ ψ) fun _ ↦ tensorFunctionalCP_nonneg φ ψ

@[simp]
theorem tensorPositiveFunctional_apply (φ : A →CP ℂ) (ψ : B →CP ℂ) (x : MinTensorProduct A B) :
    tensorPositiveFunctional φ ψ x = tensorFunctionalCP φ ψ x :=
  rfl

/-- **Product states**: the tensor product of two states is a state of `A ⊗min B`. -/
theorem tensorFunctionalCP_mem_stateSpace (φ : A →CP ℂ) (ψ : B →CP ℂ)
    (hφ : ‖φ.toContinuousLinearMap‖ = 1) (hψ : ‖ψ.toContinuousLinearMap‖ = 1) :
    StrongDual.toWeakDual (tensorFunctionalCP φ ψ) ∈ stateSpace (MinTensorProduct A B) :=
  (tensorPositiveFunctional φ ψ).toWeakDual_mem_stateSpace_iff.2 <| by
    change ‖tensorFunctionalCP φ ψ‖ = 1
    rw [norm_tensorFunctionalCP, hφ, hψ, mul_one]

end TauCeti.MinTensorProduct
