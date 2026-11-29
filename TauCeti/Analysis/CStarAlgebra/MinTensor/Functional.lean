/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.CompletelyPositive

/-!
# Scalar factors and tensor products of completely positive functionals

The minimal tensor product with `ℂ` on either side is isometrically the other factor: the maps
`TauCeti.MinTensorProduct.lidCLM : ℂ ⊗min B → B`, `z ⊗ b ↦ z • b`, and
`TauCeti.MinTensorProduct.ridCLM : A ⊗min ℂ → A`, `a ⊗ z ↦ z • a`, are isometric
(`TauCeti.MinTensorProduct.norm_lidCLM`, `TauCeti.MinTensorProduct.norm_ridCLM`), since every
element of `ℂ ⊗[ℂ] B` is an elementary tensor `1 ⊗ b` and the minimal norm is a cross norm.

For completely positive functionals `φ : A → ℂ` and `ψ : B → ℂ` (for instance positive
functionals, `PositiveLinearMap.toCompletelyPositiveMapOfCommCodomain`) this gives the functional
`φ ⊗ ψ = lidCLM ∘ (φ ⊗ ψ)` on `A ⊗min B` (`TauCeti.MinTensorProduct.tensorFunctional`), with
`(φ ⊗ ψ)(a ⊗ b) = φ a * ψ b` and `‖φ ⊗ ψ‖ = ‖φ‖ ‖ψ‖`
(`TauCeti.MinTensorProduct.norm_tensorFunctional`): the upper bound is
`TauCeti.MinTensorProduct.norm_mapCP_le` and the lower bound is evaluation on elementary tensors.
In particular the product of two states has norm `1`, and `φ ⊗ 0 = 0`.

## Main declarations

* `TauCeti.MinTensorProduct.lidCLM`, `TauCeti.MinTensorProduct.ridCLM`: the scalar factors.
* `TauCeti.MinTensorProduct.tensorFunctional`: the tensor product of completely positive
  functionals.

## Main statements

* `TauCeti.MinTensorProduct.norm_lidCLM`, `TauCeti.MinTensorProduct.norm_ridCLM`: isometry.
* `TauCeti.MinTensorProduct.norm_tensorFunctional`: `‖φ ⊗ ψ‖ = ‖φ‖ ‖ψ‖`.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.9.7.2–II.9.7.3.
-/

public section

noncomputable section

open TensorProduct
open scoped CStarAlgebra ComplexOrder

namespace TauCeti

namespace MinTensorProduct

open CStarTensorProduct

section Scalar

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Every element of `ℂ ⊗[ℂ] B` is `1 ⊗ b`, so its minimal norm is the norm of `b`. -/
private theorem norm_lid_eq (x : ℂ ⊗[ℂ] B) :
    ‖TensorProduct.lid ℂ B x‖ = minCStarTensorNorm ℂ B x := by
  have hx : x = 1 ⊗ₜ TensorProduct.lid ℂ B x := by
    induction x using TensorProduct.inductionOn with
    | tmul z b => rw [TensorProduct.lid_tmul, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, TensorProduct.tmul_add, ← hx, ← hy]
  conv_rhs => rw [hx]
  rw [minCStarTensorNorm_apply, minTensorNorm_tmul, norm_one, one_mul]

/-- Every element of `A ⊗[ℂ] ℂ` is `a ⊗ 1`, so its minimal norm is the norm of `a`. -/
private theorem norm_rid_eq (x : A ⊗[ℂ] ℂ) :
    ‖TensorProduct.rid ℂ A x‖ = minCStarTensorNorm A ℂ x := by
  have hx : x = TensorProduct.rid ℂ A x ⊗ₜ 1 := by
    induction x using TensorProduct.inductionOn with
    | tmul a z => rw [TensorProduct.rid_tmul, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, TensorProduct.add_tmul, ← hx, ← hy]
  conv_rhs => rw [hx]
  rw [minCStarTensorNorm_apply, minTensorNorm_tmul, norm_one, mul_one]

variable (B) in
/-- The map `ℂ ⊗min B → B`, `z ⊗ b ↦ z • b`; it is isometric
(`TauCeti.MinTensorProduct.norm_lidCLM`). -/
def lidCLM : MinTensorProduct ℂ B →L[ℂ] B :=
  extendLinear _ (TensorProduct.lid ℂ B).toLinearMap

/-- On `ℂ ⊗[ℂ] B`, `lidCLM` is `TensorProduct.lid`. -/
theorem lidCLM_of (x : ℂ ⊗[ℂ] B) :
    lidCLM B (of (minCStarTensorNorm ℂ B) x) = TensorProduct.lid ℂ B x :=
  extendLinear_of (c := 1) (fun x ↦ by simp [norm_lid_eq]) x

/-- `lidCLM` sends `z ⊗ b` to `z • b`. -/
@[simp]
theorem lidCLM_of_tmul (z : ℂ) (b : B) :
    lidCLM B (of (minCStarTensorNorm ℂ B) (z ⊗ₜ b)) = z • b := by
  rw [lidCLM_of, TensorProduct.lid_tmul]

/-- `ℂ ⊗min B → B` is isometric. -/
theorem norm_lidCLM (u : MinTensorProduct ℂ B) : ‖lidCLM B u‖ = ‖u‖ := by
  induction u using CStarTensorProduct.induction_on with
  | hp => exact isClosed_eq (continuous_norm.comp (lidCLM B).continuous) continuous_norm
  | ih x => rw [lidCLM_of, norm_of, norm_lid_eq]

/-- `lidCLM` is a contraction. -/
theorem norm_lidCLM_le : ‖lidCLM B‖ ≤ 1 :=
  (lidCLM B).opNorm_le_bound zero_le_one fun u ↦ by rw [norm_lidCLM, one_mul]

variable (A) in
/-- The map `A ⊗min ℂ → A`, `a ⊗ z ↦ z • a`; it is isometric
(`TauCeti.MinTensorProduct.norm_ridCLM`). -/
def ridCLM : MinTensorProduct A ℂ →L[ℂ] A :=
  extendLinear _ (TensorProduct.rid ℂ A).toLinearMap

/-- On `A ⊗[ℂ] ℂ`, `ridCLM` is `TensorProduct.rid`. -/
theorem ridCLM_of (x : A ⊗[ℂ] ℂ) :
    ridCLM A (of (minCStarTensorNorm A ℂ) x) = TensorProduct.rid ℂ A x :=
  extendLinear_of (c := 1) (fun x ↦ by simp [norm_rid_eq]) x

/-- `ridCLM` sends `a ⊗ z` to `z • a`. -/
@[simp]
theorem ridCLM_of_tmul (a : A) (z : ℂ) :
    ridCLM A (of (minCStarTensorNorm A ℂ) (a ⊗ₜ z)) = z • a := by
  rw [ridCLM_of, TensorProduct.rid_tmul]

/-- `A ⊗min ℂ → A` is isometric. -/
theorem norm_ridCLM (u : MinTensorProduct A ℂ) : ‖ridCLM A u‖ = ‖u‖ := by
  induction u using CStarTensorProduct.induction_on with
  | hp => exact isClosed_eq (continuous_norm.comp (ridCLM A).continuous) continuous_norm
  | ih x => rw [ridCLM_of, norm_of, norm_rid_eq]

end Scalar

section Functional

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder A]
  [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- **The tensor product of completely positive functionals** `φ : A → ℂ` and `ψ : B → ℂ` on the
minimal tensor product, `a ⊗ b ↦ φ a * ψ b` (`TauCeti.MinTensorProduct.tensorFunctional_of_tmul`),
of norm `‖φ‖ ‖ψ‖` (`TauCeti.MinTensorProduct.norm_tensorFunctional`). -/
def tensorFunctional (φ : A →CP ℂ) (ψ : B →CP ℂ) : MinTensorProduct A B →L[ℂ] ℂ :=
  (lidCLM ℂ).comp (mapCP φ ψ)

/-- `(φ ⊗ ψ)(a ⊗ b) = φ a * ψ b`. -/
@[simp]
theorem tensorFunctional_of_tmul (φ : A →CP ℂ) (ψ : B →CP ℂ) (a : A) (b : B) :
    tensorFunctional φ ψ (of (minCStarTensorNorm A B) (a ⊗ₜ b)) = φ a * ψ b := by
  simp [tensorFunctional]

/-- **`‖φ ⊗ ψ‖ = ‖φ‖ ‖ψ‖`** for completely positive functionals on the minimal tensor
product. -/
theorem norm_tensorFunctional (φ : A →CP ℂ) (ψ : B →CP ℂ) :
    ‖tensorFunctional φ ψ‖ = ‖φ.toContinuousLinearMap‖ * ‖ψ.toContinuousLinearMap‖ := by
  set Φ := tensorFunctional φ ψ
  refine le_antisymm (((lidCLM ℂ).opNorm_comp_le _).trans ?_) ?_
  · exact (mul_le_of_le_one_left (norm_nonneg _) norm_lidCLM_le).trans (norm_mapCP_le φ ψ)
  have key (a : A) (b : B) : ‖φ a‖ * ‖ψ b‖ ≤ ‖Φ‖ * ‖b‖ * ‖a‖ := by
    have h := Φ.le_opNorm (of (minCStarTensorNorm A B) (a ⊗ₜ b))
    rw [tensorFunctional_of_tmul, norm_mul, norm_of_tmul] at h
    linarith [mul_assoc ‖Φ‖ ‖a‖ ‖b‖, mul_comm ‖a‖ ‖b‖, mul_assoc ‖Φ‖ ‖b‖ ‖a‖]
  have hφ (b : B) : ‖φ.toContinuousLinearMap‖ * ‖ψ b‖ ≤ ‖Φ‖ * ‖b‖ := by
    rcases eq_or_ne (ψ b) 0 with h | h
    · simpa [h] using mul_nonneg (norm_nonneg Φ) (norm_nonneg b)
    have hpos : 0 < ‖ψ b‖ := norm_pos_iff.2 h
    rw [← le_div_iff₀ hpos]
    refine φ.toContinuousLinearMap.opNorm_le_bound (by positivity) fun a ↦ ?_
    rw [CompletelyPositiveMap.toContinuousLinearMap_apply, div_mul_eq_mul_div, le_div_iff₀ hpos]
    exact key a b
  rcases eq_or_ne ‖φ.toContinuousLinearMap‖ 0 with h | h
  · simp [h]
  have hpos : 0 < ‖φ.toContinuousLinearMap‖ := lt_of_le_of_ne (norm_nonneg _) h.symm
  rw [mul_comm, ← le_div_iff₀ hpos]
  refine ψ.toContinuousLinearMap.opNorm_le_bound (by positivity) fun b ↦ ?_
  rw [CompletelyPositiveMap.toContinuousLinearMap_apply, div_mul_eq_mul_div, le_div_iff₀ hpos,
    mul_comm]
  exact hφ b

end Functional

end MinTensorProduct

end TauCeti
