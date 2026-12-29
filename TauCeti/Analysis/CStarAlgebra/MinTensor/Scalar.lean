/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Comm
public import TauCeti.Analysis.CStarAlgebra.Hom
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Projection
public import TauCeti.Algebra.Star.Projection.Scalar

/-!
# The minimal tensor product with `ℂ`

The maps `TauCeti.MinTensorProduct.lidCLM : ℂ ⊗min B → B`, `z ⊗ b ↦ z • b`, and
`TauCeti.MinTensorProduct.ridCLM : A ⊗min ℂ → A`, `a ⊗ z ↦ z • a`, which absorb the scalar
factor, are isometric
(`TauCeti.MinTensorProduct.norm_lidCLM_apply`, `TauCeti.MinTensorProduct.norm_ridCLM_apply`),
since every element of `ℂ ⊗[ℂ] B` is an elementary tensor `1 ⊗ b` and the minimal norm is a
cross norm. The map `ridCLM` is `lidCLM` after the flip `A ⊗min ℂ ≃ ℂ ⊗min A`.

Being isometric, `lidCLM` is a star isomorphism `ℂ ⊗min B ≃ B` with inverse `b ↦ 1 ⊗ b`
(`TauCeti.MinTensorProduct.lidStarAlgEquiv`), and `ridCLM` is a star isomorphism `A ⊗min ℂ ≃ A` with
inverse `a ↦ a ⊗ 1` (`TauCeti.MinTensorProduct.ridStarAlgEquiv`). Under them, the corner embeddings
`z ↦ z ⊗ p` and `z ↦ p ⊗ z` of a projection `p` are both `z ↦ z p`
(`TauCeti.MinTensorProduct.lidStarAlgEquiv_symm_comp_smulProjection`,
`TauCeti.MinTensorProduct.ridStarAlgEquiv_symm_comp_smulProjection`).

## Main declarations

* `TauCeti.MinTensorProduct.lidCLM`, `TauCeti.MinTensorProduct.ridCLM`: the maps absorbing the
  scalar factor on the left and on the right.
* `TauCeti.MinTensorProduct.lidStarAlgEquiv`, `TauCeti.MinTensorProduct.ridStarAlgEquiv`: the
  star isomorphisms `ℂ ⊗min B ≃ B` and `A ⊗min ℂ ≃ A`.

## Main statements

* `TauCeti.MinTensorProduct.norm_lidCLM_apply`, `TauCeti.MinTensorProduct.norm_ridCLM_apply`:
  these maps are isometric.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti

namespace MinTensorProduct

open CStarTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Every element of `ℂ ⊗[ℂ] B` is `1 ⊗ b`, so its minimal norm is the norm of `b`. -/
private theorem norm_lid_eq (x : ℂ ⊗[ℂ] B) :
    ‖TensorProduct.lid ℂ B x‖ = minCStarTensorNorm ℂ B x := by
  have hx : x = 1 ⊗ₜ TensorProduct.lid ℂ B x := by
    rw [← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply]
  conv_rhs => rw [hx]
  rw [minCStarTensorNorm_apply, minTensorNorm_tmul, norm_one, one_mul]

variable (B) in
/-- The map `ℂ ⊗min B → B`, `z ⊗ b ↦ z • b`; it is isometric
(`TauCeti.MinTensorProduct.norm_lidCLM_apply`). -/
def lidCLM : MinTensorProduct ℂ B →L[ℂ] B :=
  extendLinear _ (TensorProduct.lid ℂ B).toLinearMap

/-- On `ℂ ⊗[ℂ] B`, `lidCLM` is `TensorProduct.lid`. -/
@[simp]
theorem lidCLM_of (x : ℂ ⊗[ℂ] B) :
    lidCLM B (of (minCStarTensorNorm ℂ B) x) = TensorProduct.lid ℂ B x :=
  extendLinear_of (c := 1) (fun x ↦ by simp [norm_lid_eq]) x

/-- `lidCLM` sends `z ⊗ b` to `z • b`. -/
theorem lidCLM_of_tmul (z : ℂ) (b : B) :
    lidCLM B (of (minCStarTensorNorm ℂ B) (z ⊗ₜ b)) = z • b := by
  rw [lidCLM_of, TensorProduct.lid_tmul]

/-- `ℂ ⊗min B → B` is isometric. -/
@[simp]
theorem norm_lidCLM_apply (u : MinTensorProduct ℂ B) : ‖lidCLM B u‖ = ‖u‖ := by
  induction u using CStarTensorProduct.induction_on with
  | hp => exact isClosed_eq (continuous_norm.comp (lidCLM B).continuous) continuous_norm
  | ih x => rw [lidCLM_of, norm_of, norm_lid_eq]

/-- `lidCLM` is a contraction. -/
theorem norm_lidCLM_le : ‖lidCLM B‖ ≤ 1 :=
  (lidCLM B).opNorm_le_bound zero_le_one fun u ↦ by rw [norm_lidCLM_apply, one_mul]

variable (A) in
/-- The map `A ⊗min ℂ → A`, `a ⊗ z ↦ z • a`: `TauCeti.MinTensorProduct.lidCLM` after the flip
`A ⊗min ℂ → ℂ ⊗min A`. It is isometric (`TauCeti.MinTensorProduct.norm_ridCLM_apply`). -/
def ridCLM : MinTensorProduct A ℂ →L[ℂ] A :=
  (lidCLM A).comp (commHom (minCStarTensorNorm_comm (A := A) (B := ℂ))).toContinuousLinearMap

/-- On `A ⊗[ℂ] ℂ`, `ridCLM` is `TensorProduct.rid`. -/
@[simp]
theorem ridCLM_of (x : A ⊗[ℂ] ℂ) :
    ridCLM A (of (minCStarTensorNorm A ℂ) x) = TensorProduct.rid ℂ A x := by
  simp [ridCLM]

/-- `ridCLM` sends `a ⊗ z` to `z • a`. -/
theorem ridCLM_of_tmul (a : A) (z : ℂ) :
    ridCLM A (of (minCStarTensorNorm A ℂ) (a ⊗ₜ z)) = z • a := by
  rw [ridCLM_of, TensorProduct.rid_tmul]

/-- `A ⊗min ℂ → A` is isometric. -/
@[simp]
theorem norm_ridCLM_apply (u : MinTensorProduct A ℂ) : ‖ridCLM A u‖ = ‖u‖ := by
  simp [ridCLM]

/-- `ridCLM` is a contraction. -/
theorem norm_ridCLM_le : ‖ridCLM A‖ ≤ 1 :=
  (ridCLM A).opNorm_le_bound zero_le_one fun u ↦ by rw [norm_ridCLM_apply, one_mul]

/-- The map `b ↦ 1 ⊗ b` is a left inverse of `TauCeti.MinTensorProduct.lidCLM`. -/
private theorem projectionTmul_one_lidCLM (u : MinTensorProduct ℂ B) :
    projectionTmul (B := B) (.one ℂ) (lidCLM B u) = u :=
  (AddMonoidHomClass.isometry_of_norm (lidCLM B) norm_lidCLM_apply).injective (by simp)

variable (B) in
/-- The star isomorphism `ℂ ⊗min B ≃ B`, `z ⊗ b ↦ z • b`, with inverse `b ↦ 1 ⊗ b`. -/
def lidStarAlgEquiv : MinTensorProduct ℂ B ≃⋆ₐ[ℂ] B :=
  (StarAlgEquiv.ofBijective (projectionTmul (B := B) (.one ℂ))
    ⟨projectionTmul_injective _ one_ne_zero,
      fun u ↦ ⟨lidCLM B u, projectionTmul_one_lidCLM u⟩⟩).symm

@[simp]
theorem lidStarAlgEquiv_apply (u : MinTensorProduct ℂ B) : lidStarAlgEquiv B u = lidCLM B u := by
  rw [lidStarAlgEquiv, StarAlgEquiv.symm_apply_eq]
  exact (projectionTmul_one_lidCLM u).symm

@[simp]
theorem lidStarAlgEquiv_symm_apply (b : B) :
    (lidStarAlgEquiv B).symm b = of (minCStarTensorNorm ℂ B) (1 ⊗ₜ b) := by
  rw [lidStarAlgEquiv, StarAlgEquiv.symm_symm]
  exact (StarAlgEquiv.ofBijective_apply _ b).trans (projectionTmul_apply (B := B) (.one ℂ) b)

/-- Under `ℂ ⊗min B ≃ B`, the corner embedding `z ↦ z ⊗ p` of a projection `p` is `z ↦ z p`. -/
theorem lidStarAlgEquiv_symm_comp_smulProjection {p : B} (hp : IsStarProjection p) :
    (lidStarAlgEquiv B).symm.toNonUnitalStarAlgHom.comp (hp.smulProjection ℂ) =
      tmulProjection hp := by
  refine NonUnitalStarAlgHom.ext fun z ↦ ?_
  rw [NonUnitalStarAlgHom.comp_apply, IsStarProjection.smulProjection_apply]
  refine (lidStarAlgEquiv_symm_apply (z • p)).trans ?_
  rw [tmulProjection_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one]

/-- The map `a ↦ a ⊗ 1` is a left inverse of `TauCeti.MinTensorProduct.ridCLM`. -/
private theorem tmulProjection_one_ridCLM (u : MinTensorProduct A ℂ) :
    tmulProjection (A := A) (.one ℂ) (ridCLM A u) = u :=
  (AddMonoidHomClass.isometry_of_norm (ridCLM A) norm_ridCLM_apply).injective (by simp)

variable (A) in
/-- The star isomorphism `A ⊗min ℂ ≃ A`, `a ⊗ z ↦ z • a`, with inverse `a ↦ a ⊗ 1`. -/
def ridStarAlgEquiv : MinTensorProduct A ℂ ≃⋆ₐ[ℂ] A :=
  (StarAlgEquiv.ofBijective (tmulProjection (A := A) (.one ℂ))
    ⟨tmulProjection_injective _ one_ne_zero,
      fun u ↦ ⟨ridCLM A u, tmulProjection_one_ridCLM u⟩⟩).symm

@[simp]
theorem ridStarAlgEquiv_apply (u : MinTensorProduct A ℂ) : ridStarAlgEquiv A u = ridCLM A u := by
  rw [ridStarAlgEquiv, StarAlgEquiv.symm_apply_eq]
  exact (tmulProjection_one_ridCLM u).symm

@[simp]
theorem ridStarAlgEquiv_symm_apply (a : A) :
    (ridStarAlgEquiv A).symm a = of (minCStarTensorNorm A ℂ) (a ⊗ₜ 1) := by
  rw [ridStarAlgEquiv, StarAlgEquiv.symm_symm]
  exact (StarAlgEquiv.ofBijective_apply _ a).trans (tmulProjection_apply (A := A) (.one ℂ) a)

/-- Under `A ⊗min ℂ ≃ A`, the corner embedding `z ↦ p ⊗ z` of a projection `p` is `z ↦ z p`. -/
theorem ridStarAlgEquiv_symm_comp_smulProjection {p : A} (hp : IsStarProjection p) :
    (ridStarAlgEquiv A).symm.toNonUnitalStarAlgHom.comp (hp.smulProjection ℂ) =
      projectionTmul hp := by
  refine NonUnitalStarAlgHom.ext fun z ↦ ?_
  rw [NonUnitalStarAlgHom.comp_apply, IsStarProjection.smulProjection_apply]
  refine (ridStarAlgEquiv_symm_apply (z • p)).trans ?_
  rw [projectionTmul_apply, TensorProduct.smul_tmul, smul_eq_mul, mul_one]

/-- Under `ℂ ⊗min B ≃ B`, the star homomorphism `b ↦ 1 ⊗ b` is the identity. -/
theorem lidStarAlgEquiv_comp_projectionTmul_one :
    (lidStarAlgEquiv B).toNonUnitalStarAlgHom.comp (projectionTmul (.one ℂ)) = .id ℂ B :=
  NonUnitalStarAlgHom.ext fun b ↦ by simp

/-- Under `A ⊗min ℂ ≃ A`, the star homomorphism `a ↦ a ⊗ 1` is the identity. -/
theorem ridStarAlgEquiv_comp_tmulProjection_one :
    (ridStarAlgEquiv A).toNonUnitalStarAlgHom.comp (tmulProjection (.one ℂ)) = .id ℂ A :=
  NonUnitalStarAlgHom.ext fun a ↦ by simp

end MinTensorProduct

end TauCeti
