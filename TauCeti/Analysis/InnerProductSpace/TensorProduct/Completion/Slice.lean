/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Vector-functional slice maps (Fubini maps) on completed Hilbert tensor products

Vector-functional *slice maps* (Fubini maps) `TensorProduct.sliceRight` and
`TensorProduct.sliceLeft` contract one factor of an operator
`T : Completion (E₁ ⊗[𝕜] F₁) →L[𝕜] Completion (E₂ ⊗[𝕜] F₂)` against a pair of vectors, satisfy
sesquilinearity, bimodule, flip, and adjoint covariance, separate all bounded operators
(`TensorProduct.ext_of_sliceRight`, `TensorProduct.ext_of_sliceLeft`), and characterize operators
commuting with amplified rank-one operators
(`TensorProduct.eq_rTensorCompletion_sliceRight_of_commute_rankOne`,
`TensorProduct.eq_lTensorCompletion_sliceLeft_of_commute_rankOne`). Ultraweak continuity is proved
in `TauCeti.Analysis.InnerProductSpace.TensorProduct.Ultraweak`.

## References

* J. Dixmier, *Von Neumann Algebras*, North-Holland, 1981, Part I, Chapter 2, §4.
* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras*, Vol. II,
  Academic Press, 1986, §11.2.
* M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979, Chapter IV, §5.
-/

public section

noncomputable section

open UniformSpace TensorProduct
open scoped InnerProduct InnerProductSpace

namespace TensorProduct

variable {𝕜 E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace 𝕜 E₃] [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [NormedAddCommGroup F₃] [InnerProductSpace 𝕜 F₃]

/-- **Right slice map** `R_{ξ, η}` (for complete `E₂`): contracts the right tensor factor against
`ξ ∈ F₁` and `η ∈ F₂`, characterized by `⟪x₂, sliceRight ξ η T x₁⟫ = ⟪↑(x₂ ⊗ₜ η), T ↑(x₁ ⊗ₜ ξ)⟫`. -/
def sliceRight [CompleteSpace E₂] (ξ : F₁) (η : F₂) :
    (Completion (E₁ ⊗[𝕜] F₁) →L[𝕜] Completion (E₂ ⊗[𝕜] F₂)) →L[𝕜] (E₁ →L[𝕜] E₂) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ ((tmulCLM 𝕜 E₂ F₂).flip η).adjoint ∘L T ∘L (tmulCLM 𝕜 E₁ F₁).flip ξ
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
    (‖ξ‖ * ‖η‖) fun T ↦ (ContinuousLinearMap.norm_adjoint_comp_comp_le _ T _).trans <| by
      rw [mul_comm ‖ξ‖, mul_right_comm]
      gcongr; exacts [norm_flip_tmulCLM_apply_le η, norm_flip_tmulCLM_apply_le ξ]

/-- **Left slice map** `L_{e₁, e₂}` (for complete `F₂`): contracts the left tensor factor against
`e₁ ∈ E₁` and `e₂ ∈ E₂`, characterized by
`⟪y₂, sliceLeft e₁ e₂ T y₁⟫ = ⟪↑(e₂ ⊗ₜ y₂), T ↑(e₁ ⊗ₜ y₁)⟫`. -/
def sliceLeft [CompleteSpace F₂] (e₁ : E₁) (e₂ : E₂) :
    (Completion (E₁ ⊗[𝕜] F₁) →L[𝕜] Completion (E₂ ⊗[𝕜] F₂)) →L[𝕜] (F₁ →L[𝕜] F₂) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ (tmulCLM 𝕜 E₂ F₂ e₂).adjoint ∘L T ∘L tmulCLM 𝕜 E₁ F₁ e₁
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
    (‖e₁‖ * ‖e₂‖) fun T ↦ (ContinuousLinearMap.norm_adjoint_comp_comp_le _ T _).trans <| by
      rw [mul_comm ‖e₁‖, mul_right_comm]
      gcongr; exacts [norm_tmulCLM_apply_le e₂, norm_tmulCLM_apply_le e₁]

section SliceLemmas

variable (T : Completion (E₁ ⊗[𝕜] F₁) →L[𝕜] Completion (E₂ ⊗[𝕜] F₂))

theorem sliceRight_apply [CompleteSpace E₂] (ξ : F₁) (η : F₂) :
    sliceRight ξ η T = ((tmulCLM 𝕜 E₂ F₂).flip η).adjoint ∘L T ∘L (tmulCLM 𝕜 E₁ F₁).flip ξ := (rfl)

theorem sliceLeft_apply [CompleteSpace F₂] (e₁ : E₁) (e₂ : E₂) :
    sliceLeft e₁ e₂ T = (tmulCLM 𝕜 E₂ F₂ e₂).adjoint ∘L T ∘L tmulCLM 𝕜 E₁ F₁ e₁ := (rfl)

@[simp]
theorem inner_sliceRight_apply [CompleteSpace E₂] (ξ : F₁) (η : F₂) (x₁ : E₁) (x₂ : E₂) :
    ⟪x₂, sliceRight ξ η T x₁⟫_𝕜 =
      ⟪((x₂ ⊗ₜ[𝕜] η : E₂ ⊗[𝕜] F₂) : Completion (E₂ ⊗[𝕜] F₂)), T (x₁ ⊗ₜ[𝕜] ξ : E₁ ⊗[𝕜] F₁)⟫_𝕜 := by
  simp [sliceRight_apply, ContinuousLinearMap.adjoint_inner_right]

@[simp]
theorem inner_sliceLeft_apply [CompleteSpace F₂] (e₁ : E₁) (e₂ : E₂) (y₁ : F₁) (y₂ : F₂) :
    ⟪y₂, sliceLeft e₁ e₂ T y₁⟫_𝕜 =
      ⟪((e₂ ⊗ₜ[𝕜] y₂ : E₂ ⊗[𝕜] F₂) : Completion (E₂ ⊗[𝕜] F₂)), T (e₁ ⊗ₜ[𝕜] y₁ : E₁ ⊗[𝕜] F₁)⟫_𝕜 := by
  simp [sliceLeft_apply, ContinuousLinearMap.adjoint_inner_right]

theorem norm_sliceRight_le [CompleteSpace E₂] (ξ : F₁) (η : F₂) :
    ‖(sliceRight ξ η : _ →L[𝕜] E₁ →L[𝕜] E₂)‖ ≤ ‖ξ‖ * ‖η‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem norm_sliceLeft_le [CompleteSpace F₂] (e₁ : E₁) (e₂ : E₂) :
    ‖(sliceLeft e₁ e₂ : _ →L[𝕜] F₁ →L[𝕜] F₂)‖ ≤ ‖e₁‖ * ‖e₂‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem norm_sliceRight_apply_le [CompleteSpace E₂] (ξ : F₁) (η : F₂) :
    ‖sliceRight ξ η T‖ ≤ ‖T‖ * ‖ξ‖ * ‖η‖ := by
  rw [sliceRight_apply, mul_right_comm, mul_comm ‖T‖]
  exact (ContinuousLinearMap.norm_adjoint_comp_comp_le _ T _).trans <| by
    gcongr; exacts [norm_flip_tmulCLM_apply_le η, norm_flip_tmulCLM_apply_le ξ]

theorem norm_sliceLeft_apply_le [CompleteSpace F₂] (e₁ : E₁) (e₂ : E₂) :
    ‖sliceLeft e₁ e₂ T‖ ≤ ‖T‖ * ‖e₁‖ * ‖e₂‖ := by
  rw [sliceLeft_apply, mul_right_comm, mul_comm ‖T‖]
  exact (ContinuousLinearMap.norm_adjoint_comp_comp_le _ T _).trans <| by
    gcongr; exacts [norm_tmulCLM_apply_le e₂, norm_tmulCLM_apply_le e₁]

@[simp]
theorem adjoint_sliceRight [CompleteSpace E₁] [CompleteSpace E₂] (ξ : F₁) (η : F₂) :
    (sliceRight ξ η T).adjoint = sliceRight η ξ T.adjoint := by
  simp [sliceRight_apply, ContinuousLinearMap.comp_assoc]

@[simp]
theorem adjoint_sliceLeft [CompleteSpace F₁] [CompleteSpace F₂] (e₁ : E₁) (e₂ : E₂) :
    (sliceLeft e₁ e₂ T).adjoint = sliceLeft e₂ e₁ T.adjoint := by
  simp [sliceLeft_apply, ContinuousLinearMap.comp_assoc]

end SliceLemmas

@[simp] theorem sliceRight_zero_left [CompleteSpace E₂] (η : F₂) :
    (sliceRight (0 : F₁) η : _ →L[𝕜] E₁ →L[𝕜] E₂) = 0 := by ext; simp [sliceRight_apply]
@[simp] theorem sliceRight_zero_right [CompleteSpace E₂] (ξ : F₁) :
    (sliceRight ξ (0 : F₂) : _ →L[𝕜] E₁ →L[𝕜] E₂) = 0 := by ext; simp [sliceRight_apply]
theorem sliceRight_add_left [CompleteSpace E₂] (ξ₁ ξ₂ : F₁) (η : F₂) :
    (sliceRight (ξ₁ + ξ₂) η : _ →L[𝕜] E₁ →L[𝕜] E₂) = sliceRight ξ₁ η + sliceRight ξ₂ η := by
  ext; simp [sliceRight_apply]
theorem sliceRight_add_right [CompleteSpace E₂] (ξ : F₁) (η₁ η₂ : F₂) :
    (sliceRight ξ (η₁ + η₂) : _ →L[𝕜] E₁ →L[𝕜] E₂) = sliceRight ξ η₁ + sliceRight ξ η₂ := by
  ext; simp [sliceRight_apply]
theorem sliceRight_smul_left [CompleteSpace E₂] (c : 𝕜) (ξ : F₁) (η : F₂) :
    (sliceRight (c • ξ) η : _ →L[𝕜] E₁ →L[𝕜] E₂) = c • sliceRight ξ η := by
  ext; simp [sliceRight_apply]
theorem sliceRight_smul_right [CompleteSpace E₂] (c : 𝕜) (ξ : F₁) (η : F₂) :
    (sliceRight ξ (c • η) : _ →L[𝕜] E₁ →L[𝕜] E₂) = star c • sliceRight ξ η := by
  ext; simp [sliceRight_apply, map_smulₛₗ]
theorem sliceRight_neg_left [CompleteSpace E₂] (ξ : F₁) (η : F₂) :
    (sliceRight (-ξ) η : _ →L[𝕜] E₁ →L[𝕜] E₂) = -sliceRight ξ η := by ext; simp [sliceRight_apply]
theorem sliceRight_neg_right [CompleteSpace E₂] (ξ : F₁) (η : F₂) :
    (sliceRight ξ (-η) : _ →L[𝕜] E₁ →L[𝕜] E₂) = -sliceRight ξ η := by ext; simp [sliceRight_apply]
theorem sliceRight_sub_left [CompleteSpace E₂] (ξ₁ ξ₂ : F₁) (η : F₂) :
    (sliceRight (ξ₁ - ξ₂) η : _ →L[𝕜] E₁ →L[𝕜] E₂) = sliceRight ξ₁ η - sliceRight ξ₂ η := by
  ext; simp [sliceRight_apply, sub_eq_add_neg]
theorem sliceRight_sub_right [CompleteSpace E₂] (ξ : F₁) (η₁ η₂ : F₂) :
    (sliceRight ξ (η₁ - η₂) : _ →L[𝕜] E₁ →L[𝕜] E₂) = sliceRight ξ η₁ - sliceRight ξ η₂ := by
  ext; simp [sliceRight_apply, sub_eq_add_neg]

@[simp] theorem sliceLeft_zero_left [CompleteSpace F₂] (e₂ : E₂) :
    (sliceLeft (0 : E₁) e₂ : _ →L[𝕜] F₁ →L[𝕜] F₂) = 0 := by ext; simp [sliceLeft_apply]
@[simp] theorem sliceLeft_zero_right [CompleteSpace F₂] (e₁ : E₁) :
    (sliceLeft e₁ (0 : E₂) : _ →L[𝕜] F₁ →L[𝕜] F₂) = 0 := by ext; simp [sliceLeft_apply]
theorem sliceLeft_add_left [CompleteSpace F₂] (e₁ e₁' : E₁) (e₂ : E₂) :
    (sliceLeft (e₁ + e₁') e₂ : _ →L[𝕜] F₁ →L[𝕜] F₂) = sliceLeft e₁ e₂ + sliceLeft e₁' e₂ := by
  ext; simp [sliceLeft_apply]
theorem sliceLeft_add_right [CompleteSpace F₂] (e₁ : E₁) (e₂ e₂' : E₂) :
    (sliceLeft e₁ (e₂ + e₂') : _ →L[𝕜] F₁ →L[𝕜] F₂) = sliceLeft e₁ e₂ + sliceLeft e₁ e₂' := by
  ext; simp [sliceLeft_apply]
theorem sliceLeft_smul_left [CompleteSpace F₂] (c : 𝕜) (e₁ : E₁) (e₂ : E₂) :
    (sliceLeft (c • e₁) e₂ : _ →L[𝕜] F₁ →L[𝕜] F₂) = c • sliceLeft e₁ e₂ := by
  ext; simp [sliceLeft_apply]
theorem sliceLeft_smul_right [CompleteSpace F₂] (c : 𝕜) (e₁ : E₁) (e₂ : E₂) :
    (sliceLeft e₁ (c • e₂) : _ →L[𝕜] F₁ →L[𝕜] F₂) = star c • sliceLeft e₁ e₂ := by
  ext; simp [sliceLeft_apply, map_smulₛₗ]
theorem sliceLeft_neg_left [CompleteSpace F₂] (e₁ : E₁) (e₂ : E₂) :
    (sliceLeft (-e₁) e₂ : _ →L[𝕜] F₁ →L[𝕜] F₂) = -sliceLeft e₁ e₂ := by ext; simp [sliceLeft_apply]
theorem sliceLeft_neg_right [CompleteSpace F₂] (e₁ : E₁) (e₂ : E₂) :
    (sliceLeft e₁ (-e₂) : _ →L[𝕜] F₁ →L[𝕜] F₂) = -sliceLeft e₁ e₂ := by ext; simp [sliceLeft_apply]
theorem sliceLeft_sub_left [CompleteSpace F₂] (e₁ e₁' : E₁) (e₂ : E₂) :
    (sliceLeft (e₁ - e₁') e₂ : _ →L[𝕜] F₁ →L[𝕜] F₂) = sliceLeft e₁ e₂ - sliceLeft e₁' e₂ := by
  ext; simp [sliceLeft_apply, sub_eq_add_neg]
theorem sliceLeft_sub_right [CompleteSpace F₂] (e₁ : E₁) (e₂ e₂' : E₂) :
    (sliceLeft e₁ (e₂ - e₂') : _ →L[𝕜] F₁ →L[𝕜] F₂) = sliceLeft e₁ e₂ - sliceLeft e₁ e₂' := by
  ext; simp [sliceLeft_apply, sub_eq_add_neg]

@[simp] theorem sliceRight_mapLCompletion [CompleteSpace E₂] (ξ : F₁) (η : F₂)
    (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    sliceRight ξ η (mapLCompletion f g) = ⟪η, g ξ⟫_𝕜 • f := by ext; simp [sliceRight_apply]
@[simp] theorem sliceLeft_mapLCompletion [CompleteSpace F₂] (e₁ : E₁) (e₂ : E₂)
    (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    sliceLeft e₁ e₂ (mapLCompletion f g) = ⟪e₂, f e₁⟫_𝕜 • g := by ext; simp [sliceLeft_apply]
@[simp] theorem sliceRight_rTensorCompletion [CompleteSpace E₂] (ξ η : F₁) (f : E₁ →L[𝕜] E₂) :
    sliceRight ξ η (f.rTensorCompletion F₁) = ⟪η, ξ⟫_𝕜 • f := by
  simp [ContinuousLinearMap.rTensorCompletion_eq_mapLCompletion]
@[simp] theorem sliceRight_lTensorCompletion [CompleteSpace E₁] (ξ : F₁) (η : F₂)
    (g : F₁ →L[𝕜] F₂) : sliceRight ξ η (g.lTensorCompletion E₁) = ⟪η, g ξ⟫_𝕜 • .id 𝕜 E₁ := by
  simp [ContinuousLinearMap.lTensorCompletion_eq_mapLCompletion]
@[simp] theorem sliceLeft_lTensorCompletion [CompleteSpace F₂] (e₁ e₂ : E₁) (g : F₁ →L[𝕜] F₂) :
    sliceLeft e₁ e₂ (g.lTensorCompletion E₁) = ⟪e₂, e₁⟫_𝕜 • g := by
  simp [ContinuousLinearMap.lTensorCompletion_eq_mapLCompletion]
@[simp] theorem sliceLeft_rTensorCompletion [CompleteSpace F₁] (e₁ : E₁) (e₂ : E₂)
    (f : E₁ →L[𝕜] E₂) : sliceLeft e₁ e₂ (f.rTensorCompletion F₁) = ⟪e₂, f e₁⟫_𝕜 • .id 𝕜 F₁ := by
  simp [ContinuousLinearMap.rTensorCompletion_eq_mapLCompletion]
theorem sliceRight_rTensorCompletion_of_norm_eq_one [CompleteSpace E₂] {ξ : F₁} (hξ : ‖ξ‖ = 1)
    (f : E₁ →L[𝕜] E₂) : sliceRight ξ ξ (f.rTensorCompletion F₁) = f := by simp [hξ]
theorem sliceLeft_lTensorCompletion_of_norm_eq_one [CompleteSpace F₂] {e : E₁} (he : ‖e‖ = 1)
    (g : F₁ →L[𝕜] F₂) : sliceLeft e e (g.lTensorCompletion E₁) = g := by simp [he]

/-- Flip transport swaps right and left slice maps across heterogeneous completed tensor factors. -/
theorem sliceRight_commIsometry_completion_comp_comp [CompleteSpace F₂] (e₁ : E₁) (e₂ : E₂)
    (T : Completion (E₁ ⊗[𝕜] F₁) →L[𝕜] Completion (E₂ ⊗[𝕜] F₂)) :
    sliceRight e₁ e₂ (((commIsometry 𝕜 E₂ F₂).completion : _ →L[𝕜] _) ∘L T ∘L
      ((commIsometry 𝕜 F₁ E₁).completion : _ →L[𝕜] _)) = sliceLeft e₁ e₂ T := by
  ext y₁
  refine ext_inner_left 𝕜 fun y₂ ↦ ?_
  simp only [inner_sliceRight_apply, inner_sliceLeft_apply, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.completion_apply_coe, commIsometry_apply,
    comm_tmul]
  have hcomm : ((y₂ ⊗ₜ[𝕜] e₂ : F₂ ⊗[𝕜] E₂) : Completion (F₂ ⊗[𝕜] E₂)) =
      (commIsometry 𝕜 E₂ F₂).completion (e₂ ⊗ₜ[𝕜] y₂ : E₂ ⊗[𝕜] F₂) := by simp
  rw [hcomm, LinearIsometryEquiv.inner_map_map]

theorem sliceLeft_commIsometry_completion_comp_comp [CompleteSpace E₂] (ξ : F₁) (η : F₂)
    (T : Completion (E₁ ⊗[𝕜] F₁) →L[𝕜] Completion (E₂ ⊗[𝕜] F₂)) :
    sliceLeft ξ η (((commIsometry 𝕜 E₂ F₂).completion : _ →L[𝕜] _) ∘L T ∘L
      ((commIsometry 𝕜 F₁ E₁).completion : _ →L[𝕜] _)) = sliceRight ξ η T := by
  ext x₁
  refine ext_inner_left 𝕜 fun x₂ ↦ ?_
  simp only [inner_sliceLeft_apply, inner_sliceRight_apply, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.completion_apply_coe, commIsometry_apply,
    comm_tmul]
  have hcomm : ((η ⊗ₜ[𝕜] x₂ : F₂ ⊗[𝕜] E₂) : Completion (F₂ ⊗[𝕜] E₂)) =
      (commIsometry 𝕜 E₂ F₂).completion (x₂ ⊗ₜ[𝕜] η : E₂ ⊗[𝕜] F₂) := by simp
  rw [hcomm, LinearIsometryEquiv.inner_map_map]

/-- Right slice maps are right module homomorphisms over operators on the left factor. -/
theorem sliceRight_comp_rTensorCompletion [CompleteSpace E₃] (ξ : F₁) (η : F₂)
    (T : Completion (E₂ ⊗[𝕜] F₁) →L[𝕜] Completion (E₃ ⊗[𝕜] F₂)) (f : E₁ →L[𝕜] E₂) :
    sliceRight ξ η (T ∘L f.rTensorCompletion F₁) = sliceRight ξ η T ∘L f := by
  ext; exact ext_inner_left 𝕜 fun _ ↦ by simp

/-- Right slice maps are left module homomorphisms over operators on the left factor. -/
theorem sliceRight_rTensorCompletion_comp [CompleteSpace E₂] [CompleteSpace E₃] (ξ : F₁) (η : F₂)
    (f : E₂ →L[𝕜] E₃) (T : Completion (E₁ ⊗[𝕜] F₁) →L[𝕜] Completion (E₂ ⊗[𝕜] F₂)) :
    sliceRight ξ η (f.rTensorCompletion F₂ ∘L T) = f ∘L sliceRight ξ η T := by
  ext; exact ext_inner_left 𝕜 fun _ ↦ by simp [← ContinuousLinearMap.adjoint_inner_left]

/-- Left slice maps are right module homomorphisms over operators on the right factor. -/
theorem sliceLeft_comp_lTensorCompletion [CompleteSpace F₃] (e₁ : E₁) (e₂ : E₂)
    (T : Completion (E₁ ⊗[𝕜] F₂) →L[𝕜] Completion (E₂ ⊗[𝕜] F₃)) (g : F₁ →L[𝕜] F₂) :
    sliceLeft e₁ e₂ (T ∘L g.lTensorCompletion E₁) = sliceLeft e₁ e₂ T ∘L g := by
  ext; exact ext_inner_left 𝕜 fun _ ↦ by simp

/-- Left slice maps are left module homomorphisms over operators on the right factor. -/
theorem sliceLeft_lTensorCompletion_comp [CompleteSpace F₂] [CompleteSpace F₃] (e₁ : E₁) (e₂ : E₂)
    (g : F₂ →L[𝕜] F₃) (T : Completion (E₁ ⊗[𝕜] F₁) →L[𝕜] Completion (E₂ ⊗[𝕜] F₂)) :
    sliceLeft e₁ e₂ (g.lTensorCompletion E₂ ∘L T) = g ∘L sliceLeft e₁ e₂ T := by
  ext; exact ext_inner_left 𝕜 fun _ ↦ by simp [← ContinuousLinearMap.adjoint_inner_left]

section EndSlice

variable (T : Completion (E₁ ⊗[𝕜] F₁) →L[𝕜] Completion (E₁ ⊗[𝕜] F₁))

@[simp]
theorem sliceRight_conjStarAlgEquiv_commIsometry_completion [CompleteSpace F₁]
    (e₁ e₂ : E₁) : sliceRight e₁ e₂ ((commIsometry 𝕜 E₁ F₁).completion.conjStarAlgEquiv T) =
      sliceLeft e₁ e₂ T := by
  rw [← sliceRight_commIsometry_completion_comp_comp]
  congr 1
  ext; simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

@[simp]
theorem sliceLeft_conjStarAlgEquiv_commIsometry_completion [CompleteSpace E₁] (ξ η : F₁) :
    sliceLeft ξ η ((commIsometry 𝕜 E₁ F₁).completion.conjStarAlgEquiv T) = sliceRight ξ η T := by
  rw [← sliceLeft_commIsometry_completion_comp_comp]
  congr 1
  ext; simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

theorem sliceRight_mul_rTensorCompletion [CompleteSpace E₁] (ξ η : F₁) (f : E₁ →L[𝕜] E₁) :
    sliceRight ξ η (T * f.rTensorCompletion F₁) = sliceRight ξ η T * f :=
  sliceRight_comp_rTensorCompletion ξ η T f

theorem sliceRight_rTensorCompletion_mul [CompleteSpace E₁] (ξ η : F₁) (f : E₁ →L[𝕜] E₁) :
    sliceRight ξ η (f.rTensorCompletion F₁ * T) = f * sliceRight ξ η T :=
  sliceRight_rTensorCompletion_comp ξ η f T

theorem sliceLeft_mul_lTensorCompletion [CompleteSpace F₁] (e₁ e₂ : E₁) (g : F₁ →L[𝕜] F₁) :
    sliceLeft e₁ e₂ (T * g.lTensorCompletion E₁) = sliceLeft e₁ e₂ T * g :=
  sliceLeft_comp_lTensorCompletion e₁ e₂ T g

theorem sliceLeft_lTensorCompletion_mul [CompleteSpace F₁] (e₁ e₂ : E₁) (g : F₁ →L[𝕜] F₁) :
    sliceLeft e₁ e₂ (g.lTensorCompletion E₁ * T) = g * sliceLeft e₁ e₂ T :=
  sliceLeft_lTensorCompletion_comp e₁ e₂ g T

@[simp]
theorem star_sliceRight [CompleteSpace E₁] (ξ η : F₁) :
    star (sliceRight ξ η T) = sliceRight η ξ (star T) := adjoint_sliceRight T ξ η

@[simp]
theorem star_sliceLeft [CompleteSpace F₁] (e₁ e₂ : E₁) :
    star (sliceLeft e₁ e₂ T) = sliceLeft e₂ e₁ (star T) := adjoint_sliceLeft T e₁ e₂

end EndSlice

/-- When `E₂` is complete, right slice maps separate all bounded operators between completed tensor
products. -/
theorem ext_of_sliceRight [CompleteSpace E₂]
    {S T : Completion (E₁ ⊗[𝕜] F₁) →L[𝕜] Completion (E₂ ⊗[𝕜] F₂)}
    (h : ∀ (ξ : F₁) (η : F₂), sliceRight ξ η S = sliceRight ξ η T) : S = T :=
  completion_ext fun x₁ ξ ↦ ext_iff_completion_inner_tmul_left.2 fun x₂ η ↦ by
    rw [← inner_sliceRight_apply, ← inner_sliceRight_apply, h]

/-- When `F₂` is complete, left slice maps separate all bounded operators between completed tensor
products. -/
theorem ext_of_sliceLeft [CompleteSpace F₂]
    {S T : Completion (E₁ ⊗[𝕜] F₁) →L[𝕜] Completion (E₂ ⊗[𝕜] F₂)}
    (h : ∀ (e₁ : E₁) (e₂ : E₂), sliceLeft e₁ e₂ S = sliceLeft e₁ e₂ T) : S = T :=
  completion_ext fun e₁ y₁ ↦ ext_iff_completion_inner_tmul_left.2 fun e₂ y₂ ↦ by
    rw [← inner_sliceLeft_apply, ← inner_sliceLeft_apply, h]

/-- An operator commuting with all `1 ⊗ |y⟩⟨ξ₀|` (`‖ξ₀‖ = 1`) equals `(sliceRight ξ₀ ξ₀ T) ⊗ 1`. -/
theorem eq_rTensorCompletion_sliceRight_of_commute_rankOne [CompleteSpace E₁]
    {T : Completion (E₁ ⊗[𝕜] F₁) →L[𝕜] Completion (E₁ ⊗[𝕜] F₁)} {ξ₀ : F₁} (hξ₀ : ‖ξ₀‖ = 1)
    (hcomm : ∀ y : F₁, (InnerProductSpace.rankOne 𝕜 y ξ₀).lTensorCompletion E₁ * T =
      T * (InnerProductSpace.rankOne 𝕜 y ξ₀).lTensorCompletion E₁) :
    T = (sliceRight ξ₀ ξ₀ T).rTensorCompletion F₁ := by
  refine ContinuousLinearMap.eq_rTensorCompletion_iff.2 fun x y ↦ ?_
  have hy : ((x ⊗ₜ[𝕜] y : E₁ ⊗[𝕜] F₁) : Completion (E₁ ⊗[𝕜] F₁)) =
      (InnerProductSpace.rankOne 𝕜 y ξ₀).lTensorCompletion E₁ (x ⊗ₜ[𝕜] ξ₀ : E₁ ⊗[𝕜] F₁) := by
    simp [hξ₀]
  rw [hy, ← mul_apply_eq_comp, ← hcomm y, mul_apply_eq_comp, ← flip_tmulCLM_comp_adjoint]
  simp [sliceRight_apply]

/-- An operator commuting with all `|x⟩⟨e₀| ⊗ 1` (`‖e₀‖ = 1`) equals `1 ⊗ (sliceLeft e₀ e₀ T)`. -/
theorem eq_lTensorCompletion_sliceLeft_of_commute_rankOne [CompleteSpace F₁]
    {T : Completion (E₁ ⊗[𝕜] F₁) →L[𝕜] Completion (E₁ ⊗[𝕜] F₁)} {e₀ : E₁} (he₀ : ‖e₀‖ = 1)
    (hcomm : ∀ x : E₁, (InnerProductSpace.rankOne 𝕜 x e₀).rTensorCompletion F₁ * T =
      T * (InnerProductSpace.rankOne 𝕜 x e₀).rTensorCompletion F₁) :
    T = (sliceLeft e₀ e₀ T).lTensorCompletion E₁ := by
  refine ContinuousLinearMap.eq_lTensorCompletion_iff.2 fun x y ↦ ?_
  have hx : ((x ⊗ₜ[𝕜] y : E₁ ⊗[𝕜] F₁) : Completion (E₁ ⊗[𝕜] F₁)) =
      (InnerProductSpace.rankOne 𝕜 x e₀).rTensorCompletion F₁ (e₀ ⊗ₜ[𝕜] y : E₁ ⊗[𝕜] F₁) := by
    simp [he₀]
  rw [hx, ← mul_apply_eq_comp, ← hcomm x, mul_apply_eq_comp, ← tmulCLM_comp_adjoint]
  simp [sliceLeft_apply]

end TensorProduct
