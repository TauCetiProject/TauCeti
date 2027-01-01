/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Induced
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Lift

/-!
# The adjointable maps `y ↦ x ⊗ y` into an interior tensor product

Let `E` be a right Hilbert `B`-module and `(F, φ)` a Hilbert `A`-module with a left action
`φ : B →⋆ₙₐ[ℂ] L_A(F)`. A vector `x : E` gives the adjointable map `y ↦ x ⊗ y` from `F` to
`E ⊗_B F`, whose adjoint is `x' ⊗ y ↦ φ ⟨x, x'⟩ y`.

## Main declarations

* `TauCeti.InteriorTensorProduct.tmulLeft φ x`: the adjointable map `y ↦ x ⊗ y`, with
  `adjoint_tmulLeft_tmul`, `adjoint_tmulLeft_comp_tmulLeft` and `rTensor_comp_tmulLeft`, and the
  balancing relation `tmulLeft_op_smul`.
* `TauCeti.InteriorTensorProduct.rTensor_injective`: `T ↦ T ⊗ 1` is injective when `φ` is.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open MulOpposite TensorProduct CStarModule

namespace TauCeti

variable {A B E E' F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [CompleteSpace F]
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F}

open InteriorTensor

namespace InteriorTensorProduct

variable (φ) in
/-- The bilinear map `(x', y) ↦ φ ⟨x, x'⟩ y`. -/
private noncomputable def contract (x : E) : E →ₗ[ℂ] F →ₗ[ℂ] F :=
  LinearMap.mk₂ ℂ (fun x' y ↦ φ (unop (inner Bᵐᵒᵖ x x')) y)
    (fun x₁ x₂ y ↦ by simp) (fun c x' y ↦ by simp)
    (fun x' y₁ y₂ ↦ map_add _ _ _) (fun c x' y ↦ map_smul _ _ _)

omit [StarOrderedRing A] [StarOrderedRing B] [CompleteSpace F] in
private theorem contract_apply (x x' : E) (y : F) :
    contract φ x x' y = φ (unop (inner Bᵐᵒᵖ x x')) y := by
  simp [contract]

omit [CompleteSpace F] in
private theorem inner_contract (x : E) (y : F) (t : E ⊗[ℂ] F) :
    inner A y (TensorProduct.lift (contract φ x) t) = inner A (tmul E φ x y) (ofTensor E φ t) := by
  rw [← ofTensor_tmul, inner_ofTensor_ofTensor]
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, CStarModule.inner_add_right, h₁, h₂]
  | tmul x' y' => rw [TensorProduct.lift.tmul, contract_apply, innerForm_tmul_tmul]

omit [CompleteSpace F] in
private theorem norm_lift_contract_le (x : E) (t : E ⊗[ℂ] F) :
    ‖TensorProduct.lift (contract φ x) t‖ ≤ ‖x‖ * ‖ofTensor E φ t‖ := by
  set w := TensorProduct.lift (contract φ x) t with hw
  obtain h | h := (norm_nonneg w).eq_or_lt'
  · rw [h]; positivity
  refine le_of_mul_le_mul_left ?_ h
  calc ‖w‖ * ‖w‖ = ‖inner A (tmul E φ x w) (ofTensor E φ t)‖ := by
        rw [← inner_contract, ← hw, ← CStarModule.norm_sq_eq A (x := w), sq]
    _ ≤ ‖x‖ * ‖w‖ * ‖ofTensor E φ t‖ :=
        (CStarModule.norm_inner_le (A := A) (InteriorTensorProduct E φ)).trans <|
          mul_le_mul_of_nonneg_right (norm_tmul_le _ _) (norm_nonneg _)
    _ = ‖w‖ * (‖x‖ * ‖ofTensor E φ t‖) := by ring

variable (φ) in
/-- The adjointable map `y ↦ x ⊗ y` from `F` to `E ⊗_B F` given by a vector `x : E`. Its adjoint is
`x' ⊗ y ↦ φ ⟨x, x'⟩ y` (`adjoint_tmulLeft_tmul`). -/
noncomputable def tmulLeft (x : E) : AdjointableMap A F (InteriorTensorProduct E φ) where
  toContinuousLinearMap := LinearMap.mkContinuous
    { toFun := tmul E φ x
      map_add' := tmul_add x
      map_smul' c y := tmul_smul c x y } ‖x‖ (norm_tmul_le x)
  adjoint' := lift (contract φ x) ‖x‖ (norm_lift_contract_le x)
  inner_map_eq' y z := by
    refine induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) fun t ↦ ?_
    rw [lift_ofTensor, inner_contract, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]

@[simp]
theorem tmulLeft_apply (x : E) (y : F) : tmulLeft φ x y = tmul E φ x y := (rfl)

@[simp]
theorem adjoint_tmulLeft_tmul (x x' : E) (y : F) :
    (tmulLeft φ x).adjoint (tmul E φ x' y) = φ (unop (inner Bᵐᵒᵖ x x')) y := by
  refine (AdjointableMap.adjoint_mk_apply ..).trans ?_
  rw [lift_tmul, contract_apply]

theorem norm_tmulLeft_le (x : E) : ‖tmulLeft φ x‖ ≤ ‖x‖ :=
  AdjointableMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ by
    simpa only [tmulLeft_apply] using norm_tmul_le x y

theorem tmulLeft_add (x x' : E) : tmulLeft φ (x + x') = tmulLeft φ x + tmulLeft φ x' :=
  AdjointableMap.ext fun y ↦ by simp [add_tmul]

theorem tmulLeft_smul (c : ℂ) (x : E) : tmulLeft φ (c • x) = c • tmulLeft φ x :=
  AdjointableMap.ext fun y ↦ by simp [smul_tmul']

/-- The balancing relation `(x b ⊗ ·) = (x ⊗ ·) φ(b)`. -/
theorem tmulLeft_op_smul (b : B) (x : E) :
    tmulLeft φ (op b • x) = (tmulLeft φ x).comp (φ b) :=
  AdjointableMap.ext fun y ↦ by simp [op_smul_tmul]

/-- The inner product in terms of the maps `y ↦ x ⊗ y`: `(x ⊗ ·)* (x' ⊗ ·) = φ ⟨x, x'⟩`. -/
@[simp]
theorem adjoint_tmulLeft_comp_tmulLeft (x x' : E) :
    (tmulLeft φ x).adjoint.comp (tmulLeft φ x') = φ (unop (inner Bᵐᵒᵖ x x')) :=
  AdjointableMap.ext fun y ↦ by simp

/-- `(T ⊗ 1) (x ⊗ ·) = T x ⊗ ·`. -/
@[simp]
theorem rTensor_comp_tmulLeft [CompleteSpace E] [CompleteSpace E'] (T : AdjointableMap Bᵐᵒᵖ E E')
    (x : E) : (rTensor φ T).comp (tmulLeft φ x) = tmulLeft φ (T x) :=
  AdjointableMap.ext fun y ↦ by simp

omit [CompleteSpace F] in
/-- `T ↦ T ⊗ 1` is injective when `φ` is. -/
theorem rTensor_injective [CompleteSpace E] [CompleteSpace E'] (hφ : Function.Injective φ) :
    Function.Injective (rTensor (E := E) (E' := E') φ) := fun S T h ↦ by
  refine AdjointableMap.ext fun x ↦ sub_eq_zero.mp ?_
  have hd (y : F) : tmul E' φ (S x - T x) y = 0 := by
    rw [sub_tmul, ← rTensor_tmul (φ := φ) S, ← rTensor_tmul (φ := φ) T, h, sub_self]
  generalize S x - T x = d at hd ⊢
  -- `⟨d ⊗ φ⟨d, d⟩ y, d ⊗ y⟩ = ⟨φ⟨d, d⟩ y, φ⟨d, d⟩ y⟩` vanishes, so `φ⟨d, d⟩ = 0`.
  have h0 : φ (unop (inner Bᵐᵒᵖ d d)) = 0 := AdjointableMap.ext fun y ↦ by
    have h' : inner A (φ (unop (inner Bᵐᵒᵖ d d)) y) (φ (unop (inner Bᵐᵒᵖ d d)) y) = 0 := by
      rw [← inner_tmul_tmul, hd]
      simp
    simpa using CStarModule.inner_self.mp h'
  rw [← map_zero φ] at h0
  exact CStarModule.inner_self.mp (unop_injective ((hφ h0).trans unop_zero.symm))

end InteriorTensorProduct

end TauCeti
