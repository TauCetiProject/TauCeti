/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Graded
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Induced
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.TmulLeft

import TauCeti.Analysis.CStarAlgebra.Module.Action

/-!
# The grading of an interior tensor product of graded Hilbert C⋆-modules

Let `γ_B`, `γ_A` be `ℤ/2`-gradings of C⋆-algebras `B` and `A`, let `E` be a right Hilbert
`B`-module graded by `S_E` (a `TauCeti.CStarModuleGrading` over `(Bᵐᵒᵖ, γ_B.op)`), let `F` be a
Hilbert `A`-module graded by `S_F`, and let the left action `φ : B →⋆ₙₐ[ℂ] L_A(F)` be graded:
`S_F (φ b y) = φ (γ_B b) (S_F y)`. Then `S_E ⊗ S_F` grades the interior tensor product `E ⊗_B F`
over `(A, γ_A)`: it is an involution with `(S_E ⊗ S_F) (a • z) = γ_A a • (S_E ⊗ S_F) z` and
`⟪(S_E ⊗ S_F) z, (S_E ⊗ S_F) w⟫_A = γ_A ⟪z, w⟫_A`. This is the grading of the graded interior
tensor product used for the change of coefficients of Kasparov cycles.
Elementary tensors of homogeneous vectors are homogeneous, of the sum of the degrees.

## Main declarations

* `TauCeti.InteriorTensor.gradingMap S_E S_F`: the map `S_E ⊗ S_F` on the algebraic tensor
  product, with `innerForm_gradingMap_gradingMap` and `gradingMap_coeffAction`.
* `TauCeti.InteriorTensorProduct.grading S_E S_F hφ : CStarModuleGrading γ_A (E ⊗_B F)`, with
  `grading_tmul : (S_E ⊗ S_F) (x ⊗ y) = S_E x ⊗ S_F y` and `adjoint_tmulLeft_grading`, its form
  `(x ⊗ ·)* (S_E ⊗ S_F) = S_F (S_E x ⊗ ·)*` for the maps `y ↦ x ⊗ y`.
* `TauCeti.InteriorTensorProduct.tmul_mem_even_of_mem_even`, `tmul_mem_even_of_mem_odd`,
  `tmul_mem_odd_of_mem_even_of_mem_odd`, `tmul_mem_odd_of_mem_odd_of_mem_even`: the parity of
  elementary tensors of homogeneous vectors.
* `TauCeti.InteriorTensorProduct.grading_ext`: a grading of `E ⊗_B F` is determined by its values
  on elementary tensors.
* `TauCeti.InteriorTensorProduct.operatorGrading_grading_rTensor`: the grading of `T ⊗ 1`.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Definition 14.1.1 (graded C⋆-algebras).
-/

public section

open MulOpposite TensorProduct

namespace TauCeti

variable {A B F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [NonUnitalCStarAlgebra B] [PartialOrder B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F} {γA : StarGrading A} {γB : StarGrading B}

namespace InteriorTensor

/-- The map `S_E ⊗ S_F` on the algebraic tensor product `E ⊗[ℂ] F`. -/
noncomputable def gradingMap (SE : CStarModuleGrading γB.op E) (SF : CStarModuleGrading γA F) :
    E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F :=
  TensorProduct.map SE.toLinearMap SF.toLinearMap

variable (SE : CStarModuleGrading γB.op E) (SF : CStarModuleGrading γA F)

@[simp] theorem gradingMap_tmul (x : E) (y : F) :
    gradingMap SE SF (x ⊗ₜ y) = SE x ⊗ₜ SF y :=
  (rfl)

@[simp] theorem gradingMap_gradingMap (t : E ⊗[ℂ] F) :
    gradingMap SE SF (gradingMap SE SF t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add t t' ht ht' => rw [map_add, map_add, ht, ht']

variable [StarOrderedRing A] in
/-- `S_E ⊗ S_F` is `γ_A`-semilinear for the coefficient action. -/
theorem gradingMap_coeffAction (a : A) (t : E ⊗[ℂ] F) :
    gradingMap SE SF (coeffAction E a t) = coeffAction E (γA a) (gradingMap SE SF t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, map_add]

/-- For a graded left action, `S_E ⊗ S_F` intertwines the form of the interior tensor product
through `γ_A`. -/
theorem innerForm_gradingMap_gradingMap (hφ : ∀ b y, SF (φ b y) = φ (γB b) (SF y))
    (t t' : E ⊗[ℂ] F) :
    innerForm φ (gradingMap SE SF t) (gradingMap SE SF t') = γA (innerForm φ t t') := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    induction t' using TensorProduct.inductionOn with
    | tmul x' y' =>
      rw [gradingMap_tmul, gradingMap_tmul, innerForm_tmul_tmul, innerForm_tmul_tmul,
        SE.inner_map_map, StarGrading.op_apply, unop_op, ← hφ, SF.inner_map_map]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

end InteriorTensor

open InteriorTensor

namespace InteriorTensorProduct

variable [StarOrderedRing A] [StarOrderedRing B]
variable (SE : CStarModuleGrading γB.op E) (SF : CStarModuleGrading γA F)

private theorem norm_ofTensor_gradingMap (hφ : ∀ b y, SF (φ b y) = φ (γB b) (SF y))
    (t : E ⊗[ℂ] F) : ‖ofTensor E φ (gradingMap SE SF t)‖ = ‖ofTensor E φ t‖ := by
  rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := A),
    CStarModule.norm_eq_sqrt_norm_inner_self (A := A) (x := ofTensor E φ t),
    inner_ofTensor_ofTensor, inner_ofTensor_ofTensor, innerForm_gradingMap_gradingMap SE SF hφ,
    StarAlgEquiv.norm_map]

/-- `S_E ⊗ S_F` from the algebraic interior tensor product `Pre E φ` to `E ⊗_B F`, an isometry
for the seminorm of `Pre E φ`. -/
private noncomputable def preGrading (hφ : ∀ b y, SF (φ b y) = φ (γB b) (SF y)) :
    Pre E φ →L[ℂ] InteriorTensorProduct E φ :=
  (ofTensor E φ ∘ₗ gradingMap SE SF ∘ₗ (Pre.linearEquivTensor E φ).toLinearMap).mkContinuous 1
    fun p ↦ by
      rw [one_mul, ← norm_ofTensor]
      simpa using (norm_ofTensor_gradingMap SE SF hφ p.toTensor).le

@[simp] private theorem preGrading_ofTensor (hφ : ∀ b y, SF (φ b y) = φ (γB b) (SF y))
    (t : E ⊗[ℂ] F) :
    preGrading SE SF hφ (Pre.ofTensor t) = ofTensor E φ (gradingMap SE SF t) := by
  simp [preGrading]

/-- The grading `S_E ⊗ S_F` of the interior tensor product of graded modules, for a graded left
action `φ`. -/
noncomputable def grading (hφ : ∀ b y, SF (φ b y) = φ (γB b) (SF y)) :
    CStarModuleGrading γA (InteriorTensorProduct E φ) where
  toLinearMap := (liftCLM (preGrading SE SF hφ)).toLinearMap
  apply_apply' z := by
    induction z using induction_on with
    | hp => exact isClosed_eq (by fun_prop) continuous_id
    | h t => simp
  map_smul_coeff' a z := by
    have := CStarModule.continuousConstSMul A (InteriorTensorProduct E φ)
    induction z using induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h t =>
      rw [ContinuousLinearMap.coe_coe, smul_ofTensor, liftCLM_ofTensor, liftCLM_ofTensor,
        preGrading_ofTensor, preGrading_ofTensor, gradingMap_coeffAction, smul_ofTensor]
  inner_map_map' z w := by
    have hγ : Continuous γA := (StarAlgEquiv.isometry γA).continuous
    induction z using induction_on with
    | hp => exact isClosed_eq (by fun_prop) (hγ.comp (by fun_prop))
    | h t =>
      induction w using induction_on with
      | hp => exact isClosed_eq (by fun_prop) (hγ.comp (by fun_prop))
      | h t' => simp [innerForm_gradingMap_gradingMap SE SF hφ]

variable {SE SF}
variable (hφ : ∀ b y, SF (φ b y) = φ (γB b) (SF y))

@[simp] theorem grading_ofTensor (t : E ⊗[ℂ] F) :
    grading SE SF hφ (ofTensor E φ t) = ofTensor E φ (gradingMap SE SF t) := by
  simp [grading]

/-- On elementary tensors the grading is `x ⊗ y ↦ S_E x ⊗ S_F y`. -/
@[simp] theorem grading_tmul (x : E) (y : F) :
    grading SE SF hφ (tmul E φ x y) = tmul E φ (SE x) (SF y) := by
  rw [← ofTensor_tmul, grading_ofTensor, gradingMap_tmul, ofTensor_tmul]

variable [CompleteSpace F] in
/-- The adjoints of the maps `T_x = (x ⊗ ·)` transform under the gradings by
`T_x* (S_E ⊗ S_F) = S_F T_{S_E x}*`. -/
theorem adjoint_tmulLeft_grading (x : E) (z : InteriorTensorProduct E φ) :
    (tmulLeft φ x).adjoint (grading SE SF hφ z) = SF ((tmulLeft φ (SE x)).adjoint z) := by
  refine CStarModule.ext_inner_left (A := A) fun w ↦ ?_
  have h : grading SE SF hφ (tmulLeft φ (SE x) (SF w)) = tmulLeft φ x w := by
    rw [tmulLeft_apply, tmulLeft_apply, grading_tmul, SE.apply_apply, SF.apply_apply]
  have h' := SF.inner_map_map (SF w) ((tmulLeft φ (SE x)).adjoint z)
  rw [SF.apply_apply] at h'
  rw [AdjointableMap.adjoint_inner_right, h', AdjointableMap.adjoint_inner_right, ← h,
    (grading SE SF hφ).inner_map_map]

/-- The tensor product of two even vectors is even. -/
theorem tmul_mem_even_of_mem_even {x : E} {y : F} (hx : x ∈ SE.even) (hy : y ∈ SF.even) :
    tmul E φ x y ∈ (grading SE SF hφ).even := by
  rw [CStarModuleGrading.mem_even] at hx hy ⊢
  rw [grading_tmul, hx, hy]

/-- The tensor product of two odd vectors is even. -/
theorem tmul_mem_even_of_mem_odd {x : E} {y : F} (hx : x ∈ SE.odd) (hy : y ∈ SF.odd) :
    tmul E φ x y ∈ (grading SE SF hφ).even := by
  rw [CStarModuleGrading.mem_odd] at hx hy
  rw [CStarModuleGrading.mem_even, grading_tmul, hx, hy, neg_tmul, tmul_neg, neg_neg]

/-- The tensor product of an even and an odd vector is odd. -/
theorem tmul_mem_odd_of_mem_even_of_mem_odd {x : E} {y : F} (hx : x ∈ SE.even)
    (hy : y ∈ SF.odd) : tmul E φ x y ∈ (grading SE SF hφ).odd := by
  rw [CStarModuleGrading.mem_even] at hx
  rw [CStarModuleGrading.mem_odd] at hy ⊢
  rw [grading_tmul, hx, hy, tmul_neg]

/-- The tensor product of an odd and an even vector is odd. -/
theorem tmul_mem_odd_of_mem_odd_of_mem_even {x : E} {y : F} (hx : x ∈ SE.odd)
    (hy : y ∈ SF.even) : tmul E φ x y ∈ (grading SE SF hφ).odd := by
  rw [CStarModuleGrading.mem_odd] at hx ⊢
  rw [CStarModuleGrading.mem_even] at hy
  rw [grading_tmul, hx, hy, neg_tmul]

/-- Two gradings of an interior tensor product agree once they agree on the elementary tensors. -/
theorem grading_ext {S S' : CStarModuleGrading γA (InteriorTensorProduct E φ)}
    (h : ∀ x y, S (tmul E φ x y) = S' (tmul E φ x y)) : S = S' := by
  have h' : S.toLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap =
      S'.toLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap :=
    ext fun x y ↦ by simpa using h x y
  exact CStarModuleGrading.ext fun z ↦ by simpa using DFunLike.congr_fun h' z

/-- The grading of `T ⊗ 1` is that of `T`: `(S ⊗ S') (T ⊗ 1) (S ⊗ S') = (S T S) ⊗ 1`. -/
@[simp]
theorem operatorGrading_grading_rTensor [CompleteSpace E] (T : AdjointableMap Bᵐᵒᵖ E E) :
    (grading SE SF hφ).operatorGrading (rTensor φ T) = rTensor φ (SE.operatorGrading T) :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y ↦ by simp

end InteriorTensorProduct

end TauCeti
