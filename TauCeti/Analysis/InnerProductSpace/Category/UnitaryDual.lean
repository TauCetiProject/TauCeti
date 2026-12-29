/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.InnerProductSpace.Category.Rigid
public import TauCeti.CategoryTheory.Dagger.UnitaryDual
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical.Basic
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# The unitary dual functor of finite-dimensional Hilbert spaces

The dual Hilbert spaces `X* = StrongDual 𝕜 X`, with the standard cups and caps, form a unitary dual
functor on `TauCeti.FDHilbertCat 𝕜`. The canonical comparison `Y* ⊗ X* ≅ (X ⊗ Y)*` sends `ψ ⊗ φ` to
the functional `x ⊗ y ↦ φ x * ψ y`. In terms of the functionals `⟪x, ·⟫` it sends
`⟪y, ·⟫ ⊗ ⟪x, ·⟫` to `⟪x ⊗ y, ·⟫`, hence it preserves inner products and is unitary.

In the pivotal structure which this unitary dual functor induces, the isomorphism `X ≅ X**` is
evaluation, `x ↦ (φ ↦ φ x)`. The left and the right trace of an endomorphism are both its linear
trace, so the structure is spherical, and the left and the right dimension of `X` are its Hilbert
dimension.

The pivotal structure is not a global instance, as for `TauCeti.pivotalCategoryOfUnitaryDual`. To
use the statements about it, make `TauCeti.pivotalCategoryOfUnitaryDual` a local instance.

## Main declarations

* `TauCeti.FDHilbertCat.rightDualTensorIso_inv_hom_tmul_apply_tmul`,
  `TauCeti.FDHilbertCat.rightDualTensorIso_hom_hom_innerSL_tmul`: the tensor comparison.
* `TauCeti.FDHilbertCat.isUnitaryDualFunctor`: the dual Hilbert spaces form a unitary dual functor.
* `TauCeti.FDHilbertCat.daggerPivotalIsoApp_hom_hom`: the isomorphism `X ≅ X**` is evaluation.
* `TauCeti.FDHilbertCat.leftTrace_eq_trace_smul_id`,
  `TauCeti.FDHilbertCat.rightTrace_eq_trace_smul_id`: both traces are the linear trace.
* `TauCeti.FDHilbertCat.leftDim_eq_finrank_smul_id`,
  `TauCeti.FDHilbertCat.rightDim_eq_finrank_smul_id`: both dimensions are the Hilbert dimension.
* `TauCeti.FDHilbertCat.sphericalCategory`: the induced pivotal structure is spherical.

## References

* D. Penneys, *Unitary dual functors for unitary multitensor categories*, arXiv:1808.00323,
  Definition 3.11 (unitary dual functors).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Module InnerProductSpace

universe u

namespace TauCeti.FDHilbertCat

variable {𝕜 : Type u} [RCLike 𝕜] {X Y : FDHilbertCat.{u, u} 𝕜}

/-! ### The tensor comparison -/

/-- An arrow `g : Z ⟶ X*` is determined by its composite with the evaluation of `X`: if
`g ▷ X ≫ ε_X = k`, then `g z` is the functional `x ↦ k (z ⊗ x)`. -/
theorem hom_apply_apply_of_whiskerRight_evaluation {Z : FDHilbertCat.{u, u} 𝕜} {g : Z ⟶ dual X}
    {k : Z ⊗ X ⟶ 𝟙_ (FDHilbertCat.{u, u} 𝕜)} (h : g ▷ X ≫ ε_ X (dual X) = k) (z : Z) (x : X) :
    (g.hom : Z →L[𝕜] StrongDual 𝕜 X) z x = (k.hom : Z ⊗[𝕜] X →L[𝕜] 𝕜) (z ⊗ₜ x) := by
  subst h
  -- The right-hand side is the evaluation at `g z ⊗ₜ x`, by `ContinuousLinearMap.rTensor_tmul`.
  exact (StrongDual.evaluation_hom_tmul ((g.hom : Z →L[𝕜] StrongDual 𝕜 X) z) x).symm

/-- The evaluation of the tensor product of the pairings of `X` and `Y` sends
`(ψ ⊗ φ) ⊗ (x ⊗ y)` to `φ x * ψ y`. -/
theorem tensor_evaluation_hom_tmul (ψ : StrongDual 𝕜 Y) (φ : StrongDual 𝕜 X) (x : X) (y : Y) :
    ((ε_ (X ⊗ Y : FDHilbertCat.{u, u} 𝕜) (dual Y ⊗ dual X : FDHilbertCat.{u, u} 𝕜)).hom :
      (dual Y ⊗ dual X : FDHilbertCat.{u, u} 𝕜) ⊗[𝕜] (X ⊗ Y : FDHilbertCat.{u, u} 𝕜) →L[𝕜] 𝕜)
        ((ψ ⊗ₜ[𝕜] φ : dual Y ⊗[𝕜] dual X) ⊗ₜ[𝕜] (x ⊗ₜ[𝕜] y : X ⊗[𝕜] Y)) = φ x * ψ y := by
  rw [ExactPairing.tensor_evaluation_eq_comp]
  simp only [ObjectProperty.FullSubcategory.comp_hom, HilbertCat.comp_eq_comp, whiskerLeft_hom,
    whiskerRight_hom, associator_hom_hom, associator_inv_hom, leftUnitor_hom_hom]
  -- The associators, the evaluation of `X` and the left unitor send the vector to `ψ ⊗ (φ x • y)`.
  have h : ((ε_ X (dual X)).hom : StrongDual 𝕜 X ⊗[𝕜] X →L[𝕜] 𝕜) (φ ⊗ₜ x) • y = φ x • y := by
    rw [StrongDual.evaluation_hom_tmul]
  refine (StrongDual.evaluation_hom_tmul (X := Y) ψ
    (((ε_ X (dual X)).hom : StrongDual 𝕜 X ⊗[𝕜] X →L[𝕜] 𝕜) (φ ⊗ₜ x) • y)).trans ?_
  rw [h, map_smul, smul_eq_mul]

/-- The inverse tensor comparison `Y* ⊗ X* ⟶ (X ⊗ Y)*` sends `ψ ⊗ φ` to the functional
`x ⊗ y ↦ φ x * ψ y`. -/
@[simp↓] theorem rightDualTensorIso_inv_hom_tmul_apply_tmul (ψ : StrongDual 𝕜 Y)
    (φ : StrongDual 𝕜 X) (x : X) (y : Y) :
    DFunLike.coe (F := StrongDual 𝕜 (X ⊗[𝕜] Y))
      (((rightDualTensorIso X Y).inv.hom : dual Y ⊗[𝕜] dual X →L[𝕜] StrongDual 𝕜 (X ⊗[𝕜] Y))
        (ψ ⊗ₜ[𝕜] φ)) (x ⊗ₜ[𝕜] y) = φ x * ψ y :=
  (hom_apply_apply_of_whiskerRight_evaluation (X := X ⊗ Y) (Z := dual Y ⊗ dual X)
    (rightDualTensorIso_inv_whiskerRight_evaluation X Y) (ψ ⊗ₜ[𝕜] φ) (x ⊗ₜ[𝕜] y)).trans
    (tensor_evaluation_hom_tmul ψ φ x y)

/-- The inverse tensor comparison `Y* ⊗ X* ⟶ (X ⊗ Y)*` sends `⟪y, ·⟫ ⊗ ⟪x, ·⟫` to
`⟪x ⊗ y, ·⟫`. -/
@[simp↓] theorem rightDualTensorIso_inv_hom_innerSL_tmul_innerSL (x : X) (y : Y) :
    ((rightDualTensorIso X Y).inv.hom : dual Y ⊗[𝕜] dual X →L[𝕜] StrongDual 𝕜 (X ⊗[𝕜] Y))
      (innerSL 𝕜 y ⊗ₜ[𝕜] innerSL 𝕜 x) = innerSL 𝕜 (x ⊗ₜ[𝕜] y) := by
  refine ContinuousLinearMap.coe_injective (TensorProduct.ext' fun x' y' ↦ ?_)
  refine (rightDualTensorIso_inv_hom_tmul_apply_tmul _ _ x' y').trans ?_
  simp

/-- The tensor comparison `(X ⊗ Y)* ⟶ Y* ⊗ X*` sends `⟪x ⊗ y, ·⟫` to `⟪y, ·⟫ ⊗ ⟪x, ·⟫`. -/
@[simp↓] theorem rightDualTensorIso_hom_hom_innerSL_tmul (x : X) (y : Y) :
    ((rightDualTensorIso X Y).hom.hom : StrongDual 𝕜 (X ⊗[𝕜] Y) →L[𝕜] dual Y ⊗[𝕜] dual X)
      (innerSL 𝕜 (x ⊗ₜ[𝕜] y)) = innerSL 𝕜 y ⊗ₜ[𝕜] innerSL 𝕜 x := by
  rw [← rightDualTensorIso_inv_hom_innerSL_tmul_innerSL]
  exact hom_hom_inv_hom_apply (rightDualTensorIso X Y) _

/-- The inverse tensor comparison `Y* ⊗ X* ⟶ (X ⊗ Y)*` preserves inner products. -/
private theorem inner_rightDualTensorIso_inv_hom (s t : dual Y ⊗[𝕜] dual X) :
    inner 𝕜
      (((rightDualTensorIso X Y).inv.hom : dual Y ⊗[𝕜] dual X →L[𝕜] StrongDual 𝕜 (X ⊗[𝕜] Y)) s)
      (((rightDualTensorIso X Y).inv.hom : dual Y ⊗[𝕜] dual X →L[𝕜] StrongDual 𝕜 (X ⊗[𝕜] Y)) t) =
        inner 𝕜 s t := by
  induction s with
  | add s₁ s₂ h₁ h₂ =>
    rw [map_add, inner_add_left, h₁, h₂]
    exact (inner_add_left (𝕜 := 𝕜) s₁ s₂ t).symm
  | tmul ψ φ =>
    induction t with
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, inner_add_right, h₁, h₂]
      exact (inner_add_right (𝕜 := 𝕜) (ψ ⊗ₜ[𝕜] φ) t₁ t₂).symm
    | tmul ψ' φ' =>
      obtain ⟨y, rfl⟩ : ∃ y, innerSL 𝕜 y = ψ := ⟨_, InnerProductSpace.innerSL_toDual_symm ψ⟩
      obtain ⟨x, rfl⟩ : ∃ x, innerSL 𝕜 x = φ := ⟨_, InnerProductSpace.innerSL_toDual_symm φ⟩
      rw [rightDualTensorIso_inv_hom_innerSL_tmul_innerSL, inner_innerSL_left, inner_tmul]
      refine (rightDualTensorIso_inv_hom_tmul_apply_tmul ψ' φ' x y).trans ?_
      rw [mul_comm]
      exact congrArg₂ (· * ·) (inner_innerSL_left y ψ').symm (inner_innerSL_left x φ').symm

/-! ### The unitary dual functor -/

/-- The dual Hilbert spaces, with the standard cups and caps, form a unitary dual functor. -/
instance isUnitaryDualFunctor : IsUnitaryDualFunctor (FDHilbertCat.{u, u} 𝕜) where
  dagger_rightAdjointMate := dagger_rightAdjointMate
  isUnitary_rightDualTensorIso_hom X Y := by
    have h : IsUnitary (rightDualTensorIso X Y).symm.hom :=
      (isUnitary_hom_iff_forall_inner _).2 inner_rightDualTensorIso_inv_hom
    rw [Iso.symm_hom, ← IsIso.Iso.inv_hom] at h
    exact (isUnitary_inv_iff _).1 h

/-! ### The induced pivotal structure -/

/-- The canonical isomorphism `X ≅ X**` of the unitary dual functor is evaluation: it sends `x` to
`φ ↦ φ x`. -/
@[simp] theorem daggerPivotalIsoApp_hom_hom (X : FDHilbertCat.{u, u} 𝕜) :
    (daggerPivotalIsoApp X).hom.hom = NormedSpace.inclusionInDoubleDual 𝕜 X := by
  refine ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun φ ↦ ?_
  rw [NormedSpace.dual_def]
  exact (hom_apply_apply_of_whiskerRight_evaluation (X := dual X)
    (daggerPivotalIsoApp_hom_whiskerRight_evaluation X) x φ).trans
    (dagger_coevaluation_hom_tmul x φ)

/-- The inverse `X** ⟶ X` of the canonical isomorphism sends `Φ` to the vector at which every
functional `φ` has the value `Φ φ`. -/
@[simp↓] theorem apply_daggerPivotalIsoApp_inv_hom (φ : StrongDual 𝕜 X)
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    φ (((daggerPivotalIsoApp X).inv.hom : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] X) Φ) = Φ φ := by
  have h : NormedSpace.inclusionInDoubleDual 𝕜 X
      (((daggerPivotalIsoApp X).inv.hom : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] X) Φ) = Φ := by
    rw [← daggerPivotalIsoApp_hom_hom]
    exact hom_hom_inv_hom_apply (daggerPivotalIsoApp X) Φ
  rw [← NormedSpace.dual_def, h]

attribute [local instance] pivotalCategoryOfUnitaryDual

/-- The left trace of an endomorphism is its linear trace. -/
@[simp] theorem leftTrace_eq_trace_smul_id (f : X ⟶ X) :
    leftTrace f =
      LinearMap.trace 𝕜 X (f.hom : X →L[𝕜] X).toLinearMap • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) :=
  (leftTrace_pivotalCategoryOfUnitaryDual f).trans
    (dagger_evaluation_comp_whiskerLeft_comp_evaluation f)

/-- The right trace of an endomorphism is its linear trace. -/
@[simp] theorem rightTrace_eq_trace_smul_id (f : X ⟶ X) :
    rightTrace f =
      LinearMap.trace 𝕜 X (f.hom : X →L[𝕜] X).toLinearMap • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) :=
  (rightTrace_pivotalCategoryOfUnitaryDual f).trans
    (coevaluation_comp_whiskerRight_comp_dagger_coevaluation f)

/-- The pivotal structure induced by the unitary dual functor is spherical. -/
instance sphericalCategory : SphericalCategory (FDHilbertCat.{u, u} 𝕜) where
  leftTrace_eq_rightTrace f :=
    (leftTrace_eq_trace_smul_id f).trans (rightTrace_eq_trace_smul_id f).symm

variable (X)

/-- The left dimension of a finite-dimensional Hilbert space is its Hilbert dimension. -/
@[simp] theorem leftDim_eq_finrank_smul_id :
    leftDim X = (finrank 𝕜 X : 𝕜) • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  rw [← leftTrace_id, leftTrace_eq_trace_smul_id, ← LinearMap.trace_id 𝕜 X]
  -- The linear map underlying `𝟙 X` is the identity by definition.
  rfl

/-- The right dimension of a finite-dimensional Hilbert space is its Hilbert dimension. -/
@[simp] theorem rightDim_eq_finrank_smul_id :
    rightDim X = (finrank 𝕜 X : 𝕜) • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  rw [← leftDim_eq_rightDim, leftDim_eq_finrank_smul_id]

end TauCeti.FDHilbertCat
