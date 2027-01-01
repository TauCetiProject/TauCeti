/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.InnerProductSpace.Category.Rigid
public import TauCeti.Analysis.InnerProductSpace.Category.Symmetric
public import TauCeti.CategoryTheory.Dagger.UnitaryDual.Symmetric
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# The unitary dual functor of finite-dimensional Hilbert spaces

The dual Hilbert spaces `X* = StrongDual 𝕜 X`, with the standard cups and caps, form a unitary dual
functor on `TauCeti.FDHilbertCat 𝕜`. Mates are transposes, so taking mates commutes with the dagger.
The canonical comparison `Y* ⊗ X* ≅ (X ⊗ Y)*` sends `⟪y, ·⟫ ⊗ ⟪x, ·⟫` to `⟪x ⊗ y, ·⟫`, hence it
preserves inner products and is unitary.

In the pivotal structure which this unitary dual functor induces, the isomorphism `X ≅ X**` is
evaluation, `x ↦ (φ ↦ φ x)`. The left and the right trace of an endomorphism are both its linear
trace, so the structure is spherical, and the left and the right dimension of `X` are its Hilbert
dimension.

The dagger of the cup of `X` is the flip followed by the cap of `X`, so the finite-dimensional
Hilbert spaces are a *dagger compact closed category* in the sense of Selinger. Hence the induced
pivotal structure equals the canonical one of a symmetric rigid category, given by the Drinfeld
isomorphisms.

The pivotal structure of the unitary dual functor is not a global instance, as for
`TauCeti.pivotalCategoryOfUnitaryDual`. To use the statements about it, make
`TauCeti.pivotalCategoryOfUnitaryDual` a local instance. The global instance is
`TauCeti.symmetricPivotalCategory`, and
`TauCeti.FDHilbertCat.pivotalCategoryOfUnitaryDual_eq_symmetricPivotalCategory` rewrites one into
the other.

## Main declarations

* `TauCeti.FDHilbertCat.isUnitaryDualFunctor`: the dual Hilbert spaces form a unitary dual functor.
* `TauCeti.FDHilbertCat.daggerPivotalIsoApp_hom_hom`: the isomorphism `X ≅ X**` is evaluation.
* `StrongDual.apply_daggerPivotalIsoApp_inv_hom`: its inverse sends `Φ` to the vector at which every
  functional `φ` has the value `Φ φ`.
* `TauCeti.FDHilbertCat.dagger_coevaluation_eq_braiding`,
  `TauCeti.FDHilbertCat.dagger_evaluation_eq_braiding`: the dagger of the cup is the braided cap,
  and the dagger of the cap is the braided cup.
* `TauCeti.FDHilbertCat.pivotalCategoryOfUnitaryDual_eq_symmetricPivotalCategory`: the induced
  pivotal structure is the canonical one of a symmetric rigid category.
* `TauCeti.FDHilbertCat.leftTrace_eq_trace_smul_id`,
  `TauCeti.FDHilbertCat.rightTrace_eq_trace_smul_id`: both traces are the linear trace.
* `TauCeti.FDHilbertCat.leftDim_eq_finrank_smul_id`,
  `TauCeti.FDHilbertCat.rightDim_eq_finrank_smul_id`: both dimensions are the Hilbert dimension.
* `TauCeti.FDHilbertCat.sphericalCategory`: the induced pivotal structure is spherical.
* `TauCeti.FDHilbertCat.trace_eq_trace_smul_id`,
  `TauCeti.FDHilbertCat.quantumDim_eq_finrank_smul_id`: the trace and the quantum dimension in the
  canonical structure of a symmetric rigid category.

## References

* D. Penneys, *Unitary dual functors for unitary multitensor categories*, arXiv:1808.00323,
  Definition 3.11 (unitary dual functors).
* P. Selinger, *Dagger compact closed categories and completely positive maps*, Electron. Notes
  Theor. Comput. Sci. **170** (2007), 139–163. Dagger compact closed categories are
  Definition 2.6 and finite-dimensional Hilbert spaces are Example 2.16 in the QPL 2005 preliminary
  version.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Module InnerProductSpace

universe u

namespace TauCeti.FDHilbertCat

variable {𝕜 : Type u} [RCLike 𝕜] {X Y : FDHilbertCat.{u, u} 𝕜}

/-! ### The unitary dual functor -/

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
      refine (StrongDual.rightDualTensorIso_inv_hom_tmul_apply_tmul ψ' φ' x y).trans ?_
      rw [mul_comm]
      exact congrArg₂ (· * ·) (inner_innerSL_left y ψ').symm (inner_innerSL_left x φ').symm

/-- The dual Hilbert spaces, with the standard cups and caps, form a unitary dual functor. -/
instance isUnitaryDualFunctor : IsUnitaryDualFunctor (FDHilbertCat.{u, u} 𝕜) where
  dagger_rightAdjointMate f := by
    ext1
    rw [ObjectProperty.dagger_hom, HilbertCat.dagger_eq_adjoint, rightAdjointMate_hom,
      rightAdjointMate_hom, ObjectProperty.dagger_hom, HilbertCat.dagger_eq_adjoint]
    exact ContinuousLinearMap.adjoint_precomp _
  isUnitary_rightDualTensorIso_hom X Y := by
    have h : IsUnitary (rightDualTensorIso X Y).inv := by
      rw [← Functor.isUnitary_map_iff (HilbertCat.isFiniteDimensional.{u, u} 𝕜).ι, ← Iso.symm_hom,
        ← Functor.mapIso_hom, Iso.isUnitary_hom_iff_forall_inner, Functor.mapIso_hom,
        Iso.symm_hom, ObjectProperty.ι_map]
      exact inner_rightDualTensorIso_inv_hom
    rw [← IsIso.Iso.inv_hom] at h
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
@[simp↓] theorem _root_.StrongDual.apply_daggerPivotalIsoApp_inv_hom (φ : StrongDual 𝕜 X)
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    φ (((daggerPivotalIsoApp X).inv.hom : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] X) Φ) = Φ φ := by
  have h : NormedSpace.inclusionInDoubleDual 𝕜 X
      (((daggerPivotalIsoApp X).inv.hom : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] X) Φ) = Φ := by
    rw [← daggerPivotalIsoApp_hom_hom]
    exact Iso.inv_hom_id_apply (daggerPivotalIsoApp X) Φ
  rw [← NormedSpace.dual_def, h]

/-- The dagger of the cup of `X` is the flip followed by the cap of `X`: both send `x ⊗ φ` to
`φ x`. This is the dagger compact closed condition.

It is not a simp lemma, because the formulas for the dagger of the cup on vectors and for the
closures of endomorphisms are stated with the dagger. -/
theorem dagger_coevaluation_eq_braiding (X : FDHilbertCat.{u, u} 𝕜) :
    dagger (η_ X (dual X)) = (β_ X (dual X)).hom ≫ ε_ X (dual X) := by
  ext1
  rw [ObjectProperty.FullSubcategory.comp_hom, HilbertCat.comp_eq_comp]
  refine ContinuousLinearMap.coe_injective (TensorProduct.ext' fun x φ ↦ ?_)
  -- The braiding swaps the factors before the cap is applied.
  have h : ((ε_ X (dual X)).hom : StrongDual 𝕜 X ⊗[𝕜] X →L[𝕜] 𝕜)
      (((β_ X (dual X)).hom.hom : X ⊗[𝕜] StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X ⊗[𝕜] X)
        (x ⊗ₜ φ)) = φ x :=
    (congrArg _ (braiding_hom_hom_tmul (Y := dual X) x φ)).trans
      (StrongDual.evaluation_hom_tmul φ x)
  -- By definition of composition, the left side of `h` is the right side of the goal. `rw` does not
  -- apply, because the carrier of `X ⊗ dual X` is a tensor product only after unfolding.
  exact (dagger_coevaluation_hom_tmul x φ).trans h.symm

/-- The dagger of the cap of `X` is the cup of `X` followed by the flip. It is not a simp lemma, for
the same reason as `dagger_coevaluation_eq_braiding`. -/
theorem dagger_evaluation_eq_braiding (X : FDHilbertCat.{u, u} 𝕜) :
    dagger (ε_ X (dual X)) = η_ X (dual X) ≫ (β_ X (dual X)).hom := by
  rw [SymmetricCategory.braiding_swap_eq_inv_braiding]
  exact (dagger_evaluation_eq_braiding_iff X (dual X)).2 (dagger_coevaluation_eq_braiding X)

/-- The pivotal structure induced by the unitary dual functor of finite-dimensional Hilbert spaces
is the canonical one of a symmetric rigid category, given by the Drinfeld isomorphisms. -/
theorem pivotalCategoryOfUnitaryDual_eq_symmetricPivotalCategory :
    pivotalCategoryOfUnitaryDual (FDHilbertCat.{u, u} 𝕜) = symmetricPivotalCategory :=
  pivotalCategoryOfUnitaryDual_eq_symmetricPivotalCategory_iff.2 dagger_coevaluation_eq_braiding

section UnitaryDualTraces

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
  rw [← leftTrace_id, leftTrace_eq_trace_smul_id, ObjectProperty.FullSubcategory.id_hom,
    HilbertCat.id_eq_id, ContinuousLinearMap.coe_id, LinearMap.trace_id]

/-- The right dimension of a finite-dimensional Hilbert space is its Hilbert dimension. -/
@[simp] theorem rightDim_eq_finrank_smul_id :
    rightDim X = (finrank 𝕜 X : 𝕜) • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  rw [← leftDim_eq_rightDim, leftDim_eq_finrank_smul_id]

end UnitaryDualTraces

/-! ### The canonical symmetric pivotal structure -/

/-- In the canonical spherical structure of the symmetric category of finite-dimensional Hilbert
spaces, the trace of an endomorphism is its linear trace. -/
@[simp] theorem trace_eq_trace_smul_id (f : X ⟶ X) :
    trace f =
      LinearMap.trace 𝕜 X (f.hom : X →L[𝕜] X).toLinearMap • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  have h := leftTrace_eq_trace_smul_id f
  rw [pivotalCategoryOfUnitaryDual_eq_symmetricPivotalCategory] at h
  exact (trace_eq_leftTrace f).trans h

/-- In the canonical spherical structure of the symmetric category of finite-dimensional Hilbert
spaces, the quantum dimension of `X` is its Hilbert dimension. -/
@[simp] theorem quantumDim_eq_finrank_smul_id (X : FDHilbertCat.{u, u} 𝕜) :
    quantumDim X = (finrank 𝕜 X : 𝕜) • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  rw [← trace_id, trace_eq_trace_smul_id, ObjectProperty.FullSubcategory.id_hom,
    HilbertCat.id_eq_id, ContinuousLinearMap.coe_id, LinearMap.trace_id]

end TauCeti.FDHilbertCat
