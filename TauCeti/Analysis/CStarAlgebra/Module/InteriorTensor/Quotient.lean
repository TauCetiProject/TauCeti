/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Quotient
public import TauCeti.Analysis.CStarAlgebra.Module.Quotient.Extension
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic
import TauCeti.Analysis.CStarAlgebra.Module.TensorInner
import TauCeti.Topology.DenseRange

/-!
# Coefficient quotients of interior tensor products

Let `(F, φ)` be a `B`–`C` correspondence and `J` a closed two-sided ideal of `C`. Then `F/FJ` is a
`B`–`C/J` correspondence, and there is a module unitary
`(E ⊗_B F)/(E ⊗_B F)J ≅ E ⊗_B (F/FJ)` sending the class of `x ⊗ y` to `x ⊗ [y]`.

## Main declarations

* `TauCeti.InteriorTensorProduct.quotientUnitary`: the interior quotient unitary, with
  `quotientUnitary_mk_tmul`.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 3.
-/

public section

open MulOpposite
open scoped TensorProduct

namespace TauCeti.InteriorTensorProduct

variable {B C E F : Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F]
  (φ : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ F F)
  (J : TwoSidedIdeal C) [IsClosed (J : Set C)] [PartialOrder (C ⧸ J)] [StarOrderedRing (C ⧸ J)]

open NonUnitalStarAlgHom (quotientAction)

variable (E) in
/-- `x ⊗ y ↦ x ⊗ [y]` on the algebraic tensor product. -/
private noncomputable def quotientAlg :
    E ⊗[ℂ] F →ₗ[ℂ] InteriorTensorProduct E (quotientAction φ J) :=
  ofTensor E (quotientAction φ J) ∘ₗ
    (CStarModule.idealSubmodule J.op F).mkQ.lTensor E

private theorem quotientAlg_tmul (x : E) (y : F) :
    quotientAlg E φ J (x ⊗ₜ y) = tmul E (quotientAction φ J) x (Submodule.Quotient.mk y) := by
  simp [quotientAlg]

private theorem inner_quotientAlg_tmul (x : E) (y : F) (u : E) (v : F) :
    inner (C ⧸ J)ᵐᵒᵖ (quotientAlg E φ J (x ⊗ₜ y)) (quotientAlg E φ J (u ⊗ₜ v)) =
      (TwoSidedIdeal.Quotient.mkStarAlgHom J).op
        (inner Cᵐᵒᵖ (ofTensor E φ (x ⊗ₜ y)) (ofTensor E φ (u ⊗ₜ v))) := by
  apply unop_injective
  rw [quotientAlg_tmul, quotientAlg_tmul, inner_tmul_tmul,
    NonUnitalStarAlgHom.quotientAction_apply, AdjointableMap.quotientMap_mk,
    CStarModule.unop_inner_mk_mk, ofTensor_tmul, ofTensor_tmul, inner_tmul_tmul,
    NonUnitalStarAlgHom.op_apply_apply, unop_op, TwoSidedIdeal.Quotient.mkStarAlgHom_apply]

private theorem denseRange_quotientAlg : DenseRange (quotientAlg E φ J) :=
  ((LinearMap.lTensor_surjective E (Submodule.mkQ_surjective _)).denseRange_comp_iff _).mpr
    (denseRange_ofTensor E (quotientAction φ J))

variable (E) in
/-- **The interior quotient unitary** `(E ⊗_B F)/(E ⊗_B F)J ≅ E ⊗_B (F/FJ)`. -/
noncomputable def quotientUnitary :
    CStarModuleUnitary (C ⧸ J)ᵐᵒᵖ
      (InteriorTensorProduct E φ ⧸
        CStarModule.idealSubmodule J.op (InteriorTensorProduct E φ))
      (InteriorTensorProduct E (quotientAction φ J)) where
  toLinearIsometryEquiv :=
    CStarModule.quotientLinearIsometryEquivOfDenseRange
      (TwoSidedIdeal.Quotient.mkStarAlgHom J).op
      (CStarModule.inner_map_of_tmul _ (inner_quotientAlg_tmul φ J)) J.op
      (fun _ => by
        rw [NonUnitalStarAlgHom.op_apply_apply, MulOpposite.op_eq_zero_iff,
          TwoSidedIdeal.Quotient.mkStarAlgHom_apply, TwoSidedIdeal.mem_op_iff]
        exact TwoSidedIdeal.Quotient.eq_zero_iff_mem)
      ((Submodule.mkQ_surjective _).denseRange.comp (denseRange_ofTensor E φ)
        (Submodule.mkQL _).continuous) (denseRange_quotientAlg φ J)
  inner_map_map' z w := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [CStarModule.inner_quotientLinearIsometryEquivOfDenseRange_mk]
    refine unop_injective ?_
    rw [CStarModule.unop_inner_mk_mk, NonUnitalStarAlgHom.op_apply_apply, unop_op,
      TwoSidedIdeal.Quotient.mkStarAlgHom_apply]

/-- The interior quotient unitary sends the class of `x ⊗ y` to `x ⊗ [y]`. -/
@[simp] theorem quotientUnitary_mk_tmul (x : E) (y : F) :
    quotientUnitary E φ J (Submodule.Quotient.mk (tmul E φ x y)) =
      tmul E (quotientAction φ J) x (Submodule.Quotient.mk y) := by
  rw [← ofTensor_tmul]
  exact (CStarModule.quotientLinearIsometryEquivOfDenseRange_mk ..).trans (quotientAlg_tmul φ J x y)

/-- The inverse unitary sends `x ⊗ [y]` to the class of `x ⊗ y`. -/
@[simp] theorem quotientUnitary_symm_tmul_mk (x : E) (y : F) :
    (quotientUnitary E φ J).symm (tmul E (quotientAction φ J) x (Submodule.Quotient.mk y)) =
      Submodule.Quotient.mk (tmul E φ x y) :=
  (quotientUnitary E φ J).symm_apply_eq.2 (quotientUnitary_mk_tmul φ J x y).symm

end TauCeti.InteriorTensorProduct
