/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Self
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary
import all TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic

/-!
# The right unit unitary `E ⊗_B B ≅ E`

Let `E` be a right Hilbert `B`-module and regard `B` as a `B`–`B` correspondence: the right
Hilbert `B`-module `B` (`CStarModule.instMulOpposite`) with left action by left multiplication
(`TauCeti.AdjointableMap.mulLeftStarHom`). The interior tensor product `E ⊗_B B` is identified
with `E` by the module unitary `x ⊗ b ↦ x b` (Raeburn–Williams, Chapter 2). The map preserves
inner products because `⟨x ⊗ b, x' ⊗ b'⟩ = b* ⟨x, x'⟩ b' = ⟨x b, x' b'⟩`, and it is onto because
the action of `B` on `E` is essential (`CStarModule.tendsto_op_smul`).

## Main declarations

* `TauCeti.InteriorTensor.smulMap`: `x ⊗ b ↦ x b` on the algebraic tensor product, with
  `innerForm_eq_inner_smulMap`.
* `TauCeti.InteriorTensorProduct.unop_inner_tmul_tmul_mulLeftStarHom`: the inner product of
  elementary tensors in `E ⊗_B B`, `⟨x ⊗ b, x' ⊗ b'⟩ = b* ⟨x, x'⟩ b'`.
* `TauCeti.InteriorTensorProduct.rightUnitor B E : CStarModuleUnitary Bᵐᵒᵖ (E ⊗_B B) E`, with
  `rightUnitor_ofTensor`, `rightUnitor_tmul` and `rightUnitor_symm_op_smul`.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open MulOpposite TensorProduct Filter Topology

namespace TauCeti

variable {B E : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]

namespace InteriorTensor

variable (E) in
/-- The action map `x ⊗ b ↦ x b` from the algebraic tensor product `E ⊗[ℂ] B` to `E`. -/
noncomputable def smulMap : E ⊗[ℂ] B →ₗ[ℂ] E :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun x b => op b • x)
    (fun x₁ x₂ b => by
      simpa only [CStarModule.smulCLM_apply] using
        (CStarModule.smulCLM (E := E) (op b)).map_add x₁ x₂)
    (fun c x b => by
      simpa only [CStarModule.smulCLM_apply] using
        (CStarModule.smulCLM (E := E) (op b)).map_smul c x)
    (fun x b₁ b₂ => by rw [op_add, CStarModule.add_smul])
    (fun c x b => by
      have := CStarModule.isScalarTower Bᵐᵒᵖ E
      rw [op_smul, smul_assoc])

@[simp] theorem smulMap_tmul (x : E) (b : B) : smulMap E (x ⊗ₜ b) = op b • x := by
  simp [smulMap]

/-- The form of `E ⊗_B B` is the inner product of `E` transported along `x ⊗ b ↦ x b`:
`⟨x ⊗ b, x' ⊗ b'⟩ = b* ⟨x, x'⟩ b' = ⟨x b, x' b'⟩`. -/
theorem innerForm_eq_inner_smulMap (t t' : E ⊗[ℂ] B) :
    innerForm (AdjointableMap.mulLeftStarHom B) t t' =
      inner Bᵐᵒᵖ (smulMap E t) (smulMap E t') := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, CStarModule.inner_add_left]
  | tmul x b =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, CStarModule.inner_add_right]
    | tmul x' b' =>
      rw [smulMap_tmul, smulMap_tmul, CStarModule.inner_op_smul_left,
        CStarModule.inner_op_smul_right]
      apply unop_injective
      simp [mul_assoc]

end InteriorTensor

open InteriorTensor

namespace InteriorTensorProduct

/-- The inner product of elementary tensors in `E ⊗_B B`: `⟨x ⊗ b, x' ⊗ b'⟩ = b* ⟨x, x'⟩ b'`. -/
theorem unop_inner_tmul_tmul_mulLeftStarHom (x x' : E) (b b' : B) :
    unop (inner Bᵐᵒᵖ (tmul E (AdjointableMap.mulLeftStarHom B) x b)
      (tmul E (AdjointableMap.mulLeftStarHom B) x' b')) = star b * unop (inner Bᵐᵒᵖ x x') * b' := by
  simp [mul_assoc]

/-- `x ⊗ b ↦ x b` on the algebraic interior tensor product. -/
private noncomputable def preSMulMap : Pre E (AdjointableMap.mulLeftStarHom B) →ₗ[ℂ] E :=
  smulMap E ∘ₗ (Pre.linearEquivTensor E (AdjointableMap.mulLeftStarHom B)).toLinearMap

private theorem inner_preSMulMap (t t' : Pre E (AdjointableMap.mulLeftStarHom B)) :
    inner Bᵐᵒᵖ (preSMulMap t) (preSMulMap t') = inner Bᵐᵒᵖ t t' := by
  simp [preSMulMap, innerForm_eq_inner_smulMap]

/-- `x ⊗ b ↦ x b` has dense range, since `x e → x` along an approximate unit `e` of `B`. -/
private theorem denseRange_preSMulMap : DenseRange (preSMulMap (B := B) (E := E)) := by
  intro x
  have hl := CStarAlgebra.increasingApproximateUnit B
  have := hl.neBot
  exact mem_closure_of_tendsto (CStarModule.tendsto_op_smul (fun b => hl.tendsto_mul_left b) x)
    (Eventually.of_forall fun e => ⟨Pre.ofTensor (x ⊗ₜ e), by simp [preSMulMap]⟩)

variable [CompleteSpace E]

variable (B E) in
/-- **The right unit unitary** `E ⊗_B B ≅ E`, `x ⊗ b ↦ x b`, for a right Hilbert `B`-module `E`
and `B` the `B`–`B` correspondence given by left multiplication. -/
noncomputable def rightUnitor :
    CStarModuleUnitary Bᵐᵒᵖ (InteriorTensorProduct E (AdjointableMap.mulLeftStarHom B)) E where
  toLinearIsometryEquiv := IsPosSemidefCStarModuleAlong.equivOfInner
    (NonUnitalStarAlgHom.id ℂ Bᵐᵒᵖ) preSMulMap inner_preSMulMap denseRange_preSMulMap
  inner_map_map' := IsPosSemidefCStarModuleAlong.inner_equivOfInner denseRange_id _ _ _

/-- On the algebraic tensor product, the right unit unitary is the action map
`TauCeti.InteriorTensor.smulMap`. -/
@[simp] theorem rightUnitor_ofTensor (t : E ⊗[ℂ] B) :
    rightUnitor B E (ofTensor E (AdjointableMap.mulLeftStarHom B) t) = smulMap E t := by
  -- `ofTensor` is the coercion into the completion; its unfolding lemma is private to the
  -- base module, which is imported with `import all` for this step.
  rw [ofTensor_apply]
  exact IsPosSemidefCStarModuleAlong.equivOfInner_coe _ _ _ _ _

/-- The right unit unitary sends `x ⊗ b` to `x b`. -/
@[simp] theorem rightUnitor_tmul (x : E) (b : B) :
    rightUnitor B E (tmul E (AdjointableMap.mulLeftStarHom B) x b) = op b • x := by
  rw [← ofTensor_tmul, rightUnitor_ofTensor, smulMap_tmul]

/-- The inverse of the right unit unitary sends `x b` to `x ⊗ b`. -/
theorem rightUnitor_symm_op_smul (x : E) (b : B) :
    (rightUnitor B E).symm (op b • x) = tmul E (AdjointableMap.mulLeftStarHom B) x b :=
  (rightUnitor B E).symm_apply_eq.2 (rightUnitor_tmul x b).symm

end InteriorTensorProduct

end TauCeti
