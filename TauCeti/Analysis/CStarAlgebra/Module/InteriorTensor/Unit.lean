/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Self
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary

/-!
# The right unit unitary `E ⊗_B B ≅ E`

Let `E` be a right Hilbert `B`-module and regard `B` as a `B`–`B` correspondence: the right
Hilbert `B`-module `B` (`CStarModule.instMulOpposite`) with left action by left multiplication
(`TauCeti.AdjointableMap.mulLeftStarHom`). The interior tensor product `E ⊗_B B` is identified
with `E` by the module unitary `x ⊗ b ↦ x b` (Raeburn–Williams, Chapter 2). The map preserves
inner products because `⟨x ⊗ b, x' ⊗ b'⟩ = b* ⟨x, x'⟩ b' = ⟨x b, x' b'⟩`, and it is onto because
the action of `B` on `E` is essential (`CStarModule.tendsto_op_smul`).

## Main declarations

* `TauCeti.InteriorTensor.rightUnitor`: `x ⊗ b ↦ x b` on the algebraic tensor product, with
  `innerForm_eq_inner_rightUnitor`.
* `TauCeti.InteriorTensorProduct.unop_inner_tmul_tmul_mulLeftStarHom`: the §3.2 Check
  `⟨x ⊗ b, x' ⊗ b'⟩ = b* ⟨x, x'⟩ b'`.
* `TauCeti.InteriorTensorProduct.rightUnitor E : CStarModuleUnitary Bᵐᵒᵖ (E ⊗_B B) E`, with
  `rightUnitor_tmul`.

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
/-- The map `x ⊗ b ↦ x b` from the algebraic tensor product `E ⊗[ℂ] B` to `E`. -/
noncomputable def rightUnitor : E ⊗[ℂ] B →ₗ[ℂ] E :=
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

@[simp] theorem rightUnitor_tmul (x : E) (b : B) : rightUnitor E (x ⊗ₜ b) = op b • x := by
  simp [rightUnitor]

/-- The form of `E ⊗_B B` is the inner product of `E` transported along `x ⊗ b ↦ x b`:
`⟨x ⊗ b, x' ⊗ b'⟩ = b* ⟨x, x'⟩ b' = ⟨x b, x' b'⟩`. -/
theorem innerForm_eq_inner_rightUnitor (t t' : E ⊗[ℂ] B) :
    innerForm (AdjointableMap.mulLeftStarHom B) t t' =
      inner Bᵐᵒᵖ (rightUnitor E t) (rightUnitor E t') := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, CStarModule.inner_add_left]
  | tmul x b =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, CStarModule.inner_add_right]
    | tmul x' b' =>
      rw [rightUnitor_tmul, rightUnitor_tmul, CStarModule.inner_op_smul_left,
        CStarModule.inner_op_smul_right]
      apply unop_injective
      simp [mul_assoc]

end InteriorTensor

open InteriorTensor

namespace InteriorTensorProduct

/-- The Check of HilbertModules §3.2: in `E ⊗_B B`, `⟨x ⊗ b, x' ⊗ b'⟩ = b* ⟨x, x'⟩ b'`. -/
theorem unop_inner_tmul_tmul_mulLeftStarHom (x x' : E) (b b' : B) :
    unop (inner Bᵐᵒᵖ (tmul E (AdjointableMap.mulLeftStarHom B) x b)
      (tmul E (AdjointableMap.mulLeftStarHom B) x' b')) = star b * unop (inner Bᵐᵒᵖ x x') * b' := by
  simp [mul_assoc]

/-- `x ⊗ b ↦ x b` on the algebraic interior tensor product, an isometry. -/
private noncomputable def preRightUnitor :
    Pre E (AdjointableMap.mulLeftStarHom B) →L[ℂ] E :=
  LinearMap.mkContinuous
    (rightUnitor E ∘ₗ (Pre.linearEquivTensor E (AdjointableMap.mulLeftStarHom B)).toLinearMap) 1
    fun t => by
      rw [one_mul, PosSemidefCStarModule.norm_eq_sqrt_norm_inner_self (A := Bᵐᵒᵖ) t,
        Pre.inner_def, innerForm_eq_inner_rightUnitor,
        ← CStarModule.norm_eq_sqrt_norm_inner_self (A := Bᵐᵒᵖ)]
      simp

variable [CompleteSpace E]

/-- `x ⊗ b ↦ x b` on `E ⊗_B B`, as a continuous linear map. -/
private noncomputable def rightUnitorCLM :
    InteriorTensorProduct E (AdjointableMap.mulLeftStarHom B) →L[ℂ] E :=
  liftCLM preRightUnitor

private theorem rightUnitorCLM_ofTensor (t : E ⊗[ℂ] B) :
    rightUnitorCLM (ofTensor E (AdjointableMap.mulLeftStarHom B) t) = rightUnitor E t := by
  simp [rightUnitorCLM, preRightUnitor]

private theorem inner_rightUnitorCLM
    (z w : InteriorTensorProduct E (AdjointableMap.mulLeftStarHom B)) :
    inner Bᵐᵒᵖ (rightUnitorCLM z) (rightUnitorCLM w) = inner Bᵐᵒᵖ z w := by
  have hc₁ := CStarModule.continuous_inner (A := Bᵐᵒᵖ) (E := E)
  have hc₂ := CStarModule.continuous_inner (A := Bᵐᵒᵖ)
    (E := InteriorTensorProduct E (AdjointableMap.mulLeftStarHom B))
  refine induction_on z (isClosed_eq (hc₁.comp ((rightUnitorCLM.continuous.prodMk
    (rightUnitorCLM.continuous.comp continuous_const)))) (hc₂.comp (continuous_id.prodMk
    continuous_const))) fun t => ?_
  refine induction_on w (isClosed_eq (hc₁.comp (continuous_const.prodMk
    rightUnitorCLM.continuous)) (hc₂.comp (continuous_const.prodMk continuous_id))) fun t' => ?_
  rw [rightUnitorCLM_ofTensor, rightUnitorCLM_ofTensor, inner_ofTensor_ofTensor,
    innerForm_eq_inner_rightUnitor]

private theorem rightUnitorCLM_surjective :
    Function.Surjective (rightUnitorCLM (B := B) (E := E)) := by
  have hiso : Isometry (rightUnitorCLM (B := B) (E := E)) :=
    AddMonoidHomClass.isometry_of_norm _ fun z =>
      (CStarModule.norm_eq_of_inner_self_eq (A := Bᵐᵒᵖ) (inner_rightUnitorCLM z z).symm).symm
  have hclosed := hiso.isClosedEmbedding.isClosed_range
  intro x
  have hl := CStarAlgebra.increasingApproximateUnit B
  have := hl.neBot
  have hx : x ∈ closure (Set.range rightUnitorCLM) :=
    mem_closure_of_tendsto (CStarModule.tendsto_op_smul (fun b => hl.tendsto_mul_left b) x)
      (Eventually.of_forall fun e => ⟨ofTensor E _ (x ⊗ₜ e), by
        rw [rightUnitorCLM_ofTensor, rightUnitor_tmul]⟩)
  rw [hclosed.closure_eq] at hx
  exact hx

variable (B E) in
/-- **The right unit unitary** `E ⊗_B B ≅ E`, `x ⊗ b ↦ x b`, for a right Hilbert `B`-module `E`
and `B` the `B`–`B` correspondence given by left multiplication. -/
noncomputable def rightUnitor :
    CStarModuleUnitary Bᵐᵒᵖ (InteriorTensorProduct E (AdjointableMap.mulLeftStarHom B)) E :=
  CStarModuleUnitary.ofSurjective rightUnitorCLM rightUnitorCLM_surjective inner_rightUnitorCLM

@[simp] theorem rightUnitor_tmul (x : E) (b : B) :
    rightUnitor B E (tmul E (AdjointableMap.mulLeftStarHom B) x b) = op b • x := by
  rw [rightUnitor, CStarModuleUnitary.ofSurjective_apply, ← ofTensor_tmul,
    rightUnitorCLM_ofTensor, InteriorTensor.rightUnitor_tmul]

end InteriorTensorProduct

end TauCeti
