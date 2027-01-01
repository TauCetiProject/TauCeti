/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Induced
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Lift

/-!
# Associativity of interior tensor products

Let `E` be a right Hilbert `B`-module, `F` a right Hilbert `C`-module with a left action
`φ : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ F F`, and `G` a Hilbert `A`-module with a left action
`ψ : C →⋆ₙₐ[ℂ] AdjointableMap A G G`. The interior tensor product `F ⊗_C G` carries the left
action `b ↦ φ b ⊗ 1` of `B`, and `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)` is a module unitary
`(E ⊗_B F) ⊗_C G ≅ E ⊗_B (F ⊗_C G)`, natural in the three factors and satisfying the pentagon
identity (Raeburn–Williams, Chapter 3).

## Main declarations

* `TauCeti.InteriorTensorProduct.associator E φ ψ`: the unitary
  `(E ⊗_B F) ⊗_C G ≅ E ⊗_B (F ⊗_C G)`, with `associator_tmul_tmul` and
  `associator_symm_tmul_tmul`.
* `TauCeti.InteriorTensorProduct.associator_rTensor_rTensor`, `associator_rTensor_lTensor`,
  `associator_lTensor`: naturality in `E`, `F` and `G`.
* `NonUnitalStarAlgHom.associator_comp_rTensorAction`: the associativity unitary
  intertwines the induced left actions.
* `TauCeti.InteriorTensorProduct.associator_pentagon`: pentagon coherence.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 3.
-/

public section

open MulOpposite TensorProduct

namespace TauCeti

namespace InteriorTensorProduct

open InteriorTensor
open NonUnitalStarAlgHom (rTensorAction)

section Associator

variable {A B C E F G : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ F F} {ψ : C →⋆ₙₐ[ℂ] AdjointableMap A G G}

variable (E φ ψ)

/-- The bilinear map `(x, y) ↦ x ⊗ (y ⊗ z)`. -/
private noncomputable def assocBilin (z : G) :
    E →ₗ[ℂ] F →ₗ[ℂ] InteriorTensorProduct E (rTensorAction φ ψ) :=
  (TensorProduct.curry (ofTensor E (rTensorAction φ ψ))).compl₂
    ((TensorProduct.curry (ofTensor F ψ)).flip z)

private theorem inner_lift_assocBilin (z z' : G) (t t' : E ⊗[ℂ] F) :
    inner A (TensorProduct.lift (assocBilin E φ ψ z) t)
        (TensorProduct.lift (assocBilin E φ ψ z') t') =
      inner A (tmul _ ψ (ofTensor E φ t) z) (tmul _ ψ (ofTensor E φ t') z') := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, add_tmul, PosSemidefCStarModule.inner_add_left, h₁, h₂]
  | tmul x y =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      simp only [map_add, add_tmul, PosSemidefCStarModule.inner_add_right, h₁, h₂]
    | tmul x' y' => simp [assocBilin]

private theorem norm_lift_assocBilin_le (z : G) (t : E ⊗[ℂ] F) :
    ‖TensorProduct.lift (assocBilin E φ ψ z) t‖ ≤ ‖z‖ * ‖ofTensor E φ t‖ := by
  rw [CStarModule.norm_eq_of_inner_self_eq (A := A) (inner_lift_assocBilin E φ ψ z z t t),
    mul_comm]
  exact norm_tmul_le _ _

/-- The map `w ↦ x ⊗ (y ⊗ z)` for `w = x ⊗ y`, linear in `z`. -/
private noncomputable def assocCreation :
    G →ₗ[ℂ] InteriorTensorProduct E φ →L[ℂ] InteriorTensorProduct E (rTensorAction φ ψ) where
  toFun z := lift (assocBilin E φ ψ z) ‖z‖ (norm_lift_assocBilin_le E φ ψ z)
  map_add' _ _ := ext fun _ _ ↦ by simp [assocBilin, tmul_add]
  map_smul' _ _ := ext fun _ _ ↦ by simp [assocBilin]

private theorem inner_assocCreation (z z' : G) (w w' : InteriorTensorProduct E φ) :
    inner A (assocCreation E φ ψ z w) (assocCreation E φ ψ z' w') =
      inner A (tmul _ ψ w z) (tmul _ ψ w' z') := by
  refine induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun t ↦ ?_
  refine induction_on w' (isClosed_eq (by fun_prop) (by fun_prop)) fun t' ↦ ?_
  simpa [assocCreation] using inner_lift_assocBilin E φ ψ z z' t t'

/-- `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)` on the algebraic interior tensor product. -/
private noncomputable def preAssociator :
    Pre (InteriorTensorProduct E φ) ψ →ₗ[ℂ] InteriorTensorProduct E (rTensorAction φ ψ) :=
  TensorProduct.lift ((ContinuousLinearMap.coeLM ℂ).comp (assocCreation E φ ψ)).flip ∘ₗ
    (Pre.linearEquivTensor (InteriorTensorProduct E φ) ψ).toLinearMap

private theorem preAssociator_ofTensor_tmul (w : InteriorTensorProduct E φ) (z : G) :
    preAssociator E φ ψ (Pre.ofTensor (w ⊗ₜ z)) = assocCreation E φ ψ z w := by
  simp [preAssociator]

private theorem inner_preAssociator (t t' : Pre (InteriorTensorProduct E φ) ψ) :
    inner A (preAssociator E φ ψ t) (preAssociator E φ ψ t') = inner A t t' := by
  obtain ⟨s⟩ := t
  obtain ⟨s'⟩ := t'
  rw [Pre.inner_def]
  induction s using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ =>
    simp only [Pre.ofTensor_add, map_add, LinearMap.add_apply, PosSemidefCStarModule.inner_add_left,
      h₁, h₂]
  | tmul w z =>
    induction s' using TensorProduct.inductionOn with
    | add s₁ s₂ h₁ h₂ =>
      simp only [Pre.ofTensor_add, map_add, PosSemidefCStarModule.inner_add_right, h₁, h₂]
    | tmul w' z' =>
      rw [preAssociator_ofTensor_tmul, preAssociator_ofTensor_tmul, inner_assocCreation,
        inner_tmul_tmul, innerForm_tmul_tmul]

private theorem denseRange_preAssociator : DenseRange (preAssociator E φ ψ) := by
  set K := (LinearMap.range (preAssociator E φ ψ)).topologicalClosure
  have h (x : E) (v : InteriorTensorProduct F ψ) : tmul E (rTensorAction φ ψ) x v ∈ K := by
    refine induction_on v ((LinearMap.range
      (preAssociator E φ ψ)).isClosed_topologicalClosure.preimage (by fun_prop)) fun s ↦ ?_
    induction s using TensorProduct.inductionOn with
    | add s₁ s₂ h₁ h₂ => simpa only [map_add, tmul_add] using add_mem h₁ h₂
    | tmul y z =>
      refine Submodule.le_topologicalClosure _ ⟨Pre.ofTensor (tmul E φ x y ⊗ₜ z), ?_⟩
      simp [preAssociator_ofTensor_tmul, assocCreation, assocBilin]
  have htop : K = ⊤ := by
    refine eq_top_iff.2 ((topologicalClosure_span_range_tmul E _).ge.trans ?_)
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (LinearMap.range (preAssociator E φ ψ)).isClosed_topologicalClosure
    rintro _ ⟨⟨x, v⟩, rfl⟩
    exact h x v
  exact Submodule.dense_iff_topologicalClosure_eq_top.2 htop

/-- **The associativity unitary** `(E ⊗_B F) ⊗_C G ≅ E ⊗_B (F ⊗_C G)`,
`(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)`. -/
noncomputable def associator :
    CStarModuleUnitary A (InteriorTensorProduct (InteriorTensorProduct E φ) ψ)
      (InteriorTensorProduct E (rTensorAction φ ψ)) :=
  unitaryOfInner (preAssociator E φ ψ) (inner_preAssociator E φ ψ)
    (denseRange_preAssociator E φ ψ)

variable {E φ ψ}

@[simp] theorem associator_tmul_tmul (x : E) (y : F) (z : G) :
    associator E φ ψ (tmul _ ψ (tmul E φ x y) z) =
      tmul E (rTensorAction φ ψ) x (tmul F ψ y z) := by
  rw [associator, unitaryOfInner_tmul, preAssociator_ofTensor_tmul]
  simp [assocCreation, assocBilin]

@[simp] theorem associator_symm_tmul_tmul (x : E) (y : F) (z : G) :
    (associator E φ ψ).symm (tmul E (rTensorAction φ ψ) x (tmul F ψ y z)) =
      tmul _ ψ (tmul E φ x y) z :=
  (associator E φ ψ).symm_apply_eq.2 (associator_tmul_tmul x y z).symm

end Associator

section Naturality

variable {A B C E E' F F' G G' : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Cᵐᵒᵖ F'] [CStarModule Cᵐᵒᵖ F']
  [CompleteSpace F']
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [SMul A G'] [CStarModule A G']
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ F F} {φ' : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ F' F'}
  {ψ : C →⋆ₙₐ[ℂ] AdjointableMap A G G} {ψ' : C →⋆ₙₐ[ℂ] AdjointableMap A G' G'}

/-- The associativity unitary is natural in the first factor:
`(T ⊗ 1) ⊗ 1` corresponds to `T ⊗ 1`. -/
theorem associator_rTensor_rTensor [CompleteSpace E] [CompleteSpace E']
    (T : AdjointableMap Bᵐᵒᵖ E E')
    (w : InteriorTensorProduct (InteriorTensorProduct E φ) ψ) :
    associator E' φ ψ (rTensor ψ (rTensor φ T) w) =
      rTensor (rTensorAction φ ψ) T (associator E φ ψ w) := by
  have h : (associator E' φ ψ).toAdjointableMap.comp (rTensor ψ (rTensor φ T)) =
      (rTensor (rTensorAction φ ψ) T).comp (associator E φ ψ).toAdjointableMap :=
    AdjointableMap.toContinuousLinearMap_injective <| ext_tmul_tmul fun x y z ↦ by simp
  simpa using DFunLike.congr_fun h w

/-- The associativity unitary is natural in the second factor:
`(1 ⊗ S) ⊗ 1` corresponds to `1 ⊗ (S ⊗ 1)`. -/
theorem associator_rTensor_lTensor {S : AdjointableMap Cᵐᵒᵖ F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S)
    (w : InteriorTensorProduct (InteriorTensorProduct E φ) ψ) :
    associator E φ' ψ (rTensor ψ (lTensor E hS) w) =
      lTensor E (rTensor_comp_rTensorAction (ψ := ψ) hS) (associator E φ ψ w) := by
  have h : (associator E φ' ψ).toAdjointableMap.comp (rTensor ψ (lTensor E hS)) =
      (lTensor E (rTensor_comp_rTensorAction (ψ := ψ) hS)).comp
        (associator E φ ψ).toAdjointableMap :=
    AdjointableMap.toContinuousLinearMap_injective <| ext_tmul_tmul fun x y z ↦ by simp
  simpa using DFunLike.congr_fun h w

/-- The associativity unitary is natural in the third factor:
`1 ⊗ R` corresponds to `1 ⊗ (1 ⊗ R)`. -/
theorem associator_lTensor [CompleteSpace G] [CompleteSpace G'] {R : AdjointableMap A G G'}
    (hR : ∀ c, R.comp (ψ c) = (ψ' c).comp R)
    (w : InteriorTensorProduct (InteriorTensorProduct E φ) ψ) :
    associator E φ ψ' (lTensor (InteriorTensorProduct E φ) hR w) =
      lTensor E (lTensor_comp_rTensorAction (φ := φ) hR) (associator E φ ψ w) := by
  have h : (associator E φ ψ').toAdjointableMap.comp (lTensor (InteriorTensorProduct E φ) hR) =
      (lTensor E (lTensor_comp_rTensorAction (φ := φ) hR)).comp
        (associator E φ ψ).toAdjointableMap :=
    AdjointableMap.toContinuousLinearMap_injective <| ext_tmul_tmul fun x y z ↦ by simp
  simpa using DFunLike.congr_fun h w

end Naturality

section Intertwine

variable {A B C D F G H : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalNonAssocSemiring B] [DistribMulAction ℂ B] [Star B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Dᵐᵒᵖ G] [CStarModule Dᵐᵒᵖ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]
  (φ : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ F F) (ψ : C →⋆ₙₐ[ℂ] AdjointableMap Dᵐᵒᵖ G G)
  (χ : D →⋆ₙₐ[ℂ] AdjointableMap A H H)

/-- The associativity unitary `(F ⊗_C G) ⊗_D H ≅ F ⊗_C (G ⊗_D H)` intertwines the left actions
of `B`. -/
theorem _root_.NonUnitalStarAlgHom.associator_comp_rTensorAction (b : B) :
    (associator F ψ χ).toAdjointableMap.comp (rTensorAction (rTensorAction φ ψ) χ b) =
      (rTensorAction φ (rTensorAction ψ χ) b).comp (associator F ψ χ).toAdjointableMap :=
  AdjointableMap.ext fun w ↦ by
    simpa using associator_rTensor_rTensor (φ := ψ) (ψ := χ) (φ b) w

end Intertwine

section Pentagon

open NonUnitalStarAlgHom (associator_comp_rTensorAction)

variable {A B C D E F G H : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Dᵐᵒᵖ G] [CStarModule Dᵐᵒᵖ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ F F} {ψ : C →⋆ₙₐ[ℂ] AdjointableMap Dᵐᵒᵖ G G}
  {χ : D →⋆ₙₐ[ℂ] AdjointableMap A H H}

/-- **Pentagon coherence** for the associativity unitaries: the two ways from
`((E ⊗_B F) ⊗_C G) ⊗_D H` to `E ⊗_B (F ⊗_C (G ⊗_D H))` agree. -/
theorem associator_pentagon
    (w : InteriorTensorProduct
      (InteriorTensorProduct (InteriorTensorProduct E φ) ψ) χ) :
    lTensor E (associator_comp_rTensorAction φ ψ χ)
        (associator E (rTensorAction φ ψ) χ
          (rTensor χ (associator E φ ψ).toAdjointableMap w)) =
      associator E φ (rTensorAction ψ χ) (associator (InteriorTensorProduct E φ) ψ χ w) := by
  have h : (lTensor E (associator_comp_rTensorAction φ ψ χ)).toContinuousLinearMap ∘L
        (associator E (rTensorAction φ ψ) χ).toAdjointableMap.toContinuousLinearMap ∘L
          (rTensor χ (associator E φ ψ).toAdjointableMap).toContinuousLinearMap =
      (associator E φ (rTensorAction ψ χ)).toAdjointableMap.toContinuousLinearMap ∘L
        (associator (InteriorTensorProduct E φ) ψ χ).toAdjointableMap.toContinuousLinearMap := by
    refine ext_tmul_tmul fun v z u ↦ ?_
    refine induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, add_tmul, h₁, h₂]
    | tmul x y => simp
  simpa using DFunLike.congr_fun h w

end Pentagon

end InteriorTensorProduct

end TauCeti
