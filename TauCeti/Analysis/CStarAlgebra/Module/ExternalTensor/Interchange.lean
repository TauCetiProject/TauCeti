/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.ExternalTensor.Map
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic
import TauCeti.Topology.Algebra.Module.Span

/-!
# Interchange of external and interior tensor products

Let `(F, φ)` be a `B`–`C` correspondence and `(F', φ')` a `B'`–`C'` correspondence. The external
tensor product `F ⊗ F'` is a `B ⊗min B'`–`C ⊗min C'` correspondence, and there is a module
unitary

`(E ⊗_B F) ⊗ (E' ⊗_B' F') ≅ (E ⊗ E') ⊗_(B ⊗min B') (F ⊗ F')`,

sending `(x ⊗ y) ⊗ (x' ⊗ y')` to `(x ⊗ x') ⊗ (y ⊗ y')`.

## Main declarations

* `TauCeti.ExternalTensorProduct.interchange`: the interchange unitary, with `interchange_tmul` and
  `interchange_symm_tmul`. The left action of `B ⊗min B'` on `F ⊗ F'` is
  `TauCeti.ExternalTensorProduct.leftAction φ φ'`.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 4.
* B. Blackadar, *K-Theory for Operator Algebras*, Section 14.5.
-/

public section

open MulOpposite
open scoped TensorProduct ComplexOrder

namespace TauCeti

namespace ExternalTensorProduct

variable {B B' C C' E E' F F' : Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NonUnitalCStarAlgebra C'] [PartialOrder C'] [StarOrderedRing C']
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul B'ᵐᵒᵖ E'] [CStarModule B'ᵐᵒᵖ E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul C'ᵐᵒᵖ F'] [CStarModule C'ᵐᵒᵖ F']
  [CompleteSpace F']
  [PartialOrder (MinTensorProduct B B')] [StarOrderedRing (MinTensorProduct B B')]
  [PartialOrder (MinTensorProduct C C')] [StarOrderedRing (MinTensorProduct C C')]

variable {φ : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ F F}
  {φ' : B' →⋆ₙₐ[ℂ] AdjointableMap C'ᵐᵒᵖ F' F'}

variable (E E' φ φ') in
/-- `(x ⊗ y) ⊗ (x' ⊗ y') ↦ (x ⊗ x') ⊗ (y ⊗ y')` on the algebraic tensor products. -/
private noncomputable def shuffle :
    (E ⊗[ℂ] F) ⊗[ℂ] (E' ⊗[ℂ] F') →ₗ[ℂ]
      InteriorTensorProduct (ExternalTensorProduct B B' E E') (leftAction φ φ') :=
  InteriorTensorProduct.ofTensor (ExternalTensorProduct B B' E E') (leftAction φ φ') ∘ₗ
    TensorProduct.map (ofTensor B B' E E') (ofTensor C C' F F') ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℂ E F E' F').toLinearMap

private theorem shuffle_tmul (x : E) (y : F) (x' : E') (y' : F') :
    shuffle E E' φ φ' ((x ⊗ₜ y) ⊗ₜ (x' ⊗ₜ y')) =
      InteriorTensorProduct.tmul (ExternalTensorProduct B B' E E') (leftAction φ φ')
        (tmul B B' x x') (tmul C C' y y') := by
  simp [shuffle]

private theorem inner_shuffle (s t : E ⊗[ℂ] F) (s' t' : E' ⊗[ℂ] F') :
    inner (MinTensorProduct C C')ᵐᵒᵖ (shuffle E E' φ φ' (s ⊗ₜ s'))
        (shuffle E E' φ φ' (t ⊗ₜ t')) =
      op (CStarTensorProduct.of (minCStarTensorNorm C C')
        (unop (inner Cᵐᵒᵖ (InteriorTensorProduct.ofTensor E φ s)
            (InteriorTensorProduct.ofTensor E φ t)) ⊗ₜ
          unop (inner C'ᵐᵒᵖ (InteriorTensorProduct.ofTensor E' φ' s')
            (InteriorTensorProduct.ofTensor E' φ' t')))) := by
  induction s using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ =>
    simp only [TensorProduct.add_tmul, map_add,
      PosSemidefCStarModule.inner_add_left, h₁, h₂, unop_add, op_add]
  | tmul x y =>
    induction s' using TensorProduct.inductionOn with
    | add s₁ s₂ h₁ h₂ =>
      simp only [TensorProduct.tmul_add, map_add,
        PosSemidefCStarModule.inner_add_left, h₁, h₂, unop_add, op_add]
    | tmul x' y' =>
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ =>
        simp only [TensorProduct.add_tmul, map_add,
          PosSemidefCStarModule.inner_add_right, h₁, h₂, unop_add, op_add]
      | tmul u v =>
        induction t' using TensorProduct.inductionOn with
        | add t₁ t₂ h₁ h₂ =>
          simp only [TensorProduct.tmul_add, map_add,
            PosSemidefCStarModule.inner_add_right, h₁, h₂, unop_add, op_add]
        | tmul u' v' => simp [shuffle_tmul, InteriorTensorProduct.inner_tmul_tmul]

private theorem norm_shuffle (s : E ⊗[ℂ] F) (s' : E' ⊗[ℂ] F') :
    ‖shuffle E E' φ φ' (s ⊗ₜ s')‖ =
      ‖InteriorTensorProduct.ofTensor E φ s‖ * ‖InteriorTensorProduct.ofTensor E' φ' s'‖ := by
  rw [← norm_tmul (B := C) (B' := C')]
  exact CStarModule.norm_eq_of_inner_self_eq (A := (MinTensorProduct C C')ᵐᵒᵖ)
    (by rw [inner_shuffle, inner_tmul_tmul])

variable (E E' φ φ') in
/-- The shuffle map as a bounded bilinear map of the algebraic interior tensor products. -/
private noncomputable def shufflePre :
    InteriorTensor.Pre E φ →L[ℂ] InteriorTensor.Pre E' φ' →L[ℂ]
      InteriorTensorProduct (ExternalTensorProduct B B' E E') (leftAction φ φ') :=
  LinearMap.mkContinuous₂ ((TensorProduct.curry (shuffle E E' φ φ')).compl₁₂
      (InteriorTensor.Pre.linearEquivTensor E φ).toLinearMap
      (InteriorTensor.Pre.linearEquivTensor E' φ').toLinearMap) 1
    fun ⟨s⟩ ⟨s'⟩ => by simp [norm_shuffle, InteriorTensorProduct.norm_ofTensor]

variable (E E' φ φ') in
/-- The shuffle map as a continuous bilinear map of the interior tensor products. -/
private noncomputable def shuffleCLM :
    InteriorTensorProduct E' φ' →L[ℂ] InteriorTensorProduct E φ →L[ℂ]
      InteriorTensorProduct (ExternalTensorProduct B B' E E') (leftAction φ φ') :=
  InteriorTensorProduct.liftCLM (InteriorTensorProduct.liftCLM (shufflePre E E' φ φ')).flip

private theorem shuffleCLM_ofTensor (s : E ⊗[ℂ] F) (s' : E' ⊗[ℂ] F') :
    shuffleCLM E E' φ φ' (InteriorTensorProduct.ofTensor E' φ' s')
      (InteriorTensorProduct.ofTensor E φ s) = shuffle E E' φ φ' (s ⊗ₜ s') := by
  simp [shuffleCLM, shufflePre]

private theorem inner_shuffleCLM (z w : InteriorTensorProduct E φ)
    (z' w' : InteriorTensorProduct E' φ') :
    inner (MinTensorProduct C C')ᵐᵒᵖ (shuffleCLM E E' φ φ' z' z) (shuffleCLM E E' φ φ' w' w) =
      inner (MinTensorProduct C C')ᵐᵒᵖ (tmul C C' z z') (tmul C C' w w') := by
  have hS : Continuous fun q : InteriorTensorProduct E φ × InteriorTensorProduct E' φ' =>
      shuffleCLM E E' φ φ' q.2 q.1 :=
    (shuffleCLM E E' φ φ').flip.continuous₂.congr fun _ => ContinuousLinearMap.flip_apply _ _ _
  have hT : Continuous fun q : InteriorTensorProduct E φ × InteriorTensorProduct E' φ' =>
      tmul C C' q.1 q.2 :=
    (tmulCLM C C' _ _).continuous₂.congr fun _ => tmulCLM_apply _ _
  refine ((InteriorTensorProduct.denseRange_ofTensor E φ).prodMap
    (InteriorTensorProduct.denseRange_ofTensor E' φ')).induction_on₂
    (p := fun q q' : InteriorTensorProduct E φ × InteriorTensorProduct E' φ' =>
      inner (MinTensorProduct C C')ᵐᵒᵖ (shuffleCLM E E' φ φ' q.2 q.1)
        (shuffleCLM E E' φ φ' q'.2 q'.1) =
      inner (MinTensorProduct C C')ᵐᵒᵖ (tmul C C' q.1 q.2) (tmul C C' q'.1 q'.2))
    (isClosed_eq
      ((CStarModule.continuous_inner (A := (MinTensorProduct C C')ᵐᵒᵖ)).comp
        ((hS.comp continuous_fst).prodMk (hS.comp continuous_snd)))
      ((CStarModule.continuous_inner (A := (MinTensorProduct C C')ᵐᵒᵖ)).comp
        ((hT.comp continuous_fst).prodMk (hT.comp continuous_snd))))
    (fun ⟨s, s'⟩ ⟨t, t'⟩ => ?_) (z, z') (w, w')
  simp only [Prod.map_apply, shuffleCLM_ofTensor, inner_shuffle, inner_tmul_tmul]

variable (E E' φ φ') in
/-- The shuffle map on the algebraic tensor product of the interior tensor products. -/
private noncomputable def interchangeAlg :
    InteriorTensorProduct E φ ⊗[ℂ] InteriorTensorProduct E' φ' →ₗ[ℂ]
      InteriorTensorProduct (ExternalTensorProduct B B' E E') (leftAction φ φ') :=
  TensorProduct.lift (shuffleCLM E E' φ φ').toLinearMap₁₂.flip

private theorem interchangeAlg_tmul (z : InteriorTensorProduct E φ)
    (z' : InteriorTensorProduct E' φ') :
    interchangeAlg E E' φ φ' (z ⊗ₜ z') = shuffleCLM E E' φ φ' z' z := by
  simp [interchangeAlg]

private theorem denseRange_interchangeAlg : DenseRange (interchangeAlg E E' φ φ') := by
  refine DenseRange.of_forall_isClosed_submodule_eq_top fun p hp hrange => ?_
  -- The elementary tensor as a bounded bilinear map, continuous in each variable.
  let T : ExternalTensorProduct B B' E E' →L[ℂ] ExternalTensorProduct C C' F F' →L[ℂ]
      InteriorTensorProduct (ExternalTensorProduct B B' E E') (leftAction φ φ') :=
    LinearMap.mkContinuous₂
      (TensorProduct.curry (InteriorTensorProduct.ofTensor _ (leftAction φ φ'))) 1
      fun z w => by simpa using InteriorTensorProduct.norm_tmul_le z w
  have hT (z : ExternalTensorProduct B B' E E') (w : ExternalTensorProduct C C' F F') :
      T z w = InteriorTensorProduct.tmul _ (leftAction φ φ') z w := by
    simp [T]
  have h₀ (x : E) (x' : E') (y : F) (y' : F') : T (tmul B B' x x') (tmul C C' y y') ∈ p := by
    have h := hrange (InteriorTensorProduct.tmul E φ x y ⊗ₜ InteriorTensorProduct.tmul E' φ' x' y')
    rw [hT]
    rwa [interchangeAlg_tmul, ← InteriorTensorProduct.ofTensor_tmul,
      ← InteriorTensorProduct.ofTensor_tmul, shuffleCLM_ofTensor, shuffle_tmul] at h
  have h₁ (y : F) (y' : F') (z : ExternalTensorProduct B B' E E') :
      T z (tmul C C' y y') ∈ p :=
    (T.flip (tmul C C' y y')).continuous.apply_mem_of_dense_span
      (Submodule.dense_iff_topologicalClosure_eq_top.2
        (topologicalClosure_span_range_tmul B B' E E')) hp
      (by rintro _ ⟨⟨x, x'⟩, rfl⟩; exact h₀ x x' y y') z
  have h₂ (z : ExternalTensorProduct B B' E E') (w : ExternalTensorProduct C C' F F') :
      T z w ∈ p :=
    (T z).continuous.apply_mem_of_dense_span
      (Submodule.dense_iff_topologicalClosure_eq_top.2
        (topologicalClosure_span_range_tmul C C' F F')) hp
      (by rintro _ ⟨⟨y, y'⟩, rfl⟩; exact h₁ y y' z) w
  rw [eq_top_iff, ← InteriorTensorProduct.topologicalClosure_span_range_tmul
    (ExternalTensorProduct B B' E E') (leftAction φ φ')]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hp
  rintro _ ⟨⟨z, w⟩, rfl⟩
  simpa only [hT, SetLike.mem_coe] using h₂ z w

variable (E E' φ φ') in
/-- **The interchange unitary**
`(E ⊗_B F) ⊗ (E' ⊗_B' F') ≅ (E ⊗ E') ⊗_(B ⊗min B') (F ⊗ F')`. -/
noncomputable def interchange :
    CStarModuleUnitary (MinTensorProduct C C')ᵐᵒᵖ
      (ExternalTensorProduct C C' (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ'))
      (InteriorTensorProduct (ExternalTensorProduct B B' E E') (leftAction φ φ')) :=
  unitaryOfInner (interchangeAlg E E' φ φ')
    (fun z w z' w' => by rw [interchangeAlg_tmul, interchangeAlg_tmul, inner_shuffleCLM])
    denseRange_interchangeAlg

/-- The interchange unitary regroups an elementary tensor by module:
`(x ⊗ y) ⊗ (x' ⊗ y') ↦ (x ⊗ x') ⊗ (y ⊗ y')`. -/
@[simp] theorem interchange_tmul (x : E) (y : F) (x' : E') (y' : F') :
    interchange E E' φ φ'
        (tmul C C' (InteriorTensorProduct.tmul E φ x y)
          (InteriorTensorProduct.tmul E' φ' x' y')) =
      InteriorTensorProduct.tmul (ExternalTensorProduct B B' E E') (leftAction φ φ')
        (tmul B B' x x') (tmul C C' y y') := by
  rw [interchange, unitaryOfInner_tmul, interchangeAlg_tmul,
    ← InteriorTensorProduct.ofTensor_tmul, ← InteriorTensorProduct.ofTensor_tmul,
    shuffleCLM_ofTensor, shuffle_tmul]

/-- The inverse of the interchange unitary: `(x ⊗ x') ⊗ (y ⊗ y') ↦ (x ⊗ y) ⊗ (x' ⊗ y')`. -/
@[simp] theorem interchange_symm_tmul (x : E) (y : F) (x' : E') (y' : F') :
    (interchange E E' φ φ').symm
        (InteriorTensorProduct.tmul (ExternalTensorProduct B B' E E') (leftAction φ φ')
          (tmul B B' x x') (tmul C C' y y')) =
      tmul C C' (InteriorTensorProduct.tmul E φ x y) (InteriorTensorProduct.tmul E' φ' x' y') := by
  rw [CStarModuleUnitary.symm_apply_eq, interchange_tmul]

end ExternalTensorProduct

end TauCeti
