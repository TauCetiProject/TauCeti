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

* `TauCeti.ExternalTensorProduct.leftAction φ φ'`: the left action of `B ⊗min B'` on `F ⊗ F'`.
* `TauCeti.ExternalTensorProduct.interchange`: the interchange unitary, with `interchange_tmul`.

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

/-- The left action of `B ⊗min B'` on the external tensor product `F ⊗ F'` of a `B`–`C`
correspondence `(F, φ)` and a `B'`–`C'` correspondence `(F', φ')`. -/
noncomputable def leftAction (φ : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ F F)
    (φ' : B' →⋆ₙₐ[ℂ] AdjointableMap C'ᵐᵒᵖ F' F') :
    MinTensorProduct B B' →⋆ₙₐ[ℂ] AdjointableMap (MinTensorProduct C C')ᵐᵒᵖ
      (ExternalTensorProduct C C' F F') (ExternalTensorProduct C C' F F') :=
  (endStarHom C C' F F').comp (MinTensorProduct.map φ φ')

variable {φ : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ F F}
  {φ' : B' →⋆ₙₐ[ℂ] AdjointableMap C'ᵐᵒᵖ F' F'}

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder B'] [StarOrderedRing B']
  [PartialOrder (MinTensorProduct B B')] [StarOrderedRing (MinTensorProduct B B')] in
theorem leftAction_of_tmul (b : B) (b' : B') :
    leftAction φ φ' (CStarTensorProduct.of (minCStarTensorNorm B B') (b ⊗ₜ b')) =
      map (φ b) (φ' b') := by
  rw [leftAction, NonUnitalStarAlgHom.comp_apply, MinTensorProduct.map_of_tmul,
    endStarHom_of_tmul]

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
        | tmul u' v' =>
          rw [shuffle_tmul, shuffle_tmul, InteriorTensorProduct.inner_tmul_tmul,
            inner_tmul_tmul, unop_op, leftAction_of_tmul, map_tmul, inner_tmul_tmul,
            InteriorTensorProduct.ofTensor_tmul, InteriorTensorProduct.ofTensor_tmul,
            InteriorTensorProduct.ofTensor_tmul, InteriorTensorProduct.ofTensor_tmul,
            InteriorTensorProduct.inner_tmul_tmul, InteriorTensorProduct.inner_tmul_tmul]

private theorem norm_shuffle (s : E ⊗[ℂ] F) (s' : E' ⊗[ℂ] F') :
    ‖shuffle E E' φ φ' (s ⊗ₜ s')‖ =
      ‖InteriorTensorProduct.ofTensor E φ s‖ * ‖InteriorTensorProduct.ofTensor E' φ' s'‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have h (X : InteriorTensorProduct E φ) : ‖inner Cᵐᵒᵖ X X‖ = ‖X‖ ^ 2 :=
    (CStarModule.norm_sq_eq Cᵐᵒᵖ (x := X)).symm
  have h' (X : InteriorTensorProduct E' φ') : ‖inner C'ᵐᵒᵖ X X‖ = ‖X‖ ^ 2 :=
    (CStarModule.norm_sq_eq C'ᵐᵒᵖ (x := X)).symm
  rw [CStarModule.norm_sq_eq (MinTensorProduct C C')ᵐᵒᵖ, inner_shuffle, norm_op,
    MinTensorProduct.norm_of_tmul, norm_unop, norm_unop, mul_pow, h, h']

variable (E E' φ φ') in
/-- The shuffle map, extended in its first argument. -/
private noncomputable def shuffleRight :
    E' ⊗[ℂ] F' →ₗ[ℂ] InteriorTensorProduct E φ →L[ℂ]
      InteriorTensorProduct (ExternalTensorProduct B B' E E') (leftAction φ φ') :=
  let g (s' : E' ⊗[ℂ] F') := (shuffle E E' φ φ').comp
    ((TensorProduct.mk ℂ (E ⊗[ℂ] F) (E' ⊗[ℂ] F')).flip s')
  let e := InteriorTensorProduct.ofTensor E φ
  have hd : DenseRange e := InteriorTensorProduct.denseRange_ofTensor E φ
  have hb (s' : E' ⊗[ℂ] F') : ∃ c : ℝ, ∀ s, ‖g s' s‖ ≤ c * ‖e s‖ :=
    ⟨‖InteriorTensorProduct.ofTensor E' φ' s'‖, fun s => by
      rw [mul_comm]
      exact (norm_shuffle s s').le⟩
  have happ (s' : E' ⊗[ℂ] F') (s : E ⊗[ℂ] F) :
      (g s').extendOfNorm e (e s) = shuffle E E' φ φ' (s ⊗ₜ s') :=
    LinearMap.extendOfNorm_eq hd (hb s') s
  { toFun := fun s' => (g s').extendOfNorm e
    map_add' := fun a b => ContinuousLinearMap.coeFn_injective <|
      hd.equalizer (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) <|
        funext fun s => by
          simp only [Function.comp_apply, add_apply, happ,
            TensorProduct.tmul_add, map_add]
    map_smul' := fun c a => ContinuousLinearMap.coeFn_injective <|
      hd.equalizer (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) <|
        funext fun s => by
          simp only [Function.comp_apply, RingHom.id_apply, smul_apply, happ,
            TensorProduct.tmul_smul, map_smul] }

private theorem shuffleRight_apply (s : E ⊗[ℂ] F) (s' : E' ⊗[ℂ] F') :
    shuffleRight E E' φ φ' s' (InteriorTensorProduct.ofTensor E φ s) =
      shuffle E E' φ φ' (s ⊗ₜ s') :=
  LinearMap.extendOfNorm_eq (InteriorTensorProduct.denseRange_ofTensor E φ)
    ⟨‖InteriorTensorProduct.ofTensor E' φ' s'‖, fun t => by
      rw [mul_comm]
      exact (norm_shuffle t s').le⟩ s

private theorem norm_shuffleRight_le (s' : E' ⊗[ℂ] F') :
    ‖shuffleRight E E' φ φ' s'‖ ≤ 1 * ‖InteriorTensorProduct.ofTensor E' φ' s'‖ := by
  rw [one_mul]
  exact LinearMap.opNorm_extendOfNorm_le (InteriorTensorProduct.denseRange_ofTensor E φ)
    (norm_nonneg _) fun t => by
      rw [mul_comm]
      exact (norm_shuffle t s').le

variable (E E' φ φ') in
/-- The shuffle map as a continuous bilinear map of the interior tensor products. -/
private noncomputable def shuffleCLM :
    InteriorTensorProduct E' φ' →L[ℂ] InteriorTensorProduct E φ →L[ℂ]
      InteriorTensorProduct (ExternalTensorProduct B B' E E') (leftAction φ φ') :=
  (shuffleRight E E' φ φ').extendOfNorm (InteriorTensorProduct.ofTensor E' φ')

private theorem shuffleCLM_ofTensor (s : E ⊗[ℂ] F) (s' : E' ⊗[ℂ] F') :
    shuffleCLM E E' φ φ' (InteriorTensorProduct.ofTensor E' φ' s')
      (InteriorTensorProduct.ofTensor E φ s) = shuffle E E' φ φ' (s ⊗ₜ s') := by
  have h : ∃ c : ℝ, ∀ t', ‖shuffleRight E E' φ φ' t'‖ ≤
      c * ‖InteriorTensorProduct.ofTensor E' φ' t'‖ :=
    ⟨1, fun t' => norm_shuffleRight_le (E := E) (φ := φ) t'⟩
  rw [shuffleCLM, LinearMap.extendOfNorm_eq
    (InteriorTensorProduct.denseRange_ofTensor E' φ') h, shuffleRight_apply]

private theorem inner_shuffleCLM (z w : InteriorTensorProduct E φ)
    (z' w' : InteriorTensorProduct E' φ') :
    inner (MinTensorProduct C C')ᵐᵒᵖ (shuffleCLM E E' φ φ' z' z) (shuffleCLM E E' φ φ' w' w) =
      inner (MinTensorProduct C C')ᵐᵒᵖ (tmul C C' z z') (tmul C C' w w') := by
  have hG := CStarModule.continuous_inner (A := (MinTensorProduct C C')ᵐᵒᵖ)
    (E := InteriorTensorProduct (ExternalTensorProduct B B' E E') (leftAction φ φ'))
  have hX := CStarModule.continuous_inner (A := (MinTensorProduct C C')ᵐᵒᵖ)
    (E := ExternalTensorProduct C C' (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ'))
  have hS₁ (a : InteriorTensorProduct E' φ') :
      Continuous fun b => shuffleCLM E E' φ φ' a b :=
    (shuffleCLM E E' φ φ' a).continuous
  have hS₂ (b : InteriorTensorProduct E φ) : Continuous fun a => shuffleCLM E E' φ φ' a b :=
    ((shuffleCLM E E' φ φ').flip b).continuous
  have hT₁ (a : InteriorTensorProduct E' φ') : Continuous fun b : InteriorTensorProduct E φ =>
      tmul C C' b a :=
    ((tmulCLM C C' (InteriorTensorProduct E φ)
        (InteriorTensorProduct E' φ')).flip a).continuous.congr fun b => by
      rw [ContinuousLinearMap.flip_apply, tmulCLM_apply]
  have hT₂ (b : InteriorTensorProduct E φ) : Continuous fun a : InteriorTensorProduct E' φ' =>
      tmul C C' b a :=
    (tmulCLM C C' (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ') b).continuous.congr
      fun a => tmulCLM_apply b a
  refine InteriorTensorProduct.induction_on z (isClosed_eq
    (hG.comp ((hS₁ z').prodMk continuous_const))
    (hX.comp ((hT₁ z').prodMk continuous_const))) fun s => ?_
  refine InteriorTensorProduct.induction_on w (isClosed_eq
    (hG.comp (continuous_const.prodMk (hS₁ w')))
    (hX.comp (continuous_const.prodMk (hT₁ w')))) fun t => ?_
  refine InteriorTensorProduct.induction_on z' (isClosed_eq
    (hG.comp ((hS₂ _).prodMk continuous_const))
    (hX.comp ((hT₂ _).prodMk continuous_const))) fun s' => ?_
  refine InteriorTensorProduct.induction_on w' (isClosed_eq
    (hG.comp (continuous_const.prodMk (hS₂ _)))
    (hX.comp (continuous_const.prodMk (hT₂ _)))) fun t' => ?_
  rw [shuffleCLM_ofTensor, shuffleCLM_ofTensor, inner_shuffle, inner_tmul_tmul]

variable (E E' φ φ') in
/-- The shuffle map on the algebraic tensor product of the interior tensor products. -/
private noncomputable def interchangeAlg :
    InteriorTensorProduct E φ ⊗[ℂ] InteriorTensorProduct E' φ' →ₗ[ℂ]
      InteriorTensorProduct (ExternalTensorProduct B B' E E') (leftAction φ φ') :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun z z' => shuffleCLM E E' φ φ' z' z)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)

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
      (LinearMap.mk₂ ℂ (InteriorTensorProduct.tmul (ExternalTensorProduct B B' E E')
          (leftAction φ φ'))
        InteriorTensorProduct.add_tmul
        (fun c z w => (InteriorTensorProduct.smul_tmul' c z w).symm)
        InteriorTensorProduct.tmul_add
        (fun c z w => InteriorTensorProduct.tmul_smul c z w))
      1 fun z w => by simpa using InteriorTensorProduct.norm_tmul_le z w
  have h₀ (x : E) (x' : E') (y : F) (y' : F') : T (tmul B B' x x') (tmul C C' y y') ∈ p := by
    have h := hrange (InteriorTensorProduct.tmul E φ x y ⊗ₜ InteriorTensorProduct.tmul E' φ' x' y')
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
  exact h₂ z w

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

@[simp] theorem interchange_tmul (x : E) (y : F) (x' : E') (y' : F') :
    interchange E E' φ φ'
        (tmul C C' (InteriorTensorProduct.tmul E φ x y)
          (InteriorTensorProduct.tmul E' φ' x' y')) =
      InteriorTensorProduct.tmul (ExternalTensorProduct B B' E E') (leftAction φ φ')
        (tmul B B' x x') (tmul C C' y y') := by
  rw [interchange, unitaryOfInner_tmul, interchangeAlg_tmul,
    ← InteriorTensorProduct.ofTensor_tmul, ← InteriorTensorProduct.ofTensor_tmul,
    shuffleCLM_ofTensor, shuffle_tmul]

end ExternalTensorProduct

end TauCeti
