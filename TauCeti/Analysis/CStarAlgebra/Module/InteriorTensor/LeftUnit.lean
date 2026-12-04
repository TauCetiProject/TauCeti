/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Self
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary

/-!
# The left unit unitary `B ⊗_B F ≅ F`

Let `(F, φ)` be a Hilbert `A`-module with a left action `φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F`, and
regard `B` as a right Hilbert `B`-module over itself (`CStarModule.instMulOpposite`). The map
`b ⊗ y ↦ φ b y` preserves inner products, `⟨b ⊗ y, b' ⊗ y'⟩ = ⟨y, φ (b* b') y'⟩ = ⟨φ b y, φ b' y'⟩`,
so it is an isometry of the interior tensor product `B ⊗_B F` into `F`. When the action is
nondegenerate, that is, the span of the `φ b y` is dense in `F`, it is onto, and `B ⊗_B F ≅ F` as
Hilbert `A`-modules (Raeburn–Williams, Chapter 2). For the zero action, `B ⊗_B F` is the zero
module, so nondegeneracy cannot be dropped.

## Main declarations

* `TauCeti.InteriorTensor.leftUnitor`: `b ⊗ y ↦ φ b y` on the algebraic tensor product, with
  `innerForm_eq_inner_leftUnitor`.
* `TauCeti.InteriorTensorProduct.leftUnitor φ hφ : CStarModuleUnitary A (B ⊗_B F) F` for a
  nondegenerate action, with `leftUnitor_ofTensor` and `leftUnitor_tmul`.
* `TauCeti.InteriorTensorProduct.subsingleton_zero`: for the zero action, `B ⊗_B F` is zero.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open MulOpposite TensorProduct

namespace TauCeti

variable {A B F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

namespace InteriorTensor

/-- The map `b ⊗ y ↦ φ b y` from the algebraic tensor product `B ⊗[ℂ] F` to `F`. -/
noncomputable def leftUnitor (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F) : B ⊗[ℂ] F →ₗ[ℂ] F :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun b y => φ b y)
    (fun b₁ b₂ y => by rw [map_add, add_apply])
    (fun c b y => by rw [map_smul, smul_apply])
    (fun b y₁ y₂ => map_add (φ b) y₁ y₂)
    (fun c b y => map_smul (φ b) c y)

omit [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
@[simp] theorem leftUnitor_tmul (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F) (b : B) (y : F) :
    leftUnitor φ (b ⊗ₜ y) = φ b y := by
  simp [leftUnitor]

omit [StarOrderedRing A] in
/-- The form of `B ⊗_B F` is the inner product of `F` transported along `b ⊗ y ↦ φ b y`:
`⟨b ⊗ y, b' ⊗ y'⟩ = ⟨y, φ (b* b') y'⟩ = ⟨φ b y, φ b' y'⟩`. -/
theorem innerForm_eq_inner_leftUnitor (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F) (t t' : B ⊗[ℂ] F) :
    innerForm φ t t' = inner A (leftUnitor φ t) (leftUnitor φ t') := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, CStarModule.inner_add_left]
  | tmul b y =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, CStarModule.inner_add_right]
    | tmul b' y' =>
      rw [innerForm_tmul_tmul, leftUnitor_tmul, leftUnitor_tmul,
        AdjointableMap.inner_map_apply_left]
      simp [AdjointableMap.mul_def, CStarModule.unop_inner_mulOpposite]

end InteriorTensor

open InteriorTensor

namespace InteriorTensorProduct

/-- `b ⊗ y ↦ φ b y` on the algebraic interior tensor product, an isometry. -/
private noncomputable def preLeftUnitor (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F) :
    Pre B φ →L[ℂ] F :=
  LinearMap.mkContinuous (leftUnitor φ ∘ₗ (Pre.linearEquivTensor B φ).toLinearMap) 1
    fun t => by
      rw [one_mul, PosSemidefCStarModule.norm_eq_sqrt_norm_inner_self (A := A) t,
        Pre.inner_def, innerForm_eq_inner_leftUnitor,
        ← CStarModule.norm_eq_sqrt_norm_inner_self (A := A)]
      simp

variable [CompleteSpace F] (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F)

/-- `b ⊗ y ↦ φ b y` on `B ⊗_B F`, as a continuous linear map. -/
private noncomputable def leftUnitorCLM : InteriorTensorProduct B φ →L[ℂ] F :=
  liftCLM (preLeftUnitor φ)

private theorem leftUnitorCLM_ofTensor (t : B ⊗[ℂ] F) :
    leftUnitorCLM φ (ofTensor B φ t) = leftUnitor φ t := by
  simp [leftUnitorCLM, preLeftUnitor]

private theorem inner_leftUnitorCLM (z w : InteriorTensorProduct B φ) :
    inner A (leftUnitorCLM φ z) (leftUnitorCLM φ w) = inner A z w := by
  have hc₁ := CStarModule.continuous_inner (A := A) (E := F)
  have hc₂ := CStarModule.continuous_inner (A := A) (E := InteriorTensorProduct B φ)
  refine induction_on z (isClosed_eq (hc₁.comp (((leftUnitorCLM φ).continuous.prodMk
    continuous_const))) (hc₂.comp (continuous_id.prodMk continuous_const))) fun t => ?_
  refine induction_on w (isClosed_eq (hc₁.comp (continuous_const.prodMk
    (leftUnitorCLM φ).continuous)) (hc₂.comp (continuous_const.prodMk continuous_id))) fun t' => ?_
  rw [leftUnitorCLM_ofTensor, leftUnitorCLM_ofTensor, inner_ofTensor_ofTensor,
    innerForm_eq_inner_leftUnitor]

private theorem leftUnitorCLM_surjective
    (hφ : (Submodule.span ℂ (Set.range fun p : B × F => φ p.1 p.2)).topologicalClosure = ⊤) :
    Function.Surjective (leftUnitorCLM φ) := by
  have hiso : Isometry (leftUnitorCLM φ) :=
    AddMonoidHomClass.isometry_of_norm _ fun z =>
      (CStarModule.norm_eq_of_inner_self_eq (A := A) (inner_leftUnitorCLM φ z z).symm).symm
  let R := LinearMap.range ((leftUnitorCLM φ : InteriorTensorProduct B φ →L[ℂ] F) :
    InteriorTensorProduct B φ →ₗ[ℂ] F)
  have hclosed : IsClosed (R : Set F) := by
    simpa [R, LinearMap.coe_range] using hiso.isClosedEmbedding.isClosed_range
  have hspan : Submodule.span ℂ (Set.range fun p : B × F => φ p.1 p.2) ≤ R := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨b, y⟩, rfl⟩
    exact ⟨ofTensor B φ (b ⊗ₜ y), by
      simp only [ContinuousLinearMap.coe_coe, leftUnitorCLM_ofTensor, leftUnitor_tmul]⟩
  intro y
  have hy : y ∈ (Submodule.span ℂ (Set.range fun p : B × F => φ p.1 p.2)).topologicalClosure := by
    rw [hφ]; trivial
  obtain ⟨z, hz⟩ := Submodule.topologicalClosure_minimal _ hspan hclosed hy
  exact ⟨z, hz⟩

/-- **The left unit unitary** `B ⊗_B F ≅ F`, `b ⊗ y ↦ φ b y`, for a nondegenerate left action
`φ` of `B` on a Hilbert `A`-module `F`. -/
noncomputable def leftUnitor
    (hφ : (Submodule.span ℂ (Set.range fun p : B × F => φ p.1 p.2)).topologicalClosure = ⊤) :
    CStarModuleUnitary A (InteriorTensorProduct B φ) F :=
  CStarModuleUnitary.ofSurjective (leftUnitorCLM φ) (leftUnitorCLM_surjective φ hφ)
    (inner_leftUnitorCLM φ)

/-- On the algebraic tensor product, the left unit unitary is `InteriorTensor.leftUnitor`. -/
@[simp] theorem leftUnitor_ofTensor
    (hφ : (Submodule.span ℂ (Set.range fun p : B × F => φ p.1 p.2)).topologicalClosure = ⊤)
    (t : B ⊗[ℂ] F) :
    leftUnitor φ hφ (ofTensor B φ t) = InteriorTensor.leftUnitor φ t := by
  rw [leftUnitor, CStarModuleUnitary.ofSurjective_apply, leftUnitorCLM_ofTensor]

@[simp] theorem leftUnitor_tmul
    (hφ : (Submodule.span ℂ (Set.range fun p : B × F => φ p.1 p.2)).topologicalClosure = ⊤)
    (b : B) (y : F) :
    leftUnitor φ hφ (tmul B φ b y) = φ b y := by
  rw [← ofTensor_tmul, leftUnitor_ofTensor, InteriorTensor.leftUnitor_tmul]

omit [CompleteSpace F] in
/-- For the zero action, `B ⊗_B F` is the zero module: every inner product of elementary tensors
vanishes. So the left unit unitary needs nondegeneracy. -/
theorem subsingleton_zero : Subsingleton (InteriorTensorProduct B (0 : B →⋆ₙₐ[ℂ]
    AdjointableMap A F F)) := by
  refine ⟨fun z w => ?_⟩
  have h0 : ∀ z : InteriorTensorProduct B (0 : B →⋆ₙₐ[ℂ] AdjointableMap A F F), z = 0 := by
    intro z
    refine induction_on z (isClosed_eq continuous_id continuous_const) fun t => ?_
    rw [ofTensor_eq_zero_iff, innerForm_eq_inner_leftUnitor]
    have : InteriorTensor.leftUnitor (0 : B →⋆ₙₐ[ℂ] AdjointableMap A F F) = 0 :=
      TensorProduct.ext' fun _ _ => by simp
    simp [this]
  rw [h0 z, h0 w]

end InteriorTensorProduct

end TauCeti
