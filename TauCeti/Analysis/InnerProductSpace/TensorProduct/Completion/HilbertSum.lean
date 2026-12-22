/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion

/-!
# Vector-valued `ℓ²` coordinates on completed Hilbert tensor products

Choosing a Hilbert basis `b` of `F` identifies the completed Hilbert tensor product
`Completion (E ⊗[𝕜] F)` isometrically with the vector-valued Hilbert sum `ℓ²(ι, E)`
(`HilbertBasis.tensorCompletionEquiv`), specialized to `ℓ²(ι, 𝕜)` in
`TensorProduct.lpTensorCompletionEquiv`, intertwining left-factor amplification `f ⊗ 1`
(`ContinuousLinearMap.rTensorCompletion`) with `lp.ampliation ι 2 f`.

## References

* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras*, Vol. I,
  Academic Press, 1983, §2.6.
* M. Reed, B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §II.4.
-/

public section

noncomputable section

open Filter UniformSpace TensorProduct
open scoped InnerProductSpace lp

variable {𝕜 E E' F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace HilbertBasis

section Coordinates

variable {ι : Type*}

variable (E) in
/-- The `i`-th fiberwise isometric embedding `x ↦ ↑(x ⊗ₜ b i)` of `E` into `Completion (E ⊗[𝕜] F)`
associated to a Hilbert basis `b` of `F`. -/
def tensorCompletionFiber (b : HilbertBasis ι 𝕜 F) (i : ι) :
    E →ₗᵢ[𝕜] Completion (E ⊗[𝕜] F) :=
  { ((tmulCLM 𝕜 E F).flip (b i)).toLinearMap with norm_map' x := by simp [b.orthonormal.1 i] }

@[simp]
theorem tensorCompletionFiber_apply (b : HilbertBasis ι 𝕜 F) (i : ι) (x : E) :
    b.tensorCompletionFiber E i x = (x ⊗ₜ[𝕜] b i : E ⊗[𝕜] F) :=
  tmulCLM_apply x (b i)

variable [CompleteSpace E] [CompleteSpace E']

variable (E) in
/-- For a Hilbert basis `b` of `F`, the fiberwise embeddings `x ↦ ↑(x ⊗ₜ b i)` exhibit
`Completion (E ⊗[𝕜] F)` as the Hilbert sum of `ι`-indexed copies of `E`. -/
theorem isHilbertSum_tensorCompletionFiber (b : HilbertBasis ι 𝕜 F) :
    IsHilbertSum 𝕜 (fun _ : ι ↦ E) (b.tensorCompletionFiber E) := by
  refine IsHilbertSum.mk (fun _ _ hij _ _ ↦ by simp [b.orthonormal.2 hij]) ?_
  rw [← dense_span_coe_tmul 𝕜 E F]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨⟨x, y⟩, rfl⟩
  dsimp only
  rw [← tmulCLM_apply]
  exact mem_closure_of_tendsto ((b.hasSum_repr y).mapL (tmulCLM 𝕜 E F x))
    (Eventually.of_forall fun _ ↦ sum_mem fun i _ ↦
      Submodule.mem_iSup_of_mem i ⟨b.repr y i • x, by simp⟩)

variable (E) in
/-- **Vector-valued `ℓ²` identification of a completed tensor product.** A Hilbert basis `b` of `F`
identifies `Completion (E ⊗[𝕜] F)` isometrically with `ℓ²(ι, E)`, sending `(x ⊗ₜ y : E ⊗[𝕜] F)` to
the sequence `i ↦ ⟪b i, y⟫ • x`. -/
def tensorCompletionEquiv (b : HilbertBasis ι 𝕜 F) :
    Completion (E ⊗[𝕜] F) ≃ₗᵢ[𝕜] ℓ²(ι, E) :=
  (b.isHilbertSum_tensorCompletionFiber E).linearIsometryEquiv

@[simp]
theorem tensorCompletionEquiv_symm_single [DecidableEq ι] (b : HilbertBasis ι 𝕜 F) (i : ι)
    (x : E) : (b.tensorCompletionEquiv E).symm (lp.single 2 i x) = (x ⊗ₜ[𝕜] b i : E ⊗[𝕜] F) :=
  ((b.isHilbertSum_tensorCompletionFiber E).linearIsometryEquiv_symm_apply_single x).trans
    (b.tensorCompletionFiber_apply i x)

@[simp]
theorem tensorCompletionEquiv_tmul_apply (b : HilbertBasis ι 𝕜 F) (x : E) (y : F) (i : ι) :
    b.tensorCompletionEquiv E (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) i = b.repr y i • x := by
  classical
  refine ext_inner_left 𝕜 fun z ↦ ?_
  calc ⟪z, b.tensorCompletionEquiv E (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) i⟫_𝕜
      = ⟪lp.single 2 i z, b.tensorCompletionEquiv E (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F)⟫_𝕜 :=
        (lp.inner_single_left (G := fun _ : ι ↦ E) i z _).symm
    _ = ⟪(b.tensorCompletionEquiv E).symm (lp.single 2 i z), (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F)⟫_𝕜 :=
        ((b.tensorCompletionEquiv E).symm.inner_map_eq_flip (lp.single 2 i z) _).symm
    _ = ⟪z, b.repr y i • x⟫_𝕜 := by
        rw [tensorCompletionEquiv_symm_single, Completion.inner_coe, inner_tmul,
          b.repr_apply_apply, inner_smul_right, mul_comm]

/-- Under `HilbertBasis.tensorCompletionEquiv`, left-factor amplification `f.rTensorCompletion F`
(`f ⊗ 1`) becomes the Hilbert-sum ampliation `lp.ampliation ι 2 f`. -/
theorem tensorCompletionEquiv_comp_rTensorCompletion (b : HilbertBasis ι 𝕜 F) (f : E →L[𝕜] E') :
    (b.tensorCompletionEquiv E' : _ →L[𝕜] _) ∘L f.rTensorCompletion F =
      lp.ampliation ι 2 f ∘L (b.tensorCompletionEquiv E : _ →L[𝕜] _) :=
  completion_ext fun _ _ ↦ by ext; simp

end Coordinates

end HilbertBasis

namespace TensorProduct

section lpTensor

/-- Canonical isometric identification `Completion (E ⊗[𝕜] ℓ²(ι, 𝕜)) ≃ₗᵢ[𝕜] ℓ²(ι, E)` for a
Hilbert space `E` and any index type `ι`. -/
def lpTensorCompletionEquiv (𝕜 ι E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] : Completion (E ⊗[𝕜] ℓ²(ι, 𝕜)) ≃ₗᵢ[𝕜] ℓ²(ι, E) :=
  (HilbertBasis.ofRepr (.refl 𝕜 ℓ²(ι, 𝕜))).tensorCompletionEquiv E

variable {ι : Type*} [CompleteSpace E] [CompleteSpace F]

@[simp]
theorem lpTensorCompletionEquiv_tmul_apply (x : E) (ξ : ℓ²(ι, 𝕜)) (i : ι) :
    lpTensorCompletionEquiv 𝕜 ι E (x ⊗ₜ[𝕜] ξ : E ⊗[𝕜] ℓ²(ι, 𝕜)) i = ξ i • x :=
  (HilbertBasis.ofRepr (.refl 𝕜 ℓ²(ι, 𝕜))).tensorCompletionEquiv_tmul_apply x ξ i

@[simp]
theorem lpTensorCompletionEquiv_symm_single [DecidableEq ι] (i : ι) (x : E) :
    (lpTensorCompletionEquiv 𝕜 ι E).symm (lp.single 2 i x) =
      (x ⊗ₜ[𝕜] lp.single 2 i (1 : 𝕜) : E ⊗[𝕜] ℓ²(ι, 𝕜)) := by
  rw [lpTensorCompletionEquiv, HilbertBasis.tensorCompletionEquiv_symm_single]
  congr 2
  exact (HilbertBasis.ofRepr (.refl 𝕜 ℓ²(ι, 𝕜))).repr_self i

theorem lpTensorCompletionEquiv_comp_rTensorCompletion (f : E →L[𝕜] F) :
    (lpTensorCompletionEquiv 𝕜 ι F : _ →L[𝕜] _) ∘L f.rTensorCompletion ℓ²(ι, 𝕜) =
      lp.ampliation ι 2 f ∘L (lpTensorCompletionEquiv 𝕜 ι E : _ →L[𝕜] _) :=
  (HilbertBasis.ofRepr (.refl 𝕜 ℓ²(ι, 𝕜))).tensorCompletionEquiv_comp_rTensorCompletion f

end lpTensor

end TensorProduct
