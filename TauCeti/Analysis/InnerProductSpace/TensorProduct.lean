/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Gram matrices of tensor products

The Gram matrix of the pairwise tensor products of two families is the Kronecker product of
their Gram matrices. In particular this holds for the tensor product of two bases.

Every element of `M ⊗[𝕜] V`, for a module `M` and an inner product space `V`, is a finite sum of
elementary tensors `m i ⊗ₜ e i` whose second factors form an orthonormal family
(`TensorProduct.exists_orthonormal_sum_tmul_eq`): expand the second factors of any finite
representation in an orthonormal basis of their span.
-/

public section

open scoped Kronecker TensorProduct InnerProductSpace

variable {𝕜 V W ι κ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

/-- The Gram matrix of the pairwise tensor products of two vector families. -/
theorem Matrix.gram_tensorProduct (v : ι → V) (w : κ → W) :
    Matrix.gram 𝕜 (fun p : ι × κ ↦ v p.1 ⊗ₜ[𝕜] w p.2) =
      Matrix.gram 𝕜 v ⊗ₖ Matrix.gram 𝕜 w := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.gram_apply, TensorProduct.inner_tmul, Matrix.kronecker_apply]

/-- The Gram matrix of a tensor product basis is the Kronecker product of the two Gram matrices. -/
theorem Module.Basis.gram_tensorProduct
    (b : Module.Basis ι 𝕜 V) (c : Module.Basis κ 𝕜 W) :
    Matrix.gram 𝕜 (b.tensorProduct c) = Matrix.gram 𝕜 b ⊗ₖ Matrix.gram 𝕜 c := by
  have h : (b.tensorProduct c : ι × κ → V ⊗[𝕜] W) =
      fun p ↦ b p.1 ⊗ₜ[𝕜] c p.2 :=
    funext fun p ↦ Module.Basis.tensorProduct_apply' b c p
  rw [h]
  exact Matrix.gram_tensorProduct b c

/-- Every element of `M ⊗[𝕜] V` is a finite sum of elementary tensors `m i ⊗ₜ e i` whose second
factors `e i` form an orthonormal family. -/
theorem TensorProduct.exists_orthonormal_sum_tmul_eq {M : Type*} [AddCommMonoid M] [Module 𝕜 M]
    (x : M ⊗[𝕜] V) :
    ∃ (n : ℕ) (m : Fin n → M) (e : Fin n → V), Orthonormal 𝕜 e ∧ x = ∑ i, m i ⊗ₜ[𝕜] e i := by
  classical
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset x
  -- An orthonormal basis of the span of the second factors.
  set W : Submodule 𝕜 V := Submodule.span 𝕜 (S.image Prod.snd : Set V)
  let b := stdOrthonormalBasis 𝕜 W
  have hexp (y : M × V) (hy : y ∈ S) : ∑ i, ⟪(b i : V), y.2⟫_𝕜 • (b i : V) = y.2 := by
    have hmem : y.2 ∈ W :=
      Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy))
    simpa only [Submodule.coe_inner, Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (b.sum_repr' ⟨y.2, hmem⟩)
  refine ⟨_, fun i ↦ ∑ y ∈ S, ⟪(b i : V), y.2⟫_𝕜 • y.1, fun i ↦ (b i : V),
    b.orthonormal.comp_linearIsometry W.subtypeₗᵢ, ?_⟩
  calc ∑ y ∈ S, y.1 ⊗ₜ[𝕜] y.2
      = ∑ y ∈ S, y.1 ⊗ₜ[𝕜] ∑ i, ⟪(b i : V), y.2⟫_𝕜 • (b i : V) :=
        Finset.sum_congr rfl fun y hy ↦ by rw [hexp y hy]
    _ = ∑ i, (∑ y ∈ S, ⟪(b i : V), y.2⟫_𝕜 • y.1) ⊗ₜ[𝕜] (b i : V) := by
        simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
        exact Finset.sum_comm
