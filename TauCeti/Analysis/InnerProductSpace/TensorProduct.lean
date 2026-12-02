/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Gram matrices of tensor products

The Gram matrix of the pairwise tensor products of two families is the Kronecker product of
their Gram matrices. In particular this holds for the tensor product of two bases.
-/

public section

open scoped Kronecker TensorProduct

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
