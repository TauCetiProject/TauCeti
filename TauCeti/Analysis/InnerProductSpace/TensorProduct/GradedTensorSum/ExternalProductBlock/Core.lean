/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.ExternalProductBlock
import TauCeti.Analysis.InnerProductSpace.LinearPMap.HermitianDilation.Core
import TauCeti.Analysis.InnerProductSpace.Spectral.BlockSum
import TauCeti.Topology.Algebra.Module.LinearPMap.Conj

/-!
# Tensor cores of the external product block

Under the even-odd splitting, a tensor of pairs contributes just the two diagonal
tensors to the even part. When the original tensors span a graph core, these pairs of
diagonal tensors therefore suffice for graph approximation in the external product
block of Atiyah and Singer, *The index of elliptic operators I*, §9, pp. 526–530.
-/

public section

noncomputable section

open UniformSpace TensorProduct LinearPMap
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ 𝕜 V₀ V₁ W₀ W₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁]
  {b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁))} {lam : ι → ℝ}
  {c : HilbertBasis κ 𝕜 (WithLp 2 (W₀ × W₁))} {mu : κ → ℝ}

/-- If tensors from two sets span a core for the graded tensor sum, their even components
span a core for its external product block. The grading conditions hold for eigenbases
of Hermitian dilations. -/
theorem hasCore_externalProductBlock [CompleteSpace V₀] [CompleteSpace V₁]
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 W₁) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j)
    {X : Set (WithLp 2 (V₀ × V₁))} {Y : Set (WithLp 2 (W₀ × W₁))}
    (h : (b.gradedTensorSum c lam mu
      ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).HasCore
        (Submodule.span 𝕜 (Set.image2 (fun x y ↦ ((x ⊗ₜ[𝕜] y : _ ⊗[𝕜] _) : Completion _))
          X Y))) :
    (b.externalProductBlock c lam mu).HasCore (Submodule.span 𝕜 (Set.image2
      (fun x y ↦ WithLp.toLp 2 (((x.fst ⊗ₜ[𝕜] y.fst : V₀ ⊗[𝕜] W₀) : Completion _),
        ((x.snd ⊗ₜ[𝕜] y.snd : V₁ ⊗[𝕜] W₁) : Completion _))) X Y)) := by
  let e := evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁
  have hc := h.conj e.toContinuousLinearEquiv
  have hd := (isSelfAdjoint_gradedTensorSum (c := c) (mu := mu)
    ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
    ContinuousLinearMap.withLpProdMap_id_neg_mul_self hΓb).isClosed.conj e.toContinuousLinearEquiv
  -- Both forgetful paths retain the same underlying linear equivalence.
  have he : e.toContinuousLinearEquiv.toLinearEquiv = e.toLinearEquiv := rfl
  rw [he] at hc hd
  rw [conj_gradedTensorSum_eq_hermitianDilation hΓb hΓ'c] at hc hd
  have hp := hc.fst_of_hermitianDilation hd
  rw [Submodule.map_span, Submodule.map_span, Set.image_image2, Set.image_image2] at hp
  simp only [e, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
    evenOddIsometryCompletion_coe_tmul] at hp
  -- The linear first projection of the split pair computes to its even component.
  exact hp

end HilbertBasis
