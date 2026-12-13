/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Basic
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GraphSpace

/-!
# The graph domain of the graded tensor sum

Let `A` and `B` be self-adjoint operators on Hilbert spaces `E` and `F` with Hilbert bases `b` and
`c` of eigenvectors, with real eigenvalues `λ i` and `μ j`, and let
`D = A ⊗ 1 + Γ ⊗ B` be their graded tensor sum on `E ⊗̂ F` (`HilbertBasis.gradedTensorSum`).
Write `G_A` and `G_B` for the graph spaces of `A` and `B`, with the graph inner products
(`LinearPMap.graphSpace`), and `A_fst : G_A → E`, `B_fst : G_B → F` for their inclusions
(`LinearPMap.graphFst`). This file identifies the domain of `D` with the intersection of the two
"partial graph spaces" `G_A ⊗̂ F` and `E ⊗̂ G_B`:

`u ∈ dom D ↔ u ∈ range (A_fst ⊗ 1) ∧ u ∈ range (1 ⊗ B_fst)`

(`HilbertBasis.mem_gradedTensorSum_domain_iff_mem_range_and_mem_range`), and compares the norms:
when `Γ` is a grading anticommuting with `A`, so that the cross terms of `‖D u‖²` cancel,
`‖x‖² + ‖y‖² = 2 ‖u‖² + ‖D u‖²` for the preimages `x ∈ G_A ⊗̂ F` and `y ∈ E ⊗̂ G_B` of `u`
(`HilbertBasis.norm_sq_add_norm_sq_eq_two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq`). So the
graph norm of `D` is equivalent to the norm of the intersection.

For first-order elliptic operators `A` and `B` on closed manifolds `X` and `Y`, whose graph spaces
are the Sobolev spaces `H¹(X)` and `H¹(Y)` with equivalent norms, these results identify the domain
of the product operator of Atiyah and Singer with the intersection
`(H¹(X) ⊗̂ L²(Y)) ∩ (L²(X) ⊗̂ H¹(Y))` of the two partial Sobolev spaces. This intersection is
expected to be the Sobolev space `H¹` of the product, but that comparison is not made here.

## Main results

* `HilbertBasis.mem_gradedTensorSum_domain_iff_mem_range_and_mem_range`: the domain of `D` is the
  intersection of `G_A ⊗̂ F` and `E ⊗̂ G_B`.
* `HilbertBasis.norm_sq_add_norm_sq_eq_two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq`: the norm
  identity `‖x‖² + ‖y‖² = 2 ‖u‖² + ‖D u‖²`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530, for the graded product `D_P ⊗ 1 + Γ ⊗ D_Q` of two elliptic operators.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §VIII.10 (tensor products of unbounded operators, defined on tensor products of
  their domains).
-/

public section

noncomputable section

open UniformSpace TensorProduct LinearPMap
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {b : HilbertBasis ι 𝕜 E} {c : HilbertBasis κ 𝕜 F} {lam : ι → ℝ} {mu : κ → ℝ}
  {Γ : E →L[𝕜] E} {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F}

/-- **The domain of `D = A ⊗ 1 + Γ ⊗ B`.** Let `A` and `B` be self-adjoint operators with Hilbert
bases `b` and `c` of eigenvectors, with real eigenvalues `λ i` and `μ j`. A vector `u` of `E ⊗̂ F`
lies in the domain of the graded tensor sum `D` if and only if it is the image of `G_A ⊗̂ F` under
the amplification of the inclusion `A_fst : G_A → E`, and the image of `E ⊗̂ G_B` under the
amplification of `B_fst : G_B → F`. -/
theorem mem_gradedTensorSum_domain_iff_mem_range_and_mem_range (hA : IsSelfAdjoint A)
    (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i) (hB : IsSelfAdjoint B)
    (hc : ∀ j, ∃ hj : c j ∈ B.domain, B ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    {u : Completion (E ⊗[𝕜] F)} :
    u ∈ (b.gradedTensorSum c lam mu Γ).domain ↔
      u ∈ Set.range (A.graphFst.rTensorCompletion F) ∧
        u ∈ Set.range (B.graphFst.lTensorCompletion E) := by
  obtain rfl := hA.eq_diagonalPMap hb
  obtain rfl := hB.eq_diagonalPMap hc
  rw [gradedTensorSum_domain, Submodule.mem_inf, b.mem_range_rTensorCompletion_graphFst_iff c,
    b.mem_range_lTensorCompletion_graphFst_iff c]

/-- **The graph norm of `D = A ⊗ 1 + Γ ⊗ B` in the partial graph spaces.** Let `A` and `B` be
self-adjoint operators with Hilbert bases `b` and `c` of eigenvectors, with real eigenvalues `λ i`
and `μ j`, and let `Γ` be a self-adjoint involution that only connects `b i` to basis vectors
`b k` with `λ k = -λ i`. If `x ∈ G_A ⊗̂ F` and `y ∈ E ⊗̂ G_B` both map to the vector `u` of the
domain of `D`, then `‖x‖² + ‖y‖² = 2 ‖u‖² + ‖D u‖²`. -/
theorem norm_sq_add_norm_sq_eq_two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq
    (hA : IsSelfAdjoint A) (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hB : IsSelfAdjoint B) (hc : ∀ j, ∃ hj : c j ∈ B.domain, B ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1)
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (u : (b.gradedTensorSum c lam mu Γ).domain) {x : Completion (A.graphSpace ⊗[𝕜] F)}
    {y : Completion (E ⊗[𝕜] B.graphSpace)} (hx : A.graphFst.rTensorCompletion F x = u)
    (hy : B.graphFst.lTensorCompletion E y = u) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 =
      2 * ‖(u : Completion (E ⊗[𝕜] F))‖ ^ 2 + ‖b.gradedTensorSum c lam mu Γ u‖ ^ 2 := by
  obtain rfl := hA.eq_diagonalPMap hb
  obtain rfl := hB.eq_diagonalPMap hc
  -- The second graph coordinates of `x` and `y` are `(A ⊗ 1) u` and `(1 ⊗ B) u`.
  have hx' := b.rTensorCompletion_graphFst_graphSnd_mem_graph_diagonalPMap_tensorProduct c _ x
  have hy' := b.lTensorCompletion_graphFst_graphSnd_mem_graph_diagonalPMap_tensorProduct c _ y
  rw [hx] at hx'
  rw [hy] at hy'
  rw [norm_gradedTensorSum_apply_sq hΓ hΓ2 hΓb, ((image_iff _).2 hx').symm,
    ((image_iff _).2 hy').symm,
    ← norm_rTensorCompletion_graphFst_sq_add_norm_rTensorCompletion_graphSnd_sq _ x,
    ← norm_lTensorCompletion_graphFst_sq_add_norm_lTensorCompletion_graphSnd_sq _ y, hx, hy]
  ring

end HilbertBasis
