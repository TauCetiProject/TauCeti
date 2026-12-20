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
graph norm of `D` is equivalent to the norm of the intersection. The same holds, up to constants,
when `G_A` and `G_B` are replaced by spaces `X ≃ G_A` and `Y ≃ G_B` isomorphic to them, such as
Sobolev spaces: the norms of preimages `x ∈ X ⊗̂ F` and `y ∈ E ⊗̂ Y` of `u` are bounded by the graph
norm of `D`, and conversely, with constants given by the norms of the isomorphisms and of their
inverses
(`HilbertBasis.norm_sq_add_norm_sq_le_mul_two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq`,
`HilbertBasis.two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq_le_mul_norm_sq_add_norm_sq`,
`HilbertBasis.exists_pos_forall_norm_sq_add_norm_sq_le_and_le`).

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
* `HilbertBasis.norm_sq_add_norm_sq_le_mul_two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq` and
  `HilbertBasis.two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq_le_mul_norm_sq_add_norm_sq`: the
  comparison of norms in models `X ≃ G_A` and `Y ≃ G_B` of the graph spaces, and
  `HilbertBasis.exists_pos_forall_norm_sq_add_norm_sq_le_and_le`, both bounds with one constant.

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

section Model

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [NormedAddCommGroup Y]
  [InnerProductSpace 𝕜 Y]

omit [CompleteSpace E] [CompleteSpace F] in
/-- `‖(f ⊗ 1) w‖ ≤ ‖f‖ ‖w‖`. This is stated for abstract spaces `G` and `G'`, rather than applied to
the operator norm of `f ⊗ 1` directly: when `G` or `G'` is a graph space, instance search does not
find the operator norm on the maps between the completed tensor products. -/
private theorem norm_rTensorCompletion_apply_le {G G' : Type*} [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 G] [NormedAddCommGroup G'] [InnerProductSpace 𝕜 G'] (f : G →L[𝕜] G')
    (w : Completion (G ⊗[𝕜] F)) : ‖f.rTensorCompletion F w‖ ≤ ‖f‖ * ‖w‖ :=
  ((f.rTensorCompletion F).le_opNorm w).trans
    (by gcongr; exact ContinuousLinearMap.norm_rTensorCompletion_le f)

omit [CompleteSpace E] [CompleteSpace F] in
/-- `‖(1 ⊗ g) w‖ ≤ ‖g‖ ‖w‖`, stated for abstract spaces `G` and `G'` as
`norm_rTensorCompletion_apply_le` is. -/
private theorem norm_lTensorCompletion_apply_le {G G' : Type*} [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 G] [NormedAddCommGroup G'] [InnerProductSpace 𝕜 G'] (g : G →L[𝕜] G')
    (w : Completion (E ⊗[𝕜] G)) : ‖g.lTensorCompletion E w‖ ≤ ‖g‖ * ‖w‖ :=
  ((g.lTensorCompletion E).le_opNorm w).trans
    (by gcongr; exact ContinuousLinearMap.norm_lTensorCompletion_le g)

/-- The norm identity
`HilbertBasis.norm_sq_add_norm_sq_eq_two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq` for the
images `(S ⊗ 1) x` and `(1 ⊗ T) y` of preimages `x ∈ X ⊗̂ F` and `y ∈ E ⊗̂ Y` of `u` in models
`X ≃ G_A` and `Y ≃ G_B` of the graph spaces. -/
private theorem norm_rTensorCompletion_sq_add_norm_lTensorCompletion_sq_eq
    (hA : IsSelfAdjoint A) (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hB : IsSelfAdjoint B) (hc : ∀ j, ∃ hj : c j ∈ B.domain, B ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1)
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (S : X ≃L[𝕜] A.graphSpace) (T : Y ≃L[𝕜] B.graphSpace)
    (u : (b.gradedTensorSum c lam mu Γ).domain) {x : Completion (X ⊗[𝕜] F)}
    {y : Completion (E ⊗[𝕜] Y)}
    (hx : (A.graphFst ∘L (S : X →L[𝕜] A.graphSpace)).rTensorCompletion F x = u)
    (hy : (B.graphFst ∘L (T : Y →L[𝕜] B.graphSpace)).lTensorCompletion E y = u) :
    ‖(S : X →L[𝕜] A.graphSpace).rTensorCompletion F x‖ ^ 2 +
        ‖(T : Y →L[𝕜] B.graphSpace).lTensorCompletion E y‖ ^ 2 =
      2 * ‖(u : Completion (E ⊗[𝕜] F))‖ ^ 2 + ‖b.gradedTensorSum c lam mu Γ u‖ ^ 2 := by
  refine norm_sq_add_norm_sq_eq_two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq hA hb hB hc hΓ
    hΓ2 hΓb u ?_ ?_
  · rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.rTensorCompletion_comp, hx]
  · rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.lTensorCompletion_comp, hy]

/-- **The graph norm of `D = A ⊗ 1 + Γ ⊗ B` bounds the norms in models of the partial graph
spaces.** Let `A` and `B` be self-adjoint operators with Hilbert bases `b` and `c` of eigenvectors,
with real eigenvalues `λ i` and `μ j`, and let `Γ` be a self-adjoint involution that only connects
`b i` to basis vectors `b k` with `λ k = -λ i`. Let `S : X ≃ G_A` and `T : Y ≃ G_B` be
isomorphisms of normed spaces with the graph spaces of `A` and `B`. If `x ∈ X ⊗̂ F` and
`y ∈ E ⊗̂ Y` are mapped to the vector `u` of the domain of `D` by `(A_fst ∘ S) ⊗ 1` and
`1 ⊗ (B_fst ∘ T)`, then

`‖x‖² + ‖y‖² ≤ max ‖S⁻¹‖ ‖T⁻¹‖ ² (2 ‖u‖² + ‖D u‖²)`.

For elliptic operators `A` and `B` of order `m`, `X` and `Y` are the Sobolev spaces `H^m` of the
two factors, and this bounds the norms in the partial Sobolev spaces `H^m ⊗̂ L²` and `L² ⊗̂ H^m` by
the graph norm of `D`. -/
theorem norm_sq_add_norm_sq_le_mul_two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq
    (hA : IsSelfAdjoint A) (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hB : IsSelfAdjoint B) (hc : ∀ j, ∃ hj : c j ∈ B.domain, B ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1)
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (S : X ≃L[𝕜] A.graphSpace) (T : Y ≃L[𝕜] B.graphSpace)
    (u : (b.gradedTensorSum c lam mu Γ).domain) {x : Completion (X ⊗[𝕜] F)}
    {y : Completion (E ⊗[𝕜] Y)}
    (hx : (A.graphFst ∘L (S : X →L[𝕜] A.graphSpace)).rTensorCompletion F x = u)
    (hy : (B.graphFst ∘L (T : Y →L[𝕜] B.graphSpace)).lTensorCompletion E y = u) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤
      max ‖(S.symm : A.graphSpace →L[𝕜] X)‖ ‖(T.symm : B.graphSpace →L[𝕜] Y)‖ ^ 2 *
        (2 * ‖(u : Completion (E ⊗[𝕜] F))‖ ^ 2 + ‖b.gradedTensorSum c lam mu Γ u‖ ^ 2) := by
  set C := max ‖(S.symm : A.graphSpace →L[𝕜] X)‖ ‖(T.symm : B.graphSpace →L[𝕜] Y)‖
  -- `x = (S⁻¹ ⊗ 1) ((S ⊗ 1) x)` and `y = (1 ⊗ T⁻¹) ((1 ⊗ T) y)`.
  have hx' : ‖x‖ ≤ C * ‖(S : X →L[𝕜] A.graphSpace).rTensorCompletion F x‖ := by
    have hxS : x = (S.symm : A.graphSpace →L[𝕜] X).rTensorCompletion F
        ((S : X →L[𝕜] A.graphSpace).rTensorCompletion F x) := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.rTensorCompletion_comp,
        S.coe_symm_comp_coe, ContinuousLinearMap.rTensorCompletion_id,
        ContinuousLinearMap.id_apply]
    conv_lhs => rw [hxS]
    exact (norm_rTensorCompletion_apply_le _ _).trans (by gcongr; exact le_max_left _ _)
  have hy' : ‖y‖ ≤ C * ‖(T : Y →L[𝕜] B.graphSpace).lTensorCompletion E y‖ := by
    have hyT : y = (T.symm : B.graphSpace →L[𝕜] Y).lTensorCompletion E
        ((T : Y →L[𝕜] B.graphSpace).lTensorCompletion E y) := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.lTensorCompletion_comp,
        T.coe_symm_comp_coe, ContinuousLinearMap.lTensorCompletion_id,
        ContinuousLinearMap.id_apply]
    conv_lhs => rw [hyT]
    exact (norm_lTensorCompletion_apply_le _ _).trans (by gcongr; exact le_max_right _ _)
  rw [← norm_rTensorCompletion_sq_add_norm_lTensorCompletion_sq_eq hA hb hB hc hΓ hΓ2 hΓb S T u
    hx hy, mul_add, ← mul_pow, ← mul_pow]
  gcongr

/-- **The norms in models of the partial graph spaces bound the graph norm of
`D = A ⊗ 1 + Γ ⊗ B`.** Let `A` and `B` be self-adjoint operators with Hilbert bases `b` and `c` of
eigenvectors, with real eigenvalues `λ i` and `μ j`, and let `Γ` be a self-adjoint involution that
only connects `b i` to basis vectors `b k` with `λ k = -λ i`. Let `S : X ≃ G_A` and `T : Y ≃ G_B`
be isomorphisms of normed spaces with the graph spaces of `A` and `B`. If `x ∈ X ⊗̂ F` and
`y ∈ E ⊗̂ Y` are mapped to the vector `u` of the domain of `D` by `(A_fst ∘ S) ⊗ 1` and
`1 ⊗ (B_fst ∘ T)`, then

`2 ‖u‖² + ‖D u‖² ≤ max ‖S‖ ‖T‖ ² (‖x‖² + ‖y‖²)`.

This is the converse of
`HilbertBasis.norm_sq_add_norm_sq_le_mul_two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq`: the
graph norm of `D` is equivalent to the norm of the intersection of `X ⊗̂ F` and `E ⊗̂ Y`. -/
theorem two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq_le_mul_norm_sq_add_norm_sq
    (hA : IsSelfAdjoint A) (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hB : IsSelfAdjoint B) (hc : ∀ j, ∃ hj : c j ∈ B.domain, B ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1)
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (S : X ≃L[𝕜] A.graphSpace) (T : Y ≃L[𝕜] B.graphSpace)
    (u : (b.gradedTensorSum c lam mu Γ).domain) {x : Completion (X ⊗[𝕜] F)}
    {y : Completion (E ⊗[𝕜] Y)}
    (hx : (A.graphFst ∘L (S : X →L[𝕜] A.graphSpace)).rTensorCompletion F x = u)
    (hy : (B.graphFst ∘L (T : Y →L[𝕜] B.graphSpace)).lTensorCompletion E y = u) :
    2 * ‖(u : Completion (E ⊗[𝕜] F))‖ ^ 2 + ‖b.gradedTensorSum c lam mu Γ u‖ ^ 2 ≤
      max ‖(S : X →L[𝕜] A.graphSpace)‖ ‖(T : Y →L[𝕜] B.graphSpace)‖ ^ 2 *
        (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  set C := max ‖(S : X →L[𝕜] A.graphSpace)‖ ‖(T : Y →L[𝕜] B.graphSpace)‖
  have hx' : ‖(S : X →L[𝕜] A.graphSpace).rTensorCompletion F x‖ ≤ C * ‖x‖ :=
    (norm_rTensorCompletion_apply_le _ _).trans (by gcongr; exact le_max_left _ _)
  have hy' : ‖(T : Y →L[𝕜] B.graphSpace).lTensorCompletion E y‖ ≤ C * ‖y‖ :=
    (norm_lTensorCompletion_apply_le _ _).trans (by gcongr; exact le_max_right _ _)
  rw [← norm_rTensorCompletion_sq_add_norm_lTensorCompletion_sq_eq hA hb hB hc hΓ hΓ2 hΓb S T u
    hx hy, mul_add, ← mul_pow, ← mul_pow]
  gcongr

/-- **The graph norm of `D = A ⊗ 1 + Γ ⊗ B` is equivalent to the norm in models of the partial
graph spaces.** Under the hypotheses of
`HilbertBasis.norm_sq_add_norm_sq_le_mul_two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq`, there
is `C > 0` such that whenever `x ∈ X ⊗̂ F` and `y ∈ E ⊗̂ Y` are mapped to the vector `u` of the
domain of `D` by `(A_fst ∘ S) ⊗ 1` and `1 ⊗ (B_fst ∘ T)`,

`‖x‖² + ‖y‖² ≤ C (‖u‖² + ‖D u‖²)` and `‖u‖² + ‖D u‖² ≤ C (‖x‖² + ‖y‖²)`. -/
theorem exists_pos_forall_norm_sq_add_norm_sq_le_and_le
    (hA : IsSelfAdjoint A) (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hB : IsSelfAdjoint B) (hc : ∀ j, ∃ hj : c j ∈ B.domain, B ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1)
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (S : X ≃L[𝕜] A.graphSpace) (T : Y ≃L[𝕜] B.graphSpace) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : (b.gradedTensorSum c lam mu Γ).domain) (x : Completion (X ⊗[𝕜] F))
      (y : Completion (E ⊗[𝕜] Y)),
      (A.graphFst ∘L (S : X →L[𝕜] A.graphSpace)).rTensorCompletion F x = u →
      (B.graphFst ∘L (T : Y →L[𝕜] B.graphSpace)).lTensorCompletion E y = u →
      ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤
          C * (‖(u : Completion (E ⊗[𝕜] F))‖ ^ 2 + ‖b.gradedTensorSum c lam mu Γ u‖ ^ 2) ∧
        ‖(u : Completion (E ⊗[𝕜] F))‖ ^ 2 + ‖b.gradedTensorSum c lam mu Γ u‖ ^ 2 ≤
          C * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  set a := max ‖(S.symm : A.graphSpace →L[𝕜] X)‖ ‖(T.symm : B.graphSpace →L[𝕜] Y)‖
  set d := max ‖(S : X →L[𝕜] A.graphSpace)‖ ‖(T : Y →L[𝕜] B.graphSpace)‖
  refine ⟨2 * a ^ 2 + d ^ 2 + 1, by positivity, fun u x y hx hy ↦ ⟨?_, ?_⟩⟩
  · have h := norm_sq_add_norm_sq_le_mul_two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq hA hb hB
      hc hΓ hΓ2 hΓb S T u hx hy
    nlinarith [sq_nonneg a, sq_nonneg d, sq_nonneg ‖(u : Completion (E ⊗[𝕜] F))‖,
      sq_nonneg ‖b.gradedTensorSum c lam mu Γ u‖]
  · have h := two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq_le_mul_norm_sq_add_norm_sq hA hb hB
      hc hΓ hΓ2 hΓb S T u hx hy
    nlinarith [sq_nonneg a, sq_nonneg d, sq_nonneg ‖(u : Completion (E ⊗[𝕜] F))‖, sq_nonneg ‖x‖,
      sq_nonneg ‖y‖]

end Model

end HilbertBasis
