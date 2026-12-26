/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.EvenToOdd
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.OddBlock
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.Prod
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.InnerProductSpace.Spectral.BlockSum
import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Core
import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Index
import TauCeti.LinearAlgebra.LinearPMap.Conj

/-!
# The unbounded external product block of the graded tensor sum

Let `T : V₀ → V₁` and `S : W₀ → W₁` be densely defined operators between Hilbert spaces, with
Hermitian dilations `D_T = [[0, T†], [T, 0]]` on `V₀ ⊕ V₁` and `D_S` on `W₀ ⊕ W₁` which have Hilbert
bases `b` and `c` of eigenvectors with real eigenvalues `λ` and `μ`, and grade `V₀ ⊕ V₁` by
`Γ = 1 ⊕ -1`. Atiyah and Singer form the product of `T` and `S` as the graded tensor sum

`D = D_T ⊗ 1 + Γ ⊗ D_S`

on `(V₀ ⊕ V₁) ⊗̂ (W₀ ⊕ W₁)` (`HilbertBasis.gradedTensorSum`), an unbounded self-adjoint operator.
Split this space into its even part `(V₀ ⊗̂ W₀) ⊕ (V₁ ⊗̂ W₁)` and its odd part
`(V₁ ⊗̂ W₀) ⊕ (V₀ ⊗̂ W₁)` for the total grading `Γ ⊗ Γ` (`TensorProduct.evenOddIsometryCompletion`).
This file shows that the splitting carries `D` to the Hermitian dilation `[[0, K†], [K, 0]]` of an
operator

`K : (V₀ ⊗̂ W₀) ⊕ (V₁ ⊗̂ W₁) → (V₁ ⊗̂ W₀) ⊕ (V₀ ⊗̂ W₁)`

(`HilbertBasis.externalProductBlock`, `HilbertBasis.conj_gradedTensorSum_eq_hermitianDilation`),
the even-to-odd block of the split `D` (`LinearPMap.evenToOddBlock`), and that on pure tensors `K`
is the external product block of Atiyah and Singer,

`K = [[T ⊗ 1, -(1 ⊗ S†)], [1 ⊗ S, T† ⊗ 1]]`:

for `x ∈ dom T`, `y ∈ dom S`, `x' ∈ dom T†` and `y' ∈ dom S†`,

`K (x ⊗ y, x' ⊗ y') = (T x ⊗ y - x' ⊗ S† y', x ⊗ S y + T† x' ⊗ y')`

(`HilbertBasis.mem_graph_externalProductBlock`). This is the unbounded form of
`ContinuousLinearMap.evenOddIsometryCompletion_rTensorCompletion_hermitianDilation_add`, which
makes the same identification for bounded `T` and `S`, with `K` the bounded block
`ContinuousLinearMap.externalProductBlockCompletion`.

The splitting carries `Γ ⊗ Γ` to `1 ⊕ -1`
(`TensorProduct.evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg`), and `D` is odd
for `Γ ⊗ Γ` (`HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum`), so the split operator is
self-adjoint and odd for `1 ⊕ -1`. Such an operator is the Hermitian dilation of its even-to-odd
block (`LinearPMap.eq_hermitianDilation_evenToOddBlock`). The kernel of a Hermitian dilation splits
into the kernels of `K` and of `K†` (`LinearPMap.kerHermitianDilationEvenEquiv`,
`LinearPMap.kerHermitianDilationOddEquiv`), which the splitting identifies with the even and the odd
part of `ker D`. The action on pure tensors is that of `D`
(`HilbertBasis.coe_tmul_mem_graph_gradedTensorSum_of_isFormalAdjoint`), read through the splitting.

The same holds for the transport `U' K U⁻¹` of `K` along unitaries `U` and `U'` from the even and
odd parts onto other models, such as the `L²` sections of external tensor products: it is read from
`D` through the splitting followed by `U ⊕ U'`, so by
`LinearPMap.isFredholm_graphSnd_of_forall_mem_graph_iff` it is Fredholm on its graph space when `D`
is.

## Main declarations

* `HilbertBasis.externalProductBlock`: the even-to-odd block `K` of the split graded tensor sum.
* `HilbertBasis.mem_graph_externalProductBlock_iff`: `K x = y` exactly when `D` sends the vector
  `(x, 0)` of the even part to the vector `(0, y)` of the odd part.
* `HilbertBasis.dense_externalProductBlock_domain`: `K` is densely defined.
* `HilbertBasis.isClosed_externalProductBlock`: `K` is closed.
* `HilbertBasis.conj_gradedTensorSum_eq_hermitianDilation`: the splitting carries `D` to
  `[[0, K†], [K, 0]]`.
* `HilbertBasis.hasCore_externalProductBlock`: the even components of a tensor core for `D`
  span a graph core for `K`.
* `HilbertBasis.mem_graph_externalProductBlock`: `K` on pure tensors is
  `[[T ⊗ 1, -(1 ⊗ S†)], [1 ⊗ S, T† ⊗ 1]]`.
* `HilbertBasis.finrank_ker_externalProductBlock`,
  `HilbertBasis.finrank_ker_adjoint_externalProductBlock`: `ker K` and `ker K†` have the dimensions
  of the even and the odd part of `ker D`, so that `dim ker K - dim ker K†` is the graded dimension
  of `ker D`.
* `HilbertBasis.mem_graph_arrowCongr_externalProductBlock_iff`: the transport `U' K U⁻¹` of `K`
  along unitaries is read from `D` through the splitting followed by `U ⊕ U'`.
* `HilbertBasis.isFredholm_graphSnd_arrowCongr_externalProductBlock`: `K` and its unitary
  transports are Fredholm on their graph spaces when `D` is.
* `HilbertBasis.isClosed_range_arrowCongr_externalProductBlock`: `K` and its unitary transports have
  closed range when `T` and `S` do.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbol complexes) and §9, pp. 526–530 (the product of two
  elliptic operators).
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

/-- **The external product block** built from the eigendata `b`, `c`, `λ`, `μ`: the even-to-odd
block `K : (V₀ ⊗̂ W₀) ⊕ (V₁ ⊗̂ W₁) → (V₁ ⊗̂ W₀) ⊕ (V₀ ⊗̂ W₁)` of the graded tensor sum
`D = b.gradedTensorSum c λ μ (1 ⊕ -1)`, read through the splitting of `(V₀ ⊕ V₁) ⊗̂ (W₀ ⊕ W₁)` into
its even and odd parts. When `b` and `c` are Hilbert bases of eigenvectors of the Hermitian
dilations `D_T` and `D_S` of densely defined operators `T : V₀ → V₁` and `S : W₀ → W₁`, the
splitting carries `D` to `[[0, K†], [K, 0]]`
(`HilbertBasis.conj_gradedTensorSum_eq_hermitianDilation`), and `K` acts on pure tensors as
`[[T ⊗ 1, -(1 ⊗ S†)], [1 ⊗ S, T† ⊗ 1]]` (`HilbertBasis.mem_graph_externalProductBlock`). -/
def externalProductBlock (b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁)))
    (c : HilbertBasis κ 𝕜 (WithLp 2 (W₀ × W₁))) (lam : ι → ℝ) (mu : κ → ℝ) :
    WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁)) →ₗ.[𝕜]
      WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁)) :=
  ((b.gradedTensorSum c lam mu
      ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).conj
    (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toLinearEquiv).evenToOddBlock

variable {T : V₀ →ₗ.[𝕜] V₁} {S : W₀ →ₗ.[𝕜] W₁}
  {b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁))} {lam : ι → ℝ}
  {c : HilbertBasis κ 𝕜 (WithLp 2 (W₀ × W₁))} {mu : κ → ℝ}

/-- **The split graded tensor sum is odd** for `1 ⊕ -1`, since `D` is odd for `Γ ⊗ Γ` when the
gradings only pair basis vectors with opposite eigenvalues. This is the oddness hypothesis of the
general lemmas on `LinearPMap.evenToOddBlock` for the external product block. -/
theorem withLpProdMap_id_neg_mem_graph_conj_gradedTensorSum
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 W₁) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j)
    {u w : WithLp 2 (WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁)) ×
      WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁)))}
    (h : (u, w) ∈ ((b.gradedTensorSum c lam mu
      ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).conj
        (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toLinearEquiv).graph) :
    ((ContinuousLinearMap.id 𝕜 _).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 _) u,
      -(ContinuousLinearMap.id 𝕜 _).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 _) w) ∈
      ((b.gradedTensorSum c lam mu
        ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).conj
          (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toLinearEquiv).graph := by
  -- The inverse of the splitting turns `(v₊, v₋) ↦ (v₊, -v₋)` into the total grading `Γ ⊗ Γ`.
  have hΓ (v : WithLp 2 (WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁)) ×
      WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁)))) :
      (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).symm (WithLp.toLp 2 (v.fst, -v.snd)) =
        mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁))
          ((evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).symm v) := by
    rw [LinearIsometryEquiv.symm_apply_eq,
      evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg,
      LinearIsometryEquiv.apply_symm_apply]
  rw [mem_graph_conj_iff] at h ⊢
  convert mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c h using 2 <;> simp [hΓ]

/-- **The graph of the external product block.** `K x = y` exactly when the graded tensor sum `D`
sends the vector of the even part `(x, 0)` to the vector of the odd part `(0, y)`, both read back
through the splitting `e` of `(V₀ ⊕ V₁) ⊗̂ (W₀ ⊕ W₁)`. -/
theorem mem_graph_externalProductBlock_iff
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 W₁) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j)
    {x : WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁))}
    {y : WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁))} :
    (x, y) ∈ (b.externalProductBlock c lam mu).graph ↔
      ((evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).symm (WithLp.toLp 2 (x, 0)),
        (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).symm (WithLp.toLp 2 (0, y))) ∈
        (b.gradedTensorSum c lam mu ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
          (-ContinuousLinearMap.id 𝕜 V₁))).graph := by
  rw [externalProductBlock, mem_graph_evenToOddBlock_iff
    (withLpProdMap_id_neg_mem_graph_conj_gradedTensorSum hΓb hΓ'c), mem_graph_conj_iff,
    LinearIsometryEquiv.coe_symm_toLinearEquiv]

/-- **The external product block is densely defined.** -/
theorem dense_externalProductBlock_domain
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 W₁) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) :
    Dense ((b.externalProductBlock c lam mu).domain :
      Set (WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁)))) := by
  refine dense_evenToOddBlock_domain
    (withLpProdMap_id_neg_mem_graph_conj_gradedTensorSum hΓb hΓ'c)
    ((dense_conj_domain_iff (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toContinuousLinearEquiv).2
      (dense_gradedTensorSum_domain b c lam mu _))

/-- **The external product block is closed**, as the even-to-odd block of the self-adjoint, hence
closed, split graded tensor sum (`LinearPMap.isClosed_evenToOddBlock`). -/
theorem isClosed_externalProductBlock [CompleteSpace V₀] [CompleteSpace V₁]
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 W₁) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) :
    (b.externalProductBlock c lam mu).IsClosed :=
  isClosed_evenToOddBlock (withLpProdMap_id_neg_mem_graph_conj_gradedTensorSum hΓb hΓ'c)
    ((isSelfAdjoint_gradedTensorSum ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
      ContinuousLinearMap.withLpProdMap_id_neg_mul_self hΓb).isClosed.conj
        (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toContinuousLinearEquiv)

/-- **The graded tensor sum is the Hermitian dilation of the external product block.** Let the
gradings `Γ = 1 ⊕ -1` only pair basis vectors `b i`, `b k` (and `c j`, `c l`) with opposite
eigenvalues `λ k = -λ i` (and `μ l = -μ j`), as for Hilbert bases of eigenvectors of the Hermitian
dilations `D_T` and `D_S` of densely defined operators
(`LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero`). The splitting of
`(V₀ ⊕ V₁) ⊗̂ (W₀ ⊕ W₁)` into its even part `(V₀ ⊗̂ W₀) ⊕ (V₁ ⊗̂ W₁)` and its odd part
`(V₁ ⊗̂ W₀) ⊕ (V₀ ⊗̂ W₁)` carries the graded tensor sum `D = D_T ⊗ 1 + Γ ⊗ D_S` to
`[[0, K†], [K, 0]]`, for the external product block `K`. -/
theorem conj_gradedTensorSum_eq_hermitianDilation [CompleteSpace V₀] [CompleteSpace V₁]
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 W₁) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) :
    (b.gradedTensorSum c lam mu
      ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).conj
        (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toLinearEquiv =
      (b.externalProductBlock c lam mu).hermitianDilation :=
  eq_hermitianDilation_evenToOddBlock
    ((isSelfAdjoint_gradedTensorSum ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
      ContinuousLinearMap.withLpProdMap_id_neg_mul_self hΓb).conj _)
    (withLpProdMap_id_neg_mem_graph_conj_gradedTensorSum hΓb hΓ'c)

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

/-- The external product block on a pure tensor `u ⊗ v`, for `u ∈ dom D_T` and `v ∈ dom D_S`,
whose splitting lies in the even part: `K` sends it to the splitting of `D_T u ⊗ v + Γ u ⊗ D_S v`,
which lies in the odd part. -/
private theorem mem_graph_externalProductBlock_of_tmul [CompleteSpace V₀] [CompleteSpace W₀]
    (hT : Dense (T.domain : Set V₀))
    (hb : ∀ i, ∃ hi : b i ∈ T.hermitianDilation.domain,
      T.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hS : Dense (S.domain : Set W₀))
    (hc : ∀ j, ∃ hj : c j ∈ S.hermitianDilation.domain,
      S.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (u : T.hermitianDilation.domain) (v : S.hermitianDilation.domain)
    {x : WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁))}
    {y : WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁))}
    (hx : evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁ ((u : WithLp 2 (V₀ × V₁)) ⊗ₜ[𝕜]
      (v : WithLp 2 (W₀ × W₁))) = WithLp.toLp 2 (x, 0))
    (hy : evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁ ((T.hermitianDilation u ⊗ₜ[𝕜]
      (v : WithLp 2 (W₀ × W₁)) + (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
        (-ContinuousLinearMap.id 𝕜 V₁) u ⊗ₜ[𝕜] S.hermitianDilation v :
          WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) :
        Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) = WithLp.toLp 2 (0, y)) :
    (x, y) ∈ (b.externalProductBlock c lam mu).graph := by
  rw [mem_graph_externalProductBlock_iff (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hT hb)
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hS hc), ← hx, ← hy,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  exact coe_tmul_mem_graph_gradedTensorSum_of_isFormalAdjoint
    (isFormalAdjoint_hermitianDilation hT) hb (isFormalAdjoint_hermitianDilation hS) hc u v

/-- The external product block on `x ⊗ y ∈ V₀ ⊗̂ W₀`, for `x ∈ dom T` and `y ∈ dom S`:
`K (x ⊗ y, 0) = (T x ⊗ y, x ⊗ S y)`. -/
private theorem mem_graph_externalProductBlock_inl [CompleteSpace V₀] [CompleteSpace W₀]
    (hT : Dense (T.domain : Set V₀))
    (hb : ∀ i, ∃ hi : b i ∈ T.hermitianDilation.domain,
      T.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hS : Dense (S.domain : Set W₀))
    (hc : ∀ j, ∃ hj : c j ∈ S.hermitianDilation.domain,
      S.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (x : T.domain) (y : S.domain) :
    (WithLp.toLp 2 ((((x : V₀) ⊗ₜ[𝕜] (y : W₀) : V₀ ⊗[𝕜] W₀) : Completion (V₀ ⊗[𝕜] W₀)), 0),
      WithLp.toLp 2 (((T x ⊗ₜ[𝕜] (y : W₀) : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
        (((x : V₀) ⊗ₜ[𝕜] S y : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)))) ∈
      (b.externalProductBlock c lam mu).graph := by
  refine mem_graph_externalProductBlock_of_tmul hT hb hS hc
    ⟨WithLp.toLp 2 ((x : V₀), ((0 : T†.domain) : V₁)),
      mem_hermitianDilation_domain.2 ⟨x.property, (0 : T†.domain).property⟩⟩
    ⟨WithLp.toLp 2 ((y : W₀), ((0 : S†.domain) : W₁)),
      mem_hermitianDilation_domain.2 ⟨y.property, (0 : S†.domain).property⟩⟩ ?_ ?_
  · simp
  · rw [hermitianDilation_apply_toLp, hermitianDilation_apply_toLp]
    simp [Completion.coe_add, ContinuousLinearMap.withLpProdMap_apply, WithLp.ext_iff, Prod.ext_iff]

/-- The external product block on `x' ⊗ y' ∈ V₁ ⊗̂ W₁`, for `x' ∈ dom T†` and `y' ∈ dom S†`:
`K (0, x' ⊗ y') = (-(x' ⊗ S† y'), T† x' ⊗ y')`. -/
private theorem mem_graph_externalProductBlock_inr [CompleteSpace V₀] [CompleteSpace W₀]
    (hT : Dense (T.domain : Set V₀))
    (hb : ∀ i, ∃ hi : b i ∈ T.hermitianDilation.domain,
      T.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hS : Dense (S.domain : Set W₀))
    (hc : ∀ j, ∃ hj : c j ∈ S.hermitianDilation.domain,
      S.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (x' : T†.domain) (y' : S†.domain) :
    (WithLp.toLp 2 (0, (((x' : V₁) ⊗ₜ[𝕜] (y' : W₁) : V₁ ⊗[𝕜] W₁) : Completion (V₁ ⊗[𝕜] W₁))),
      WithLp.toLp 2 (-(((x' : V₁) ⊗ₜ[𝕜] S† y' : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
        ((T† x' ⊗ₜ[𝕜] (y' : W₁) : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)))) ∈
      (b.externalProductBlock c lam mu).graph := by
  refine mem_graph_externalProductBlock_of_tmul hT hb hS hc
    ⟨WithLp.toLp 2 (((0 : T.domain) : V₀), (x' : V₁)),
      mem_hermitianDilation_domain.2 ⟨(0 : T.domain).property, x'.property⟩⟩
    ⟨WithLp.toLp 2 (((0 : S.domain) : W₀), (y' : W₁)),
      mem_hermitianDilation_domain.2 ⟨(0 : S.domain).property, y'.property⟩⟩ ?_ ?_
  · simp
  · rw [hermitianDilation_apply_toLp, hermitianDilation_apply_toLp]
    simp [Completion.coe_add, Completion.coe_neg, TensorProduct.neg_tmul,
      ContinuousLinearMap.withLpProdMap_apply, WithLp.ext_iff, Prod.ext_iff]

/-- **The external product block on pure tensors.** Let `T` and `S` be densely defined operators
whose Hermitian dilations have Hilbert bases `b` and `c` of eigenvectors with real eigenvalues. For
`x ∈ dom T`, `y ∈ dom S`, `x' ∈ dom T†` and `y' ∈ dom S†`, the external product block
`K = [[T ⊗ 1, -(1 ⊗ S†)], [1 ⊗ S, T† ⊗ 1]]` sends `(x ⊗ y, x' ⊗ y')` to
`(T x ⊗ y - x' ⊗ S† y', x ⊗ S y + T† x' ⊗ y')`. -/
theorem mem_graph_externalProductBlock [CompleteSpace V₀] [CompleteSpace W₀]
    (hT : Dense (T.domain : Set V₀))
    (hb : ∀ i, ∃ hi : b i ∈ T.hermitianDilation.domain,
      T.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hS : Dense (S.domain : Set W₀))
    (hc : ∀ j, ∃ hj : c j ∈ S.hermitianDilation.domain,
      S.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (x : T.domain) (y : S.domain) (x' : T†.domain) (y' : S†.domain) :
    (WithLp.toLp 2 ((((x : V₀) ⊗ₜ[𝕜] (y : W₀) : V₀ ⊗[𝕜] W₀) : Completion (V₀ ⊗[𝕜] W₀)),
        (((x' : V₁) ⊗ₜ[𝕜] (y' : W₁) : V₁ ⊗[𝕜] W₁) : Completion (V₁ ⊗[𝕜] W₁))),
      WithLp.toLp 2 (((T x ⊗ₜ[𝕜] (y : W₀) : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)) -
          (((x' : V₁) ⊗ₜ[𝕜] S† y' : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
        (((x : V₀) ⊗ₜ[𝕜] S y : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)) +
          ((T† x' ⊗ₜ[𝕜] (y' : W₁) : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)))) ∈
      (b.externalProductBlock c lam mu).graph := by
  convert (b.externalProductBlock c lam mu).graph.add_mem
    (mem_graph_externalProductBlock_inl hT hb hS hc x y)
    (mem_graph_externalProductBlock_inr hT hb hS hc x' y') using 1
  refine Prod.ext ?_ ?_ <;> simp [WithLp.ext_iff, sub_eq_add_neg]

/-- **The kernel of the external product block** is the even part of the kernel of the graded
tensor sum `D`: `ker K` has the dimension of the vectors of `ker D` fixed by the total grading
`Γ ⊗ Γ`, whenever the gradings only pair basis vectors with opposite eigenvalues. -/
theorem finrank_ker_externalProductBlock [CompleteSpace V₀] [CompleteSpace V₁]
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 W₁) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) :
    Module.finrank 𝕜 (b.externalProductBlock c lam mu).ker =
      Module.finrank 𝕜 ↥((b.gradedTensorSum c lam mu
        ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).ker ⊓
        Module.End.eigenspace (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) :
            Module.End 𝕜 (Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))) 1) := by
  rw [(b.externalProductBlock c lam mu).kerHermitianDilationEvenEquiv.finrank_eq,
    ← conj_gradedTensorSum_eq_hermitianDilation hΓb hΓ'c,
    ← map_ker_inf_eigenspace_eq_ker_conj_inf_eigenspace
      evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg, LinearEquiv.finrank_map_eq]

/-- **The kernel of the adjoint of the external product block** is the odd part of the kernel of
the graded tensor sum `D`: `ker K†` has the dimension of the vectors of `ker D` negated by the total
grading `Γ ⊗ Γ`, whenever the gradings only pair basis vectors with opposite eigenvalues. -/
theorem finrank_ker_adjoint_externalProductBlock [CompleteSpace V₀] [CompleteSpace V₁]
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 W₁) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) :
    Module.finrank 𝕜 (b.externalProductBlock c lam mu)†.ker =
      Module.finrank 𝕜 ↥((b.gradedTensorSum c lam mu
        ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).ker ⊓
        Module.End.eigenspace (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) :
            Module.End 𝕜 (Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))) (-1)) := by
  rw [(b.externalProductBlock c lam mu).kerHermitianDilationOddEquiv.finrank_eq,
    ← conj_gradedTensorSum_eq_hermitianDilation hΓb hΓ'c,
    ← map_ker_inf_eigenspace_eq_ker_conj_inf_eigenspace
      evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg, LinearEquiv.finrank_map_eq]

/-! ### The external product block read on other models of the even and odd parts -/

section ArrowCongr

variable {X₀ X₁ : Type*} [NormedAddCommGroup X₀] [InnerProductSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [InnerProductSpace 𝕜 X₁]
  (U : WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁)) ≃ₗᵢ[𝕜] X₀)
  (U' : WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁)) ≃ₗᵢ[𝕜] X₁)

/-- **The external product block read on other models of the even and odd parts.** For unitaries
`U` and `U'` from the even and odd parts of `(V₀ ⊕ V₁) ⊗̂ (W₀ ⊕ W₁)`, the transport `U' K U⁻¹` of
the external product block sends `x` to `y` exactly when the graded tensor sum `D` sends
`e⁻¹ (x, 0)` to `e⁻¹ (0, y)`, for the splitting `e` (`TensorProduct.evenOddIsometryCompletion`)
followed by `U ⊕ U'`. -/
theorem mem_graph_arrowCongr_externalProductBlock_iff
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 W₁) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) (x : X₀) (y : X₁) :
    (x, y) ∈ ((b.externalProductBlock c lam mu).arrowCongr U.toContinuousLinearEquiv.toLinearEquiv
        U'.toContinuousLinearEquiv.toLinearEquiv).graph ↔
      (((evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).trans
          (LinearIsometryEquiv.withLpProdCongr 2 U U')).symm (WithLp.toLp 2 (x, 0)),
        ((evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).trans
          (LinearIsometryEquiv.withLpProdCongr 2 U U')).symm (WithLp.toLp 2 (0, y))) ∈
        (b.gradedTensorSum c lam mu ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
          (-ContinuousLinearMap.id 𝕜 V₁))).graph :=
  mem_graph_arrowCongr_iff_of_forall_mem_graph_iff
    (fun _ _ ↦ mem_graph_externalProductBlock_iff hΓb hΓ'c) U U' x y

/-- **The external product block is Fredholm** on its graph space when the graded tensor sum `D`
is, whenever the gradings only pair basis vectors with opposite eigenvalues, and so is its
transport `U' K U⁻¹` along unitaries `U` and `U'`: its kernel and the kernel of its adjoint are the
even and odd parts of `ker D`, and its range is closed. -/
theorem isFredholm_graphSnd_arrowCongr_externalProductBlock [CompleteSpace V₀] [CompleteSpace V₁]
    [CompleteSpace X₀] [CompleteSpace X₁]
    (hΓb : ∀ i k, ⟪b k, (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁) (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 W₁) (c j)⟫_𝕜 ≠ 0 → mu l = -mu j)
    (hF : (b.gradedTensorSum c lam mu ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁))).graphSnd.IsFredholm) :
    ((b.externalProductBlock c lam mu).arrowCongr U.toContinuousLinearEquiv.toLinearEquiv
      U'.toContinuousLinearEquiv.toLinearEquiv).graphSnd.IsFredholm :=
  isFredholm_graphSnd_of_forall_mem_graph_iff
    (fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c)
    (LinearIsometryEquiv.trans_withLpProdCongr_apply_eq_toLp_neg
      evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg U U')
    (mem_graph_arrowCongr_externalProductBlock_iff U U' hΓb hΓ'c)
    (isSelfAdjoint_gradedTensorSum ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
      ContinuousLinearMap.withLpProdMap_id_neg_mul_self hΓb) hF

/-- **The external product block has closed range** when `T` and `S` are closed and densely defined
with closed range, and so does its transport `U' K U⁻¹` along unitaries `U` and `U'`: the Hermitian
dilations `D_T` and `D_S` then have closed range, and so does the graded tensor sum
`D = D_T ⊗ 1 + Γ ⊗ D_S`. The kernels may be infinite-dimensional. -/
theorem isClosed_range_arrowCongr_externalProductBlock [CompleteSpace V₀] [CompleteSpace V₁]
    [CompleteSpace W₀] [CompleteSpace W₁]
    (hT : T.IsClosed) (hTd : Dense (T.domain : Set V₀)) (hS : S.IsClosed)
    (hSd : Dense (S.domain : Set W₀))
    (hb : ∀ i, ∃ hi : b i ∈ T.hermitianDilation.domain,
      T.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hc : ∀ j, ∃ hj : c j ∈ S.hermitianDilation.domain,
      S.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (hRT : _root_.IsClosed (LinearMap.range T.toFun : Set V₁))
    (hRS : _root_.IsClosed (LinearMap.range S.toFun : Set W₁)) :
    _root_.IsClosed (LinearMap.range ((b.externalProductBlock c lam mu).arrowCongr
      U.toContinuousLinearEquiv.toLinearEquiv
      U'.toContinuousLinearEquiv.toLinearEquiv).toFun : Set X₁) := by
  have hΓb := eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hTd hb
  have hΓ'c := eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hSd hc
  rw [← isClosed_range_hermitianDilation_iff hT hTd,
    (isSelfAdjoint_hermitianDilation hT hTd).eq_diagonalPMap hb] at hRT
  rw [← isClosed_range_hermitianDilation_iff hS hSd,
    (isSelfAdjoint_hermitianDilation hS hSd).eq_diagonalPMap hc] at hRS
  exact isClosed_range_of_forall_mem_graph_iff
    (fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c)
    (LinearIsometryEquiv.trans_withLpProdCongr_apply_eq_toLp_neg
      evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg U U')
    (mem_graph_arrowCongr_externalProductBlock_iff U U' hΓb hΓ'c)
    (isClosed_range_gradedTensorSum ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
      ContinuousLinearMap.withLpProdMap_id_neg_mul_self hΓb hRT hRS)

end ArrowCongr

end HilbertBasis
