/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HermitianDilation
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Basic
import TauCeti.Analysis.InnerProductSpace.Spectral.BlockSum
import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Kernel
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The graded index of the graded tensor sum

Let `S = b.diagonalPMap λ` and `T = c.diagonalPMap μ` be self-adjoint operators on Hilbert spaces
`E` and `F`, diagonal in Hilbert bases `b` and `c` with real eigenvalues, and let `Γ` and `Γ'` be
gradings of `E` and `F` (involutions) anticommuting with `S` and `T`, in the sense that `Γ` only
connects `b i` to basis vectors `b k` with `λ k = -λ i`, and similarly for `Γ'`. The results on
kernels for general `S` and `T` do not assume that `Γ` and `Γ'` are self-adjoint.
The graded tensor sum `D = S ⊗ 1 + Γ ⊗ T` (`HilbertBasis.gradedTensorSum`) is then odd for the
total grading `Γ ⊗ Γ'` of `E ⊗̂ F`: if `D u = w` then `D ((Γ ⊗ Γ') u) = -(Γ ⊗ Γ') w`
(`HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum`). So `D` exchanges the even and odd
parts of `E ⊗̂ F`, and the even and odd parts of `ker D` are the kernels of its even-to-odd block
`D⁺` and of its odd-to-even block, the adjoint of `D⁺`. This file counts these parts directly;
the operator `D⁺` and its index are in
`TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.EvenToOdd`.

This file proves that the *graded dimension* `dim (ker D)₊ - dim (ker D)₋` of the kernel is
multiplicative:

`dim (ker D)₊ - dim (ker D)₋ = (dim (ker S)₊ - dim (ker S)₋) * (dim (ker T)₊ - dim (ker T)₋)`

when `ker S` and `ker T` are finite-dimensional
(`HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub`). This follows from the
descriptions of `(ker D)₊` and `(ker D)₋` by the even and odd parts of `ker S` and `ker T`
(`HilbertBasis.gradedTensorSumKerEvenEquiv`, `HilbertBasis.gradedTensorSumKerOddEquiv`), and it
holds for every bounded operator `Γ'` on `F`.

For the Hermitian dilations `S = [[0, A†], [A, 0]]` and `T = [[0, B†], [B, 0]]` of closed densely
defined operators `A : V₀ → V₁` and `B : W₀ → W₁`, graded by `Γ = 1 ⊕ -1`, the even and odd parts
of `ker S = ker A × ker A†` are `ker A` and `ker A†`
(`LinearPMap.finrank_ker_hermitianDilation_inf_eigenspace_one`). Every Hilbert basis of
eigenvectors of `S` satisfies the hypothesis on `Γ`, since `S` is odd for `Γ`
(`LinearPMap.withLpProdMap_id_neg_mem_graph_hermitianDilation`). This gives the product formula of
Atiyah and Singer at the level of kernels
(`HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub_of_hermitianDilation`):

`dim (ker D)₊ - dim (ker D)₋ = (dim ker A - dim ker A†) * (dim ker B - dim ker B†)`,

where the right-hand side is `index A * index B` when `A` and `B` have closed range, since then
`ker A† = (range A)ᗮ` is the cokernel of `A` (`LinearPMap.orthogonal_range_eq_ker_adjoint`).

## Main results

* `HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum`: `D` anticommutes with `Γ ⊗ Γ'`;
  `HilbertBasis.mapLCompletion_mem_ker_gradedTensorSum`: so `Γ ⊗ Γ'` preserves `ker D`.
* `HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub`: the graded dimension of `ker D`
  is the product of those of `ker S` and `ker T`.
* `HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum_of_hermitianDilation`: the graded tensor
  sum `D_A ⊗ 1 + Γ ⊗ D_B` of two Hermitian dilations anticommutes with the total grading.
* `HilbertBasis.isSelfAdjoint_gradedTensorSum_of_hermitianDilation`: the graded tensor sum of two
  Hermitian dilations is self-adjoint.
* `HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub_of_hermitianDilation`: for Hermitian
  dilations it is `(dim ker A - dim ker A†) * (dim ker B - dim ker B†)`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530, for the graded product `D_P ⊗ 1 + Γ ⊗ D_Q` and the kernel and cokernel of its
  even-to-odd block.
-/

public section

noncomputable section

open UniformSpace TensorProduct LinearPMap Module
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {b : HilbertBasis ι 𝕜 E} {c : HilbertBasis κ 𝕜 F} {lam : ι → ℝ} {mu : κ → ℝ}
  {Γ : E →L[𝕜] E} {Γ' : F →L[𝕜] F}

/-! ### The total grading -/

/-- If `Γ` and `Γ'` only connect basis vectors with opposite eigenvalues, then so does `Γ ⊗ Γ'` in
the product basis, in each factor. -/
private theorem eq_neg_of_inner_tensorProduct_mapLCompletion_ne_zero
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) {p q : ι × κ}
    (h : ⟪b.tensorProduct c p, mapLCompletion Γ Γ' (b.tensorProduct c q)⟫_𝕜 ≠ 0) :
    lam p.1 = -lam q.1 ∧ mu p.2 = -mu q.2 := by
  rw [inner_tensorProduct_mapLCompletion_tensorProduct] at h
  exact ⟨hΓb _ _ (left_ne_zero_of_mul h), hΓ'c _ _ (right_ne_zero_of_mul h)⟩

/-- **The graded tensor sum is odd.** If `Γ` and `Γ'` only connect basis vectors with opposite
eigenvalues, as gradings anticommuting with `S` and `T` do, then `D = S ⊗ 1 + Γ ⊗ T` anticommutes
with the total grading `Γ ⊗ Γ'`: if `D u = w` then `D ((Γ ⊗ Γ') u) = -(Γ ⊗ Γ') w`. -/
theorem mapLCompletion_mem_graph_gradedTensorSum
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) {u w : Completion (E ⊗[𝕜] F)}
    (h : (u, w) ∈ (b.gradedTensorSum c lam mu Γ).graph) :
    (mapLCompletion Γ Γ' u, -mapLCompletion Γ Γ' w) ∈ (b.gradedTensorSum c lam mu Γ).graph := by
  have hu : u ∈ (b.gradedTensorSum c lam mu Γ).domain := mem_domain_of_mem_graph h
  -- `w = a + (Γ ⊗ 1) β` with `a = (S ⊗ 1) u` and `β = (1 ⊗ T) u`.
  have ha := LinearPMap.mem_graph _
    (⟨u, mem_diagonalPMap_fst_domain_of_mem_gradedTensorSum_domain hu⟩ :
      ((b.tensorProduct c).diagonalPMap fun p ↦ (lam p.1 : 𝕜)).domain)
  have hβ := LinearPMap.mem_graph _
    (⟨u, mem_diagonalPMap_snd_domain_of_mem_gradedTensorSum_domain hu⟩ :
      ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜)).domain)
  have hw : w = _ :=
    ((LinearPMap.image_iff hu).2 h).trans (b.gradedTensorSum_apply c lam mu Γ ⟨u, hu⟩)
  -- `Γ ⊗ Γ'` anticommutes with `S ⊗ 1` and with `1 ⊗ T`, and commutes with `Γ ⊗ 1`.
  have hGa := (b.tensorProduct c).map_neg_mem_graph_diagonalPMap (mapLCompletion Γ Γ')
    (fun _ _ hpq ↦ by
      rw [(eq_neg_of_inner_tensorProduct_mapLCompletion_ne_zero hΓb hΓ'c hpq).1,
        RCLike.ofReal_neg]) ha
  have hGβ := (b.tensorProduct c).map_neg_mem_graph_diagonalPMap (mapLCompletion Γ Γ')
    (fun _ _ hpq ↦ by
      rw [(eq_neg_of_inner_tensorProduct_mapLCompletion_ne_zero hΓb hΓ'c hpq).2,
        RCLike.ofReal_neg]) hβ
  -- `Γ ⊗ Γ'` commutes with `Γ ⊗ 1`: both products are `Γ² ⊗ Γ'`.
  have hcomm : mapLCompletion Γ Γ' ∘L Γ.rTensorCompletion F =
      Γ.rTensorCompletion F ∘L mapLCompletion Γ Γ' := by
    rw [ContinuousLinearMap.rTensorCompletion_eq_mapLCompletion, ← mapLCompletion_comp,
      ← mapLCompletion_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  convert b.mem_graph_gradedTensorSum c lam mu Γ hGa hGβ using 2
  rw [hw, _root_.map_add, ← ContinuousLinearMap.comp_apply, hcomm,
    ContinuousLinearMap.comp_apply, _root_.map_neg, neg_add]

/-- **The total grading preserves the kernel** of the graded tensor sum `D = S ⊗ 1 + Γ ⊗ T`, which
splits into its even and odd parts. -/
theorem mapLCompletion_mem_ker_gradedTensorSum
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) {u : Completion (E ⊗[𝕜] F)}
    (hu : u ∈ (b.gradedTensorSum c lam mu Γ).ker) :
    mapLCompletion Γ Γ' u ∈ (b.gradedTensorSum c lam mu Γ).ker := by
  rw [LinearPMap.mem_ker_iff_mem_graph] at hu ⊢
  simpa using mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c hu

/-! ### The graded dimension of the kernel -/

/-- **The graded dimension of the kernel of the graded tensor sum is multiplicative.** Let
`Γ` be an involution of `E` only connecting basis vectors with opposite eigenvalues, let `Γ'` be a
bounded operator on `F`, and let `ker S` and `ker T` be finite-dimensional. Then the kernel of
`D = S ⊗ 1 + Γ ⊗ T` satisfies

`dim (ker D)₊ - dim (ker D)₋ = (dim (ker S)₊ - dim (ker S)₋) * (dim (ker T)₊ - dim (ker T)₋)`,

where `(·)₊` and `(·)₋` are the `±1`-eigenspaces of the operators `Γ ⊗ Γ'`, `Γ` and `Γ'`. -/
theorem finrank_ker_gradedTensorSum_inf_eigenspace_sub (hΓ2 : Γ * Γ = 1)
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    [FiniteDimensional 𝕜 (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker]
    [FiniteDimensional 𝕜 (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker] :
    (finrank 𝕜 ↥((b.gradedTensorSum c lam mu Γ).ker ⊓
        End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) 1) : ℤ) -
        finrank 𝕜 ↥((b.gradedTensorSum c lam mu Γ).ker ⊓
          End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) (-1)) =
      ((finrank 𝕜 ↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓
          End.eigenspace (Γ : End 𝕜 E) 1) : ℤ) -
          finrank 𝕜 ↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓
            End.eigenspace (Γ : End 𝕜 E) (-1))) *
        ((finrank 𝕜 ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓
          End.eigenspace (Γ' : End 𝕜 F) 1) : ℤ) -
          finrank 𝕜 ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓
            End.eigenspace (Γ' : End 𝕜 F) (-1))) := by
  rw [← (gradedTensorSumKerEvenEquiv hΓ2 hΓb).finrank_eq,
    ← (gradedTensorSumKerOddEquiv hΓ2 hΓb).finrank_eq]
  simp only [finrank_prod, finrank_tensorProduct]
  push_cast
  ring

/-! ### Hermitian dilations -/

section HermitianDilation

variable {V₀ V₁ W₀ W₁ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [CompleteSpace W₁]
  {A : V₀ →ₗ.[𝕜] V₁} {B : W₀ →ₗ.[𝕜] W₁}

omit [CompleteSpace V₁] [CompleteSpace W₁] in
/-- **The graded tensor sum of two Hermitian dilations is odd.** For closed densely defined `A` and
`B` with Hilbert bases `b` and `c` of eigenvectors of their Hermitian dilations,
`D = D_A ⊗ 1 + Γ ⊗ D_B` anticommutes with the total grading `Γ ⊗ Γ` for `Γ = 1 ⊕ -1`: if `D u = w`
then `D ((Γ ⊗ Γ) u) = -(Γ ⊗ Γ) w`. This is `HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum`
for Hermitian dilations. -/
theorem mapLCompletion_mem_graph_gradedTensorSum_of_hermitianDilation
    (hAd : Dense (A.domain : Set V₀)) (hBd : Dense (B.domain : Set W₀))
    {b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁))} {c : HilbertBasis κ 𝕜 (WithLp 2 (W₀ × W₁))}
    (hb : ∀ i, ∃ hi : b i ∈ A.hermitianDilation.domain,
      A.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hc : ∀ j, ∃ hj : c j ∈ B.hermitianDilation.domain,
      B.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    {u w : Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))}
    (h : (u, w) ∈ (b.gradedTensorSum c lam mu
      ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).graph) :
    (mapLCompletion ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
        ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) u,
      -mapLCompletion ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
        ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) w) ∈
      (b.gradedTensorSum c lam mu
        ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).graph :=
  mapLCompletion_mem_graph_gradedTensorSum (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb)
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hBd hc) h

omit [CompleteSpace W₀] [CompleteSpace W₁] in
/-- **The graded tensor sum of two Hermitian dilations is self-adjoint.** For a densely defined `A`
with a Hilbert basis `b` of eigenvectors of its Hermitian dilation, `D = D_A ⊗ 1 + Γ ⊗ T` is
self-adjoint for `Γ = 1 ⊕ -1` and the diagonal operator `T` of any Hilbert basis `c`. This is
`HilbertBasis.isSelfAdjoint_gradedTensorSum` for Hermitian dilations. -/
theorem isSelfAdjoint_gradedTensorSum_of_hermitianDilation (hAd : Dense (A.domain : Set V₀))
    {b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁))} {c : HilbertBasis κ 𝕜 (WithLp 2 (W₀ × W₁))}
    (hb : ∀ i, ∃ hi : b i ∈ A.hermitianDilation.domain,
      A.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i) :
    IsSelfAdjoint (b.gradedTensorSum c lam mu
      ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))) :=
  isSelfAdjoint_gradedTensorSum ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
    ContinuousLinearMap.withLpProdMap_id_neg_mul_self
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb)

/-- **The product formula for the graded tensor sum of two Hermitian dilations.** Let `A` and `B`
be closed densely defined operators whose Hermitian dilations `D_A = [[0, A†], [A, 0]]` and
`D_B` have finite-dimensional kernels and Hilbert bases `b` and `c` of eigenvectors with real
eigenvalues `λ` and `μ`. Grade `V₀ ⊕ V₁` and `W₀ ⊕ W₁` by `Γ = 1 ⊕ -1`. Then the kernel of the
graded tensor sum `D = D_A ⊗ 1 + Γ ⊗ D_B` satisfies

`dim (ker D)₊ - dim (ker D)₋ = (dim ker A - dim ker A†) * (dim ker B - dim ker B†)`,

for the `±1`-eigenspaces of the total grading `Γ ⊗ Γ`. When `A` and `B` have closed range the
right-hand side is the product of their indices. -/
theorem finrank_ker_gradedTensorSum_inf_eigenspace_sub_of_hermitianDilation
    (hA : A.IsClosed) (hAd : Dense (A.domain : Set V₀)) (hB : B.IsClosed)
    (hBd : Dense (B.domain : Set W₀)) {b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁))}
    {c : HilbertBasis κ 𝕜 (WithLp 2 (W₀ × W₁))}
    (hb : ∀ i, ∃ hi : b i ∈ A.hermitianDilation.domain,
      A.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hc : ∀ j, ∃ hj : c j ∈ B.hermitianDilation.domain,
      B.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    [FiniteDimensional 𝕜 A.hermitianDilation.ker] [FiniteDimensional 𝕜 B.hermitianDilation.ker] :
    (finrank 𝕜 ↥((b.gradedTensorSum c lam mu
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).ker ⊓
        End.eigenspace (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) :
            End 𝕜 (Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))) 1) : ℤ) -
        finrank 𝕜 ↥((b.gradedTensorSum c lam mu
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).ker ⊓
        End.eigenspace (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) :
            End 𝕜 (Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))) (-1)) =
      ((finrank 𝕜 A.ker : ℤ) - finrank 𝕜 A†.ker) * ((finrank 𝕜 B.ker : ℤ) - finrank 𝕜 B†.ker) := by
  -- The dilations are the diagonal operators of their eigenvalues.
  have hSA := (isSelfAdjoint_hermitianDilation hA hAd).eq_diagonalPMap hb
  have hSB := (isSelfAdjoint_hermitianDilation hB hBd).eq_diagonalPMap hc
  have : FiniteDimensional 𝕜 (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker := hSA ▸ inferInstance
  have : FiniteDimensional 𝕜 (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker := hSB ▸ inferInstance
  rw [finrank_ker_gradedTensorSum_inf_eigenspace_sub
    ContinuousLinearMap.withLpProdMap_id_neg_mul_self
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb), ← hSA, ← hSB,
    finrank_ker_hermitianDilation_inf_eigenspace_one,
    finrank_ker_hermitianDilation_inf_eigenspace_neg_one,
    finrank_ker_hermitianDilation_inf_eigenspace_one,
    finrank_ker_hermitianDilation_inf_eigenspace_neg_one]

end HermitianDilation

end HilbertBasis
