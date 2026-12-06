/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.EvenToOdd
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Index
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The even-to-odd part of the graded tensor sum

Let `S = b.diagonalPMap λ` and `T = c.diagonalPMap μ` be self-adjoint operators on complex Hilbert
spaces `E` and `F`, diagonal in Hilbert bases `b` and `c` with real eigenvalues, and let `Γ` and
`Γ'` be gradings of `E` and `F` anticommuting with `S` and `T`, in the sense that `Γ` only connects
`b i` to basis vectors `b k` with `λ k = -λ i`, and similarly for `Γ'`. The graded tensor sum
`D = S ⊗ 1 + Γ ⊗ T` (`HilbertBasis.gradedTensorSum`) anticommutes with the total grading `Γ ⊗ Γ'`
(`HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum`), so it has an even-to-odd part

`D⁺ : dom D ∩ (E ⊗̂ F)⁺ → (E ⊗̂ F)⁻`

(`LinearPMap.evenToOddPart`), the operator of Atiyah and Singer (§9) whose index is the index of
the external product of two elliptic operators.

When `D` has compact resolvent, for instance because `S` and `T` do
(`HilbertBasis.hasCompactResolvent_gradedTensorSum`), this file deduces that `D⁺` is Fredholm
(`HilbertBasis.isFredholm_evenToOddPart_gradedTensorSum`). Since `D` is then self-adjoint with
closed range, the kernel and cokernel of `D⁺` are the even and odd parts of `ker D`
(`LinearPMap.index_evenToOddPart`), so the index of `D⁺` is the graded dimension of `ker D`
(`HilbertBasis.index_evenToOddPart_gradedTensorSum_eq_finrank_sub`). When `S` and `T` have compact
resolvent, the graded dimension of `ker D` is multiplicative
(`HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub`), so the index of `D⁺` is the product
of the graded dimensions of the kernels of `S` and `T`:

`index D⁺ = (dim (ker S)₊ - dim (ker S)₋) * (dim (ker T)₊ - dim (ker T)₋)`

(`HilbertBasis.index_evenToOddPart_gradedTensorSum`). For the Hermitian dilations
`S = [[0, A†], [A, 0]]` and `T = [[0, B†], [B, 0]]` of closed operators `A` and `B` with closed
range, graded by `1 ⊕ -1`, the right-hand side is `index A * index B`.

## Main results

* `HilbertBasis.isFredholm_evenToOddPart_gradedTensorSum`: `D⁺` is Fredholm.
* `HilbertBasis.index_evenToOddPart_gradedTensorSum_eq_finrank_sub`: the index of `D⁺` is the
  graded dimension of `ker D`.
* `HilbertBasis.index_evenToOddPart_gradedTensorSum`: the index of `D⁺` is the product of the
  graded dimensions of `ker S` and `ker T`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530, for the even-to-odd part of the graded product `D_P ⊗ 1 + Γ ⊗ D_Q` and the
  multiplicativity of its index.
-/

public section

open UniformSpace TensorProduct LinearPMap Module
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {b : HilbertBasis ι ℂ E} {c : HilbertBasis κ ℂ F} {lam : ι → ℝ} {mu : κ → ℝ}
  {Γ : E →L[ℂ] E} {Γ' : F →L[ℂ] F}

/-- **The even-to-odd part of the graded tensor sum is Fredholm.** Let `Γ` and `Γ'` be involutions
of `E` and `F`, `Γ` self-adjoint, each only connecting basis vectors with opposite eigenvalues of
`S = b.diagonalPMap λ` and `T = c.diagonalPMap μ`, and let `D = S ⊗ 1 + Γ ⊗ T` have compact
resolvent, for instance because `S` and `T` do (`HilbertBasis.hasCompactResolvent_gradedTensorSum`).
Then the even-to-odd part `D⁺ : dom D ∩ (E ⊗̂ F)⁺ → (E ⊗̂ F)⁻` of `D`, for the total grading
`Γ ⊗ Γ'`, is a Fredholm operator. -/
theorem isFredholm_evenToOddPart_gradedTensorSum (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1)
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_ℂ ≠ 0 → lam k = -lam i) (hΓ'2 : Γ' * Γ' = 1)
    (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_ℂ ≠ 0 → mu l = -mu j)
    (hD : (b.gradedTensorSum c lam mu Γ).HasCompactResolvent) :
    (evenToOddPart fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c).IsFredholm :=
  isFredholm_evenToOddPart _
    (ContinuousLinearMap.involutive_of_mul_self_eq_one (mapLCompletion_mul_self_eq_one hΓ2 hΓ'2))
    ((isSelfAdjoint_gradedTensorSum hΓ hΓ2 hΓb).isFredholm_graphSnd_of_hasCompactResolvent hD)

/-- **The index of the even-to-odd part of the graded tensor sum.** Let `Γ` and `Γ'` be involutions
of `E` and `F`, `Γ` self-adjoint, each only connecting basis vectors with opposite eigenvalues of
`S = b.diagonalPMap λ` and `T = c.diagonalPMap μ`, and let `D = S ⊗ 1 + Γ ⊗ T` have compact
resolvent. Then the even-to-odd part `D⁺` of `D`, for the total grading `G = Γ ⊗ Γ'`, has index
the graded dimension of `ker D`:

`index D⁺ = dim (ker D ∩ (E ⊗̂ F)⁺) - dim (ker D ∩ (E ⊗̂ F)⁻)`,

where `(E ⊗̂ F)⁺` and `(E ⊗̂ F)⁻` are the `±1`-eigenspaces of `G`. -/
theorem index_evenToOddPart_gradedTensorSum_eq_finrank_sub (hΓ : IsSelfAdjoint Γ)
    (hΓ2 : Γ * Γ = 1) (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_ℂ ≠ 0 → lam k = -lam i) (hΓ'2 : Γ' * Γ' = 1)
    (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_ℂ ≠ 0 → mu l = -mu j)
    (hD : (b.gradedTensorSum c lam mu Γ).HasCompactResolvent) :
    (evenToOddPart fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c).index =
      (finrank ℂ ↥((b.gradedTensorSum c lam mu Γ).ker ⊓
          End.eigenspace (mapLCompletion Γ Γ' : End ℂ (Completion (E ⊗[ℂ] F))) 1) : ℤ) -
        finrank ℂ ↥((b.gradedTensorSum c lam mu Γ).ker ⊓
          End.eigenspace (mapLCompletion Γ Γ' : End ℂ (Completion (E ⊗[ℂ] F))) (-1)) :=
  have hD' := isSelfAdjoint_gradedTensorSum (c := c) (mu := mu) hΓ hΓ2 hΓb
  index_evenToOddPart _
    (ContinuousLinearMap.involutive_of_mul_self_eq_one (mapLCompletion_mul_self_eq_one hΓ2 hΓ'2))
    hD' (hD'.isClosed_range hD)

/-- **The index of the even-to-odd part of the graded tensor sum is multiplicative.** Let
`S = b.diagonalPMap λ` and `T = c.diagonalPMap μ` have compact resolvent, and let `Γ` and `Γ'` be
involutions of `E` and `F`, `Γ` self-adjoint, each only connecting basis vectors with opposite
eigenvalues. Then the even-to-odd part `D⁺` of `D = S ⊗ 1 + Γ ⊗ T`, for the total grading
`Γ ⊗ Γ'`, has index

`index D⁺ = (dim (ker S)₊ - dim (ker S)₋) * (dim (ker T)₊ - dim (ker T)₋)`,

where `(·)₊` and `(·)₋` are the `±1`-eigenspaces of the respective gradings. -/
theorem index_evenToOddPart_gradedTensorSum (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1)
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_ℂ ≠ 0 → lam k = -lam i) (hΓ'2 : Γ' * Γ' = 1)
    (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_ℂ ≠ 0 → mu l = -mu j)
    (hS : (b.diagonalPMap fun i ↦ (lam i : ℂ)).HasCompactResolvent)
    (hT : (c.diagonalPMap fun j ↦ (mu j : ℂ)).HasCompactResolvent) :
    (evenToOddPart fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c).index =
      ((finrank ℂ ↥((b.diagonalPMap fun i ↦ (lam i : ℂ)).ker ⊓
          End.eigenspace (Γ : End ℂ E) 1) : ℤ) -
          finrank ℂ ↥((b.diagonalPMap fun i ↦ (lam i : ℂ)).ker ⊓
            End.eigenspace (Γ : End ℂ E) (-1))) *
        ((finrank ℂ ↥((c.diagonalPMap fun j ↦ (mu j : ℂ)).ker ⊓
          End.eigenspace (Γ' : End ℂ F) 1) : ℤ) -
          finrank ℂ ↥((c.diagonalPMap fun j ↦ (mu j : ℂ)).ker ⊓
            End.eigenspace (Γ' : End ℂ F) (-1))) := by
  have := hS.finiteDimensional_ker
  have := hT.finiteDimensional_ker
  rw [index_evenToOddPart_gradedTensorSum_eq_finrank_sub hΓ hΓ2 hΓb hΓ'2 hΓ'c
    (hasCompactResolvent_gradedTensorSum hΓ hΓ2 hΓb hS hT)]
  exact finrank_ker_gradedTensorSum_inf_eigenspace_sub hΓ hΓ2 hΓb hΓ'2 hΓ'c

end HilbertBasis
