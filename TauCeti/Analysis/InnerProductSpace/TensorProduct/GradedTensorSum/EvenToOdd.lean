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
# The even-to-odd block of the graded tensor sum

Let `S = b.diagonalPMap λ` and `T = c.diagonalPMap μ` be self-adjoint operators on Hilbert spaces
`E` and `F`, diagonal in Hilbert bases `b` and `c` with real eigenvalues, and let `Γ` and `Γ'` be
gradings of `E` and `F` anticommuting with `S` and `T`, in the sense that `Γ` only connects `b i`
to basis vectors `b k` with `λ k = -λ i`, and similarly for `Γ'`. The graded tensor sum
`D = S ⊗ 1 + Γ ⊗ T` (`HilbertBasis.gradedTensorSum`) is self-adjoint and odd for the total grading
`Γ ⊗ Γ'` of `E ⊗̂ F` (`HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum`), so it has an
even-to-odd block

`D⁺ : dom D ∩ (E ⊗̂ F)₊ → (E ⊗̂ F)₋`,

the restriction of `D` to the even vectors of its domain with the graph norm
(`LinearPMap.evenToOddPart`). This is the operator whose index Atiyah and Singer compute for the
external product of two elliptic operators. This file shows:

* if `ker S` and `ker T` are finite-dimensional and `D` has closed range, then `D⁺` is a Fredholm
  operator (`HilbertBasis.isFredholm_evenToOddPart_gradedTensorSum`), and so it is when `D` has
  compact resolvent
  (`HilbertBasis.isFredholm_evenToOddPart_gradedTensorSum_of_hasCompactResolvent`);
* if `D` has closed range, the index of `D⁺` is the graded dimension of `ker D`
  (`HilbertBasis.index_evenToOddPart_gradedTensorSum_eq_finrank_sub`);
* its index is the product of the graded dimensions of `ker S` and `ker T`:

  `index D⁺ = (dim (ker S)₊ - dim (ker S)₋) * (dim (ker T)₊ - dim (ker T)₋)`

  (`HilbertBasis.index_evenToOddPart_gradedTensorSum`).

The kernel of `D⁺` is the even part of `ker D` and, since `D` is self-adjoint with closed range,
its cokernel is the odd part (`LinearPMap.index_evenToOddPart`); the graded dimension of `ker D`
is multiplicative (`HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub`). The kernel of
`D` is finite-dimensional because it is spanned by the `b i ⊗ c j` with `λ i = 0` and `μ j = 0`
(`HilbertBasis.finiteDimensional_ker_gradedTensorSum`), so `D` is Fredholm on its graph space
(`IsSelfAdjoint.isFredholm_graphSnd_iff`), and hence so is `D⁺`
(`LinearPMap.isFredholm_evenToOddPart`).

## Main results

* `HilbertBasis.isFredholm_evenToOddPart_gradedTensorSum`: the even-to-odd block of
  `S ⊗ 1 + Γ ⊗ T` is Fredholm.
* `HilbertBasis.isFredholm_evenToOddPart_gradedTensorSum_of_hasCompactResolvent`: the same when
  `S ⊗ 1 + Γ ⊗ T` has compact resolvent.
* `HilbertBasis.index_evenToOddPart_gradedTensorSum_eq_finrank_sub`: the index of the even-to-odd
  block is the graded dimension of the kernel of `S ⊗ 1 + Γ ⊗ T`.
* `HilbertBasis.index_evenToOddPart_gradedTensorSum`: its index is the product of the graded
  dimensions of `ker S` and `ker T`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530, for the even-to-odd block of the graded product `D_P ⊗ 1 + Γ ⊗ D_Q` and its
  index.
-/

public section

open UniformSpace TensorProduct LinearPMap Module
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {b : HilbertBasis ι 𝕜 E} {c : HilbertBasis κ 𝕜 F} {lam : ι → ℝ} {mu : κ → ℝ}
  {Γ : E →L[𝕜] E} {Γ' : F →L[𝕜] F}
  (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1) (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
  (hΓ'2 : Γ' * Γ' = 1) (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_𝕜 ≠ 0 → mu l = -mu j)
  (hR : IsClosed (LinearMap.range (b.gradedTensorSum c lam mu Γ).toFun :
    Set (Completion (E ⊗[𝕜] F))))

include hΓ hΓ2 hΓb hΓ'2 hΓ'c hR

/-- **The index of the even-to-odd block of the graded tensor sum is the graded dimension of its
kernel.** Let `Γ` and `Γ'` be gradings that only connect basis vectors with opposite eigenvalues
of `S = b.diagonalPMap λ` and `T = c.diagonalPMap μ`. If `D = S ⊗ 1 + Γ ⊗ T` has closed range,
for instance because it has compact resolvent (`IsSelfAdjoint.isClosed_range`), the even-to-odd
block `D⁺` of `D` for the total grading `G = Γ ⊗ Γ'` has index

`index D⁺ = dim (ker D ∩ (E ⊗̂ F)₊) - dim (ker D ∩ (E ⊗̂ F)₋)`,

where `(E ⊗̂ F)₊` and `(E ⊗̂ F)₋` are the `±1`-eigenspaces of `G`. -/
theorem index_evenToOddPart_gradedTensorSum_eq_finrank_sub :
    (evenToOddPart fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c).index =
      (finrank 𝕜 ↥((b.gradedTensorSum c lam mu Γ).ker ⊓
          End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) 1) : ℤ) -
        finrank 𝕜 ↥((b.gradedTensorSum c lam mu Γ).ker ⊓
          End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) (-1)) :=
  index_evenToOddPart _ (ContinuousLinearMap.involutive_of_mul_self_eq_one
      (mapLCompletion_mul_self_eq_one hΓ2 hΓ'2))
    (isSelfAdjoint_gradedTensorSum hΓ hΓ2 hΓb) hR

variable [FiniteDimensional 𝕜 (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker]
  [FiniteDimensional 𝕜 (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker]

/-- **The even-to-odd block of the graded tensor sum is Fredholm.** Let `Γ` and `Γ'` be gradings
that only connect basis vectors with opposite eigenvalues of `S = b.diagonalPMap λ` and
`T = c.diagonalPMap μ`, and let `ker S` and `ker T` be finite-dimensional. If
`D = S ⊗ 1 + Γ ⊗ T` has closed range, its even-to-odd block `D⁺ : dom D ∩ (E ⊗̂ F)₊ → (E ⊗̂ F)₋`
for the total grading `Γ ⊗ Γ'` is a Fredholm operator. -/
theorem isFredholm_evenToOddPart_gradedTensorSum :
    (evenToOddPart fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c).IsFredholm :=
  have := finiteDimensional_ker_gradedTensorSum hΓ hΓ2 hΓb (c := c) (mu := mu)
  isFredholm_evenToOddPart _ (ContinuousLinearMap.involutive_of_mul_self_eq_one
      (mapLCompletion_mul_self_eq_one hΓ2 hΓ'2))
    ((isSelfAdjoint_gradedTensorSum hΓ hΓ2 hΓb).isFredholm_graphSnd_iff.2 ⟨this, hR⟩)

/-- **The index of the even-to-odd block of the graded tensor sum.** Let `Γ` and `Γ'` be gradings
that only connect basis vectors with opposite eigenvalues of `S = b.diagonalPMap λ` and
`T = c.diagonalPMap μ`, and let `ker S` and `ker T` be finite-dimensional. If
`D = S ⊗ 1 + Γ ⊗ T` has closed range, the even-to-odd block `D⁺` of `D` for the total grading
`Γ ⊗ Γ'` has index

`index D⁺ = (dim (ker S)₊ - dim (ker S)₋) * (dim (ker T)₊ - dim (ker T)₋)`,

where `(·)₊` and `(·)₋` are the `±1`-eigenspaces of the respective gradings. -/
theorem index_evenToOddPart_gradedTensorSum :
    (evenToOddPart fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c).index =
      ((finrank 𝕜 ↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓
          End.eigenspace (Γ : End 𝕜 E) 1) : ℤ) -
          finrank 𝕜 ↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓
            End.eigenspace (Γ : End 𝕜 E) (-1))) *
        ((finrank 𝕜 ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓
          End.eigenspace (Γ' : End 𝕜 F) 1) : ℤ) -
          finrank 𝕜 ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓
            End.eigenspace (Γ' : End 𝕜 F) (-1))) := by
  rw [index_evenToOddPart_gradedTensorSum_eq_finrank_sub hΓ hΓ2 hΓb hΓ'2 hΓ'c hR]
  exact finrank_ker_gradedTensorSum_inf_eigenspace_sub hΓ hΓ2 hΓb hΓ'2 hΓ'c

end HilbertBasis

namespace HilbertBasis

variable {ι κ E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {b : HilbertBasis ι ℂ E} {c : HilbertBasis κ ℂ F} {lam : ι → ℝ} {mu : κ → ℝ}
  {Γ : E →L[ℂ] E} {Γ' : F →L[ℂ] F}

/-- **The even-to-odd block of a graded tensor sum with compact resolvent is Fredholm.** Let `Γ`
and `Γ'` be gradings that only connect basis vectors with opposite eigenvalues of
`S = b.diagonalPMap λ` and `T = c.diagonalPMap μ`, and let `D = S ⊗ 1 + Γ ⊗ T` have compact
resolvent, for instance because `S` and `T` do (`HilbertBasis.hasCompactResolvent_gradedTensorSum`).
Then the even-to-odd block `D⁺ : dom D ∩ (E ⊗̂ F)₊ → (E ⊗̂ F)₋` of `D`, for the total grading
`Γ ⊗ Γ'`, is a Fredholm operator. -/
theorem isFredholm_evenToOddPart_gradedTensorSum_of_hasCompactResolvent (hΓ : IsSelfAdjoint Γ)
    (hΓ2 : Γ * Γ = 1) (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_ℂ ≠ 0 → lam k = -lam i) (hΓ'2 : Γ' * Γ' = 1)
    (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_ℂ ≠ 0 → mu l = -mu j)
    (hD : (b.gradedTensorSum c lam mu Γ).HasCompactResolvent) :
    (evenToOddPart fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c).IsFredholm :=
  isFredholm_evenToOddPart _
    (ContinuousLinearMap.involutive_of_mul_self_eq_one (mapLCompletion_mul_self_eq_one hΓ2 hΓ'2))
    ((isSelfAdjoint_gradedTensorSum hΓ hΓ2 hΓb).isFredholm_graphSnd_of_hasCompactResolvent hD)

end HilbertBasis
