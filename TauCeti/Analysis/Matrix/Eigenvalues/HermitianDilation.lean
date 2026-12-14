/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.HermitianDilation.Spectrum
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Eigenvalues of the block matrix `[[0, B], [Bᴴ, 0]]`

For a rectangular matrix `B : Matrix m n 𝕜`, the Hermitian block matrix `[[0, B], [Bᴴ, 0]]`
indexed by `m ⊕ n` is the Hermitian dilation of `B`, read in the standard basis. Its decreasingly
ordered eigenvalues are the singular values of `B`, then zeros, then the negated singular values
in increasing order (`Matrix.IsHermitian.eigenvalues₀_fromBlocks_zero`). In particular the
spectrum of a bipartite graph is symmetric about `0`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Theorem 7.3.3.
-/

public section

open Module (finrank)

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The eigenvalue at index `i` of the Hermitian block matrix `[[0, B], [Bᴴ, 0]]` is
`σᵢ - σ_{N - 1 - i}`, where `σ` lists the singular values of `B` and `N = card m + card n`; at
most one of the two terms is nonzero. -/
theorem IsHermitian.eigenvalues₀_fromBlocks_zero {B : Matrix m n 𝕜}
    (hB : (Matrix.fromBlocks 0 B Bᴴ 0).IsHermitian) (i : Fin (Fintype.card (m ⊕ n))) :
    hB.eigenvalues₀ i = (toEuclideanLin B).singularValues i -
      (toEuclideanLin B).singularValues (Fintype.card (m ⊕ n) - 1 - i) := by
  set A := toEuclideanLin B
  -- The coordinate map `z ↦ (z ∘ inr, z ∘ inl)` intertwines the block matrix with the dilation.
  let f : EuclideanSpace 𝕜 (m ⊕ n) →ₗ[𝕜] WithLp 2 (EuclideanSpace 𝕜 n × EuclideanSpace 𝕜 m) :=
    { toFun z := WithLp.toLp 2 (WithLp.toLp 2 fun j ↦ z (Sum.inr j),
        WithLp.toLp 2 fun i ↦ z (Sum.inl i))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hfz (z : EuclideanSpace 𝕜 (m ⊕ n)) : f z = WithLp.toLp 2
      (WithLp.toLp 2 fun j ↦ z (Sum.inr j), WithLp.toLp 2 fun i ↦ z (Sum.inl i)) := rfl
  have hf : Function.Injective f := by
    intro z w h
    have h₁ := congrArg (fun x ↦ (WithLp.ofLp (WithLp.ofLp x).1)) h
    have h₂ := congrArg (fun x ↦ (WithLp.ofLp (WithLp.ofLp x).2)) h
    ext (k | k)
    · exact congrFun h₂ k
    · exact congrFun h₁ k
  have hcomm : f ∘ₗ toEuclideanLin (Matrix.fromBlocks 0 B Bᴴ 0) = A.hermitianDilation ∘ₗ f := by
    ext z : 1
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> ext j <;>
      simp [hfz, A, LinearMap.hermitianDilation_apply, ← toEuclideanLin_conjTranspose_eq_adjoint,
        fromBlocks_mulVec, Function.comp_def]
  have hN : finrank 𝕜 (WithLp 2 (EuclideanSpace 𝕜 n × EuclideanSpace 𝕜 m)) =
      Fintype.card (m ⊕ n) := by
    rw [(WithLp.linearEquiv 2 𝕜 _).finrank_eq, Module.finrank_prod, finrank_euclideanSpace,
      finrank_euclideanSpace, Fintype.card_sum, add_comm]
  rw [hB.eigenvalues₀_eq_eigenvalues,
    (isSymmetric_toEuclideanLin_iff.mpr hB).eigenvalues_eq_of_comp_eq finrank_euclideanSpace
      A.isSymmetric_hermitianDilation hN hf hcomm,
    A.eigenvalues_hermitianDilation]

end Matrix
