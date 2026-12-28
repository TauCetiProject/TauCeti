/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Idempotents
import Mathlib.Tactic.FinCases

/-!
# The primitive idempotents and the eigenmatrix of a strongly regular graph

Let `G` be a strongly regular graph with parameters `(n, k, ℓ, μ)` that is neither complete nor
edgeless, with adjacency matrix `A`, all-ones matrix `J` and restricted eigenvalues
`r = srgEigenvalueR k ℓ μ` and `s = srgEigenvalueS k ℓ μ`. Its diagonal, edges and nonedges form a
symmetric association scheme with two classes (`SimpleGraph.IsSRGWith.isAssocScheme_srgClass`),
whose adjacency matrices are `I`, `A` and `J - I - A`. The spectral idempotents `J / n`,
`E_r = SimpleGraph.idempotentR G k ℓ μ` and `E_s = SimpleGraph.idempotentS G k ℓ μ` are a family
of primitive idempotents of this scheme, in the sense of `TauCeti.IsPrimitiveIdempotents`, so the
whole theory of the eigenmatrices and the Krein parameters of a scheme applies to them.

With respect to this family, the first eigenmatrix of the scheme, whose entry `P_ij` is the
eigenvalue of the `j`-th adjacency matrix on the column space of the `i`-th idempotent, has rows
`(1, k, n - k - 1)`, `(1, r, -1 - r)` and `(1, s, -1 - s)`: `A` acts on the columns of `J / n`,
`E_r`, `E_s` by `k`, `r`, `s`, and `J` kills the columns of `E_r` and `E_s`.

## Main results

* `SimpleGraph.IsSRGWith.isPrimitiveIdempotents`: `![J / n, E_r, E_s]` is a family of primitive
  idempotents of the scheme of `G`.
* `SimpleGraph.IsSRGWith.eigenmatrix_srgClass`: the first eigenmatrix of the scheme of `G` with
  respect to this family.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §11.2,
  p. 167.
-/

public section

open Matrix TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}

/-- **The primitive idempotents of a strongly regular graph.** For a strongly regular graph that is
neither complete nor edgeless, `J / n`, `E_r` and `E_s` are a family of primitive idempotents of
the association scheme of its diagonal, edges and nonedges. The adjacency matrix decomposes as
`A = k J / n + r E_r + s E_s`
(`SimpleGraph.IsSRGWith.adjMatrix_eq_smul_add_smul_idempotentR_add_smul_idempotentS`). -/
theorem IsSRGWith.isPrimitiveIdempotents (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤)
    (hbot : G ≠ ⊥) :
    IsPrimitiveIdempotents G.srgClass
      ![(Fintype.card V : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)), G.idempotentR k ℓ μ,
        G.idempotentS k ℓ μ] where
  complete := h.completeOrthogonalIdempotents htop hbot
  ne_zero i := by
    obtain ⟨v, -, -⟩ := ne_bot_iff_exists_adj.1 hbot
    have : Nonempty V := ⟨v⟩
    fin_cases i
    · intro hJ
      have := congr_fun₂ hJ v v
      simp at this
    · exact h.idempotentR_ne_zero htop hbot
    · exact h.idempotentS_ne_zero htop hbot
  mem_bmAlgebra i := by
    fin_cases i
    · exact smul_of_one_mem_bmAlgebra_srgClass
    · exact idempotentR_mem_bmAlgebra_srgClass k ℓ μ
    · exact idempotentS_mem_bmAlgebra_srgClass k ℓ μ
  apply_zero := rfl

/-- **The eigenmatrix of a strongly regular graph.** For a strongly regular graph that is neither
complete nor edgeless, the first eigenmatrix of its scheme with respect to the primitive
idempotents `J / n`, `E_r` and `E_s` has rows `(1, k, n - k - 1)`, `(1, r, -1 - r)` and
`(1, s, -1 - s)`. -/
theorem IsSRGWith.eigenmatrix_srgClass (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤)
    (hbot : G ≠ ⊥) :
    eigenmatrix G.srgClass
        ![(Fintype.card V : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)), G.idempotentR k ℓ μ,
          G.idempotentS k ℓ μ] =
      !![1, (k : ℝ), (n : ℝ) - k - 1;
        1, srgEigenvalueR k ℓ μ, -1 - srgEigenvalueR k ℓ μ;
        1, srgEigenvalueS k ℓ μ, -1 - srgEigenvalueS k ℓ μ] := by
  have hE := h.isPrimitiveIdempotents htop hbot
  have hO := (h.completeOrthogonalIdempotents htop hbot).ortho
  set J := (Fintype.card V : ℝ)⁻¹ • (Matrix.of fun _ _ ↦ (1 : ℝ) : Matrix V V ℝ) with hJdef
  obtain ⟨v, -, -⟩ := ne_bot_iff_exists_adj.1 hbot
  have : Nonempty V := ⟨v⟩
  -- The all-ones matrix is `n • J`, and the adjacency matrix of class `2` is `n J - I - A`.
  have hJ : (Matrix.of fun _ _ ↦ (1 : ℝ) : Matrix V V ℝ) = (n : ℝ) • J := by
    rw [hJdef, smul_smul, ← h.card, mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
      one_smul]
  have h2 : adjMat G.srgClass 2 = (n : ℝ) • J - 1 - G.adjMatrix ℝ := by
    rw [adjMat_srgClass_two, adjMatrix_compl_eq_of_one_sub_one_sub_adjMatrix, Pi.one_def,
      Pi.one_def, hJ]
  have hJJ : J * J = J := isIdempotentElem_inv_card_smul_of_one.eq
  have hAJ : G.adjMatrix ℝ * J = (k : ℝ) • J := by
    rw [hJdef, mul_smul_comm, h.regular.adjMatrix_mul_of_one, smul_comm]
  have hJR : J * G.idempotentR k ℓ μ = 0 := hO (i := 0) (j := 1) (by decide)
  have hJS : J * G.idempotentS k ℓ μ = 0 := hO (i := 0) (j := 2) (by decide)
  ext i j
  refine eigenmatrix_eq_of_adjMat_mul_eq_smul hE ?_
  fin_cases i <;> fin_cases j
  all_goals simp [h2, sub_mul, hJJ, hAJ, hJR, hJS, h.adjMatrix_mul_idempotentR,
    h.adjMatrix_mul_idempotentS, sub_smul]
  -- the remaining goal is the entry `n - k - 1` of the first row
  abel

end SimpleGraph
