/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.LinearAlgebra.Matrix.Trace.Bipartite
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness
import TauCeti.Analysis.Matrix.Trace.Gram
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# Purifications and the Araki–Lieb inequality

A *purification* of a positive semidefinite matrix `ρ` on an index type `ι` is a vector `u` on a
product `ι × κ` such that `ρ` is the reduction of the rank-one matrix `u uᴴ` to the first factor,
`ρ = Tr₂ (u uᴴ)`. For a density matrix `ρ`, this presents a mixed state as the reduction of a pure
state of a larger system. A purification on `ι × κ` exists exactly when `ρ` has rank at most
`card κ`, and any two purifications on the same `ι × κ` differ by a unitary of the auxiliary
factor `κ`.

Writing `u` as the column stacking of a matrix `X`, the two reductions of `u uᴴ` are `(Xᴴ * X)ᵀ` and
`X * Xᴴ`. Hence existence and uniqueness of purifications are those of Gram factorizations, and the
two reductions, which have the same nonzero eigenvalues, have the same von Neumann entropy.

Applied to a purification of a density matrix `ρ` of a bipartite system, this converts the
subadditivity of the entropy into the **Araki–Lieb inequality** `|S(ρ_A) - S(ρ_B)| ≤ S(ρ)`, where
`ρ_A = Tr₂ ρ` and `ρ_B = Tr₁ ρ`. With subadditivity it says that `S(ρ_A)`, `S(ρ_B)` and `S(ρ)`
satisfy the three triangle inequalities. The normalization `Tr ρ = 1` cannot be dropped: for
`ρ = 10 • (diagonal ![1/2, 1/2] ⊗ₖ diagonal ![1, 0])` the right-hand side is negative.

## Main results

* `Matrix.PosSemidef.partialTraceRight_vecMulVec_vec_transpose_sqrt`: the canonical purification,
  by the square root of `ρ`.
* `Matrix.exists_partialTraceRight_vecMulVec_star_eq_iff`: `ρ` has a purification on `ι × κ` if and
  only if it is positive semidefinite of rank at most `card κ`.
* `Matrix.partialTraceRight_vecMulVec_star_eq_iff`: unitary equivalence of purifications.
* `Matrix.vonNeumannEntropy_partialTraceRight_vecMulVec_star`: the two reductions of a pure state
  have the same entropy.
* `Matrix.PosSemidef.abs_sub_vonNeumannEntropy_partialTrace_le`: the Araki–Lieb inequality.

## References

* H. Araki, E. H. Lieb, *Entropy inequalities*, Comm. Math. Phys. **18** (1970), 160–170.
* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  Theorems 2.10, 2.12 and 5.25.
* I. Bengtsson, K. Zyczkowski, *Geometry of Quantum States*, second edition, Cambridge University
  Press, 2017, Section 13.4.
-/

public section

open scoped Kronecker ComplexOrder MatrixOrder

namespace Matrix

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]

/-! ### Existence and uniqueness of purifications -/

/-- **The canonical purification.** A positive semidefinite matrix `ρ` on `ι` is the reduction to
the first factor of `u uᴴ`, where `u` on `ι × ι` has the entries of the square root of `ρ`,
`u (i, j) = (√ρ) i j`. -/
theorem PosSemidef.partialTraceRight_vecMulVec_vec_transpose_sqrt {ρ : Matrix ι ι 𝕜}
    (hρ : ρ.PosSemidef) :
    open scoped Classical in
    Matrix.partialTraceRight (vecMulVec (CFC.sqrt ρ)ᵀ.vec (star (CFC.sqrt ρ)ᵀ.vec)) = ρ := by
  classical
  have hs : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg ρ)).1
  have hT : (CFC.sqrt ρ)ᵀᴴᵀ = (CFC.sqrt ρ)ᴴ := by ext; simp
  rw [partialTraceRight_vecMulVec_vec_star, transpose_mul, transpose_transpose, hT, hs,
    CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]

omit [Fintype ι] in
/-- **Existence of purifications.** A square matrix on `ι` is the reduction to the first factor of
`u uᴴ` for some vector `u` on `ι × κ` if and only if it is positive semidefinite of rank at most
`card κ`. -/
theorem exists_partialTraceRight_vecMulVec_star_eq_iff [Finite ι] {ρ : Matrix ι ι 𝕜} :
    (∃ u : ι × κ → 𝕜, partialTraceRight (vecMulVec u (star u)) = ρ) ↔
      ρ.PosSemidef ∧ ρ.rank ≤ Fintype.card κ := by
  rw [← posSemidef_transpose_iff, ← rank_transpose ρ,
    posSemidef_and_rank_le_iff_eq_conjTranspose_mul_self, vec_bijective.surjective.exists]
  simp only [partialTraceRight_vecMulVec_vec_star]
  exact exists_congr fun X ↦ ⟨fun h ↦ by rw [← h, transpose_transpose],
    fun h ↦ by rw [← h, transpose_transpose]⟩

/-- **Unitary equivalence of purifications.** Two vectors `u` and `v` on `ι × κ` have the same
reduction to the first factor, `Tr₂ (u uᴴ) = Tr₂ (v vᴴ)`, if and only if `v = (1 ⊗ U) u` for a
unitary `U` of the second factor. -/
theorem partialTraceRight_vecMulVec_star_eq_iff [DecidableEq ι] [DecidableEq κ]
    {u v : ι × κ → 𝕜} :
    partialTraceRight (vecMulVec u (star u)) = partialTraceRight (vecMulVec v (star v)) ↔
      ∃ U ∈ unitaryGroup κ 𝕜, v = ((1 : Matrix ι ι 𝕜) ⊗ₖ U) *ᵥ u := by
  obtain ⟨X, rfl⟩ := vec_bijective.surjective u
  obtain ⟨Y, rfl⟩ := vec_bijective.surjective v
  simp only [partialTraceRight_vecMulVec_vec_star, transpose_inj,
    TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul, ← vec_mul_eq_mulVec, vec_inj,
    Subtype.exists, exists_prop]

/-! ### The two reductions of a pure state -/

variable [DecidableEq ι] [DecidableEq κ]

/-- The Gram matrices `Aᴴ * A` and `A * Aᴴ` of a rectangular matrix have the same von Neumann
entropy. -/
theorem vonNeumannEntropy_conjTranspose_mul_self (A : Matrix ι κ 𝕜) :
    (Aᴴ * A).vonNeumannEntropy = (A * Aᴴ).vonNeumannEntropy := by
  rw [vonNeumannEntropy_def, trace_cfc_conjTranspose_mul_self A Real.negMulLog_zero,
    vonNeumannEntropy_def]

/-- **The two halves of a pure state** have the same von Neumann entropy:
`S(Tr₂ (u uᴴ)) = S(Tr₁ (u uᴴ))` for every vector `u` on `ι × κ`, normalized or not. -/
theorem vonNeumannEntropy_partialTraceRight_vecMulVec_star (u : ι × κ → 𝕜) :
    (partialTraceRight (vecMulVec u (star u))).vonNeumannEntropy =
      (partialTraceLeft (vecMulVec u (star u))).vonNeumannEntropy := by
  obtain ⟨X, rfl⟩ := vec_bijective.surjective u
  rw [partialTraceRight_vecMulVec_vec_star, partialTraceLeft_vecMulVec_vec_star,
    vonNeumannEntropy_transpose, vonNeumannEntropy_conjTranspose_mul_self]

/-! ### The Araki–Lieb inequality -/

/-- One half of the Araki–Lieb inequality: `S(Tr₂ ρ) ≤ S(Tr₁ ρ) + S(ρ)` for a density matrix. -/
private theorem PosSemidef.vonNeumannEntropy_partialTraceRight_le {ρ : Matrix (ι × κ) (ι × κ) 𝕜}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    ρ.partialTraceRight.vonNeumannEntropy ≤
      ρ.partialTraceLeft.vonNeumannEntropy + ρ.vonNeumannEntropy := by
  -- Purify `ρ` by a vector `u` on `(ι × κ) × μ`, where `μ = ι × κ`.
  obtain ⟨u, hu⟩ := (exists_partialTraceRight_vecMulVec_star_eq_iff (κ := ι × κ)).2
    ⟨hρ, ρ.rank_le_card_width⟩
  set P := vecMulVec u (star u)
  let e := Equiv.prodAssoc ι κ (ι × κ)
  -- Regrouped as a vector on `ι × (κ × μ)`, `u` is a purification of `ρ_ι = Tr₂ ρ`.
  have hP : reindex e e P = vecMulVec (u ∘ e.symm) (star (u ∘ e.symm)) :=
    submatrix_vecMulVec u (star u) e.symm e.symm
  -- Subadditivity for the reduction of `u uᴴ` to `κ × μ`.
  have hsub := PosSemidef.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft
    (ρ := (reindex e e P).partialTraceLeft)
    (hP ▸ (posSemidef_vecMulVec_self_star _).partialTraceLeft)
    (by rw [trace_partialTraceLeft, trace_reindex_self, ← trace_partialTraceRight, hu, htr])
  -- The complementary reductions of `u uᴴ` to `ι` and `κ × μ`, and to `ι × κ` and `μ`, have equal
  -- entropies.
  rwa [partialTraceRight_partialTraceLeft_reindex_prodAssoc,
    partialTraceLeft_partialTraceLeft_reindex_prodAssoc, hP,
    ← vonNeumannEntropy_partialTraceRight_vecMulVec_star, ← hP,
    ← vonNeumannEntropy_partialTraceRight_vecMulVec_star, partialTraceRight_reindex_prodAssoc,
    hu] at hsub

/-- **The Araki–Lieb inequality.** For a density matrix `ρ` of a bipartite system, the entropies of
its two reduced density matrices differ by at most the entropy of `ρ`:
`|S(Tr₂ ρ) - S(Tr₁ ρ)| ≤ S(ρ)`. -/
theorem PosSemidef.abs_sub_vonNeumannEntropy_partialTrace_le {ρ : Matrix (ι × κ) (ι × κ) 𝕜}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    |ρ.partialTraceRight.vonNeumannEntropy - ρ.partialTraceLeft.vonNeumannEntropy| ≤
      ρ.vonNeumannEntropy := by
  -- The second half is the first one for `ρ` with its two factors swapped.
  have h := PosSemidef.vonNeumannEntropy_partialTraceRight_le
    (ρ := reindex (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) ρ)
    (by simpa only [reindex_apply] using hρ.submatrix _) (by rw [trace_reindex_self, htr])
  rw [partialTraceRight_reindex_prodComm, partialTraceLeft_reindex_prodComm,
    vonNeumannEntropy_reindex] at h
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨hρ.vonNeumannEntropy_partialTraceRight_le htr, h⟩

end Matrix
