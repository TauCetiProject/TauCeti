/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.PEquiv
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram

/-!
# The highest coefficient of a Weyl module

Let `μ` be a Young diagram and `p : Fin N ≃ Fin n` a numbering of the `N` rows of an `N × n`
matrix by its columns, `n ≥ μ.colLen 0`. The **permutation array** `y_p = p.toPEquiv.toMatrix` has
entry `1` in row `a` and column `p a`, and `0` elsewhere. Its evaluation vector
`v = ev_{y_p}` (`TauCeti.DualWeylModule.evalVector`), the values at `y_p` of the standard
bideterminants, spans the highest weight line of the Weyl module of shape `μ` for the order of the
rows by `p` (this is not used or proved here). This file computes its length and its matrix
coefficient for the contravariant form `⟨v, w⟩ = v ⬝ᵥ (G *ᵥ w)` of the Gram matrix `G`
(`TauCeti.DualWeylModule.gramMatrix`). The highest coefficient is the function that appears in
the matrix coefficients of holomorphic discrete series of unitary groups and, restricted to a
compact unitary group, in the Schur orthogonality relations for the Weyl modules.

Since `S(g) *ᵥ ev_{y_p} = ev_{g * y_p}`, the coefficient is the Weyl kernel `K(y_p, g * y_p)`,
the product over the columns `j` of `μ` of the leading `μ.colLen j` minors of
`y_pᵀ * gᵀ * y_p`, which is `gᵀ` with rows and columns renumbered by `p`. These leading minors
are the principal minors of `g` on the sets `{a | p a < μ.colLen j}`
(`TauCeti.DualWeylModule.weylKernel_toMatrix_toPEquiv_mul`). In particular `⟨v, v⟩ = 1`, and the
entries of `v` are integers, so `v` is also a unit vector for the Hermitian form
`star v ⬝ᵥ (G *ᵥ w)` over `ℂ`.

Over a field, twisting by `det ^ e` turns the product of these principal minors into the
product of principal minors `m_w(g)` of the weight `w a = e + λ_{p a}`, `λ_i = μ.rowLen i` the
highest weight of `μ` (`Matrix.principalMinorProd`): the superlevel set
`{a | t ≤ e + λ_{p a}}` is `{a | p a < μ.colLen (t - e - 1)}` for `t > e`, and everything for
`t ≤ e`. So the highest coefficient of the representation `g ↦ det g ^ e • S(g)` of
`GL_N` (`TauCeti.DualWeylModule.schurRep`) is `m_w`.

## Main results

* `TauCeti.DualWeylModule.weylKernel_toMatrix_toPEquiv_mul`: `K(y_p, g * y_p)` is the product
  over the columns `j` of `μ` of the principal minors of `g` on `{a | p a < μ.colLen j}`.
* `TauCeti.DualWeylModule.dotProduct_gramMatrix_mulVec_evalVector_toMatrix_toPEquiv` and
  `TauCeti.DualWeylModule.star_evalVector_toMatrix_toPEquiv`: the evaluation vector of a
  permutation array has length `1`, and is fixed by `star`.
* `DualWeylModule.dotProduct_gramMatrix_mulVec_schurMatrix_mulVec_evalVector_toMatrix_toPEquiv`:
  the matrix coefficient `⟨v, S(g) *ᵥ v⟩` as a product of principal minors, over any commutative
  ring.
* `Matrix.principalMinorProd_const_add_rowLen`: the product of principal minors of the weight
  `a ↦ e + μ.rowLen (r a)` of an invertible matrix.
* `DualWeylModule.dotProduct_gramMatrix_mulVec_schurRep_mulVec_evalVector_toMatrix_toPEquiv`:
  the highest coefficient `⟨v, ρ(g) *ᵥ v⟩` of `ρ = schurRep μ e` is `m_w(g)` with
  `w a = e + μ.rowLen (p a)`.

## References

* R. Goodman, N. R. Wallach, *Symmetry, Representations, and Invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5 (highest weight vectors of the polynomial representations of
  `GL_n`).

The computation of the highest coefficient through the Weyl kernel at a permutation array follows
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
`src/Lib/GLn/SchurModule/SchurOrthogonality.lean` and `src/Lib/GLn/SchurModule/GramMatrix.lean`
(`New.weylRep_coeff_eq_prod_weightMinors`, `New.gramForm_highestVector_self`,
`New.GL.weylNormSq_weylEval_permArray`).
-/

public section

open Matrix Finset

namespace Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The product of principal minors of an invertible matrix `g` for the weight
`a ↦ e + μ.rowLen (r a)`, `μ` a Young diagram and `r a` a row index of `μ` for each `a`: it is
`det(g) ^ e` times the product over the columns `j` of `μ` of the principal minors of `g` on
`{a | r a < μ.colLen j}`. -/
theorem principalMinorProd_const_add_rowLen {g : Matrix ι ι K} (hg : g.det ≠ 0) (μ : YoungDiagram)
    (r : ι → ℕ) (e : ℤ) :
    g.principalMinorProd (fun a ↦ e + μ.rowLen (r a)) =
      g.det ^ e * ∏ j : Fin (μ.rowLen 0), g.principalMinor {a | r a < μ.colLen j} := by
  rw [principalMinorProd_eq_zpow_mul_prod_Ioc hg (c := e) (M := e + μ.rowLen 0) (fun a ↦ by omega)
    fun a ↦ by have := μ.rowLen_anti 0 (r a) (Nat.zero_le _); omega]
  congr 1
  rw [Fin.prod_univ_eq_prod_range (fun j ↦ g.principalMinor {a | r a < μ.colLen j})]
  -- Number the levels `e < t ≤ e + μ.rowLen 0` by the columns `j = t - e - 1` of `μ`.
  refine prod_nbij' (fun t ↦ (t - e - 1).toNat) (fun j ↦ e + j + 1) (fun t ht ↦ ?_)
    (fun j hj ↦ ?_) (fun t ht ↦ ?_) (fun j _ ↦ by omega) fun t ht ↦ ?_
  · simp only [mem_Ioc, mem_range] at ht ⊢
    omega
  · simp only [mem_Ioc, mem_range] at hj ⊢
    omega
  · simp only [mem_Ioc] at ht
    omega
  · simp only [mem_Ioc] at ht
    congr 1
    ext a
    -- `t ≤ e + λ_i` says that the box `(i, t - e - 1)` lies in `μ`.
    simp only [mem_filter, mem_univ, true_and]
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
    omega

end Matrix

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {N n : ℕ} {μ : YoungDiagram}

/-- **The Weyl kernel at a permutation array.** For a numbering `p` of the rows by the columns
and the array `y_p` with entry `1` in row `a` and column `p a`, `K(y_p, g * y_p)` is the product
over the columns `j` of `μ` of the principal minors of `g` on the rows `a` with
`p a < μ.colLen j`. -/
theorem weylKernel_toMatrix_toPEquiv_mul (hμ : μ.colLen 0 ≤ n) (p : Fin N ≃ Fin n)
    (g : Matrix (Fin N) (Fin N) R) :
    weylKernel μ hμ p.toPEquiv.toMatrix (g * p.toPEquiv.toMatrix) =
      ∏ j : Fin (μ.rowLen 0), g.principalMinor {a | (p a : ℕ) < μ.colLen j} := by
  have hy : (g * p.toPEquiv.toMatrix)ᵀ * p.toPEquiv.toMatrix = gᵀ.submatrix p.symm p.symm := by
    rw [transpose_mul, ← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, Matrix.mul_assoc,
      PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul, submatrix_submatrix,
      Function.id_comp, Function.comp_id]
  rw [weylKernel_def, hy]
  refine prod_congr rfl fun j _ ↦ ?_
  -- The leading minor of size `μ.colLen j` is the principal minor on `p⁻¹ {0, …, k - 1}`.
  have hk : μ.colLen j ≤ n := (μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ
  have hS : univ.map ((Fin.castLEEmb hk).trans p.symm.toEmbedding) =
      ({a | (p a : ℕ) < μ.colLen j} : Finset (Fin N)) := by
    ext a
    simp only [mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
      Fin.castLEEmb_apply, Equiv.coe_toEmbedding, mem_filter]
    refine ⟨?_, fun ha ↦ ⟨⟨p a, ha⟩, by ext; simp⟩⟩
    rintro ⟨i, rfl⟩
    simp
  rw [submatrix_submatrix, ← principalMinor_transpose, ← hS, ← principalMinor_submatrix,
    principalMinor_univ, Function.Embedding.coe_trans, Fin.coe_castLEEmb, Equiv.coe_toEmbedding]

/-- The Weyl kernel of a permutation array with itself is `1`. -/
@[simp]
theorem weylKernel_toMatrix_toPEquiv_self (hμ : μ.colLen 0 ≤ n) (p : Fin N ≃ Fin n) :
    weylKernel μ hμ (p.toPEquiv.toMatrix : Matrix (Fin N) (Fin n) R) p.toPEquiv.toMatrix = 1 := by
  simpa using weylKernel_toMatrix_toPEquiv_mul hμ p (1 : Matrix (Fin N) (Fin N) R)

/-- **The evaluation vector of a permutation array has length one.** The evaluation vector `v`
of a permutation array satisfies `⟨v, v⟩ = v ⬝ᵥ (G *ᵥ v) = 1` for the Gram matrix `G`. -/
@[simp]
theorem dotProduct_gramMatrix_mulVec_evalVector_toMatrix_toPEquiv (hμ : μ.colLen 0 ≤ n)
    (p : Fin N ≃ Fin n) :
    evalVector μ hμ (p.toPEquiv.toMatrix : Matrix (Fin N) (Fin n) R) ⬝ᵥ
      (gramMatrix R N μ *ᵥ evalVector μ hμ p.toPEquiv.toMatrix) = 1 := by
  rw [← weylKernel_eq_dotProduct_gramMatrix_mulVec, weylKernel_toMatrix_toPEquiv_self]

/-- The evaluation vector of a permutation array has integer entries, so it is fixed by `star`.
Together with `TauCeti.DualWeylModule.dotProduct_gramMatrix_mulVec_evalVector_toMatrix_toPEquiv`
it is a unit vector for the Hermitian form `star v ⬝ᵥ (G *ᵥ w)` as well. -/
@[simp]
theorem star_evalVector_toMatrix_toPEquiv [StarRing R] (hμ : μ.colLen 0 ≤ n)
    (p : Fin N ≃ Fin n) :
    star (evalVector μ hμ (p.toPEquiv.toMatrix : Matrix (Fin N) (Fin n) R)) =
      evalVector μ hμ p.toPEquiv.toMatrix := by
  have hy : (p.toPEquiv.toMatrix : Matrix (Fin N) (Fin n) R) =
      (p.toPEquiv.toMatrix : Matrix (Fin N) (Fin n) ℤ).map (Int.castRingHom R) := by
    ext a i
    simp only [PEquiv.toMatrix_apply, map_apply, apply_ite (Int.castRingHom R), map_one, map_zero]
  rw [hy, evalVector_map]
  funext U
  simp

/-- **The matrix coefficient at the evaluation vector of a permutation array**, over any
commutative ring: for the evaluation vector `v` of a permutation array `y_p`,
`⟨v, S(g) *ᵥ v⟩ = v ⬝ᵥ (G *ᵥ (S(g) *ᵥ v))` is the product over the columns `j` of `μ` of the
principal minors of `g` on `{a | p a < μ.colLen j}`. -/
theorem dotProduct_gramMatrix_mulVec_schurMatrix_mulVec_evalVector_toMatrix_toPEquiv
    (hμ : μ.colLen 0 ≤ n) (p : Fin N ≃ Fin n) (g : Matrix (Fin N) (Fin N) R) :
    evalVector μ hμ (p.toPEquiv.toMatrix : Matrix (Fin N) (Fin n) R) ⬝ᵥ
        (gramMatrix R N μ *ᵥ (schurMatrix μ g *ᵥ evalVector μ hμ p.toPEquiv.toMatrix)) =
      ∏ j : Fin (μ.rowLen 0), g.principalMinor {a | (p a : ℕ) < μ.colLen j} := by
  rw [schurMatrix_mulVec_evalVector, ← weylKernel_eq_dotProduct_gramMatrix_mulVec,
    weylKernel_toMatrix_toPEquiv_mul]

/-- **The highest coefficient.** Over a field `K`, for the evaluation vector `v` of a permutation
array `y_p` and the representation `ρ = schurRep μ e`, `g ↦ det g ^ e • S(g)`, of `GL_N(K)`, the
coefficient `⟨v, ρ(g) *ᵥ v⟩ = v ⬝ᵥ (G *ᵥ (ρ(g) *ᵥ v))` is the product of principal minors `m_w(g)`
of the weight `w a = e + μ.rowLen (p a)`. -/
theorem dotProduct_gramMatrix_mulVec_schurRep_mulVec_evalVector_toMatrix_toPEquiv
    {K : Type*} [Field K] [DecidableEq (BoundedSSYT N μ)] (hμ : μ.colLen 0 ≤ n)
    (p : Fin N ≃ Fin n) (e : ℤ) (g : GL (Fin N) K) :
    evalVector μ hμ (p.toPEquiv.toMatrix : Matrix (Fin N) (Fin n) K) ⬝ᵥ
        (gramMatrix K N μ *ᵥ
          ((schurRep μ e g : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) K) *ᵥ
            evalVector μ hμ p.toPEquiv.toMatrix)) =
      (g : Matrix (Fin N) (Fin N) K).principalMinorProd fun a ↦ e + μ.rowLen (p a) := by
  rw [coe_schurRep_apply, smul_mulVec, mulVec_smul, dotProduct_smul,
    dotProduct_gramMatrix_mulVec_schurMatrix_mulVec_evalVector_toMatrix_toPEquiv,
    principalMinorProd_const_add_rowLen (g.det_ne_zero) μ (fun a ↦ (p a : ℕ)) e, smul_eq_mul,
    Units.val_zpow_eq_zpow_val, Matrix.GeneralLinearGroup.val_det_apply]

end TauCeti.DualWeylModule
