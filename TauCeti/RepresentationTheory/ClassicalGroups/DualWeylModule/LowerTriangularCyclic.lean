/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.BlockSucc
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.LDU
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.LeadingMinor.Basic
import TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Evaluation

/-!
# Cyclic vectors for the lower triangular subgroup of `GL_N` inside `GL_{N+1}`

This file proves the cyclic-vector property of the lower triangular subgroup of `GL_N` acting via
`Matrix.blockSucc` on the Weyl module of `GL_{N+1}`, in the coordinates dual to the standard
bideterminant basis of the dual Weyl module: `v` is read as a linear functional on the dual Weyl
module, and `schurMatrix μ g *ᵥ v` precomposes it with the substitution `y ↦ g * y`. In
characteristic zero this underlies multiplicity-at-most-one branching from `GL_{N+1}` to `GL_N`.
In positive characteristic it is not a statement about the dual Weyl module itself.

The proof is algebraic. Let `u` be the identity matrix with its last row replaced by ones. By the
`LDU` factorization, a matrix `z` outside the zero locus of a certain product of minors factors as
`blockSucc g * u * B` with `g` invertible lower triangular and `B` upper triangular. As `B` rescales
the evaluation vector at `1`, the evaluation vector at `z` is a multiple of the translate by `g` of
the evaluation vector at `u`, and over an infinite field the evaluation vectors at such `z` span.

## Main results

* `TauCeti.DualWeylModule.exists_cyclic_lowerTriangular`: over any infinite field `𝕜`, there exists
  a vector `v : BoundedSSYT (N + 1) μ → 𝕜` whose translates `schurMatrix μ (blockSucc g) *ᵥ v` for
  invertible lower triangular `g : GL (Fin N) 𝕜` span the entire coordinate space.

## Provenance

The cyclic-vector theorem is `New.GL.exists_cyclic_lower_triangular` in
`src/Lib/GLn/Branching/IntegralMap.lean` of `grh-lean` (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic PBC), revision `72fead1`, where it is stated over `ℂ` for
products of general linear groups in orthogonality form; here it holds over any infinite field and
is stated directly as a span over the lower triangular subgroup of `GL_N`. The factorization
`blockSucc g * u * B` and its use in the proof are adapted from
`New.GL.exists_upperTriangular_decomp` in the same file; here it is proved algebraically from the
`LDU` factorization.
-/

public section

namespace TauCeti

open MvPolynomial Matrix Finset

namespace DualWeylModule

variable {N : ℕ}

/-- Let `u` be the identity matrix with its last row replaced by ones. If the leading principal
minors of `z` and the minors obtained from them by replacing their last row with the last row of `z`
are nonzero, then `z` is `blockSucc g * u * B` with `g` invertible lower triangular and `B` upper
triangular. -/
private theorem exists_eq_blockSucc_mul_mul {𝕜 : Type*} [Field 𝕜]
    (z : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜)
    (h₀ : ∀ c, (z.toBlock (· ≤ c) (· ≤ c)).det ≠ 0)
    (h₁ : ∀ c, (z.submatrix (fun j : {j // j ≤ c} ↦ if j.val < c then j.val else Fin.last N)
      Subtype.val).det ≠ 0) :
    ∃ (g : GL (Fin N) 𝕜) (B : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜),
      (g : Matrix (Fin N) (Fin N) 𝕜)ᵀ.BlockTriangular id ∧ B.BlockTriangular id ∧
      z = blockSucc (g : Matrix (Fin N) (Fin N) 𝕜) *
        Matrix.updateRow 1 (Fin.last N) (fun _ ↦ 1) * B := by
  obtain ⟨L, D, U, hL, -, hD, hU, hDdet, h⟩ :=
    (exists_blockLDU_iff (b := id) z).1 fun c ↦ (h₀ c).isUnit
  -- Write `z = l * U` with `l` lower triangular.
  set l := L * D with hl
  have hlt (a c : Fin (N + 1)) (hac : a < c) : l a c = 0 :=
    (hL.blockTriangular.mul hD) (OrderDual.toDual_lt_toDual.2 hac)
  have hlast (c : Fin (N + 1)) : l (Fin.last N) c ≠ 0 := fun h0 ↦ h₁ c <| by
    let e : {j // j ≤ c} → Fin (N + 1) := Subtype.val
    let r : {j // j ≤ c} → Fin (N + 1) := fun j ↦ if j.val < c then j.val else Fin.last N
    have hmul : z.submatrix r e = l.submatrix r e * U.submatrix e e := by
      rw [h]
      exact submatrix_mul_of_injective_right l U r e e Subtype.val_injective fun j k hj ↦
        ⟨⟨j, (le_of_not_gt fun hlt ↦ hj (hU.blockTriangular hlt)).trans k.property⟩, rfl⟩
    change (z.submatrix r e).det = 0
    rw [hmul, det_mul, det_eq_zero_of_column_eq_zero ⟨c, le_rfl⟩ fun a ↦ ?_, zero_mul]
    by_cases ha : a.val < c
    · simpa [r, e, ha] using hlt _ _ ha
    · simpa [r, e, ha] using h0
  -- Divide the columns of `l` by its last row.
  let w := Matrix.of fun i j : Fin N ↦ l i.castSucc j.castSucc / l (Fin.last N) j.castSucc
  have hw : l = blockSucc w * Matrix.updateRow 1 (Fin.last N) (fun _ ↦ 1) *
      diagonal (l (Fin.last N)) := by
    ext a c
    rw [mul_diagonal, Matrix.mul_apply, Fin.sum_univ_castSucc]
    induction a using Fin.lastCases with
    | last => simp
    | cast i =>
      induction c using Fin.lastCases with
      | last => simp [Fin.castSucc_ne_last, hlt _ _ (Fin.castSucc_lt_last i)]
      | cast j => simp [w, Fin.castSucc_ne_last, Matrix.one_apply, hlast]
  have hwdet : w.det ≠ 0 := fun h0 ↦ hDdet.ne_zero <| by
    rw [← one_mul D.det, ← hL.det_eq_one, ← det_mul, ← hl, hw, det_mul, det_mul, det_blockSucc,
      h0, zero_mul, zero_mul]
  refine ⟨.mkOfDetNeZero w hwdet, diagonal (l (Fin.last N)) * U, fun i j hij ↦ ?_,
    (blockTriangular_diagonal _).mul hU.blockTriangular, ?_⟩
  · have : l j.castSucc i.castSucc = 0 := hlt _ _ (Fin.castSucc_lt_castSucc_iff.2 hij)
    simp [w, this]
  · rw [Matrix.GeneralLinearGroup.val_mkOfDetNeZero, ← Matrix.mul_assoc, ← hw, h]

/-- Outside the zero locus of some nonzero polynomial, a matrix satisfies the hypotheses of
`exists_eq_blockSucc_mul_mul`. -/
private theorem exists_polynomial_minors_ne_zero (𝕜 : Type*) [CommRing 𝕜] [IsDomain 𝕜] (N : ℕ) :
    ∃ P : MvPolynomial (Fin (N + 1) × Fin (N + 1)) 𝕜, P ≠ 0 ∧
      ∀ z : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜, eval (fun p ↦ z p.1 p.2) P ≠ 0 →
        (∀ c, (z.toBlock (· ≤ c) (· ≤ c)).det ≠ 0) ∧
          ∀ c, (z.submatrix (fun j : {j // j ≤ c} ↦ if j.val < c then j.val else Fin.last N)
            Subtype.val).det ≠ 0 := by
  refine ⟨leadingMinorProd 𝕜 1 * ∏ c, mvPolynomialMinor 𝕜
      (fun j : {j // j ≤ c} ↦ if j.val < c then j.val else Fin.last N) Subtype.val,
    mul_ne_zero (leadingMinorProd_ne_zero 1) (prod_ne_zero_iff.2 fun c _ ↦
      mvPolynomialMinor_ne_zero (fun i j hij ↦ ?_) Subtype.val_injective), fun z hz ↦ ?_⟩
  · have hi := i.property
    have hj := j.property
    have := c.le_last
    ext
    split_ifs at hij <;> simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.val_last] at * <;>
      omega
  · simpa only [leadingMinorProd_def, Pi.one_apply, pow_one, ← aeval_eq_eval, map_mul, map_prod,
      aeval_mvPolynomialMinor, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, true_implies,
      toSquareBlockProp_eq_submatrix] using hz

/-- Over any infinite field `𝕜`, there exists a vector `v : BoundedSSYT (N + 1) μ → 𝕜` whose
translates `schurMatrix μ (blockSucc g) *ᵥ v` for invertible lower triangular `g : GL (Fin N) 𝕜`
span the entire coordinate space. -/
theorem exists_cyclic_lowerTriangular (𝕜 : Type*) [Field 𝕜] [Infinite 𝕜] (N : ℕ)
    (μ : YoungDiagram) :
    ∃ v : BoundedSSYT (N + 1) μ → 𝕜,
      Submodule.span 𝕜 (Set.range fun g :
        {g : GL (Fin N) 𝕜 // (g : Matrix (Fin N) (Fin N) 𝕜)ᵀ.BlockTriangular id} ↦
        schurMatrix μ (blockSucc (g.val : Matrix (Fin N) (Fin N) 𝕜)) *ᵥ v) = ⊤ := by
  -- If the first column is too long, there is no tableau and the coordinate space is zero.
  by_cases hμ : μ.colLen 0 ≤ N + 1; swap
  · have := BoundedSSYT.isEmpty_of_lt_colLen (not_le.mp hμ)
    exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨P, hP, hdet⟩ := exists_polynomial_minors_ne_zero 𝕜 N
  -- The evaluation vectors off the zero locus of `P` span; each is a multiple of a translate.
  refine ⟨evalVector μ hμ (Matrix.updateRow 1 (Fin.last N) fun _ ↦ 1), top_le_iff.1 <|
    (span_range_evalVector_eq_top μ hμ (s := fun _ ↦ Set.univ) (fun _ ↦ Set.infinite_univ)
      hP).ge.trans (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨⟨x, -, hx⟩, rfl⟩
  obtain ⟨h₀, h₁⟩ := hdet (Matrix.of fun a b ↦ x (a, b)) hx
  obtain ⟨g, B, hg, hB, h⟩ := exists_eq_blockSucc_mul_mul _ h₀ h₁
  simp only [h]
  rw [evalVector_mul_of_isUpperTriangular μ hμ _ hB, ← schurMatrix_mulVec_evalVector]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩)

end DualWeylModule

end TauCeti
