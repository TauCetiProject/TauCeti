/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Hadamard
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

/-!
# The Krein parameters of an association scheme

The Bose–Mesner algebra of a symmetric association scheme is closed under the entrywise product
`⊙` as well as under the matrix product. Expanding the entrywise product of two primitive
idempotents in the basis of primitive idempotents gives the Krein parameters `q^k_ij`,

  `E_i ⊙ E_j = |X|⁻¹ ∑_k q^k_ij E_k`,

the dual counterpart of the intersection numbers in `A_i A_j = ∑_k p^k_ij A_k`. In terms of the
second eigenmatrix `Q`, the valencies `v_l` and the multiplicities `m_k = tr E_k`,
`q^k_ij = (∑_l v_l Q_li Q_lj Q_lk) / (|X| m_k)`; this is the normalisation of Delsarte and of
Brouwer and Haemers, whereas Seidel's parameters differ by the factor `|X|`.

Unlike the intersection numbers, the Krein parameters need not be integers, but they are
nonnegative: `E_i ⊙ E_j` is positive semidefinite by the Schur product theorem, and
`|X|⁻¹ q^k_ij` is its eigenvalue on the column space of `E_k`. These *Krein conditions*, due to
Scott, are necessary conditions for the existence of a scheme with given parameters.

## Main definitions

* `TauCeti.kreinParam rel E i j k`: the Krein parameter `q^k_ij`.
* `TauCeti.kreinMatrix rel E i`: the matrix with entry `q^k_ij` in row `k`, column `j`.

## Main results

* `TauCeti.dualEigenmatrix_mul_kreinMatrix`: the rows of the dual eigenmatrix are common left
  eigenvectors of the Krein matrices.
* `TauCeti.commute_kreinMatrix`: the Krein matrices commute pairwise.

* `TauCeti.hadamard_eq_sum_kreinParam`: `E_i ⊙ E_j = |X|⁻¹ ∑_k q^k_ij E_k`.
* `TauCeti.kreinParam_nonneg`: the Krein conditions `q^k_ij ≥ 0`.
* `TauCeti.kreinParam_eq_sum_eigenmatrix`: `q^k_ij = (m_i m_j / |X|) ∑_l P_il P_jl P_kl / v_l²`
  in terms of the first eigenmatrix `P`.
* `TauCeti.kreinParam_eq_intersectionNumber`: `q^k_ij = p^k_ij` when the two eigenmatrices coincide.
* `TauCeti.kreinParam_zero_left`, `TauCeti.kreinParam_apply_zero`, `TauCeti.kreinParam_comm`,
  `TauCeti.sum_kreinParam`: `q^k_0j = δ_jk`, `q^0_ij = δ_ij m_j`, `q^k_ij = q^k_ji` and
  `∑_i q^k_ij = m_j`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §11.4, Theorems 11.4.1
  and 11.4.2.
* C. Godsil, *Association Schemes*, lecture notes, University of Waterloo, 2010, §2.4,
  Theorem 2.4.2.
* L. L. Scott, *A condition on Higman's parameters*, Notices Amer. Math. Soc. 20 (1973), A-97.
-/

public section

noncomputable section

open Finset Matrix

open scoped Matrix.Norms.Frobenius

namespace TauCeti

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}

/-- The Krein parameter `q^k_ij = (∑_l v_l Q_li Q_lj Q_lk) / (|X| m_k)` of an association scheme,
relative to a family of primitive idempotents, where `Q` is the second eigenmatrix, `v_l` the
valency of class `l` and `m_k = tr E_k`. On a scheme these are the coefficients of
`E_i ⊙ E_j = |X|⁻¹ ∑_k q^k_ij E_k` (`TauCeti.hadamard_eq_sum_kreinParam`). -/
def kreinParam (rel : X → X → Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℝ)
    (i j k : Fin (d + 1)) : ℝ :=
  (∑ l, valency rel l * dualEigenmatrix rel E l i * dualEigenmatrix rel E l j *
    dualEigenmatrix rel E l k) / ((Fintype.card X : ℝ) * (E k).trace)

omit [DecidableEq X] in
/-- Unfolds `kreinParam` to its defining quotient. -/
theorem kreinParam_def (rel : X → X → Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℝ)
    (i j k : Fin (d + 1)) :
    kreinParam rel E i j k =
      (∑ l, valency rel l * dualEigenmatrix rel E l i * dualEigenmatrix rel E l j *
        dualEigenmatrix rel E l k) / ((Fintype.card X : ℝ) * (E k).trace) :=
  (rfl)

omit [DecidableEq X] in
/-- The Krein parameters are symmetric in the two lower indices: `q^k_ij = q^k_ji`. -/
theorem kreinParam_comm (rel : X → X → Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℝ)
    (i j k : Fin (d + 1)) : kreinParam rel E i j k = kreinParam rel E j i k := by
  simp only [kreinParam_def, mul_right_comm (valency rel _) (dualEigenmatrix rel E _ i)]

variable {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}

/-- The trace of `E_k (E_i ⊙ E_j)` is `|X|⁻¹ m_k q^k_ij`. -/
theorem trace_mul_hadamard_eq_kreinParam (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (i j k : Fin (d + 1)) :
    (E k * (E i ⊙ E j)).trace =
      (Fintype.card X : ℝ)⁻¹ * (E k).trace * kreinParam rel E i j k := by
  have hX := h.natCast_card_ne_zero
  have hm := hE.trace_ne_zero k
  -- Every entry of `E_k`, `E_i` and `E_j` is `|X|⁻¹` times an entry of `Q` on the class.
  have htr : (E k * (E i ⊙ E j)).trace = (Fintype.card X : ℝ)⁻¹ ^ 3 * ∑ x, ∑ y,
      dualEigenmatrix rel E (rel x y) i * dualEigenmatrix rel E (rel x y) j *
        dualEigenmatrix rel E (rel x y) k := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hadamard_apply,
      hE.apply_eq_dualEigenmatrix h, mul_sum]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    rw [h.rel_comm y x]
    ring
  rw [htr, sum_sum_comp_rel rel fun l ↦
    dualEigenmatrix rel E l i * dualEigenmatrix rel E l j * dualEigenmatrix rel E l k,
    kreinParam_def]
  simp only [← mul_assoc]
  field_simp

/-- The entrywise product of two primitive idempotents expands in the primitive idempotents with
the Krein parameters as coefficients: `E_i ⊙ E_j = |X|⁻¹ ∑_k q^k_ij E_k`. -/
theorem hadamard_eq_sum_kreinParam (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i j : Fin (d + 1)) :
    E i ⊙ E j = (Fintype.card X : ℝ)⁻¹ • ∑ k, kreinParam rel E i j k • E k := by
  -- `E_i ⊙ E_j` lies in the Bose–Mesner algebra, so it equals its Frobenius projection onto it.
  have hproj : (bmAlgebra rel).starProjection (E i ⊙ E j) = E i ⊙ E j :=
    Submodule.starProjection_eq_self_iff.2
      (hadamard_mem_bmAlgebra (hE.mem_bmAlgebra i) (hE.mem_bmAlgebra j))
  rw [← hproj, starProjection_bmAlgebra_eq_sum_idempotents h hE, smul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [trace_mul_hadamard_eq_kreinParam h hE, smul_smul]
  congr 1
  field_simp [hE.trace_ne_zero k]

/-- The dual spectral identity `Q_li Q_lj = ∑_k q^k_ij Q_lk`, the counterpart of
`eigenmatrix_apply_mul_eigenmatrix_apply` for the entrywise product. -/
theorem dualEigenmatrix_apply_mul_dualEigenmatrix_apply (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (l i j : Fin (d + 1)) :
    dualEigenmatrix rel E l i * dualEigenmatrix rel E l j =
      ∑ k, kreinParam rel E i j k * dualEigenmatrix rel E l k := by
  obtain ⟨x, y, rfl⟩ := h.exists_rel_eq l
  have he := congrArg (fun M : Matrix X X ℝ ↦ M x y) (hadamard_eq_sum_kreinParam h hE i j)
  simp only [hadamard_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    hE.apply_eq_dualEigenmatrix h] at he
  simp_rw [mul_left_comm (kreinParam rel E i j _) (Fintype.card X : ℝ)⁻¹,
    ← Finset.mul_sum] at he
  rw [mul_mul_mul_comm, mul_assoc] at he
  have hn := inv_ne_zero h.natCast_card_ne_zero
  exact mul_left_cancel₀ hn (mul_left_cancel₀ hn he)

/-- The `i`th Krein matrix represents entrywise multiplication by `|X| E_i` in the basis of
primitive idempotents. Column `j` records the coefficients of the product with `E_j`. -/
def kreinMatrix (rel : X → X → Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℝ)
    (i : Fin (d + 1)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  of fun k j ↦ kreinParam rel E i j k

omit [DecidableEq X] in
/-- Row `k`, column `j` of the `i`th Krein matrix is the Krein parameter `q^k_ij`. -/
@[simp] theorem kreinMatrix_apply (i k j : Fin (d + 1)) :
    kreinMatrix rel E i k j = kreinParam rel E i j k := by simp [kreinMatrix]

/-- Row `l` of the dual eigenmatrix `Q` is a left eigenvector of the `i`th Krein matrix
with eigenvalue `Q_li`. -/
theorem dualEigenmatrix_mul_kreinMatrix (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (i : Fin (d + 1)) :
    dualEigenmatrix rel E * kreinMatrix rel E i =
      diagonal (fun l ↦ dualEigenmatrix rel E l i) * dualEigenmatrix rel E := by
  ext l j
  rw [Matrix.mul_apply, diagonal_mul]
  simpa only [kreinMatrix_apply, mul_comm] using
    (dualEigenmatrix_apply_mul_dualEigenmatrix_apply h hE l i j).symm

/-- The Krein matrices commute since the dual eigenmatrix diagonalizes them simultaneously. -/
theorem commute_kreinMatrix (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i j : Fin (d + 1)) : Commute (kreinMatrix rel E i) (kreinMatrix rel E j) := by
  have hi : ((Fintype.card X : ℝ)⁻¹ • eigenmatrix rel E) * dualEigenmatrix rel E = 1 := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul, eigenmatrix_mul_inv_card_smul_dualEigenmatrix h hE]
  apply Matrix.mul_right_injective_of_inv _ _ hi
  have hQ := dualEigenmatrix_mul_kreinMatrix h hE
  simp only [← Matrix.mul_assoc, hQ]
  rw [Matrix.mul_assoc, hQ, Matrix.mul_assoc, hQ, (Matrix.commute_diagonal _ _).left_comm]

/-- The entrywise product `E_i ⊙ E_j` acts on the column space of `E_k` as multiplication by
`|X|⁻¹ q^k_ij`. -/
theorem hadamard_mul_eq_kreinParam_smul (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (i j k : Fin (d + 1)) :
    (E i ⊙ E j) * E k = ((Fintype.card X : ℝ)⁻¹ * kreinParam rel E i j k) • E k := by
  rw [hadamard_eq_sum_kreinParam h hE, smul_mul_assoc, sum_mul]
  simp [hE.complete.toOrthogonalIdempotents.mul_eq, smul_smul]

/-- **The Krein conditions.** Every Krein parameter of an association scheme is nonnegative
(Brouwer–Haemers, Theorem 11.4.2; Godsil, Theorem 2.4.2). -/
theorem kreinParam_nonneg (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i j k : Fin (d + 1)) : 0 ≤ kreinParam rel E i j k := by
  -- `E_i ⊙ E_j` is positive semidefinite by the Schur product theorem, so
  -- `tr (E_k (E_i ⊙ E_j))` is nonnegative.
  have htr : 0 ≤ (E k * (E i ⊙ E j)).trace := by
    simpa using (hE.posSemidef h k).trace_conjTranspose_mul_mul_mul_nonneg
      ((hE.posSemidef h i).hadamard (hE.posSemidef h j)) 1
  rw [trace_mul_hadamard_eq_kreinParam h hE] at htr
  have hX : 0 < (Fintype.card X : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (Fintype.card_pos_iff.2 h.nonempty))
  have hm : 0 < (E k).trace :=
    (hE.posSemidef h k).trace_nonneg.lt_of_ne (hE.trace_ne_zero k).symm
  exact (mul_nonneg_iff_of_pos_left (mul_pos hX hm)).1 htr

/-- The Krein parameters with lower index `0`: `q^k_0j = δ_jk`, the expansion of
`E_0 ⊙ E_j = |X|⁻¹ E_j`. -/
@[simp]
theorem kreinParam_zero_left (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (j k : Fin (d + 1)) : kreinParam rel E 0 j k = if j = k then 1 else 0 := by
  simp only [kreinParam_def, dualEigenmatrix_apply_zero_right h hE, mul_one,
    sum_valency_mul_dualEigenmatrix_apply_mul_dualEigenmatrix_apply h hE]
  split_ifs with hjk
  · subst hjk
    exact div_self (mul_ne_zero h.natCast_card_ne_zero (hE.trace_ne_zero j))
  · exact zero_div _

/-- The Krein parameters with second lower index `0`: `q^k_i0 = δ_ik`. -/
@[simp]
theorem kreinParam_zero_right (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i k : Fin (d + 1)) : kreinParam rel E i 0 k = if i = k then 1 else 0 := by
  rw [kreinParam_comm, kreinParam_zero_left h hE]

/-- The Krein parameters with upper index `0`: `q^0_ij = δ_ij m_j`, where `m_j = tr E_j`. Not a
`@[simp]` lemma: its left-hand side overlaps those of `TauCeti.kreinParam_zero_left` and
`TauCeti.kreinParam_zero_right`. -/
theorem kreinParam_apply_zero (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i j : Fin (d + 1)) : kreinParam rel E i j 0 = if i = j then (E j).trace else 0 := by
  simp only [kreinParam_def, dualEigenmatrix_apply_zero_right h hE, mul_one, hE.trace_apply_zero,
    sum_valency_mul_dualEigenmatrix_apply_mul_dualEigenmatrix_apply h hE]
  split_ifs with hij
  · subst hij
    exact mul_div_cancel_left₀ _ h.natCast_card_ne_zero
  · exact zero_div _

/-- The Krein parameters in terms of the first eigenmatrix `P`, the multiplicities `m_i = tr E_i`
and the valencies `v_l`: `q^k_ij = (m_i m_j / |X|) ∑_l P_il P_jl P_kl / v_l²`. -/
theorem kreinParam_eq_sum_eigenmatrix (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i j k : Fin (d + 1)) :
    kreinParam rel E i j k = (E i).trace * (E j).trace / Fintype.card X *
      ∑ l, eigenmatrix rel E i l * eigenmatrix rel E j l * eigenmatrix rel E k l /
        valency rel l ^ 2 := by
  -- `Q_la = m_a P_al / v_l`.
  have hQ (a l : Fin (d + 1)) :
      dualEigenmatrix rel E l a = (E a).trace * eigenmatrix rel E a l / valency rel l := by
    rw [trace_mul_eigenmatrix_apply h hE, mul_div_cancel_left₀ _ (h.valency_ne_zero l)]
  rw [kreinParam_def, div_eq_iff (mul_ne_zero h.natCast_card_ne_zero (hE.trace_ne_zero k)),
    mul_sum, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [hQ i l, hQ j l, hQ k l]
  field_simp [h.valency_ne_zero l, h.natCast_card_ne_zero]

/-- When the two eigenmatrices coincide, `P = Q`, the Krein parameters are the intersection numbers:
`q^k_ij = p^k_ij`. -/
theorem kreinParam_eq_intersectionNumber (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (hPQ : eigenmatrix rel E = dualEigenmatrix rel E)
    (i j k : Fin (d + 1)) : kreinParam rel E i j k = intersectionNumber rel i j k := by
  -- `Q_li Q_lj = ∑_m p^m_ij Q_lm`; then use the orthogonality of the columns of `Q`.
  have hp (l : Fin (d + 1)) := eigenmatrix_apply_mul_eigenmatrix_apply h hE l i j
  simp only [hPQ] at hp
  rw [kreinParam_def, div_eq_iff (mul_ne_zero h.natCast_card_ne_zero (hE.trace_ne_zero k))]
  simp_rw [mul_assoc (valency _ _) (dualEigenmatrix _ _ _ i) (dualEigenmatrix _ _ _ j), hp,
    mul_sum, sum_mul]
  rw [sum_comm]
  simp_rw [← mul_assoc, mul_comm (valency _ _) (intersectionNumber _ _ _ _),
    mul_assoc (intersectionNumber _ _ _ _), ← mul_sum,
    sum_valency_mul_dualEigenmatrix_apply_mul_dualEigenmatrix_apply h hE]
  simp

/-- The sums of the Krein parameters over a lower index: `∑_i q^k_ij = m_j`, where
`m_j = tr E_j`. -/
theorem sum_kreinParam (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (j k : Fin (d + 1)) : ∑ i, kreinParam rel E i j k = (E j).trace := by
  -- Summing over `i` first, `∑_i Q_li = |X| δ_l0` leaves only the class `l = 0`.
  have hl (l : Fin (d + 1)) : ∑ i, valency rel l * dualEigenmatrix rel E l i *
      dualEigenmatrix rel E l j * dualEigenmatrix rel E l k =
        if l = 0 then (Fintype.card X : ℝ) * (E j).trace * (E k).trace else 0 := by
    simp only [← sum_mul, ← mul_sum, sum_dualEigenmatrix_apply h hE]
    split_ifs with hl
    · subst hl
      rw [h.valency_zero, dualEigenmatrix_apply_zero_left h, dualEigenmatrix_apply_zero_left h,
        one_mul]
    · simp
  simp only [kreinParam_def, ← sum_div]
  rw [sum_comm, sum_congr rfl fun l _ ↦ hl l]
  simp only [sum_ite_eq', mem_univ, ite_true]
  field_simp [h.natCast_card_ne_zero, hE.trace_ne_zero k]

/-- A Krein parameter vanishes precisely when the pointwise product of any two vectors
from the first two eigenspaces has zero projection onto the third
(Godsil, *Association Schemes*, Lemmas 2.4.3 and 2.4.4). -/
theorem kreinParam_eq_zero_iff (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i j k : Fin (d + 1)) :
    kreinParam rel E i j k = 0 ↔
      ∀ u v : X → ℝ, E k *ᵥ ((E i *ᵥ u) * (E j *ᵥ v)) = 0 := by
  -- The columns of B are all pairwise products of columns of the two projections.
  let B : Matrix X (X × X) ℝ := of fun x p ↦ E i x p.1 * E j x p.2
  have gram : B * Bᴴ = E i ⊙ E j := by
    have proj (l : Fin (d + 1)) : E l * (E l)ᵀ = E l := by
      rw [hE.transpose_eq_self h l, (hE.complete.idem l).eq]
    rw [conjTranspose_eq_transpose_of_trivial, ← proj i, ← proj j]
    exact (Matrix.mul_hadamard_mul (E i) (E i)ᵀ (E j) (E j)ᵀ).symm
  have vanish : E k * B = 0 ↔ kreinParam rel E i j k = 0 := by
    rw [← mul_self_mul_conjTranspose_eq_zero, gram,
      h.mul_comm_of_mem_bmAlgebra (hE.mem_bmAlgebra k)
        (hadamard_mem_bmAlgebra (hE.mem_bmAlgebra i) (hE.mem_bmAlgebra j)),
      hadamard_mul_eq_kreinParam_smul h hE]
    simp [smul_eq_zero, hE.ne_zero, h.natCast_card_ne_zero]
  rw [← vanish]
  constructor
  · intro he u v
    have hv : B *ᵥ (fun p ↦ u p.1 * v p.2) = (E i *ᵥ u) * (E j *ᵥ v) := by
      ext x
      simpa only [B, mulVec, of_apply, Pi.mul_apply, dotProduct] using
        Matrix.mul_dotProduct_mul (E i x) u (E j x) v
    rw [← hv, mulVec_mulVec, he, zero_mulVec]
  · intro he
    apply Matrix.ext_col
    intro p
    have hcol : B.col p = (E i).col p.1 * (E j).col p.2 := by
      ext x
      simp [B]
    rw [col_mul_eq_mulVec_col, hcol, col_zero, Pi.zero_apply]
    simpa only [mulVec_single_one] using he (Pi.single p.1 1) (Pi.single p.2 1)

end TauCeti
