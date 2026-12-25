/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SingularValues

import TauCeti.Algebra.Order.BigOperators.Antitone
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Analysis.InnerProductSpace.SingularValues.Planar
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Data.Fin.Sum
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block

/-!
# Diagonals and singular values of triangular matrices

The diagonal entries `μ i` of an upper triangular matrix `T` over `ℝ` or `ℂ` are its eigenvalues,
and Weyl's theorem bounds their moduli by the singular values `σ 0 ≥ σ 1 ≥ ⋯` of `T`: the product
of any `k` of the `‖μ i‖` is at most `σ 0 ⋯ σ (k - 1)`, and the product of all of them is the
product of all singular values, both being `‖det T‖`. Horn's theorem is the converse: these are the
only relations between the diagonal and the singular values.

The bound holds because a product of `k` diagonal entries of `T` is a principal `k × k` minor. For
the converse, by induction on the size, split off the last prescribed entry `z`. Two consecutive
values `a = σ j ≥ b = σ (j + 1)` with `a ≥ ‖z‖ ≥ b` are merged into the single value
`d = a b / ‖z‖`; the shorter sequence again satisfies the product inequalities for the remaining
diagonal entries, so it is realized by an upper triangular matrix `T'`. Since
`d² + ‖z‖² ≤ a² + b²`, some `2 × 2` matrix `[d x; 0 z]` has singular values `a, b`, and
correspondingly `T'` can be bordered by a last column with last entry `z` so as to have singular
values `σ`. When `z = 0` the last singular value vanishes, and the last two are merged into the
value `d` that the product of the remaining entries forces. This treats zero and nonzero values
together, and it needs no order on the diagonal.

## Main results

* `Matrix.IsUpperTriangular.prod_norm_diag_le_prod_singularValues`,
  `Matrix.IsUpperTriangular.prod_norm_diag_eq_prod_singularValues`: the bound for the diagonal of an
  upper triangular matrix, and the equality for the product of all diagonal entries.
* `Matrix.exists_unitary_mul_mul_unitary_isUpperTriangular_iff`: the possible diagonals of the upper
  triangular matrices in the two-sided unitary orbit of a square matrix.
* `Matrix.exists_isUpperTriangular_singularValues_eq`,
  `Matrix.exists_isUpperTriangular_singularValues_eq_of_forall_prod_le`: **Horn's converse of Weyl's
  theorem**, for diagonals with decreasing moduli and for diagonals in any order.

## References

* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press (1991),
  Theorem 3.3.2, p. 171, and Theorem 3.6.6, pp. 220–222.
* A. W. Marshall, I. Olkin and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer (2011), 9.E.5, p. 322.
* C.-K. Li and R. Mathias, *Construction of matrices with prescribed singular values and
  eigenvalues*, BIT Numerical Mathematics 41 (2001), for a recursive construction that, like the
  induction used here, alters two singular values at a time by a `2 × 2` matrix.
-/

public section

open Finset

namespace TauCeti

/-- The sequence `σ` with the two terms `σ j, σ (j + 1)` replaced by the single term `d`. -/
private def mergeSeq (σ : ℕ → ℝ) (j : ℕ) (d : ℝ) (i : ℕ) : ℝ :=
  if i < j then σ i else if i = j then d else σ (i + 1)

variable {σ : ℕ → ℝ} {j : ℕ} {d : ℝ}

private lemma antitone_mergeSeq (hσ : Antitone σ) (hd : d ≤ σ j) (hd' : σ (j + 2) ≤ d) :
    Antitone (mergeSeq σ j d) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  unfold mergeSeq
  rcases lt_trichotomy (i + 1) j with h | rfl | h
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    exact hσ i.le_succ
  · simpa using hd.trans (hσ i.le_succ)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    split_ifs with hi
    · exact hi ▸ hd'
    · exact hσ (by omega)

private lemma mergeSeq_nonneg (hσ0 : ∀ i, 0 ≤ σ i) (hd : 0 ≤ d) (i : ℕ) :
    0 ≤ mergeSeq σ j d i := by
  unfold mergeSeq
  split_ifs <;> simp [hσ0, hd]

private lemma prod_range_mergeSeq_of_le {k : ℕ} (hk : k ≤ j) :
    ∏ i ∈ range k, mergeSeq σ j d i = ∏ i ∈ range k, σ i :=
  prod_congr rfl fun _ hi ↦ ite_eq_left ((mem_range.1 hi).trans_le hk)

private lemma mul_prod_range_mergeSeq_of_lt {c : ℝ} (h : c * d = σ j * σ (j + 1)) {k : ℕ}
    (hk : j < k) : c * ∏ i ∈ range k, mergeSeq σ j d i = ∏ i ∈ range (k + 1), σ i := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [prod_range_succ, prod_range_mergeSeq_of_le le_rfl, prod_range_succ, prod_range_succ,
      show mergeSeq σ j d j = d by simp [mergeSeq], mul_left_comm, h, mul_assoc]
  | succ k hk ih =>
    rw [prod_range_succ, ← mul_assoc, ih, prod_range_succ _ (k + 1)]
    congr 1
    rw [mergeSeq, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The value `d` can replace `σ j, σ (j + 1)` when an entry of modulus `c` is split off from a
diagonal whose other moduli are `ν`: the pair `c, d` has the product of `σ j, σ (j + 1)` and at most
their sum of squares, and the shorter sequence is still decreasing and dominates the products
of `ν`. -/
private structure IsMergeStep {n : ℕ} (σ : ℕ → ℝ) (c : ℝ) (ν : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  mul_eq : c * d = σ j * σ (j + 1)
  sq_add_sq_le : c ^ 2 + d ^ 2 ≤ σ j ^ 2 + σ (j + 1) ^ 2
  antitone : Antitone (mergeSeq σ j d)
  prod_le (s : Finset (Fin (n + 1))) : ∏ i ∈ s, ν i ≤ ∏ i ∈ range #s, mergeSeq σ j d i
  prod_eq : ∏ i, ν i = ∏ i ∈ range (n + 1), mergeSeq σ j d i

/-- Splitting off a zero entry: the last of the `σ i` vanishes, and the product of the others
determines `d`. -/
private lemma exists_isMergeStep_zero {n : ℕ} {ν : Fin (n + 1) → ℝ} (hσ : Antitone σ)
    (hσ0 : ∀ i, 0 ≤ σ i) (hν : ∀ i, 0 ≤ ν i)
    (hle' : ∀ s : Finset (Fin (n + 1)), ∏ i ∈ s, ν i ≤ ∏ i ∈ range #s, σ i)
    (heq : 0 * ∏ i, ν i = ∏ i ∈ range (n + 2), σ i) :
    ∃ (j : Fin (n + 1)) (d : ℝ), IsMergeStep σ 0 ν j d := by
  have hP (k : ℕ) : 0 ≤ ∏ i ∈ range k, σ i := prod_nonneg fun i _ ↦ hσ0 i
  have hlast : σ (n + 1) = 0 := by
    rw [zero_mul, eq_comm, prod_eq_zero_iff] at heq
    obtain ⟨i, hi, hi0⟩ := heq
    exact ((hσ (Nat.lt_succ_iff.1 (mem_range.1 hi))).trans_eq hi0).antisymm (hσ0 _)
  set O := ∏ i, ν i
  have hO0 : 0 ≤ O := prod_nonneg fun i _ ↦ hν _
  have hOle : O ≤ (∏ i ∈ range n, σ i) * σ n := by
    simpa [prod_range_succ] using hle' univ
  set d := O / ∏ i ∈ range n, σ i with hd
  have hdσ : d ≤ σ n := div_le_of_le_mul₀ (hP n) (hσ0 n) (by rwa [mul_comm])
  have hd0 : 0 ≤ d := div_nonneg hO0 (hP n)
  have hOd : O = (∏ i ∈ range n, σ i) * d := by
    rw [hd, mul_div_cancel_of_imp' fun h ↦ ?_]
    exact (hOle.trans_eq (by rw [h, zero_mul])).antisymm hO0
  have hfull : O = ∏ i ∈ range (n + 1), mergeSeq σ n d i := by
    rw [prod_range_succ, prod_range_mergeSeq_of_le le_rfl, hOd]
    simp [mergeSeq]
  refine ⟨Fin.last n, d, hd0, by simp [hlast], ?_, ?_, fun s ↦ ?_, by simpa using hfull⟩
  · simpa [hlast] using pow_le_pow_left₀ hd0 hdσ 2
  · exact antitone_mergeSeq hσ hdσ (((hσ (Nat.le_succ _)).trans_eq hlast).trans hd0)
  · rw [Fin.val_last]
    rcases (card_le_univ s).eq_or_lt with hs | hs
    · rw [(card_eq_iff_eq_univ s).1 hs, card_univ, Fintype.card_fin, ← hfull]
    · rw [Fintype.card_fin, Nat.lt_succ_iff] at hs
      rw [prod_range_mergeSeq_of_le hs]
      exact hle' s

/-- Splitting off an entry of modulus `c > 0`: choose `j` with `σ j ≥ c ≥ σ (j + 1)` and
`d = σ j * σ (j + 1) / c`. -/
private lemma exists_isMergeStep_of_pos {n : ℕ} {ν : Fin (n + 1) → ℝ} {c : ℝ} (hσ : Antitone σ)
    (hσ0 : ∀ i, 0 ≤ σ i) (hc0 : 0 < c)
    (hle' : ∀ s : Finset (Fin (n + 1)), ∏ i ∈ s, ν i ≤ ∏ i ∈ range #s, σ i)
    (hlec : ∀ s : Finset (Fin (n + 1)), c * ∏ i ∈ s, ν i ≤ ∏ i ∈ range (#s + 1), σ i)
    (heq : c * ∏ i, ν i = ∏ i ∈ range (n + 2), σ i) :
    ∃ (j : Fin (n + 1)) (d : ℝ), IsMergeStep σ c ν j d := by
  have hP (k : ℕ) : 0 ≤ ∏ i ∈ range k, σ i := prod_nonneg fun i _ ↦ hσ0 i
  have hfirst : c ≤ σ 0 := by simpa using hlec ∅
  have hlast : σ (n + 1) ≤ c := by
    rcases (hP (n + 1)).eq_or_lt with h0 | h0
    · obtain ⟨i, hi, hi0⟩ := prod_eq_zero_iff.1 h0.symm
      exact ((hσ (mem_range.1 hi).le).trans_eq hi0).trans hc0.le
    · refine le_of_mul_le_mul_left ?_ h0
      rw [← prod_range_succ, ← heq, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa using hle' univ) hc0.le
  obtain ⟨j, hj, hj'⟩ : ∃ j : Fin (n + 1), c ≤ σ j ∧ σ (j + 1) ≤ c := by
    by_contra! h
    have hall (i : Fin (n + 2)) : c ≤ σ i := by
      induction i using Fin.induction with
      | zero => simpa using hfirst
      | succ i ih => exact (h i (by simpa using ih)).le.trans_eq (by simp)
    exact absurd hlast (not_le.2 (h (Fin.last n) (by simpa using hall (Fin.last n).castSucc)))
  set d := σ j * σ (j + 1) / c with hd
  have hcd : c * d = σ j * σ (j + 1) := mul_div_cancel₀ _ hc0.ne'
  have hdσ : d ≤ σ j := by
    rw [hd, div_le_iff₀ hc0]
    exact mul_le_mul_of_nonneg_left hj' (hσ0 _)
  have hσd : σ (j + 1) ≤ d := by
    rw [hd, le_div_iff₀ hc0, mul_comm]
    exact mul_le_mul_of_nonneg_right hj (hσ0 _)
  refine ⟨j, d, (hσ0 _).trans hσd, hcd, ?_, ?_, fun s ↦ ?_, ?_⟩
  · -- `c ^ 2 * (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) = (a ^ 2 - c ^ 2) * (c ^ 2 - b ^ 2) ≥ 0`
    have h₁ := pow_le_pow_left₀ hc0.le hj 2
    have h₂ := pow_le_pow_left₀ (hσ0 _) hj' 2
    refine le_of_mul_le_mul_left ?_ (pow_pos hc0 2)
    have h₃ : c ^ 2 * d ^ 2 = σ j ^ 2 * σ (j + 1) ^ 2 := by rw [← mul_pow, hcd, mul_pow]
    nlinarith [mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂)]
  · exact antitone_mergeSeq hσ hdσ ((hσ (Nat.le_succ _)).trans hσd)
  · rcases le_or_gt #s j with hs | hs
    · rw [prod_range_mergeSeq_of_le hs]
      exact hle' s
    · refine le_of_mul_le_mul_left ?_ hc0
      rw [mul_prod_range_mergeSeq_of_lt hcd hs]
      exact hlec s
  · refine mul_left_cancel₀ hc0.ne' ?_
    rw [mul_prod_range_mergeSeq_of_lt hcd j.isLt]
    exact heq

/-- If `σ` is decreasing and nonnegative and dominates the products of `ν : Fin (n + 2) → ℝ`, with
equality of the full products, then the last entry of `ν` can be split off. -/
private lemma exists_isMergeStep {n : ℕ} {ν : Fin (n + 2) → ℝ} (hσ : Antitone σ)
    (hσ0 : ∀ i, 0 ≤ σ i) (hν : ∀ i, 0 ≤ ν i)
    (hle : ∀ s : Finset (Fin (n + 2)), ∏ i ∈ s, ν i ≤ ∏ i ∈ range #s, σ i)
    (heq : ∏ i, ν i = ∏ i ∈ range (n + 2), σ i) :
    ∃ (j : Fin (n + 1)) (d : ℝ),
      IsMergeStep σ (ν (Fin.last _)) (fun i : Fin (n + 1) ↦ ν i.castSucc) j d := by
  have hle' (s : Finset (Fin (n + 1))) : ∏ i ∈ s, ν i.castSucc ≤ ∏ i ∈ range #s, σ i := by
    simpa using hle (s.map Fin.castSuccEmb)
  rw [Fin.prod_univ_castSucc, mul_comm] at heq
  rcases (hν (Fin.last _)).eq_or_lt with hc0 | hc0
  · rw [← hc0] at heq ⊢
    exact exists_isMergeStep_zero hσ hσ0 (fun i ↦ hν _) hle' heq
  · refine exists_isMergeStep_of_pos hσ hσ0 hc0 hle' (fun s ↦ ?_) heq
    have hlast : Fin.last (n + 1) ∉ s.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
    simpa [prod_insert hlast, card_insert_of_notMem hlast] using
      hle (insert (Fin.last _) (s.map Fin.castSuccEmb))

end TauCeti

namespace Matrix

open TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- For an upper triangular matrix, any product of moduli of diagonal entries is at most the
product of as many of the largest singular values: it is the modulus of a principal minor. -/
theorem IsUpperTriangular.prod_norm_diag_le_prod_singularValues {ι : Type*} [Fintype ι]
    [LinearOrder ι] {T : Matrix ι ι 𝕜} (hT : T.IsUpperTriangular) (s : Finset ι) :
    ∏ i ∈ s, ‖T i i‖ ≤ ∏ i ∈ range #s, (toEuclideanLin T).singularValues i := by
  have h := T.norm_det_submatrix_le_prod_singularValues (s.orderEmbOfFin rfl)
    (s.orderEmbOfFin rfl)
  rw [det_of_isUpperTriangular (hT.submatrix_of_strictMono (s.orderEmbOfFin rfl).strictMono),
    norm_prod] at h
  refine le_of_eq_of_le ?_ h
  rw [← Finset.prod_coe_sort s (fun i ↦ ‖T i i‖)]
  exact ((s.orderIsoOfFin rfl).toEquiv.prod_comp fun i : s ↦ ‖T i i‖).symm

/-- For an upper triangular matrix, the product of the moduli of all diagonal entries is the product
of all singular values: both are the modulus of the determinant. -/
theorem IsUpperTriangular.prod_norm_diag_eq_prod_singularValues {ι : Type*} [Fintype ι]
    [LinearOrder ι] {T : Matrix ι ι 𝕜} (hT : T.IsUpperTriangular) :
    ∏ i, ‖T i i‖ = ∏ i ∈ range (Fintype.card ι), (toEuclideanLin T).singularValues i := by
  rw [← norm_prod, ← det_of_isUpperTriangular hT, norm_det_eq_prod_singularValues,
    Fin.prod_univ_eq_prod_range (toEuclideanLin T).singularValues]

/-- The upper triangular `2 × 2` matrix with rows `(d, x)` and `(0, z)` has the same singular values
as `diag(a, b)` as soon as the determinants have the same modulus and the Frobenius norms agree. -/
private theorem singularValues_toEuclideanLin_fin_two {z : 𝕜} {a b d x : ℝ} (hzd : ‖z‖ * d = a * b)
    (hx : x ^ 2 = a ^ 2 + b ^ 2 - ‖z‖ ^ 2 - d ^ 2) :
    (toEuclideanLin !![(d : 𝕜), (x : 𝕜); 0, z]).singularValues =
      (toEuclideanLin !![(a : 𝕜), 0; 0, (b : 𝕜)]).singularValues := by
  have htr (A : Matrix (Fin 2) (Fin 2) 𝕜) :
      LinearMap.trace 𝕜 _ (LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A) =
        star (A 0 0) * A 0 0 + star (A 1 0) * A 1 0 +
          (star (A 0 1) * A 0 1 + star (A 1 1) * A 1 1) := by
    rw [trace_adjoint_comp_toEuclideanLin, trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [conjTranspose_apply]
  have hdet (A : Matrix (Fin 2) (Fin 2) 𝕜) :
      (LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A).det = star A.det * A.det := by
    rw [← toEuclideanLin_conjTranspose_mul, LinearMap.det_toLpLin, det_mul, det_conjTranspose]
  have hz : star z * z = (‖z‖ : 𝕜) ^ 2 := RCLike.conj_mul z
  have hreal (r : ℝ) : star (r : 𝕜) = r := RCLike.conj_ofReal r
  rw [LinearMap.singularValues_eq_iff_trace_eq_and_det_eq _ _ (by simp) (by simp), htr, htr,
    hdet, hdet, det_fin_two_of, det_fin_two_of]
  constructor
  · have hx' : (x : 𝕜) ^ 2 = (a : 𝕜) ^ 2 + (b : 𝕜) ^ 2 - (‖z‖ : 𝕜) ^ 2 - (d : 𝕜) ^ 2 := by
      exact_mod_cast congrArg ((↑) : ℝ → 𝕜) hx
    simp only [of_apply, cons_val_zero, cons_val_one, star_zero, hreal, hz]
    linear_combination hx'
  · have h : (‖z‖ : 𝕜) * d = a * b := by exact_mod_cast congrArg ((↑) : ℝ → 𝕜) hzd
    simp only [mul_zero, sub_zero, star_mul', hreal]
    linear_combination (d : 𝕜) ^ 2 * hz + ((‖z‖ : 𝕜) * d + a * b) * h

/-- Replacing the top left block `D` of `[D w; 0 z]` by a matrix `T` with the same singular values
does not change the singular values of the whole, after a suitable change of the column `w`. -/
private theorem exists_singularValues_fromBlocks_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T D : Matrix ι ι 𝕜} (h : (toEuclideanLin T).singularValues = (toEuclideanLin D).singularValues)
    (w : Matrix ι Unit 𝕜) (z : Matrix Unit Unit 𝕜) :
    ∃ w' : Matrix ι Unit 𝕜, (toEuclideanLin (fromBlocks T w' 0 z)).singularValues =
      (toEuclideanLin (fromBlocks D w 0 z)).singularValues := by
  obtain ⟨U, V, rfl⟩ := (exists_unitary_mul_mul_unitary_iff_singularValues_eq D T).2 h.symm
  refine ⟨(U : Matrix ι ι 𝕜) * w,
    ((exists_unitary_mul_mul_unitary_iff_singularValues_eq _ _).1
      ⟨⟨fromBlocks U 0 0 1, fromBlocks_zero_zero_mem_unitary_iff.2 ⟨U.property, one_mem _⟩⟩,
        ⟨fromBlocks V 0 0 1, fromBlocks_zero_zero_mem_unitary_iff.2 ⟨V.property, one_mem _⟩⟩,
        ?_⟩).symm⟩
  simp [fromBlocks_multiply]

/-- The index `j` and the added index form a pair, separated from the remaining indices. -/
private def pairSumEquiv {ι : Type*} [DecidableEq ι] (j : ι) :
    Fin 2 ⊕ {i // i ≠ j} ≃ ι ⊕ Unit where
  toFun := Sum.elim ![.inl j, .inr ()] fun i ↦ .inl i
  invFun := Sum.elim (fun i ↦ if h : i = j then .inl 0 else .inr ⟨i, h⟩) fun _ ↦ .inl 1
  left_inv := by
    rintro (i | ⟨i, hi⟩)
    · fin_cases i <;> simp
    · simp [hi]
  right_inv := by
    rintro (i | _)
    · by_cases h : i = j <;> simp [h]
    · simp

/-- **The merging step.** Let `z` and `d` satisfy `‖z‖ * d = σ j * σ (j + 1)`. The diagonal matrix
with entries `σ 0, …, σ (n + 1)` has the same singular values as the diagonal matrix in which
`σ j, σ (j + 1)` are replaced by the single entry `d`, bordered by a last diagonal entry `z` and a
last column supported on the row of `d`. -/
private theorem singularValues_fromBlocks_mergeSeq (σ : ℕ → ℝ) (j : Fin (n + 1)) {z : 𝕜} {d x : ℝ}
    (hzd : ‖z‖ * d = σ j * σ (j + 1))
    (hx : x ^ 2 = σ j ^ 2 + σ (j + 1) ^ 2 - ‖z‖ ^ 2 - d ^ 2) :
    (toEuclideanLin (fromBlocks (diagonal fun i : Fin (n + 1) ↦ (mergeSeq σ j d i : 𝕜))
      (of fun i _ ↦ if i = j then (x : 𝕜) else 0) 0
      (of fun _ _ : Unit ↦ z))).singularValues =
      (toEuclideanLin (diagonal fun i : Fin (n + 2) ↦ (σ i : 𝕜))).singularValues := by
  let e := pairSumEquiv j
  -- `f` puts the added index right after `j`.
  let f : Fin (n + 1) ⊕ Unit ≃ Fin (n + 2) :=
    (Equiv.optionEquivSumPUnit _).symm.trans (finSuccEquiv' j.succ).symm
  have hf (i : Fin (n + 1)) : f (.inl i) = j.succ.succAbove i := by
    simp [f, finSuccEquiv'_symm_some]
  have hf' : f (.inr ()) = j.succ := by simp [f]
  have hrest (i : {i // i ≠ j}) :
      σ (j.succ.succAbove (i : Fin (n + 1)) : Fin (n + 2)) = mergeSeq σ j d (i : Fin (n + 1)) := by
    have hne : ((i : Fin (n + 1)) : ℕ) ≠ j := fun h ↦ i.property (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
      simp [mergeSeq, h]
    · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
      rw [mergeSeq, ite_eq_right (by omega), ite_eq_right hne, Fin.val_succ]
  rw [← singularValues_toEuclideanLin_submatrix_equiv _ e e,
    ← singularValues_toEuclideanLin_submatrix_equiv (diagonal _) (e.trans f) (e.trans f)]
  convert singularValues_toEuclideanLin_fromBlocks_congr
    (singularValues_toEuclideanLin_fin_two (z := z) hzd hx)
    (Eq.refl (toEuclideanLin (diagonal fun i : {i // i ≠ j} ↦
      (mergeSeq σ j d (i : Fin (n + 1)) : 𝕜))).singularValues) using 3
  · ext (i | i) (k | k)
    · fin_cases i <;> fin_cases k <;> simp [e, pairSumEquiv, mergeSeq]
    · fin_cases i <;> simp [e, pairSumEquiv, k.property.symm]
    · fin_cases k <;> simp [e, pairSumEquiv, i.property]
    · simp [e, pairSumEquiv, diagonal_apply, Subtype.ext_iff]
  · rw [submatrix_diagonal_equiv]
    ext (i | i) (k | k)
    · fin_cases i <;> fin_cases k <;> simp [e, pairSumEquiv, hf, hf']
    · fin_cases i <;> simp
    · simp
    · simp [e, pairSumEquiv, diagonal_apply, hf, hrest]

/-- Horn's converse, with the prescribed singular values given as those of a diagonal matrix, by
induction on the size: the last diagonal entry is split off by `exists_isMergeStep`. -/
private theorem exists_isUpperTriangular_singularValues_eq_diagonal {σ : ℕ → ℝ} {μ : Fin n → 𝕜}
    (hσ : Antitone σ) (hσ0 : ∀ i, 0 ≤ σ i)
    (hle : ∀ s : Finset (Fin n), ∏ i ∈ s, ‖μ i‖ ≤ ∏ i ∈ range #s, σ i)
    (heq : ∏ i, ‖μ i‖ = ∏ i ∈ range n, σ i) :
    ∃ T : Matrix (Fin n) (Fin n) 𝕜, T.IsUpperTriangular ∧ (∀ i, T i i = μ i) ∧
      (toEuclideanLin T).singularValues =
        (toEuclideanLin (diagonal fun i : Fin n ↦ (σ i : 𝕜))).singularValues := by
  induction n generalizing σ with
  | zero => exact ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      by rw [Subsingleton.elim (0 : Matrix (Fin 0) (Fin 0) 𝕜) (diagonal _)]⟩
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨diagonal μ, blockTriangular_diagonal _, fun i ↦ diagonal_apply_eq _ _, ?_⟩
      have h : ‖μ 0‖ = σ 0 := by simpa using heq
      simp [singularValues_toEuclideanLin_unique, h, abs_of_nonneg (hσ0 0)]
    | succ n =>
      obtain ⟨j, d, hd, hzd, hsq, hσ', hle', heq'⟩ :=
        exists_isMergeStep hσ hσ0 (fun i ↦ norm_nonneg (μ i)) hle heq
      obtain ⟨T, hT, hTμ, hTσ⟩ :=
        ih (μ := fun i ↦ μ i.castSucc) hσ' (mergeSeq_nonneg hσ0 hd) hle' heq'
      have hx := singularValues_fromBlocks_mergeSeq σ j hzd
        (Real.sq_sqrt (by linarith : (0 : ℝ) ≤ σ j ^ 2 + σ (j + 1) ^ 2 - _ - d ^ 2))
      obtain ⟨w, hw⟩ := exists_singularValues_fromBlocks_eq hTσ _ _
      refine ⟨(fromBlocks T w 0 _).submatrix (finSumUnitEquiv _).symm (finSumUnitEquiv _).symm,
        fun i k hik ↦ ?_, fun i ↦ ?_,
        (singularValues_toEuclideanLin_submatrix_equiv _ _ _).trans (hw.trans hx)⟩
      · induction k using Fin.lastCases with
        | last => exact absurd hik (not_lt.2 (Fin.le_last i))
        | cast k =>
          induction i using Fin.lastCases with
          | last => simp
          | cast i => simpa using hT (Fin.castSucc_lt_castSucc_iff.1 hik)
      · induction i using Fin.lastCases with
        | last => simp
        | cast i => simp [hTμ]

/-- **Weyl–Horn theorem for a unitary orbit.** A tuple `μ` is the diagonal of an upper triangular
matrix `U * A * V` with `U`, `V` unitary if and only if every product of moduli `‖μ i‖` is at most
the product of as many of the largest singular values of `A`, with equality for the product of
all of them. -/
theorem exists_unitary_mul_mul_unitary_isUpperTriangular_iff (A : Matrix (Fin n) (Fin n) 𝕜)
    (μ : Fin n → 𝕜) :
    (∃ U V : unitaryGroup (Fin n) 𝕜, ((U : Matrix (Fin n) (Fin n) 𝕜) * A * V).IsUpperTriangular ∧
        ∀ i, ((U : Matrix (Fin n) (Fin n) 𝕜) * A * V) i i = μ i) ↔
      (∀ s : Finset (Fin n),
        ∏ i ∈ s, ‖μ i‖ ≤ ∏ i ∈ range #s, (toEuclideanLin A).singularValues i) ∧
      ∏ i, ‖μ i‖ = ∏ i ∈ range n, (toEuclideanLin A).singularValues i := by
  constructor
  · rintro ⟨U, V, hT, hμ⟩
    have hσ := (exists_unitary_mul_mul_unitary_iff_singularValues_eq A _).1 ⟨U, V, rfl⟩
    refine ⟨fun s ↦ ?_, ?_⟩
    · simpa only [hμ, ← hσ] using hT.prod_norm_diag_le_prod_singularValues s
    · simpa only [hμ, ← hσ, Fintype.card_fin] using hT.prod_norm_diag_eq_prod_singularValues
  · rintro ⟨hle, heq⟩
    obtain ⟨T, hT, hTμ, hTσ⟩ := exists_isUpperTriangular_singularValues_eq_diagonal
      (toEuclideanLin A).singularValues_antitone (toEuclideanLin A).singularValues_nonneg hle heq
    obtain ⟨U, V, h⟩ := A.exists_unitary_mul_diagonal_mul_unitary
    have hA := (exists_unitary_mul_mul_unitary_iff_singularValues_eq _ A).1 ⟨U, V, h⟩
    obtain ⟨U', V', rfl⟩ :=
      (exists_unitary_mul_mul_unitary_iff_singularValues_eq A T).2 (hA.symm.trans hTσ.symm)
    exact ⟨U', V', hT, hTμ⟩

/-- **Horn's converse of Weyl's theorem**, for a diagonal in any order. If `σ` is decreasing and
nonnegative, every product of moduli `‖μ i‖` is at most the product of as many of the first
`σ i`, and the full products agree, then some upper triangular matrix has diagonal `μ` and singular
values `σ`. Zero values are allowed. -/
theorem exists_isUpperTriangular_singularValues_eq_of_forall_prod_le {σ : Fin n → ℝ}
    {μ : Fin n → 𝕜} (hσ : Antitone σ) (hσ0 : 0 ≤ σ)
    (hle : ∀ s : Finset (Fin n), ∏ i ∈ s, ‖μ i‖ ≤ ∏ i with i.val < #s, σ i)
    (heq : ∏ i, ‖μ i‖ = ∏ i, σ i) :
    ∃ T : Matrix (Fin n) (Fin n) 𝕜, T.IsUpperTriangular ∧ (∀ i, T i i = μ i) ∧
      ∀ i : Fin n, (toEuclideanLin T).singularValues i = σ i := by
  set D : Matrix (Fin n) (Fin n) 𝕜 := diagonal fun i ↦ (σ i : 𝕜)
  have hD (i : Fin n) : (toEuclideanLin D).singularValues i = σ i :=
    singularValues_toEuclideanLin_diagonal_ofReal hσ0 hσ i
  have hprod (k : ℕ) (hk : k ≤ n) :
      ∏ i ∈ range k, (toEuclideanLin D).singularValues i = ∏ i : Fin n with i.val < k, σ i := by
    simp only [← hD]
    rw [prod_filter_val_lt_eq_prod_range, min_eq_left hk]
  obtain ⟨U, V, hT, hTμ⟩ := (exists_unitary_mul_mul_unitary_isUpperTriangular_iff D μ).2
    ⟨fun s ↦ (hle s).trans_eq (hprod _ (by simpa using card_le_univ s)).symm,
      heq.trans (by rw [hprod n le_rfl]; simp)⟩
  refine ⟨_, hT, hTμ, fun i ↦ ?_⟩
  rw [← (exists_unitary_mul_mul_unitary_iff_singularValues_eq D _).1 ⟨U, V, rfl⟩, hD]

/-- **Horn's converse of Weyl's theorem.** If `σ` is decreasing and nonnegative, the moduli `‖μ i‖`
are decreasing, `∏_{i < k} ‖μ i‖ ≤ ∏_{i < k} σ i` for every `k`, and the full products agree, then
some upper triangular matrix has diagonal `μ` and singular values `σ`. -/
theorem exists_isUpperTriangular_singularValues_eq {σ : Fin n → ℝ} {μ : Fin n → 𝕜}
    (hσ : Antitone σ) (hσ0 : 0 ≤ σ) (hμ : Antitone fun i ↦ ‖μ i‖)
    (hle : ∀ k, ∏ i : Fin n with i.val < k, ‖μ i‖ ≤ ∏ i : Fin n with i.val < k, σ i)
    (heq : ∏ i, ‖μ i‖ = ∏ i, σ i) :
    ∃ T : Matrix (Fin n) (Fin n) 𝕜, T.IsUpperTriangular ∧ (∀ i, T i i = μ i) ∧
      ∀ i : Fin n, (toEuclideanLin T).singularValues i = σ i :=
  exists_isUpperTriangular_singularValues_eq_of_forall_prod_le hσ hσ0
    (fun s ↦ (prod_le_prod_filter_val_lt_card (fun i ↦ norm_nonneg (μ i)) hμ s).trans (hle _)) heq

end Matrix
