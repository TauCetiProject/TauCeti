/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.LinearAlgebra.Matrix.GaussianElimination

/-!
# Gaussian elimination with partial pivoting

Gaussian elimination with partial pivoting runs on a square matrix `A` over a normed division
ring, such as `ℝ` or `ℂ`. Stage `k` first interchanges row `k` with a row `p k ≥ k` whose entry
in column `k` has the largest modulus on or below the diagonal, and then performs the elimination
stage `Matrix.gaussStep` at `k`. A run is recorded by the pivot rows `p` and the matrices
`B 0 = A, B 1, …, B n`, where `B k` is the matrix before stage `k`
(`Matrix.IsPartialPivotRun`). Ties may be broken in any way; `TauCeti.IsSmallestPivotIndex` is
the rule that takes the smallest row index among the candidates.

Let `s_k` be the transposition of `k` and `p k`, and `pivotPerm p k = s_k s_(k+1) ⋯ s_(n-1)`.
The interchanges of the stages after `k` touch only rows below `k`, and a stage at `k` commutes
with permutations of those rows (`Matrix.gaussStep_submatrix`). So partial pivoting performs the
operations of elimination without pivoting on the matrix `P A = A.submatrix (pivotPerm p 0) id`:
after `k` stages, the reduced matrix of `P A` is `B k` with its rows permuted by the
interchanges still to come. In particular the pivots of `P A` have the largest modulus in their
columns, so its multipliers have modulus at most one, and a zero pivot comes with a zero column
below it, so that stage changes nothing and the result stays upper triangular. This gives
`P A = L U` for every square matrix, singular or not.

## Main definitions

* `Matrix.IsPartialPivotRun A p B`: `p` and `B` form a run of partial pivoting on `A`.
* `TauCeti.IsSmallestPivotIndex p B`: the run breaks ties by taking the smallest row index.
* `TauCeti.pivotPerm p k`: the product of the interchanges of the stages from `k` on.

## Main results

* `Matrix.exists_isPartialPivotRun`: every square matrix has a run with the smallest-index tie
  rule.
* `Matrix.IsPartialPivotRun.gaussReduced_submatrix`: partial pivoting is elimination without
  pivoting on `P A`, up to the interchanges still to come.
* `Matrix.IsPartialPivotRun.eq_gaussReduced`: as long as a run makes no interchange, its matrices
  are those of elimination without pivoting.
* `Matrix.IsPartialPivotRun.isLU`: `P A = L U` with `L = gaussLower (P A)` and `U = B n`.
* `Matrix.norm_gaussLower_le_one`, `Matrix.IsPartialPivotRun.norm_gaussLower_le_one`: the entries
  of `gaussLower A` have modulus at most one when each pivot has the largest modulus in its column
  on and below the diagonal, and so do those of `L`.
* `Matrix.IsPartialPivotRun.det_eq`, `Matrix.IsPartialPivotRun.det_ne_zero_iff`: `det U` is
  `± det A`, so `U` is nonsingular exactly when `A` is.
* `Matrix.IsPartialPivotRun.apply_pivot_ne_zero`: for nonsingular `A`, every pivot of the run is
  nonzero.
* `Matrix.exists_isLU_submatrix_norm_le_one`: every square matrix has a row permutation with an
  LU factorization whose lower factor has entries of modulus at most one.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, §9.1, p. 173.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 3rd ed., Johns Hopkins University Press,
  1996, §3.4, Theorem 3.4.1, p. 113.
* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 21, (21.7),
  p. 160.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002, §4.1,
  (4.1.9), p. 195.
-/

public section

namespace TauCeti

/-! ### The permutation of the rows -/

section PivotPerm

variable {n : ℕ} (p : Fin n → Fin n)

/-- The product `s_k s_(k+1) ⋯ s_(n-1)` of the interchanges of the stages from `k` on, where `s_i`
is the transposition of `i` and `p i`; it is `1` for `k ≥ n`. Row `i` of
`A.submatrix (pivotPerm p 0) id` is row `pivotPerm p 0 i` of `A`, so that matrix is `P A`, the
rows of `A` in the order in which partial pivoting with pivot rows `p` uses them. -/
def pivotPerm (k : ℕ) : Equiv.Perm (Fin n) :=
  ((List.ofFn fun i ↦ Equiv.swap i (p i)).drop k).prod

/-- The defining formula of `pivotPerm`. -/
theorem pivotPerm_def (k : ℕ) :
    pivotPerm p k = ((List.ofFn fun i ↦ Equiv.swap i (p i)).drop k).prod :=
  (rfl)

/-- No interchange remains from stage `n` on. -/
theorem pivotPerm_of_le {k : ℕ} (hk : n ≤ k) : pivotPerm p k = 1 := by
  rw [pivotPerm_def, List.drop_eq_nil_of_le (by simpa using hk), List.prod_nil]

/-- `pivotPerm p k = s_k * pivotPerm p (k + 1)` for a stage `k < n`. -/
theorem pivotPerm_eq_swap_mul {k : ℕ} (hk : k < n) :
    pivotPerm p k = Equiv.swap ⟨k, hk⟩ (p ⟨k, hk⟩) * pivotPerm p (k + 1) := by
  rw [pivotPerm_def, List.drop_eq_getElem_cons (by simpa using hk), List.prod_cons,
    List.getElem_ofFn, pivotPerm_def]

variable {p}

/-- If the pivot rows of the stages from `k` on lie on or below the diagonal, the interchanges of
those stages fix the rows above row `k`. -/
theorem pivotPerm_apply_of_lt {k : ℕ} (hp : ∀ j : Fin n, k ≤ (j : ℕ) → j ≤ p j) {i : Fin n}
    (hi : (i : ℕ) < k) : pivotPerm p k i = i := by
  rcases lt_or_ge k n with hk | hk
  · rw [pivotPerm_eq_swap_mul p hk, Equiv.Perm.mul_apply,
      pivotPerm_apply_of_lt (fun j hj ↦ hp j (by omega)) (Nat.lt_succ_of_lt hi)]
    have hik : i < ⟨k, hk⟩ := Fin.lt_def.2 hi
    exact Equiv.swap_apply_of_ne_of_ne hik.ne (hik.trans_le (hp _ le_rfl)).ne
  · rw [pivotPerm_of_le p hk, Equiv.Perm.one_apply]
termination_by n - k

/-- If the pivot rows of the stages from `k` on lie on or below the diagonal, the interchanges of
those stages keep the rows above row `k` there, and so the rows on and below row `k` there. -/
theorem pivotPerm_apply_lt_iff {k : ℕ} (hp : ∀ j : Fin n, k ≤ (j : ℕ) → j ≤ p j) {i : Fin n} :
    (pivotPerm p k i : ℕ) < k ↔ (i : ℕ) < k := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rwa [pivotPerm_apply_of_lt hp h]⟩
  rwa [← (pivotPerm p k).injective (pivotPerm_apply_of_lt hp h)]

/-- If the pivot rows of the stages from `k` on lie on or below the diagonal, the interchanges of
those stages send row `k` to the pivot row `p k`. -/
theorem pivotPerm_apply_self (k : Fin n) (hp : ∀ j : Fin n, (k : ℕ) ≤ j → j ≤ p j) :
    pivotPerm p k k = p k := by
  rw [pivotPerm_eq_swap_mul p k.isLt, Equiv.Perm.mul_apply,
    pivotPerm_apply_of_lt (fun j hj ↦ hp j (by omega)) (Nat.lt_succ_self k), Fin.eta,
    Equiv.swap_apply_left]

end PivotPerm

/-! ### The smallest-index tie rule -/

section IsSmallestPivotIndex

variable {𝕜 : Type*} [NormedDivisionRing 𝕜] {n : ℕ}

/-- The tie rule of partial pivoting that takes the smallest row index among the candidates of
largest modulus: every row on or below the diagonal and above the pivot row has an entry of
strictly smaller modulus. In particular the run keeps the current row when it is a candidate. -/
def IsSmallestPivotIndex (p : Fin n → Fin n) (B : Fin (n + 1) → Matrix (Fin n) (Fin n) 𝕜) :
    Prop :=
  ∀ k i, k ≤ i → i < p k → ‖B k.castSucc i k‖ < ‖B k.castSucc (p k) k‖

/-- The defining property of `IsSmallestPivotIndex`. -/
theorem isSmallestPivotIndex_iff {p : Fin n → Fin n}
    {B : Fin (n + 1) → Matrix (Fin n) (Fin n) 𝕜} :
    IsSmallestPivotIndex p B ↔
      ∀ k i, k ≤ i → i < p k → ‖B k.castSucc i k‖ < ‖B k.castSucc (p k) k‖ :=
  Iff.rfl

end IsSmallestPivotIndex

end TauCeti

namespace Matrix

open TauCeti (pivotPerm pivotPerm_of_le pivotPerm_eq_swap_mul pivotPerm_apply_of_lt
  pivotPerm_apply_lt_iff pivotPerm_apply_self IsSmallestPivotIndex)

/-! ### Runs of partial pivoting -/

section NormedDivisionRing

variable {𝕜 : Type*} [NormedDivisionRing 𝕜] {n : ℕ}

/-- A run of Gaussian elimination with partial pivoting on `A`. The matrix `B k` is the matrix
before stage `k`, and `B n` is the computed upper triangular factor. Stage `k` interchanges the
rows `k` and `p k ≥ k`, where the entry of `p k` in column `k` has the largest modulus on and below
the diagonal, and then performs the elimination stage `gaussStep` at `k`. Ties between rows of
equal modulus may be broken in any way. -/
structure IsPartialPivotRun (A : Matrix (Fin n) (Fin n) 𝕜) (p : Fin n → Fin n)
    (B : Fin (n + 1) → Matrix (Fin n) (Fin n) 𝕜) : Prop where
  /-- The run starts from `A`. -/
  apply_zero : B 0 = A
  /-- The pivot row of stage `k` lies on or below the diagonal. -/
  le_pivot : ∀ k, k ≤ p k
  /-- The pivot of stage `k` has the largest modulus in column `k` on and below the diagonal. -/
  norm_le_norm_pivot : ∀ k i, k ≤ i → ‖B k.castSucc i k‖ ≤ ‖B k.castSucc (p k) k‖
  /-- Stage `k` interchanges the rows `k` and `p k`, then eliminates below row `k`. -/
  apply_succ : ∀ k, B k.succ = gaussStep ((B k.castSucc).submatrix (Equiv.swap k (p k)) id) k

/-- A run of partial pivoting starts from `A`, pivots on or below the diagonal on an entry of
largest modulus, and interchanges and eliminates at each stage. -/
theorem isPartialPivotRun_iff {A : Matrix (Fin n) (Fin n) 𝕜} {p : Fin n → Fin n}
    {B : Fin (n + 1) → Matrix (Fin n) (Fin n) 𝕜} :
    IsPartialPivotRun A p B ↔
      B 0 = A ∧ (∀ k, k ≤ p k) ∧ (∀ k i, k ≤ i → ‖B k.castSucc i k‖ ≤ ‖B k.castSucc (p k) k‖) ∧
        ∀ k, B k.succ = gaussStep ((B k.castSucc).submatrix (Equiv.swap k (p k)) id) k :=
  ⟨fun h ↦ ⟨h.apply_zero, h.le_pivot, h.norm_le_norm_pivot, h.apply_succ⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- **Runs exist.** Every square matrix has a run of partial pivoting, with the tie rule that
takes the smallest row index. -/
theorem exists_isPartialPivotRun (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ p B, IsPartialPivotRun A p B ∧ IsSmallestPivotIndex p B := by
  -- In every column, the smallest row on or below the diagonal of largest modulus.
  have hpivot (C : Matrix (Fin n) (Fin n) 𝕜) (k : Fin n) : ∃ q, k ≤ q ∧
      (∀ i, k ≤ i → ‖C i k‖ ≤ ‖C q k‖) ∧ ∀ i, k ≤ i → i < q → ‖C i k‖ < ‖C q k‖ := by
    obtain ⟨i₀, hi₀, hmax⟩ := (Finset.Ici k).exists_max_image (fun i ↦ ‖C i k‖)
      ⟨k, Finset.mem_Ici.2 le_rfl⟩
    let T := (Finset.Ici k).filter fun i ↦ ∀ j ∈ Finset.Ici k, ‖C j k‖ ≤ ‖C i k‖
    obtain ⟨q, hqT, hqmin⟩ := T.exists_min_image id ⟨i₀, Finset.mem_filter.2 ⟨hi₀, hmax⟩⟩
    obtain ⟨hq, hqmax⟩ := Finset.mem_filter.1 hqT
    refine ⟨q, Finset.mem_Ici.1 hq, fun i hi ↦ hqmax i (Finset.mem_Ici.2 hi),
      fun i hi hiq ↦ (hqmax i (Finset.mem_Ici.2 hi)).lt_of_ne fun heq ↦ ?_⟩
    -- a row above `q` of the same modulus would be a smaller candidate
    refine hiq.not_ge (hqmin i (Finset.mem_filter.2 ⟨Finset.mem_Ici.2 hi, fun j hj ↦ ?_⟩))
    exact heq ▸ hqmax j hj
  choose q hq using hpivot
  -- the matrices of the run, stage by stage
  let R : ℕ → Matrix (Fin n) (Fin n) 𝕜 := fun m ↦ Nat.rec A (fun k C ↦
    if hk : k < n then gaussStep (C.submatrix (Equiv.swap ⟨k, hk⟩ (q C ⟨k, hk⟩)) id) ⟨k, hk⟩
    else C) m
  have hR₀ : R 0 = A := by simp only [R, Nat.rec_zero]
  -- `simp` unfolds one step of `Nat.rec` at `k + 1`, and a stage `k < n` takes the first branch
  have hR (k : Fin n) :
      R (k + 1) = gaussStep ((R k).submatrix (Equiv.swap k (q (R k) k)) id) k := by
    simp only [R, dite_eq_left k.isLt, Fin.eta]
  exact ⟨fun k ↦ q (R k) k, fun k ↦ R k,
    ⟨hR₀, fun k ↦ (hq _ k).1, fun k ↦ (hq _ k).2.1, hR⟩, fun k ↦ (hq _ k).2.2⟩

variable {A : Matrix (Fin n) (Fin n) 𝕜} {p : Fin n → Fin n}
  {B : Fin (n + 1) → Matrix (Fin n) (Fin n) 𝕜}

/-- **Partial pivoting is elimination of `P A`.** After `k` stages, the matrix of elimination
without pivoting on `P A = A.submatrix (pivotPerm p 0) id` is the matrix `B k` of the run with its
rows permuted by the interchanges of the stages from `k` on. -/
theorem IsPartialPivotRun.gaussReduced_submatrix (h : IsPartialPivotRun A p B)
    (k : Fin (n + 1)) :
    gaussReduced (A.submatrix (pivotPerm p 0) id) k = (B k).submatrix (pivotPerm p k) id := by
  suffices ∀ (k : ℕ) (hk : k < n + 1),
      gaussReduced (A.submatrix (pivotPerm p 0) id) k = (B ⟨k, hk⟩).submatrix (pivotPerm p k) id
    from this k k.isLt
  intro k hk
  induction k with
  | zero => rw [gaussReduced_zero, Fin.mk_zero, h.apply_zero]
  | succ k ih =>
    have hkn : k < n := by omega
    -- split off the interchange of stage `k`; the later ones fix the rows up to `k` and keep
    -- the rows below `k` there
    have hp : ∀ j : Fin n, k + 1 ≤ (j : ℕ) → j ≤ p j := fun j _ ↦ h.le_pivot j
    have hfix : pivotPerm p (k + 1) ⟨k, hkn⟩ = ⟨k, hkn⟩ :=
      pivotPerm_apply_of_lt hp (Nat.lt_succ_self k)
    have hbelow (i : Fin n) : (⟨k, hkn⟩ : Fin n) < pivotPerm p (k + 1) i ↔ ⟨k, hkn⟩ < i := by
      simpa only [Fin.lt_def, Nat.lt_succ_iff, not_le] using (pivotPerm_apply_lt_iff hp).not
    have hsplit := h.apply_succ ⟨k, hkn⟩
    rw [Fin.succ_mk, Fin.castSucc_mk] at hsplit
    rw [gaussReduced_succ _ hkn, ih (by omega), pivotPerm_eq_swap_mul p hkn,
      Equiv.Perm.coe_mul, hsplit, ← gaussStep_submatrix _ hfix hbelow, submatrix_submatrix,
      Function.comp_id]

/-- After all `n` stages, elimination without pivoting on `P A` gives the final matrix `B n` of
the run. -/
theorem IsPartialPivotRun.gaussReduced_submatrix_eq_last (h : IsPartialPivotRun A p B) :
    gaussReduced (A.submatrix (pivotPerm p 0) id) n = B (Fin.last n) := by
  have := h.gaussReduced_submatrix (Fin.last n)
  rwa [Fin.val_last, pivotPerm_of_le p le_rfl, Equiv.Perm.coe_one, submatrix_id_id] at this

/-- As long as a run of partial pivoting makes no interchange, its matrices are those of elimination
without pivoting. -/
theorem IsPartialPivotRun.eq_gaussReduced (h : IsPartialPivotRun A p B) (k : Fin (n + 1))
    (hp : ∀ j : Fin n, (j : ℕ) < k → p j = j) : B k = gaussReduced A k := by
  induction k using Fin.induction with
  | zero => rw [h.apply_zero, Fin.val_zero, gaussReduced_zero]
  | succ k ih =>
    rw [h.apply_succ, hp k (by simp), Equiv.swap_self, Equiv.coe_refl, submatrix_id_id,
      ih fun j hj ↦ hp j (hj.trans (by simp)), Fin.val_succ, gaussReduced_succ A k.isLt]
    simp only [Fin.val_castSucc, Fin.eta]

/-- The pivot of stage `k` of elimination without pivoting on `P A` is the pivot `B k (p k) k` of
the run. -/
theorem IsPartialPivotRun.gaussPivot_submatrix (h : IsPartialPivotRun A p B) (k : Fin n) :
    gaussPivot (A.submatrix (pivotPerm p 0) id) k = B k.castSucc (p k) k := by
  rw [gaussPivot_def, ← Fin.val_castSucc, h.gaussReduced_submatrix, submatrix_apply, id_eq,
    Fin.val_castSucc, pivotPerm_apply_self k fun j _ ↦ h.le_pivot j]

/-- In elimination without pivoting on `P A`, each pivot has the largest modulus in its column on
and below the diagonal. -/
theorem IsPartialPivotRun.norm_gaussReduced_le (h : IsPartialPivotRun A p B) (k : Fin n)
    {i : Fin n} (hi : k ≤ i) :
    ‖gaussReduced (A.submatrix (pivotPerm p 0) id) k i k‖ ≤
      ‖gaussPivot (A.submatrix (pivotPerm p 0) id) k‖ := by
  rw [h.gaussPivot_submatrix, ← Fin.val_castSucc, h.gaussReduced_submatrix, submatrix_apply,
    id_eq, Fin.val_castSucc]
  refine h.norm_le_norm_pivot k _ (Fin.le_def.2 (not_lt.1 fun hlt ↦ ?_))
  exact (Fin.le_def.1 hi).not_gt ((pivotPerm_apply_lt_iff fun j _ ↦ h.le_pivot j).1 hlt)

/-- The final matrix of a run is upper triangular, also when some pivots vanish: a zero pivot
comes with a zero column below it. -/
theorem IsPartialPivotRun.isUpperTriangular (h : IsPartialPivotRun A p B) :
    (B (Fin.last n)).IsUpperTriangular := by
  set M := A.submatrix (pivotPerm p 0) id
  rw [← h.gaussReduced_submatrix_eq_last]
  intro r c hcr
  -- `IsUpperTriangular` is `BlockTriangular id`, so `hcr` compares `id`-images
  have hcr : c < r := hcr
  by_cases hp : gaussPivot M c = 0
  · -- the column below the zero pivot is zero, so stage `c` changes nothing
    have hcol : gaussReduced M c r c = 0 := by
      have hle := h.norm_gaussReduced_le c hcr.le
      rwa [hp, norm_zero, norm_le_zero_iff] at hle
    rw [gaussPivot_def] at hp
    rw [gaussReduced_apply_of_lt M c.isLt, gaussReduced_succ M c.isLt, Fin.eta,
      gaussStep_eq_self_of_apply_self_eq_zero _ hp, hcol]
  · exact gaussReduced_apply_eq_zero M hcr c.isLt hp

/-- **The factorization.** Every run of partial pivoting, on a singular matrix as well, gives the
LU factorization `P A = L U` with `L = gaussLower (P A)` and `U = B n`. -/
theorem IsPartialPivotRun.isLU (h : IsPartialPivotRun A p B) :
    IsLU (A.submatrix (pivotPerm p 0) id) (gaussLower (A.submatrix (pivotPerm p 0) id))
      (B (Fin.last n)) := by
  rw [← h.gaussReduced_submatrix_eq_last, isLU_gaussLower_gaussReduced_iff,
    h.gaussReduced_submatrix_eq_last]
  exact h.isUpperTriangular

/-- If each pivot of elimination without pivoting on `A` has the largest modulus in its column on
and below the diagonal, the lower factor `gaussLower A` has entries of modulus at most one. -/
theorem norm_gaussLower_le_one {A : Matrix (Fin n) (Fin n) 𝕜}
    (h : ∀ k i : Fin n, k ≤ i → ‖gaussReduced A k i k‖ ≤ ‖gaussPivot A k‖) (i j : Fin n) :
    ‖gaussLower A i j‖ ≤ 1 := by
  rcases lt_trichotomy j i with hji | rfl | hij
  · rw [gaussLower_apply_of_lt _ hji, norm_div]
    exact div_le_one_of_le₀ (h j i hji.le) (norm_nonneg _)
  · rw [gaussLower_apply_self, norm_one]
  · rw [(isLowerTriangular_gaussLower _) hij, norm_zero]
    exact zero_le_one

/-- **Multipliers of modulus at most one.** The lower factor `gaussLower (P A)` of a run of
partial pivoting has entries of modulus at most one. -/
theorem IsPartialPivotRun.norm_gaussLower_le_one (h : IsPartialPivotRun A p B) (i j : Fin n) :
    ‖gaussLower (A.submatrix (pivotPerm p 0) id) i j‖ ≤ 1 :=
  Matrix.norm_gaussLower_le_one (fun k _ hki ↦ h.norm_gaussReduced_le k hki) i j

end NormedDivisionRing

/-! ### Determinants -/

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜] {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
  {p : Fin n → Fin n} {B : Fin (n + 1) → Matrix (Fin n) (Fin n) 𝕜}

/-- The determinant of the final matrix of a run is that of `A`, up to the sign of the row
permutation. -/
theorem IsPartialPivotRun.det_eq (h : IsPartialPivotRun A p B) :
    (B (Fin.last n)).det = Equiv.Perm.sign (pivotPerm p 0) * A.det := by
  have hL : (gaussLower (A.submatrix (pivotPerm p 0) id)).det = 1 := by
    rw [det_of_isLowerTriangular _ (isLowerTriangular_gaussLower _)]
    simp
  rw [← det_permute, ← h.isLU.mul_eq, det_mul, hL, one_mul]

/-- **Nonsingularity.** The final matrix of a run is nonsingular exactly when `A` is. -/
theorem IsPartialPivotRun.det_ne_zero_iff (h : IsPartialPivotRun A p B) :
    (B (Fin.last n)).det ≠ 0 ↔ A.det ≠ 0 := by
  have hsign : ((Equiv.Perm.sign (pivotPerm p 0) : ℤ) : 𝕜) ≠ 0 :=
    ((Equiv.Perm.sign (pivotPerm p 0)).isUnit.map (Int.castRingHom 𝕜)).ne_zero
  rw [h.det_eq, mul_ne_zero_iff, and_iff_right hsign]

/-- On a nonsingular matrix, every pivot of a run of partial pivoting is nonzero. -/
theorem IsPartialPivotRun.apply_pivot_ne_zero (h : IsPartialPivotRun A p B) (hA : A.det ≠ 0)
    (k : Fin n) : B k.castSucc (p k) k ≠ 0 := by
  have hU := h.det_ne_zero_iff.2 hA
  rw [det_of_isUpperTriangular h.isUpperTriangular, Finset.prod_ne_zero_iff] at hU
  rw [← h.gaussPivot_submatrix, ← gaussReduced_apply_self _ (m := n) k.isLt.le,
    h.gaussReduced_submatrix_eq_last]
  exact hU k (Finset.mem_univ k)

/-- **Every square matrix has a pivoted LU factorization.** For every square matrix `A`, singular
or not, some permutation `σ` of the rows gives `A.submatrix σ id = L U` with `L` unit lower
triangular with entries of modulus at most one and `U` upper triangular, nonsingular exactly when
`A` is. -/
theorem exists_isLU_submatrix_norm_le_one (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ (σ : Equiv.Perm (Fin n)) (L U : Matrix (Fin n) (Fin n) 𝕜),
      IsLU (A.submatrix σ id) L U ∧ (∀ i j, ‖L i j‖ ≤ 1) ∧ (U.det ≠ 0 ↔ A.det ≠ 0) := by
  obtain ⟨p, B, h, -⟩ := exists_isPartialPivotRun A
  exact ⟨pivotPerm p 0, _, _, h.isLU, h.norm_gaussLower_le_one, h.det_ne_zero_iff⟩

end NormedField

end Matrix
