/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.BackwardError.OneSidedSteps
public import TauCeti.NumericalAnalysis.BackwardError.RankOneUpdate
import TauCeti.Analysis.InnerProductSpace.Euclidean.Abs
import TauCeti.Data.List.OfFn

/-!
# Backward stability of Householder QR

Householder QR reduces an `m × n` matrix `A` to upper trapezoidal form in `n` stages. Stage `k`
takes the current computed matrix `B_k` and the exact reflector `P_k = I - v_k v_kᵀ`,
`v_kᵀ v_k = 2`, whose vector vanishes above row `k` and which annihilates column `k` of `B_k` below
the diagonal. A computed vector `v_k'` with `|v_k' - v_k| ≤ η |v_k|` is applied to the columns
`j ≥ k` by computed rank-one updates, the columns `j < k` are kept, and a computed entry may be
replaced by `0` where the exact product is `0`, as happens below the diagonal of column `k`.

Under the standard model with unit roundoff `u` and `(m + 2) u < 1`, the computed `R = B_n` is upper
trapezoidal and is the exact factor of a nearby matrix: `A + ΔA = Q R`, where `Q = P_0 ⋯ P_(n-1)`
is orthogonal and every column of `ΔA` has Euclidean norm at most `(1 + K)ⁿ - 1` times that of the
same column of `A`, with `K = 2 η (2 + η) + (1 + 2 (1 + η)²) γ_(m+2)`.

The reflectors are those of the computed matrices `B_k`, not of the matrices that exact arithmetic
would produce, and they are not computed: the analysis takes as given the relative accuracy `η` of
the computed vectors `v_k'`. As `v_k ≠ 0` vanishes above row `k`, a run exists only for `n ≤ m`.

## Main definitions

* `TauCeti.IsHouseholderQRStage rnd u η k v B B'`: `B'` is computed from `B` by stage `k` of
  Householder QR, with exact reflector vector `v`.
* `TauCeti.IsHouseholderQRRun rnd u η A v B`: the matrices `B 0 = A, …, B n` are those of a computed
  run of Householder QR, with exact reflector vectors `v k`.

## Main results

* `TauCeti.IsHouseholderQRStage.apply_eq_zero`: a stage keeps the zeros below the diagonal of the
  earlier columns and creates those of its own column.
* `TauCeti.IsHouseholderQRStage.norm_col_sub_le`: the columnwise error of a stage.
* `TauCeti.IsHouseholderQRRun.le`: a run exists only for `n ≤ m`.
* `TauCeti.IsHouseholderQRRun.apply_eq_zero`: after `k` stages the first `k` columns are zero below
  the diagonal.
* `TauCeti.IsHouseholderQRRun.exists_eq`: backward stability of Householder QR.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  (18.5)–(18.6), p. 367, and Theorem 18.4, p. 368.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Theorem 3.5, p. 124.
* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Theorem 16.1, pp. 116–117.
-/

public section

open Matrix

namespace TauCeti

variable {rnd : ℝ → ℝ} {u η : ℝ} {m n : ℕ}

/-- Stage `k` of Householder QR, under the standard model with unit roundoff `u`, takes the current
matrix `B` to `B'`. The exact reflector `P = I - v vᵀ`, with `v` zero above row `k` and
`vᵀ v = 2`, annihilates column `k` of `B` below the diagonal, and these entries of `B'` are zero.
Columns `j < k` are kept. For one computed vector `v'` with `|v' - v| ≤ η |v|`, each column `j ≥ k`
of `B'` is a computed rank-one update `(I - v' v'ᵀ) bⱼ` of column `j` of `B`, in which entries may
be replaced by `0` where the corresponding entry of `P bⱼ` is `0`. -/
def IsHouseholderQRStage (rnd : ℝ → ℝ) (u η : ℝ) {m n : ℕ} (k : Fin n) (v : Fin m → ℝ)
    (B B' : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i : Fin m, (i : ℕ) < k → v i = 0) ∧ v ⬝ᵥ v = 2 ∧
    (∀ i : Fin m, (k : ℕ) < i →
      (((unitaryGroupOf.reflection isHermitian_one v : GL (Fin m) ℝ) :
        Matrix (Fin m) (Fin m) ℝ) *ᵥ B.col k) i = 0 ∧ B' i k = 0) ∧
    ∃ v' : Fin m → ℝ, (∀ i, |v' i - v i| ≤ η * |v i|) ∧
      ∀ j : Fin n, (j < k ∧ B'.col j = B.col j) ∨ (k ≤ j ∧ ∃ y,
        IsComputedRankOneUpdate rnd u v' v' (B.col j) y ∧
        ∀ i, B' i j = y i ∨ (B' i j = 0 ∧
          (((unitaryGroupOf.reflection isHermitian_one v : GL (Fin m) ℝ) :
            Matrix (Fin m) (Fin m) ℝ) *ᵥ B.col j) i = 0))

/-- Unfolding `IsHouseholderQRStage`. -/
theorem isHouseholderQRStage_iff {k : Fin n} {v : Fin m → ℝ} {B B' : Matrix (Fin m) (Fin n) ℝ} :
    IsHouseholderQRStage rnd u η k v B B' ↔
      (∀ i : Fin m, (i : ℕ) < k → v i = 0) ∧ v ⬝ᵥ v = 2 ∧
        (∀ i : Fin m, (k : ℕ) < i →
          (((unitaryGroupOf.reflection isHermitian_one v : GL (Fin m) ℝ) :
            Matrix (Fin m) (Fin m) ℝ) *ᵥ B.col k) i = 0 ∧ B' i k = 0) ∧
        ∃ v' : Fin m → ℝ, (∀ i, |v' i - v i| ≤ η * |v i|) ∧
          ∀ j : Fin n, (j < k ∧ B'.col j = B.col j) ∨ (k ≤ j ∧ ∃ y,
            IsComputedRankOneUpdate rnd u v' v' (B.col j) y ∧
            ∀ i, B' i j = y i ∨ (B' i j = 0 ∧
              (((unitaryGroupOf.reflection isHermitian_one v : GL (Fin m) ℝ) :
                Matrix (Fin m) (Fin m) ℝ) *ᵥ B.col j) i = 0)) := Iff.rfl

/-- A computed run of Householder QR on `A`: matrices `B 0 = A, …, B n` and exact reflector vectors
`v 0, …, v (n - 1)`, where stage `k` takes `B k` to `B (k + 1)`. The computed triangular factor is
`B n`. -/
def IsHouseholderQRRun (rnd : ℝ → ℝ) (u η : ℝ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → Fin m → ℝ) (B : Fin (n + 1) → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  B 0 = A ∧ ∀ k : Fin n, IsHouseholderQRStage rnd u η k (v k) (B k.castSucc) (B k.succ)

/-- Unfolding `IsHouseholderQRRun`. -/
theorem isHouseholderQRRun_iff {A : Matrix (Fin m) (Fin n) ℝ} {v : Fin n → Fin m → ℝ}
    {B : Fin (n + 1) → Matrix (Fin m) (Fin n) ℝ} :
    IsHouseholderQRRun rnd u η A v B ↔
      B 0 = A ∧ ∀ k : Fin n, IsHouseholderQRStage rnd u η k (v k) (B k.castSucc) (B k.succ) :=
  Iff.rfl

namespace IsHouseholderQRStage

variable {k : Fin n} {v : Fin m → ℝ} {B B' : Matrix (Fin m) (Fin n) ℝ}

/-- Stage `k` of Householder QR on a matrix with `m` rows requires `k < m`. -/
theorem lt (h : IsHouseholderQRStage rnd u η k v B B') : (k : ℕ) < m := by
  obtain ⟨hv0, hv, -⟩ := h
  by_contra! hk
  -- Otherwise every row is above row `k`, so `v` vanishes.
  have : v = 0 := funext fun i ↦ hv0 i (i.isLt.trans_le hk)
  simp [this] at hv

/-- **The zero pattern of a stage.** An entry of `B'` below the diagonal in a column `j ≤ k` is
zero, provided that for `j < k` the same entry of `B` is zero. -/
theorem apply_eq_zero (h : IsHouseholderQRStage rnd u η k v B B') {i : Fin m} {j : Fin n}
    (hjk : j ≤ k) (hij : (j : ℕ) < i) (hB : j < k → B i j = 0) : B' i j = 0 := by
  obtain ⟨-, -, hk, v', -, hcol⟩ := h
  rcases hjk.eq_or_lt with rfl | hjk
  · exact (hk i hij).2
  · obtain ⟨-, hj⟩ | ⟨hj, -⟩ := hcol j
    · simpa only [col_apply, hB hjk] using congrFun hj i
    · exact absurd hjk hj.not_gt

/-- The constant in the error bound of a stage is nonnegative. -/
private theorem errorConstant_nonneg (h : IsHouseholderQRStage rnd u η k v B B')
    (hm : ((m + 2 : ℕ) : ℝ) * u < 1) :
    0 ≤ 2 * η * (2 + η) + (1 + 2 * (1 + η) ^ 2) * roundingGamma u (m + 2) := by
  obtain ⟨-, hv, -, v', hv', hcol⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 fun hv0 : v = 0 ↦ by simp [hv0] at hv
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hv' i)) (abs_pos.2 hi)
  obtain ⟨hk, -⟩ | ⟨-, y, hy, -⟩ := hcol k
  · exact absurd hk (lt_irrefl k)
  have hγ := roundingGamma_nonneg (hy.nonneg i) hm
  positivity

/-- **The error of a stage.** Let `P = I - v vᵀ` be the exact reflector of stage `k` and let
`(m + 2) u < 1`. Then column `j` of `B' - P B` has Euclidean norm at most
`2 η (2 + η) + (1 + 2 (1 + η)²) γ_(m+2)` times that of column `j` of `B`, provided that for `j < k`
column `j` of `B` is zero in the rows `i ≥ k`, on which the reflector acts. -/
theorem norm_col_sub_le (h : IsHouseholderQRStage rnd u η k v B B')
    (hm : ((m + 2 : ℕ) : ℝ) * u < 1) {j : Fin n}
    (hB : j < k → ∀ i : Fin m, (k : ℕ) ≤ i → B i j = 0) :
    ‖WithLp.toLp 2 ((B' - ((unitaryGroupOf.reflection isHermitian_one v : GL (Fin m) ℝ) :
      Matrix (Fin m) (Fin m) ℝ) * B).col j)‖ ≤
      (2 * η * (2 + η) + (1 + 2 * (1 + η) ^ 2) * roundingGamma u (m + 2)) *
        ‖WithLp.toLp 2 (B.col j)‖ := by
  have hK := h.errorConstant_nonneg hm
  obtain ⟨hv0, hv, -, v', hv', hcol⟩ := h
  rw [col_sub, Pi.sub_apply, col_mul_eq_mulVec_col]
  obtain ⟨hj, hj'⟩ | ⟨-, y, hy, hB'⟩ := hcol j
  · -- A kept column vanishes where `v` does not, so the reflector fixes it and there is no error.
    rw [hj', unitaryGroupOf.reflection_mulVec_of_dotProduct_eq_zero, sub_self, WithLp.toLp_zero,
      norm_zero]
    · exact mul_nonneg hK (norm_nonneg _)
    · rw [one_mulVec, star_trivial]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases lt_or_ge (i : ℕ) k with hi | hi
      · rw [hv0 i hi, zero_mul]
      · rw [col_apply, hB hj i hi, mul_zero]
  · -- Replacing an entry by `0` where the exact entry is `0` only decreases the error.
    refine (EuclideanSpace.norm_toLp_le_of_abs_le fun i ↦ ?_).trans
      (hy.norm_sub_reflection_mulVec_le hv hv' hm)
    rw [Pi.sub_apply, Pi.sub_apply, col_apply]
    obtain hi | ⟨hi, hi'⟩ := hB' i
    · rw [hi]
    · rw [hi, hi', sub_self, abs_zero]
      exact abs_nonneg _

end IsHouseholderQRStage

namespace IsHouseholderQRRun

variable {A : Matrix (Fin m) (Fin n) ℝ} {v : Fin n → Fin m → ℝ}
  {B : Fin (n + 1) → Matrix (Fin m) (Fin n) ℝ}

/-- A computed run of Householder QR on an `m × n` matrix, with one stage for each column, exists
only for `n ≤ m`. -/
theorem le (h : IsHouseholderQRRun rnd u η A v B) : n ≤ m := by
  cases n with
  | zero => exact m.zero_le
  | succ n => simpa using (h.2 (Fin.last n)).lt

/-- After the stages `0, …, k - 1` the columns `j < k` are zero below the diagonal. -/
theorem apply_eq_zero (h : IsHouseholderQRRun rnd u η A v B) (k : Fin (n + 1)) {i : Fin m}
    {j : Fin n} (hjk : j.castSucc < k) (hij : (j : ℕ) < i) : B k i j = 0 := by
  induction k using Fin.induction with
  | zero => exact absurd hjk (Fin.not_lt_zero _)
  | succ k ih =>
    exact (h.2 k).apply_eq_zero (Fin.castSucc_lt_succ_iff.1 hjk) hij fun hj ↦
      ih (Fin.castSucc_lt_castSucc_iff.2 hj)

open scoped Matrix.Norms.Frobenius in
/-- **Backward stability of Householder QR.** Let `B 0 = A, …, B n` be a computed run on an
`m × n` matrix `A` with exact reflectors `P_k = I - v_k v_kᵀ` and computed vectors of relative
accuracy `η`, and let `(m + 2) u < 1`. Then the computed factor `B n` is upper trapezoidal,
`Q = P_0 ⋯ P_(n-1)` is orthogonal, and `A + ΔA = Q (B n)` for a matrix `ΔA` such that, with
`K = 2 η (2 + η) + (1 + 2 (1 + η)²) γ_(m+2)`,
* every column of `ΔA` has Euclidean norm at most `(1 + K)ⁿ - 1` times that of the same column
  of `A`;
* `‖ΔA‖ ≤ ((1 + K)ⁿ - 1) ‖A‖` in the Frobenius norm;
* `|ΔA i j| ≤ ((1 + K)ⁿ - 1) ∑ₗ |A l j|` for all `i`, `j`. -/
theorem exists_eq (h : IsHouseholderQRRun rnd u η A v B) (hm : ((m + 2 : ℕ) : ℝ) * u < 1) :
    let K := 2 * η * (2 + η) + (1 + 2 * (1 + η) ^ 2) * roundingGamma u (m + 2)
    let Q := (List.ofFn fun k ↦ ((unitaryGroupOf.reflection isHermitian_one (v k) :
      GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)).prod
    (∀ (i : Fin m) (j : Fin n), (j : ℕ) < i → B (Fin.last n) i j = 0) ∧ Qᵀ * Q = 1 ∧
      ∃ ΔA : Matrix (Fin m) (Fin n) ℝ, A + ΔA = Q * B (Fin.last n) ∧
        (∀ j, ‖WithLp.toLp 2 (ΔA.col j)‖ ≤ ((1 + K) ^ n - 1) * ‖WithLp.toLp 2 (A.col j)‖) ∧
        ‖ΔA‖ ≤ ((1 + K) ^ n - 1) * ‖A‖ ∧
        ∀ i j, |ΔA i j| ≤ ((1 + K) ^ n - 1) * ∑ l, |A l j| := by
  intro K Q
  set P : Fin n → Matrix (Fin m) (Fin m) ℝ := fun k ↦
    ((unitaryGroupOf.reflection isHermitian_one (v k) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
  have hP (k : Fin n) : (P k)ᴴ * P k = 1 := by
    simpa only [mul_one, star_eq_conjTranspose] using
      mem_unitaryGroupOf_iff.1 (unitaryGroupOf.reflection isHermitian_one (v k)).property
  have hQ : Q ∈ unitaryGroup (Fin m) ℝ :=
    list_prod_mem_unitaryGroup (List.forall_mem_ofFn_iff.2 hP)
  obtain ⟨ΔA, hBn, hcol, hfro⟩ := exists_eq_prod_mul_of_column_steps P hP B
    (fun k ↦ B k.succ - P k * B k.castSucc) (fun k ↦ (add_sub_cancel _ _).symm)
    (η := K) fun k j ↦ (h.2 k).norm_col_sub_le hm fun hj i hki ↦
      h.apply_eq_zero _ (Fin.castSucc_lt_castSucc_iff.2 hj) (lt_of_lt_of_le hj hki)
  rw [h.1] at hBn hcol hfro
  -- The reflectors are symmetric, so the accumulated product `P_(n-1) ⋯ P_0` is `Qᵀ`.
  have hrev : (List.ofFn fun k : Fin n ↦ P k.rev).prod = Qᴴ := by
    rw [conjTranspose_list_prod, List.map_ofFn, List.reverse_ofFn]
    simp only [P, Function.comp_def, unitaryGroupOf.conjTranspose_val_reflection_one]
  refine ⟨fun i j hij ↦ h.apply_eq_zero _ (Fin.castSucc_lt_last j) hij,
    by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.1 hQ, ΔA, ?_, hcol, hfro, fun i j ↦ ?_⟩
  · rw [hBn, hrev, ← Matrix.mul_assoc, ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hQ,
      Matrix.one_mul]
  · have hi : |ΔA i j| ≤ ((1 + K) ^ n - 1) * ‖WithLp.toLp 2 (A.col j)‖ :=
      (PiLp.norm_apply_le (WithLp.toLp 2 (ΔA.col j)) i).trans (hcol j)
    have hl : ‖WithLp.toLp 2 (A.col j)‖ ≤ ∑ l, |A l j| :=
      PiLp.norm_le_sum_norm (WithLp.toLp 2 (A.col j))
    have hK : 0 ≤ K := (h.2 j).errorConstant_nonneg hm
    exact hi.trans (mul_le_mul_of_nonneg_left hl
      (sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right hK))))

end IsHouseholderQRRun

end TauCeti
