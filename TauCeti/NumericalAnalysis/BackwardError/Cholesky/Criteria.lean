/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.BackwardError.Cholesky.Basic
public import TauCeti.Analysis.Matrix.DiagonalScaling
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.NumericalAnalysis.BackwardError.Cholesky.Scaling
import TauCeti.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Order.Interval.Finset.Fin

/-!
# Demmel's criteria for rounded Cholesky factorization

Let `H` be the scaling of a real symmetric matrix `A` to unit diagonal, and write
`γ = γ_(n+1)`. A completed factor gives the strict lower bound `-nγ/(1-γ)` for the
Rayleigh quotient of `H`. Conversely, a lower bound strictly above `nγ/(1+γ) = n(n+1)u`
guarantees a positive square-root argument in every partial run.

The two denominators differ. To show success, suppose a candidate argument is nonpositive.
Set that pivot to zero and let `G = RᵀR` for the resulting truncated factor. Even for the
unfinished column, `aᵢᵢ ≤ (1+γ) Gᵢᵢ`. Keeping the actual diagonal discrepancy, rather than
taking its absolute value, bounds the quadratic form of `A - G` by

`∑ᵢ (aᵢᵢ - (1-(n-1)γ) Gᵢᵢ) vᵢ² ≤ nγ/(1+γ) ∑ᵢ aᵢᵢ vᵢ²`.

On a nonzero null vector this contradicts the scaled lower bound. No upper bound on the
length of the unfinished column or interpolation of the computed factor is needed.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, second edition,
  SIAM, 2002, Theorem 10.7, p. 208.
-/

public section

open Matrix Finset

namespace TauCeti

variable {n : ℕ} {rnd : ℝ → ℝ} {u : ℝ} {A R : Matrix (Fin n) (Fin n) ℝ}

private theorem gram_pos_of_mulVec_ne_zero {v : Fin n → ℝ} (h : R *ᵥ v ≠ 0) :
    0 < v ⬝ᵥ ((Rᵀ * R) *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec]
  exact lt_of_le_of_ne (sum_nonneg fun i _ ↦ mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp h))

private theorem completed_error_le (h : IsRoundedCholesky rnd u A R) (hA : A.IsSymm)
    (hu : 0 ≤ u) (hn : ((n + 1 : ℕ) : ℝ) * u < 1 / 2) (v : Fin n → ℝ) :
    v ⬝ᵥ ((Rᵀ * R - A) *ᵥ v) ≤ n * roundingGamma u (n + 1) /
      (1 - roundingGamma u (n + 1)) * ∑ i, A i i * v i ^ 2 := by
  have hn' : ((n + 1 : ℕ) : ℝ) * u < 1 := by linarith
  have hγ := roundingGamma_nonneg hu hn'
  have hp : 0 < 1 - roundingGamma u (n + 1) := by
    rw [sub_pos, roundingGamma_def, div_lt_one (by linarith)]
    linarith
  have herr := h.abs_residual_le hA hn'
  refine (dotProduct_mulVec_le_of_offDiag_gram (R := R) (E := Rᵀ * R - A) hγ v
    (fun i j _ _ _ ↦ herr i j)).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [Matrix.sub_apply, Fintype.card_fin, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hi := (abs_le.mp (herr i i)).2
  have he : (Rᵀ.map abs * R.map abs) i i = (Rᵀ * R) i i := by
    simp only [Matrix.mul_apply, transpose_apply, map_apply, ← sq, sq_abs]
  rw [he] at hi
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hi hp.le,
    mul_le_mul_of_nonneg_left hi (mul_nonneg (Nat.cast_nonneg n) hγ)]

/-- A completed factorization gives a strict lower bound on every scaled Rayleigh
quotient, even if the input was not known to be positive definite. -/
theorem IsRoundedCholesky.lt_unitDiagonalScaling (h : IsRoundedCholesky rnd u A R)
    (hA : A.IsSymm) (hdiag : ∀ i, 0 < A i i)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1 / 2) :
    ∀ v : Fin n → ℝ, v ≠ 0 →
      -(n * roundingGamma u (n + 1) / (1 - roundingGamma u (n + 1))) * (v ⬝ᵥ v) <
        v ⬝ᵥ (A.unitDiagonalScaling *ᵥ v) := by
  rw [lt_dotProduct_unitDiagonalScaling_mulVec_iff hdiag]
  intro v hv
  obtain ⟨ht, hc⟩ := isRoundedCholesky_iff.mp h
  have hu : 0 ≤ u := by
    obtain ⟨i, _⟩ := Function.ne_iff.mp hv
    obtain ⟨s, -, -, he⟩ := (isRoundedCholeskyUpTo_iff.mp hc).2 i i.isLt
    exact he.nonneg
  have hu₁ : u < 1 := lt_one_of_natCast_mul_lt_one (k := n + 1) (by omega) (by linarith)
  have hdet : R.det ≠ 0 := by
    rw [det_of_isUpperTriangular ht]
    exact prod_ne_zero_iff.mpr fun i _ ↦ (hc.diag_pos hu₁ i.isLt).ne'
  have hne : R *ᵥ v ≠ 0 := fun hz ↦ hdet (exists_mulVec_eq_zero_iff.mp ⟨v, hv, hz⟩)
  have hb := completed_error_le h hA hu hn v
  rw [sub_mulVec, dotProduct_sub] at hb
  linarith only [hb, gram_pos_of_mulVec_ne_zero hne]

/-- **Demmel's failure criterion.** A direction at or below the negative threshold
precludes a completed factorization, including equality at the threshold. -/
theorem not_isRoundedCholesky_of_scaling (hA : A.IsSymm) (hdiag : ∀ i, 0 < A i i)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1 / 2)
    (hH : ∃ v : Fin n → ℝ, v ≠ 0 ∧ v ⬝ᵥ (A.unitDiagonalScaling *ᵥ v) ≤
      -(n * roundingGamma u (n + 1) / (1 - roundingGamma u (n + 1))) * (v ⬝ᵥ v)) :
    ¬ ∃ R, IsRoundedCholesky rnd u A R := by
  obtain ⟨v, hv, he⟩ := hH
  rintro ⟨R, hR⟩
  exact (hR.lt_unitDiagonalScaling hA hdiag hn v hv).not_ge he

section Partial

variable {k : Fin n}

/-- Keep entries used in the partial run, set the current pivot to zero, and make
the rows after it identity rows. Any null vector then vanishes past column `k`. -/
private def truncateFactor (R : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i < k ∧ i ≤ j then R i j else if k < i ∧ i = j then 1 else 0

private theorem truncateFactor_eq {i j : Fin n} (hi : i < k) (hij : i ≤ j) :
    truncateFactor R k i j = R i j := by
  simp [truncateFactor, hi, hij]

private theorem truncateFactor_triangular :
    (truncateFactor R k).IsUpperTriangular := by
  intro i j h
  change j < i at h
  simp [truncateFactor, not_le.mpr h, h.ne']

private theorem truncateFactor_run (h : IsRoundedCholeskyUpTo rnd u A R k) :
    IsRoundedCholeskyUpTo rnd u A (truncateFactor R k) k := by
  have hp (i j : Fin n) (hij : i ≤ j) (hi : i ≤ k) :
      (fun p : Fin i ↦ truncateFactor R k (Fin.castLE i.isLt.le p) j) =
        (fun p ↦ R (Fin.castLE i.isLt.le p) j) := by
    funext p
    have hpi : Fin.castLE i.isLt.le p < i := p.isLt
    exact truncateFactor_eq (hpi.trans_le hi) (hpi.le.trans hij)
  obtain ⟨hoff, hd⟩ := isRoundedCholeskyUpTo_iff.mp h
  apply isRoundedCholeskyUpTo_iff.mpr
  constructor
  · intro i j hij hj
    have hi := hij.trans_le (show j ≤ k from hj)
    rw [hp i i le_rfl hi.le, hp i j hij.le hi.le, truncateFactor_eq hi le_rfl,
      truncateFactor_eq hi hij.le]
    exact hoff i j hij hj
  · intro i hi
    rw [hp i i le_rfl (show i < k from hi).le, truncateFactor_eq (show i < k from hi) le_rfl]
    exact hd i hi

private theorem truncateFactor_null (R : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ truncateFactor R k *ᵥ v = 0 ∧ ∀ i, v i ≠ 0 → i ≤ k := by
  have hz : (truncateFactor R k).det = 0 := by
    rw [det_of_isUpperTriangular truncateFactor_triangular]
    exact prod_eq_zero (mem_univ k) (by simp [truncateFactor])
  obtain ⟨v, hv, he⟩ := exists_mulVec_eq_zero_iff.mpr hz
  refine ⟨v, hv, he, fun i hi ↦ ?_⟩
  by_contra! hki
  apply hi
  simpa [mulVec, dotProduct, truncateFactor, hki, hki.not_gt, ite_mul] using congrFun he i

private theorem truncateFactor_diag :
    ((truncateFactor R k)ᵀ * truncateFactor R k) k k =
      ∑ p : Fin k, R (Fin.castLE k.isLt.le p) k ^ 2 := by
  rw [Matrix.mul_apply, ← sum_subset (subset_univ (Iio k)) (by
    intro i _ hi
    simp only [mem_Iio] at hi
    by_cases h : i = k
    · subst i; simp [truncateFactor]
    simp [transpose_apply, truncateFactor, hi, h])]
  rw [← Fin.sum_castLE_eq_sum_Iio]
  apply sum_congr rfl
  intro p _
  have hp : Fin.castLE k.isLt.le p < k := p.isLt
  rw [transpose_apply, truncateFactor_eq hp hp.le, sq]

private theorem last_diag_le (hu : 0 ≤ u) (hn : ((n + 1 : ℕ) : ℝ) * u < 1)
    (hk : (k.val : ℝ) * u ≤ 1 / 2) {s : ℝ}
    (hs : IsComputedResidual rnd u (A k k) (fun p : Fin k ↦ R (Fin.castLE k.isLt.le p) k)
      (fun p ↦ R (Fin.castLE k.isLt.le p) k) s) (hs₀ : s ≤ 0) :
    A k k ≤ (1 + roundingGamma u (n + 1)) * ((truncateFactor R k)ᵀ * truncateFactor R k) k k := by
  obtain ⟨θ₀, θ, hθ₀, hθ, he⟩ := hs.exists_eq (by linarith)
  have hp : 0 ≤ 1 + θ₀ := by
    linarith only [(abs_le.mp hθ₀).1, roundingGamma_le_one hk]
  rw [truncateFactor_diag, mul_sum]
  apply le_trans (sub_nonpos.mp (he.symm.le.trans (mul_nonpos_of_nonpos_of_nonneg hs₀ hp)))
  apply sum_le_sum
  intro p _
  rw [← sq, mul_comm]
  have hb := (abs_le.mp (hθ p)).2.trans (roundingGamma_mono hu (by omega) hn)
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

private theorem partial_entry_le (hA : A.IsSymm) (hT : R.IsUpperTriangular)
    (hR : IsRoundedCholeskyUpTo rnd u A R k) (hn : ((n + 1 : ℕ) : ℝ) * u < 1)
    (i j : Fin n) (hi : i ≤ k) (hj : j ≤ k) (hne : i ≠ j) :
    |(A - Rᵀ * R) i j| ≤ roundingGamma u (n + 1) * (Rᵀ.map abs * R.map abs) i j := by
  rw [Matrix.sub_apply, abs_sub_comm]
  rcases lt_or_gt_of_ne hne with hij | hij
  · exact hR.abs_residual_le_of_le hn (fun _ hp ↦ hT hp) hij.le (hij.trans_le hj) hj
  · have he := (isSymm_transpose_mul_self (R.map abs)).apply i j
    rw [← Matrix.transpose_map] at he
    rw [← (isSymm_transpose_mul_self R).apply i j, ← hA.apply i j, ← he]
    exact hR.abs_residual_le_of_le hn (fun _ hp ↦ hT hp) hij.le (hij.trans_le hi) hi

private theorem partial_diag_le (hT : R.IsUpperTriangular)
    (hR : IsRoundedCholeskyUpTo rnd u A R k) (hn : ((n + 1 : ℕ) : ℝ) * u < 1)
    (hlast : A k k ≤ (1 + roundingGamma u (n + 1)) * (Rᵀ * R) k k)
    (i : Fin n) (hi : i ≤ k) :
    A i i ≤ (1 + roundingGamma u (n + 1)) * (Rᵀ * R) i i := by
  rcases hi.lt_or_eq with hi | rfl
  · have he := (abs_le.mp (hR.abs_residual_le_of_le hn (fun _ hp ↦ hT hp)
      (le_refl i) hi hi.le)).1
    simp only [Matrix.mul_apply, transpose_apply, map_apply, ← sq, sq_abs] at he ⊢
    linarith
  · exact hlast

private theorem diag_error_le {a g α : ℝ} (ha : α < 1) (ht : n * α ≤ 1)
    (hd : a ≤ (1 + α / (1 - α)) * g) :
    a - g + ((n : ℝ) - 1) * (α / (1 - α)) * g ≤ n * α * a := by
  have he : (1 - n * α) * (1 + α / (1 - α)) = 1 - (n - 1 : ℝ) * (α / (1 - α)) := by
    have := sub_pos.mpr ha
    field_simp
    ring
  have hb := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ht)
  rw [← mul_assoc, he] at hb
  linarith

private theorem partial_error_le (hA : A.IsSymm) (hu : 0 ≤ u)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1) (ht : n * (((n + 1 : ℕ) : ℝ) * u) ≤ 1)
    (hT : R.IsUpperTriangular) (hR : IsRoundedCholeskyUpTo rnd u A R k)
    (hlast : A k k ≤ (1 + roundingGamma u (n + 1)) * (Rᵀ * R) k k)
    {v : Fin n → ℝ} (hv : ∀ i, v i ≠ 0 → i ≤ k) :
    v ⬝ᵥ ((A - Rᵀ * R) *ᵥ v) ≤ n * (((n + 1 : ℕ) : ℝ) * u) * ∑ i, A i i * v i ^ 2 := by
  refine (dotProduct_mulVec_le_of_offDiag_gram (E := A - Rᵀ * R) (R := R)
    (roundingGamma_nonneg hu hn) v (fun i j hi hj ↦
      partial_entry_le hA hT hR hn i j (hv i hi) (hv j hj))).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hi : v i = 0
  · simp [hi]
  have hd := partial_diag_le hT hR hn hlast i (hv i hi)
  rw [Matrix.sub_apply, Fintype.card_fin, ← mul_assoc]
  rw [roundingGamma_def] at hd ⊢
  exact mul_le_mul_of_nonneg_right (diag_error_le hn ht hd) (sq_nonneg _)

private theorem scaled_lt_one (k : Fin n) (hdiag : ∀ i, 0 < A i i) {t : ℝ}
    (hH : ∀ v : Fin n → ℝ, v ≠ 0 → t * (v ⬝ᵥ v) < v ⬝ᵥ (A.unitDiagonalScaling *ᵥ v)) :
    t < 1 := by
  have hv : Pi.single k (1 : ℝ) ≠ (0 : Fin n → ℝ) := by
    intro he
    simpa using congrFun he k
  simpa only [single_dotProduct, Pi.single_eq_same, one_mul, mul_one, mulVec_single_one,
    col_apply, unitDiagonalScaling_apply_self (hdiag k)] using hH _ hv

private theorem partial_budget (k : Fin n) (hu : 0 ≤ u)
    (ht : n * (((n + 1 : ℕ) : ℝ) * u) < 1) :
    ((n + 1 : ℕ) : ℝ) * u < 1 ∧ (k.val : ℝ) * u ≤ 1 / 2 := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by have := k.isLt; omega)
  have hk : (k.val : ℝ) ≤ n := Nat.cast_le.mpr k.isLt.le
  constructor
  · exact (le_mul_of_one_le_left (by positivity) hn).trans_lt ht
  · push_cast at ht
    have he : 2 * (k.val : ℝ) ≤ n * (n + 1 : ℝ) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right he hu, ht]

/-- **Success of rounded Cholesky.** A strict lower bound `n(n+1)u` on the scaled
Rayleigh quotient ensures positive definiteness and a positive next pivot for any
partial run. This bound implies the needed smallness of the rounding unit. -/
theorem IsRoundedCholeskyUpTo.pos_of_scaling (hR : IsRoundedCholeskyUpTo rnd u A R k)
    (hA : A.IsSymm) (hdiag : ∀ i, 0 < A i i) (hu : 0 ≤ u)
    (hH : ∀ v : Fin n → ℝ, v ≠ 0 →
      n * (((n + 1 : ℕ) : ℝ) * u) * (v ⬝ᵥ v) < v ⬝ᵥ (A.unitDiagonalScaling *ᵥ v))
    {s : ℝ} (hs : IsComputedResidual rnd u (A k k)
      (fun p : Fin k ↦ R (Fin.castLE k.isLt.le p) k)
      (fun p ↦ R (Fin.castLE k.isLt.le p) k) s) :
    A.PosDef ∧ 0 < s := by
  have ht := scaled_lt_one k hdiag hH
  obtain ⟨hn, hk⟩ := partial_budget k hu ht
  rw [lt_dotProduct_unitDiagonalScaling_mulVec_iff hdiag] at hH
  constructor
  · refine posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_iff_isSymm.mpr hA, ?_⟩
    intro v hv
    rw [star_trivial]
    have hw : 0 ≤ ∑ i, A i i * v i ^ 2 :=
      sum_nonneg fun i _ ↦ mul_nonneg (hdiag i).le (sq_nonneg _)
    exact lt_of_le_of_lt (by positivity) (hH v hv)
  · by_contra! hs₀
    obtain ⟨v, hv, hz, hsup⟩ := truncateFactor_null R k
    have he := partial_error_le hA hu hn ht.le truncateFactor_triangular
      (truncateFactor_run hR) (last_diag_le hu hn hk hs hs₀) hsup
    rw [sub_mulVec, ← mulVec_mulVec, hz, mulVec_zero, sub_zero] at he
    exact (hH v hv).not_ge he

end Partial

end TauCeti
