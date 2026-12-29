/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.BackwardError.Cholesky.Basic
public import TauCeti.Analysis.Matrix.DiagonalScaling
import TauCeti.Data.Fin.PartialProd
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Data.Matrix.DotProduct

/-!
# Success and failure of rounded Cholesky factorization

Let `H` be the unit-diagonal scaling of a real symmetric matrix `A` and write `γ = γ_(n+1)`.
When `(n+1)u < 1/2`, a completed factor gives the strict lower bound `-nγ/(1-γ)` for the
Rayleigh quotients of `H`. For `0 ≤ u`, Rayleigh quotients strictly above `n(n+1)u` guarantee
a positive square-root argument in every partial run, without a separate smallness assumption
on `u`. Neither criterion assumes a positive diagonal. The success bound forces it, as does a
completed run when `(n+1)u < 1/2`. The failure criterion allows negative diagonal entries.

The two denominators differ. To show success, suppose a candidate argument is nonpositive.
Set that pivot to zero and let `G = RᵀR` for the resulting truncated factor. Even for the
unfinished column, `aᵢᵢ ≤ (1+γ) Gᵢᵢ`. Keeping the actual diagonal discrepancy, rather than
taking its absolute value, gives the following bound on the quadratic form of `A - G`
for vectors supported on the leading block through the candidate pivot:

`∑ᵢ (aᵢᵢ - (1-(n-1)γ) Gᵢᵢ) vᵢ² ≤ nγ/(1+γ) ∑ᵢ aᵢᵢ vᵢ²`.

On a nonzero null vector this contradicts the scaled lower bound.

## Main results

* `TauCeti.IsRoundedCholeskyUpTo.pos_of_scaling` proves positive definiteness and positivity
  of the computed square-root argument.
* `TauCeti.IsRoundedCholesky.lt_dotProduct_unitDiagonalScaling_mulVec`: for symmetric `A` and
  `(n+1)u < 1/2`, a completed run puts every scaled Rayleigh quotient above `-nγ/(1-γ)`.
* `Matrix.IsSymm.not_isRoundedCholesky_of_scaling`: under the same symmetry and smallness
  hypotheses, one quotient at or below `-nγ/(1-γ)` rules out completion.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Theorem 10.7, p. 208. Higham assumes positive definiteness and uses `nγ/(1-γ)` for both
  thresholds, with opposite signs. For `0 ≤ γ < 1` this makes the failure condition
  vacuous. Here we assume only symmetry of the input and lower the success threshold
  to `nγ/(1+γ) = n(n+1)u`.
-/

public section

open Matrix Finset

namespace TauCeti

variable {n : ℕ} {rnd : ℝ → ℝ} {u : ℝ} {A R : Matrix (Fin n) (Fin n) ℝ}

private theorem completed_error_le (h : IsRoundedCholesky rnd u A R) (hA : A.IsSymm)
    (hu : 0 ≤ u) (hn' : ((n + 1 : ℕ) : ℝ) * u < 1)
    (hp : 0 < 1 - roundingGamma u (n + 1)) (v : Fin n → ℝ) :
    v ⬝ᵥ ((Rᵀ * R - A) *ᵥ v) ≤ n * roundingGamma u (n + 1) /
      (1 - roundingGamma u (n + 1)) * ∑ i, A i i * v i ^ 2 := by
  have hγ := roundingGamma_nonneg hu hn'
  have herr := h.abs_residual_le hA hn'
  refine (dotProduct_mulVec_le_of_offDiag_gram (R := R) (E := Rᵀ * R - A) hγ v
    (fun i j _ _ _ ↦ herr i j)).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [Matrix.sub_apply, Fintype.card_fin, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  obtain ⟨hT, hrun⟩ := isRoundedCholesky_iff.mp h
  have hi : (1 - roundingGamma u (n + 1)) * (Rᵀ * R) i i ≤ A i i := by
    simpa only [Matrix.mul_apply, transpose_apply, sq] using
      hrun.one_sub_roundingGamma_mul_sum_sq_le hn' (j := i) (fun _ hpi ↦ hT hpi) i.isLt
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hi hp.le,
    mul_le_mul_of_nonneg_left hi (mul_nonneg (Nat.cast_nonneg n) hγ)]

/-- For symmetric `A` with `(n+1)u < 1/2`, a completed factorization implies that the
Rayleigh quotient of the scaled matrix at every nonzero vector is strictly greater
than `-nγ/(1-γ)`, where `γ = γ_(n+1)`. -/
theorem IsRoundedCholesky.lt_dotProduct_unitDiagonalScaling_mulVec (h : IsRoundedCholesky rnd u A R)
    (hA : A.IsSymm)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1 / 2) :
    ∀ v : Fin n → ℝ, v ≠ 0 →
      -(n * roundingGamma u (n + 1) / (1 - roundingGamma u (n + 1))) * (v ⬝ᵥ v) <
        v ⬝ᵥ (A.unitDiagonalScaling *ᵥ v) := by
  obtain ⟨ht, hc⟩ := isRoundedCholesky_iff.mp h
  have hn' : ((n + 1 : ℕ) : ℝ) * u < 1 := by linarith
  have hp : 0 < 1 - roundingGamma u (n + 1) := by
    rw [sub_pos, roundingGamma_def, div_lt_one (by linarith)]
    linarith
  have hu₁ : u < 1 := lt_one_of_natCast_mul_lt_one (k := n + 1) (by omega) hn'
  have hdiag (i : Fin n) : 0 < A i i := by
    have hsum : 0 < ∑ p, R p i ^ 2 :=
      sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, mem_univ _, pow_pos (hc.diag_pos hu₁ i.isLt) 2⟩
    exact (mul_pos hp hsum).trans_le
      (hc.one_sub_roundingGamma_mul_sum_sq_le hn' (j := i) (fun _ hpi ↦ ht hpi) i.isLt)
  rw [lt_dotProduct_unitDiagonalScaling_mulVec_iff hdiag]
  intro v hv
  have hu : 0 ≤ u := by
    obtain ⟨i, _⟩ := Function.ne_iff.mp hv
    obtain ⟨s, -, -, he⟩ := (isRoundedCholeskyUpTo_iff.mp hc).2 i i.isLt
    exact he.nonneg
  have hdet : R.det ≠ 0 :=
    ht.det_ne_zero_iff.mpr fun i ↦ (hc.diag_pos hu₁ i.isLt).ne'
  have hne : R *ᵥ v ≠ 0 := fun hz ↦ hdet (exists_mulVec_eq_zero_iff.mp ⟨v, hv, hz⟩)
  have hb := completed_error_le h hA hu hn' hp v
  rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_transpose_mulVec] at hb
  linarith only [hb, Matrix.dotProduct_self_pos_iff.mpr hne]

/-- **Demmel's failure criterion.** A direction at or below the negative threshold
precludes a completed factorization, including equality at the threshold. -/
theorem _root_.Matrix.IsSymm.not_isRoundedCholesky_of_scaling (hA : A.IsSymm)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1 / 2)
    (hH : ∃ v : Fin n → ℝ, v ≠ 0 ∧ v ⬝ᵥ (A.unitDiagonalScaling *ᵥ v) ≤
      -(n * roundingGamma u (n + 1) / (1 - roundingGamma u (n + 1))) * (v ⬝ᵥ v)) :
    ¬ ∃ R, IsRoundedCholesky rnd u A R := by
  obtain ⟨v, hv, he⟩ := hH
  rintro ⟨R, hR⟩
  exact (hR.lt_dotProduct_unitDiagonalScaling_mulVec hA hn v hv).not_ge he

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
  simp only [id_eq] at h
  simp [truncateFactor, not_le.mpr h, h.ne']

private theorem truncateFactor_run (h : IsRoundedCholeskyUpTo rnd u A R k) :
    IsRoundedCholeskyUpTo rnd u A (truncateFactor R k) k := by
  have hp (i j : Fin n) (hij : i ≤ j) (hi : i ≤ k) :
      (fun p : Fin i ↦ truncateFactor R k (Fin.castLE i.isLt.le p) j) =
        (fun p ↦ R (Fin.castLE i.isLt.le p) j) := by
    funext p
    have hpi : Fin.castLE i.isLt.le p < i := by
      apply Fin.lt_def.mpr
      rw [Fin.val_castLE]
      exact p.isLt
    exact truncateFactor_eq (hpi.trans_le hi) (hpi.le.trans hij)
  obtain ⟨hoff, hd⟩ := isRoundedCholeskyUpTo_iff.mp h
  apply isRoundedCholeskyUpTo_iff.mpr
  constructor
  · intro i j hij hj
    have hi := hij.trans_le (Fin.le_def.mpr hj)
    rw [hp i i le_rfl hi.le, hp i j hij.le hi.le, truncateFactor_eq hi le_rfl,
      truncateFactor_eq hi hij.le]
    exact hoff i j hij hj
  · intro i hi
    have hik : i < k := Fin.lt_def.mpr hi
    rw [hp i i le_rfl hik.le, truncateFactor_eq hik le_rfl]
    exact hd i hi

private theorem truncateFactor_null (R : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ truncateFactor R k *ᵥ v = 0 ∧ ∀ i, v i ≠ 0 → i ≤ k := by
  have hz : (truncateFactor R k).det = 0 :=
    det_eq_zero_of_row_eq_zero k (fun j ↦ by simp [truncateFactor])
  obtain ⟨v, hv, he⟩ := exists_mulVec_eq_zero_iff.mpr hz
  refine ⟨v, hv, he, fun i hi ↦ ?_⟩
  by_contra! hki
  apply hi
  simpa [mulVec, dotProduct, truncateFactor, hki, hki.not_gt, ite_mul] using congrFun he i

private theorem truncateFactor_diag :
    ((truncateFactor R k)ᵀ * truncateFactor R k) k k =
      ∑ p : Fin k, R (Fin.castLE k.isLt.le p) k ^ 2 := by
  have htail (p : Fin n) (hp : k < p) :
      truncateFactor R k p k * truncateFactor R k p k = 0 := by
    have hz : truncateFactor R k p k = 0 := truncateFactor_triangular hp
    rw [hz, zero_mul]
  have hkk : truncateFactor R k k k = 0 := by simp [truncateFactor]
  simp only [Matrix.mul_apply, transpose_apply]
  rw [Fin.sum_univ_eq_sum_castLE_add k _ htail, hkk, zero_mul, add_zero]
  refine sum_congr rfl fun p _ ↦ ?_
  have hp : Fin.castLE k.isLt.le p < k := by
    apply Fin.lt_def.mpr
    rw [Fin.val_castLE]
    exact p.isLt
  rw [truncateFactor_eq hp hp.le, sq]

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
    (roundingGamma_nonneg hu hn) v (fun i j hi hj hij ↦ by
      have hi' := hv i hi
      have hj' := hv j hj
      rw [Matrix.sub_apply, abs_sub_comm]
      exact hR.abs_residual_le hA (fun _ _ _ hp ↦ hT hp) hn i j
        (by omega) (by omega))).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hi : v i = 0
  · simp [hi]
  have hd := partial_diag_le hT hR hn hlast i (hv i hi)
  rw [Matrix.sub_apply, Fintype.card_fin, ← mul_assoc]
  rw [roundingGamma_def] at hd ⊢
  exact mul_le_mul_of_nonneg_right (diag_error_le hn ht hd) (sq_nonneg _)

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
Rayleigh quotient ensures positive definiteness and a positive computed square-root
argument in column `k`. The bound implies the needed smallness of the rounding unit. -/
theorem IsRoundedCholeskyUpTo.pos_of_scaling (hR : IsRoundedCholeskyUpTo rnd u A R k)
    (hA : A.IsSymm) (hu : 0 ≤ u)
    (hH : ∀ v : Fin n → ℝ, v ≠ 0 →
      n * (((n + 1 : ℕ) : ℝ) * u) * (v ⬝ᵥ v) < v ⬝ᵥ (A.unitDiagonalScaling *ᵥ v))
    {s : ℝ} (hs : IsComputedResidual rnd u (A k k)
      (fun p : Fin k ↦ R (Fin.castLE k.isLt.le p) k)
      (fun p ↦ R (Fin.castLE k.isLt.le p) k) s) :
    A.PosDef ∧ 0 < s := by
  let : Nonempty (Fin n) := ⟨k⟩
  have ht := lt_one_of_lt_dotProduct_unitDiagonalScaling_mulVec hH
  have hdiag := diag_pos_of_lt_dotProduct_unitDiagonalScaling_mulVec (by positivity) hH
  obtain ⟨hn, hk⟩ := partial_budget k hu ht
  constructor
  · exact hA.posDef_of_lt_dotProduct_unitDiagonalScaling_mulVec (by positivity) hH
  · rw [lt_dotProduct_unitDiagonalScaling_mulVec_iff hdiag] at hH
    by_contra! hs₀
    obtain ⟨v, hv, hz, hsup⟩ := truncateFactor_null R k
    have he := partial_error_le hA hu hn ht.le truncateFactor_triangular
      (truncateFactor_run hR) (last_diag_le hu hn hk hs hs₀) hsup
    rw [sub_mulVec, ← mulVec_mulVec, hz, mulVec_zero, sub_zero] at he
    exact (hH v hv).not_ge he

end Partial

end TauCeti
