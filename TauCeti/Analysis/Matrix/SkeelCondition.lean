/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Order.Lattice
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Ring.StableSequence
public import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Skeel's condition numbers

For a real square matrix `A` and a vector `x`, Skeel's condition numbers are
`cond(A, x) = ‖ |A⁻¹| |A| |x| ‖∞ / ‖x‖∞` (`Matrix.skeelCond`) and `cond(A) = ‖ |A⁻¹| |A| ‖∞`
(`Matrix.skeelCondMat`), where `|·|` is taken entrywise and `‖·‖∞` is the maximum norm of a
vector, respectively the induced operator norm of a matrix (the largest absolute row sum, Mathlib's
scoped `Matrix.Norms.Operator`). They measure the sensitivity of the solution of `A x = b` to
perturbations that are small relative to each entry of `A` and `b`, as rounding errors are, and
they are the natural condition numbers for componentwise backward errors.

This file proves the componentwise forward error bound for a linear system
(`Matrix.norm_sub_le_of_componentwise`): if `A x = b`, `(A + ΔA) y = b + Δb` with
`|ΔA| ≤ ε E` and `|Δb| ≤ ε f` entrywise and `ε ‖ |A⁻¹| E ‖∞ < 1`, then
`‖x - y‖∞ ≤ ε / (1 - ε ‖ |A⁻¹| E ‖∞) · ‖ |A⁻¹| E |x| + |A⁻¹| f ‖∞`. For `E = |A|` and `f = 0`, as
for the backward errors of substitution and of the factorizations, the factor is `cond(A, x)`.

Skeel's numbers are bounded by the normwise condition number (`Matrix.skeelCond_le_skeelCondMat`
and `Matrix.skeelCondMat_le_conditionNumber`, with `TauCeti.conditionNumber` taken for the
`∞`-operator norm), they are invariant under scaling of the rows of `A`
(`Matrix.skeelCond_diagonal_mul`, `Matrix.skeelCondMat_diagonal_mul`), and `cond(A)` is the least
value of `κ∞(D A)` over the nonsingular diagonal `D`, attained when the rows of `D A` have unit
`1`-norm (`Matrix.isLeast_conditionNumber_diagonal_mul`).

Matrix inverses are Mathlib's `Matrix.inv`, with the junk value `0` at a singular matrix. The
statements that do not need invertibility hold for every `A`, with both sides `0` at a singular
`A` where that applies.

## Main declarations

* `Matrix.skeelCond`, `Matrix.skeelCondMat`: Skeel's condition numbers.
* `Matrix.norm_sub_le_of_componentwise`: the componentwise forward error bound.
* `Matrix.norm_sub_le_skeelCond`: its case `E = |A|`, `f = 0`, through `cond(A, x)` and `cond(A)`.
* `Matrix.skeelCond_le_skeelCondMat`, `Matrix.skeelCondMat_le_conditionNumber`:
  `cond(A, x) ≤ cond(A) ≤ κ∞(A)`.
* `Matrix.skeelCond_diagonal_mul`, `Matrix.skeelCondMat_diagonal_mul`: invariance under row
  scaling.
* `Matrix.isLeast_conditionNumber_diagonal_mul`: optimal row scaling.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, Theorem 7.4 and
  (7.9)–(7.13), pp. 135–136.
* R. D. Skeel, Scaling for numerical stability in Gaussian elimination, *J. ACM* 26 (1979),
  494–526.
-/

public section

noncomputable section

open scoped Matrix.Norms.Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Skeel's condition number** of `A` at `x`, `cond(A, x) = ‖ |A⁻¹| |A| |x| ‖∞ / ‖x‖∞`, with
entrywise absolute values and the maximum norm (`0` at `x = 0`). -/
def skeelCond (A : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  ‖(A⁻¹.map abs * A.map abs) *ᵥ |x|‖ / ‖x‖

/-- **Skeel's condition number** of `A`, `cond(A) = ‖ |A⁻¹| |A| ‖∞`, with entrywise absolute
values and the `∞`-operator norm (the largest absolute row sum). -/
def skeelCondMat (A : Matrix n n ℝ) : ℝ :=
  ‖A⁻¹.map abs * A.map abs‖

theorem skeelCond_def (A : Matrix n n ℝ) (x : n → ℝ) :
    skeelCond A x = ‖(A⁻¹.map abs * A.map abs) *ᵥ |x|‖ / ‖x‖ := (rfl)

theorem skeelCondMat_def (A : Matrix n n ℝ) :
    skeelCondMat A = ‖A⁻¹.map abs * A.map abs‖ := (rfl)

theorem skeelCond_nonneg (A : Matrix n n ℝ) (x : n → ℝ) : 0 ≤ skeelCond A x :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem skeelCondMat_nonneg (A : Matrix n n ℝ) : 0 ≤ skeelCondMat A :=
  norm_nonneg _

@[simp]
theorem skeelCond_of_not_isUnit {A : Matrix n n ℝ} (hA : ¬IsUnit A) (x : n → ℝ) :
    skeelCond A x = 0 := by
  simp [skeelCond, nonsing_inv_apply_not_isUnit A ((isUnit_iff_isUnit_det A).not.mp hA)]

@[simp]
theorem skeelCondMat_of_not_isUnit {A : Matrix n n ℝ} (hA : ¬IsUnit A) : skeelCondMat A = 0 := by
  simp [skeelCondMat, nonsing_inv_apply_not_isUnit A ((isUnit_iff_isUnit_det A).not.mp hA)]

/-- **Componentwise forward error bound** (Higham, Theorem 7.4). Let `A` be invertible,
`A x = b` and `(A + ΔA) y = b + Δb`, where `|ΔA| ≤ ε E` and `|Δb| ≤ ε f` entrywise for some
`ε ≥ 0` and `ε ‖ |A⁻¹| E ‖∞ < 1`. Then
`‖x - y‖∞ ≤ ε / (1 - ε ‖ |A⁻¹| E ‖∞) · ‖ |A⁻¹| E |x| + |A⁻¹| f ‖∞`.

For `ε > 0` the hypotheses force the tolerances `E` and `f` to be entrywise nonnegative. -/
theorem norm_sub_le_of_componentwise {A ΔA E : Matrix n n ℝ} {x y b Δb f : n → ℝ} {ε : ℝ}
    (hA : IsUnit A) (hε₀ : 0 ≤ ε) (hx : A *ᵥ x = b) (hy : (A + ΔA) *ᵥ y = b + Δb)
    (hΔA : ∀ i j, |ΔA i j| ≤ ε * E i j) (hΔb : ∀ i, |Δb i| ≤ ε * f i)
    (hε : ε * ‖A⁻¹.map abs * E‖ < 1) :
    ‖x - y‖ ≤ ε / (1 - ε * ‖A⁻¹.map abs * E‖) *
      ‖(A⁻¹.map abs * E) *ᵥ |x| + A⁻¹.map abs *ᵥ f‖ := by
  set M := A⁻¹.map abs * E
  set v := M *ᵥ |x| + A⁻¹.map abs *ᵥ f
  have hinv : ∀ i j, 0 ≤ A⁻¹.map abs i j := fun i j ↦ abs_nonneg _
  -- The error `x - y` solves `A (x - y) = ΔA y - Δb`.
  have he : x - y = A⁻¹ *ᵥ (ΔA *ᵥ y - Δb) := by
    rw [add_mulVec] at hy
    have : A *ᵥ (x - y) = ΔA *ᵥ y - Δb := by
      rw [mulVec_sub, hx]
      linear_combination -hy
    rw [← this, mulVec_mulVec,
      nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hA), one_mulVec]
  -- Entrywise, `|x - y| ≤ ε v + ε M |x - y|`.
  have hentry : |x - y| ≤ ε • v + ε • (M *ᵥ |x - y|) := by
    have hy' : |y| ≤ |x| + |x - y| := fun i ↦ by
      simpa using abs_sub (x i) (x i - y i)
    have h1 : |ΔA *ᵥ y - Δb| ≤ (ε • E) *ᵥ (|x| + |x - y|) + ε • f := fun i ↦ by
      calc |(ΔA *ᵥ y - Δb) i| ≤ |(ΔA *ᵥ y) i| + |Δb i| := abs_sub _ _
        _ ≤ (ΔA.map abs *ᵥ |y|) i + |Δb i| := by gcongr; exact abs_mulVec_le ΔA y i
        _ ≤ ((ε • E) *ᵥ (|x| + |x - y|)) i + ε * f i := by
          gcongr ?_ + ?_
          · exact (dotProduct_le_dotProduct_of_nonneg_right (fun j ↦ by simpa using hΔA i j)
              (abs_nonneg y)).trans
              (dotProduct_le_dotProduct_of_nonneg_left hy'
                fun j ↦ (abs_nonneg _).trans (by simpa using hΔA i j))
          · exact hΔb i
    calc |x - y| = |A⁻¹ *ᵥ (ΔA *ᵥ y - Δb)| := by rw [he]
      _ ≤ A⁻¹.map abs *ᵥ |ΔA *ᵥ y - Δb| := abs_mulVec_le _ _
      _ ≤ A⁻¹.map abs *ᵥ ((ε • E) *ᵥ (|x| + |x - y|) + ε • f) := fun i ↦
          dotProduct_le_dotProduct_of_nonneg_left h1 (hinv i)
      _ = ε • v + ε • (M *ᵥ |x - y|) := by
          simp only [v, M, mulVec_add, mulVec_smul, mulVec_mulVec, smul_mulVec, smul_add]
          abel
  -- Take norms: `‖x - y‖ ≤ ε ‖v‖ + ε ‖M‖ ‖x - y‖`.
  have hnorm : ‖x - y‖ ≤ ε * ‖v‖ + ε * ‖M‖ * ‖x - y‖ := by
    calc ‖x - y‖ ≤ ‖ε • v + ε • (M *ᵥ |x - y|)‖ :=
          norm_le_norm_of_abs_le_abs ((abs_abs (x - y)).symm ▸ hentry.trans (le_abs_self _))
      _ ≤ ε * ‖v‖ + ε * (‖M‖ * ‖|x - y|‖) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hε₀]
          gcongr
          exact linfty_opNorm_mulVec _ _
      _ = ε * ‖v‖ + ε * ‖M‖ * ‖x - y‖ := by rw [norm_abs_eq_norm, mul_assoc]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith [norm_nonneg (x - y)]

/-- **Forward error in terms of Skeel's condition numbers.** Let `A` be invertible, `A x = b` and
`(A + ΔA) y = b` with `|ΔA| ≤ ε |A|` entrywise and `ε cond(A) < 1`. Then
`‖x - y‖∞ ≤ ε cond(A, x) / (1 - ε cond(A)) · ‖x‖∞`. This is the case `E = |A|`, `f = 0` of
`Matrix.norm_sub_le_of_componentwise`, the form taken by the backward errors of triangular
substitution. -/
theorem norm_sub_le_skeelCond {A ΔA : Matrix n n ℝ} {x y b : n → ℝ} {ε : ℝ} (hA : IsUnit A)
    (hx : A *ᵥ x = b) (hy : (A + ΔA) *ᵥ y = b) (hΔA : ∀ i j, |ΔA i j| ≤ ε * |A i j|)
    (hε : ε * skeelCondMat A < 1) :
    ‖x - y‖ ≤ ε * skeelCond A x / (1 - ε * skeelCondMat A) * ‖x‖ := by
  -- Over an empty index type both sides vanish. Otherwise a row of the invertible `A` has a
  -- nonzero entry, and `|ΔA| ≤ ε |A|` there forces `ε ≥ 0`.
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i⟩⟩
  · simp [Subsingleton.elim x 0, Subsingleton.elim y 0]
  have hε₀ : 0 ≤ ε := by
    obtain ⟨j, hj⟩ : ∃ j, A i j ≠ 0 := by
      by_contra! h
      exact ((isUnit_iff_isUnit_det A).mp hA).ne_zero (det_eq_zero_of_row_eq_zero i h)
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hΔA i j)) (abs_pos.mpr hj)
  have h := norm_sub_le_of_componentwise (E := A.map abs) (f := 0) (Δb := 0) hA hε₀ hx
    (by rwa [add_zero]) hΔA (by simp) hε
  rw [mulVec_zero, add_zero] at h
  refine h.trans_eq ?_
  have hcancel : skeelCond A x * ‖x‖ = ‖(A⁻¹.map abs * A.map abs) *ᵥ |x|‖ :=
    div_mul_cancel_of_imp fun hx₀ ↦ by simp [norm_eq_zero.mp hx₀]
  rw [mul_div_right_comm, mul_assoc, hcancel, skeelCondMat]

/-- Skeel's condition number at a vector is at most Skeel's condition number of the matrix:
`cond(A, x) ≤ cond(A)`. -/
theorem skeelCond_le_skeelCondMat (A : Matrix n n ℝ) (x : n → ℝ) :
    skeelCond A x ≤ skeelCondMat A := by
  refine div_le_of_le_mul₀ (norm_nonneg _) (skeelCondMat_nonneg A) ?_
  simpa [skeelCondMat, norm_abs_eq_norm] using linfty_opNorm_mulVec (A⁻¹.map abs * A.map abs) |x|

/-- Skeel's condition number of a matrix is at most its normwise condition number in the
`∞`-operator norm: `cond(A) ≤ κ∞(A) = ‖A‖∞ ‖A⁻¹‖∞`. -/
theorem skeelCondMat_le_conditionNumber (A : Matrix n n ℝ) :
    skeelCondMat A ≤ TauCeti.conditionNumber A := by
  rw [skeelCondMat, TauCeti.conditionNumber_def, ← nonsing_inv_eq_ringInverse, mul_comm ‖A‖]
  refine (linfty_opNorm_mul _ _).trans_eq ?_
  rw [linfty_opNorm_map_eq _ _ norm_abs_eq_norm, linfty_opNorm_map_eq _ _ norm_abs_eq_norm]

/-- The matrix `|A⁻¹| |A|` is unchanged when the rows of `A` are scaled by nonzero factors. -/
private theorem map_abs_inv_mul_map_abs_diagonal_mul {A : Matrix n n ℝ} {d : n → ℝ}
    (hd : ∀ i, d i ≠ 0) :
    (diagonal d * A)⁻¹.map abs * (diagonal d * A).map abs = A⁻¹.map abs * A.map abs := by
  rw [mul_inv_rev, inv_diagonal_of_ne_zero hd]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [map_apply, mul_diagonal, diagonal_mul, Pi.inv_apply, abs_mul, abs_inv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  field_simp [abs_ne_zero.mpr (hd k)]

/-- **Invariance of Skeel's condition number under row scaling**: `cond(D A, x) = cond(A, x)` for
a nonsingular diagonal matrix `D`. -/
theorem skeelCond_diagonal_mul (A : Matrix n n ℝ) (x : n → ℝ) {d : n → ℝ} (hd : ∀ i, d i ≠ 0) :
    skeelCond (diagonal d * A) x = skeelCond A x := by
  rw [skeelCond, map_abs_inv_mul_map_abs_diagonal_mul hd, skeelCond]

/-- **Invariance of Skeel's condition number under row scaling**: `cond(D A) = cond(A)` for a
nonsingular diagonal matrix `D`. -/
theorem skeelCondMat_diagonal_mul (A : Matrix n n ℝ) {d : n → ℝ} (hd : ∀ i, d i ≠ 0) :
    skeelCondMat (diagonal d * A) = skeelCondMat A := by
  rw [skeelCondMat, map_abs_inv_mul_map_abs_diagonal_mul hd, skeelCondMat]

/-- If no row of `A` vanishes, scaling the rows of `A` to unit `1`-norm gives
`κ∞(D A) ≤ cond(A)`. -/
private theorem conditionNumber_diagonal_inv_sum_abs_mul_le {A : Matrix n n ℝ}
    (hr : ∀ i, ∑ j, |A i j| ≠ 0) :
    TauCeti.conditionNumber (diagonal (fun i ↦ (∑ j, |A i j|)⁻¹) * A) ≤ skeelCondMat A := by
  set r : n → ℝ := fun i ↦ ∑ j, |A i j|
  -- The rows of `D A` have unit `1`-norm, so `‖D A‖∞ ≤ 1`.
  have h₁ : ‖diagonal (fun i ↦ (r i)⁻¹) * A‖ ≤ 1 := by
    rw [linfty_opNorm_eq_norm_map_abs_mulVec_one]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ le_of_eq ?_
    have hri : 0 < r i := lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (hr i).symm
    simp only [mulVec, dotProduct, map_apply, diagonal_mul, abs_mul, abs_inv, Pi.one_apply,
      mul_one, ← Finset.mul_sum]
    rw [abs_of_pos hri, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (hr i)
  -- The inverse `A⁻¹ diag(r)` has `∞`-norm `‖ |A⁻¹| |A| ‖∞ = cond(A)`.
  have h₂ : ‖Ring.inverse (diagonal (fun i ↦ (r i)⁻¹) * A)‖ = skeelCondMat A := by
    rw [← nonsing_inv_eq_ringInverse, mul_inv_rev,
      inv_diagonal_of_ne_zero fun i ↦ inv_ne_zero (hr i), Pi.inv_def,
      linfty_opNorm_eq_norm_map_abs_mulVec_one, skeelCondMat,
      linfty_opNorm_eq_norm_map_abs_mulVec_one]
    congr 1
    have hnn : (A⁻¹.map abs * A.map abs).map abs = A⁻¹.map abs * A.map abs := by
      ext i j
      exact abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [hnn, ← mulVec_mulVec]
    funext i
    simp only [mulVec, dotProduct, map_apply, mul_diagonal, abs_mul, inv_inv, Pi.one_apply, mul_one]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg (A k j))]
  rw [TauCeti.conditionNumber_def, h₂]
  exact mul_le_of_le_one_left (skeelCondMat_nonneg A) h₁

/-- **Optimal row scaling** (Higham, (7.12)). Skeel's condition number `cond(A)` is the least
value of the normwise condition number `κ∞(D A)` over the nonsingular diagonal matrices `D`. For
invertible `A` it is attained when the rows of `D A` have unit `1`-norm. -/
theorem isLeast_conditionNumber_diagonal_mul (A : Matrix n n ℝ) :
    IsLeast {c | ∃ d : n → ℝ, (∀ i, d i ≠ 0) ∧ c = TauCeti.conditionNumber (diagonal d * A)}
      (skeelCondMat A) := by
  have hlow (d : n → ℝ) (hd : ∀ i, d i ≠ 0) :
      skeelCondMat A ≤ TauCeti.conditionNumber (diagonal d * A) :=
    skeelCondMat_diagonal_mul A hd ▸ skeelCondMat_le_conditionNumber _
  refine ⟨?_, fun c ⟨d, hd, hc⟩ ↦ hc ▸ hlow d hd⟩
  by_cases hA : IsUnit A
  · -- No row of the invertible `A` vanishes, so its rows can be scaled to unit `1`-norm.
    have hr : ∀ i, ∑ j, |A i j| ≠ 0 := fun i hi ↦
      ((isUnit_iff_isUnit_det A).mp hA).ne_zero <| det_eq_zero_of_row_eq_zero i fun j ↦
        abs_eq_zero.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg _).mp hi j
          (Finset.mem_univ j)
    have hd : ∀ i, (∑ j, |A i j|)⁻¹ ≠ 0 := fun i ↦ inv_ne_zero (hr i)
    exact ⟨_, hd, le_antisymm (hlow _ hd) (conditionNumber_diagonal_inv_sum_abs_mul_le hr)⟩
  · refine ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, ?_⟩
    rw [diagonal_one, one_mul, skeelCondMat_of_not_isUnit hA,
      TauCeti.conditionNumber_of_not_isUnit hA]

end Matrix
