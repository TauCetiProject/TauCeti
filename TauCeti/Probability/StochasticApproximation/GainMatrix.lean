/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.SchurStable
import TauCeti.Analysis.Normed.Algebra.GelfandRadius

/-!
# Step products and gain matrices of averaged stochastic approximation

Linearised at a zero `x⋆` of the vector field `R`, with Jacobian `A`, the stochastic approximation
recursion `x (t + 1) = x t - γ t • (R (x t) + ξ t)` moves the error `x t - x⋆` by the step matrices
`1 - γ t • A`. This file defines the matrices through which the start and the noise enter the
averaged iterate, and proves the gain lemma of Polyak and Juditsky for a constant step.

* `Matrix.stepProduct A γ i m = (1 - γ (i + m - 1) • A) * ⋯ * (1 - γ i • A)` is the product of the
  `m` step matrices from index `i` on, later factors on the left.
* `Matrix.gainMatrix A γ t i = γ i • ∑_{m < t - i} stepProduct A γ (i + 1) m`, written `B^t_i`, is
  the matrix through which the noise `ξ i` enters `t` times the averaged error; it is `0` for
  `t ≤ i`.
* `Matrix.initialGain A γ t = ∑_{m < t} stepProduct A γ 0 (m + 1)`, written `B_t`, is the matrix
  through which the initial error enters.

Unrolling the recursion gives, for every `t`,
`∑_{s < t} (x (s + 1) - x⋆) = B_t (x 0 - x⋆) - ∑_{i < t} B^t_i (ξ i + R (x i) - A (x i - x⋆))`
(`Matrix.sum_range_sub_eq_initialGain_sub_sum_gainMatrix`); the left side is `t` times the
averaged error when the start `x 0` is not averaged. Summing the increments of the step products
gives, for invertible `A`, the identity
`B^t_i - A⁻¹ = -A⁻¹ Φ(t + 1, i) + ∑_{i < j ≤ t} (γ i - γ j) Φ(j, i)` with
`Φ(j, i) = stepProduct A γ (i + 1) (j - i - 1)` (`Matrix.gainMatrix_sub_inv`).

For a constant step `η` the sum vanishes, `Φ(j, i) = (1 - η • A) ^ (j - i - 1)`, and
`B^t_i - A⁻¹ = -A⁻¹ (1 - η • A) ^ (t - i)`. When `1 - η • A` is Schur stable, the norms of its
powers are summable by Gelfand's formula, so in the `L²` operator norm the gains `B^t_i` and the
initial gains `B_t` are uniformly bounded and `∑_{i < t} ‖B^t_i - A⁻¹‖` is bounded in `t`; the
Cesàro means `t⁻¹ ∑_{i < t} ‖B^t_i - A⁻¹‖` therefore tend to `0`. By
`Matrix.isAdmissibleStepSize_const_iff_isSchurStable`, this covers every admissible constant step.

## Main results

* `Matrix.sum_range_sub_eq_initialGain_sub_sum_gainMatrix`: the unrolled recursion.
* `Matrix.gainMatrix_sub_inv`: the gains minus `A⁻¹`, for any step schedule.
* `Matrix.IsSchurStable.exists_norm_gainMatrix_const_le`,
  `Matrix.IsSchurStable.exists_norm_initialGain_const_le`: uniform bounds for a constant step.
* `Matrix.IsSchurStable.exists_sum_norm_gainMatrix_const_sub_inv_le`,
  `Matrix.IsSchurStable.tendsto_inv_mul_sum_norm_gainMatrix_const_sub_inv`: the gains tend to
  `A⁻¹` in Cesàro mean, at rate `1 / t`, for a constant step.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*,
  SIAM J. Control Optim. **30** (1992), 838–855, Lemma 1.
* J. Cutler, M. Díaz and D. Drusvyatskiy, *Stochastic approximation with decision-dependent
  distributions: asymptotic normality and optimality*, arXiv:2207.04173, Appendix B, proof of
  Theorem B.1, display (47).
-/

public section

open Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `stepProduct A γ i m = (1 - γ (i + m - 1) • A) * ⋯ * (1 - γ i • A)` is the product of the `m`
step matrices of the schedule `γ` from index `i` on, later factors on the left;
`stepProduct A γ i 0 = 1`. -/
noncomputable def stepProduct (A : Matrix n n ℝ) (γ : ℕ → ℝ) (i : ℕ) : ℕ → Matrix n n ℝ
  | 0 => 1
  | m + 1 => (1 - γ (i + m) • A) * stepProduct A γ i m

/-- The gain matrix `B^t_i = γ i • ∑_{m < t - i} stepProduct A γ (i + 1) m`, through which the
noise at step `i` enters `t` times the averaged error of stochastic approximation; it is `0` when
`t ≤ i`. -/
noncomputable def gainMatrix (A : Matrix n n ℝ) (γ : ℕ → ℝ) (t i : ℕ) : Matrix n n ℝ :=
  γ i • ∑ m ∈ range (t - i), stepProduct A γ (i + 1) m

/-- The initial gain `B_t = ∑_{m < t} stepProduct A γ 0 (m + 1)`, through which the initial error
enters `t` times the averaged error of stochastic approximation. -/
noncomputable def initialGain (A : Matrix n n ℝ) (γ : ℕ → ℝ) (t : ℕ) : Matrix n n ℝ :=
  ∑ m ∈ range t, stepProduct A γ 0 (m + 1)

variable {A : Matrix n n ℝ} {γ : ℕ → ℝ}

/-! ### Step products -/

@[simp]
theorem stepProduct_zero (i : ℕ) : stepProduct A γ i 0 = 1 := (rfl)

theorem stepProduct_succ (i m : ℕ) :
    stepProduct A γ i (m + 1) = (1 - γ (i + m) • A) * stepProduct A γ i m := (rfl)

@[simp]
theorem stepProduct_one (i : ℕ) : stepProduct A γ i 1 = 1 - γ i • A := by
  simp [stepProduct_succ]

/-- The step products compose: the first `m` steps from `i` followed by the next `k`. -/
theorem stepProduct_add (i m k : ℕ) :
    stepProduct A γ i (m + k) = stepProduct A γ (i + m) k * stepProduct A γ i m := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, stepProduct_succ, ih, stepProduct_succ, mul_assoc, add_assoc]

/-- A step product with its first factor split off on the right. -/
theorem stepProduct_succ' (i m : ℕ) :
    stepProduct A γ i (m + 1) = stepProduct A γ (i + 1) m * (1 - γ i • A) := by
  rw [add_comm, stepProduct_add, stepProduct_one]

/-- For a constant schedule the step products are powers of the step matrix. -/
@[simp]
theorem stepProduct_const (η : ℝ) (i m : ℕ) :
    stepProduct A (fun _ ↦ η) i m = (1 - η • A) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [stepProduct_succ, ih, pow_succ']

/-- The decrements of the step products telescope: `γ j • A * Φ = Φ - (1 - γ j • A) * Φ`. -/
theorem sum_range_smul_mul_stepProduct (i k : ℕ) :
    ∑ m ∈ range k, γ (i + m) • (A * stepProduct A γ i m) = 1 - stepProduct A γ i k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, stepProduct_succ, sub_mul, one_mul, smul_mul_assoc]
    abel

/-! ### Gain matrices -/

theorem gainMatrix_def (t i : ℕ) :
    gainMatrix A γ t i = γ i • ∑ m ∈ range (t - i), stepProduct A γ (i + 1) m := (rfl)

theorem gainMatrix_of_le {t i : ℕ} (h : t ≤ i) : gainMatrix A γ t i = 0 := by
  simp [gainMatrix_def, Nat.sub_eq_zero_of_le h]

@[simp]
theorem gainMatrix_self (t : ℕ) : gainMatrix A γ t t = 0 :=
  gainMatrix_of_le le_rfl

/-- One more step adds the noise's contribution through `t - i` further step matrices. -/
theorem gainMatrix_succ {t i : ℕ} (h : i ≤ t) :
    gainMatrix A γ (t + 1) i = gainMatrix A γ t i + γ i • stepProduct A γ (i + 1) (t - i) := by
  rw [gainMatrix_def, gainMatrix_def, Nat.sub_add_comm h, sum_range_succ, smul_add]

/-- **The gain identity.** For invertible `A`, the gains differ from `A⁻¹` by the decayed term
`-A⁻¹ Φ(t + 1, i)` and the sum of `(γ i - γ j) Φ(j, i)` over `i < j ≤ t`, where
`Φ(j, i) = stepProduct A γ (i + 1) (j - i - 1)`. -/
theorem gainMatrix_sub_inv (hA : IsUnit A) (t i : ℕ) :
    gainMatrix A γ t i - A⁻¹ = -(A⁻¹ * stepProduct A γ (i + 1) (t - i)) +
      ∑ m ∈ range (t - i), (γ i - γ (i + 1 + m)) • stepProduct A γ (i + 1) m := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  have h : ∑ m ∈ range (t - i), γ (i + 1 + m) • stepProduct A γ (i + 1) m =
      A⁻¹ - A⁻¹ * stepProduct A γ (i + 1) (t - i) := by
    rw [← mul_one_sub, ← sum_range_smul_mul_stepProduct, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_smul_comm, ← mul_assoc, nonsing_inv_mul A hdet, one_mul]
  simp only [sub_smul, sum_sub_distrib, h, gainMatrix_def, smul_sum]
  abel

/-! ### Initial gains -/

theorem initialGain_def (t : ℕ) :
    initialGain A γ t = ∑ m ∈ range t, stepProduct A γ 0 (m + 1) := (rfl)

@[simp]
theorem initialGain_zero : initialGain A γ 0 = 0 := by
  simp [initialGain_def]

theorem initialGain_succ (t : ℕ) :
    initialGain A γ (t + 1) = initialGain A γ t + stepProduct A γ 0 (t + 1) := by
  simp [initialGain_def, sum_range_succ]

/-! ### Unrolling the recursion -/

/-- The error of the recursion after `m` steps: the initial error carried by the step matrices,
minus the perturbations `w i` carried from step `i + 1` on. -/
private theorem error_eq_stepProduct_sub_sum (A : Matrix n n ℝ) (γ : ℕ → ℝ)
    {e w : ℕ → EuclideanSpace ℝ n}
    (he : ∀ s, e (s + 1) = e s - γ s • (toEuclideanLin A (e s) + w s)) (m : ℕ) :
    e m = toEuclideanLin (stepProduct A γ 0 m) (e 0) -
      ∑ i ∈ range m, γ i • toEuclideanLin (stepProduct A γ (i + 1) (m - (i + 1))) (w i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    -- One more step multiplies each carried perturbation by the step matrix `1 - γ m • A`.
    have hsum : ∑ i ∈ range m,
        γ i • toEuclideanLin (stepProduct A γ (i + 1) (m + 1 - (i + 1))) (w i) =
        ∑ i ∈ range m,
          γ i • toEuclideanLin ((1 - γ m • A) * stepProduct A γ (i + 1) (m - (i + 1))) (w i) := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hi := mem_range.mp hi
      rw [show m + 1 - (i + 1) = m - (i + 1) + 1 by omega, stepProduct_succ,
        show i + 1 + (m - (i + 1)) = m by omega]
    rw [he, ih, sum_range_succ, hsum, stepProduct_succ]
    simp only [zero_add, Nat.sub_self, stepProduct_zero, map_sub, map_smul, map_sum,
      toLpLin_mul_same, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, smul_sub, smul_add, smul_sum, smul_smul, sum_sub_distrib]
    simp only [mul_comm (γ m)]
    abel

/-- The sum of the errors after `1, …, t` steps: the initial error carried by the initial gain,
minus each perturbation `w i` carried by its gain. -/
private theorem sum_range_error_eq (A : Matrix n n ℝ) (γ : ℕ → ℝ) {e w : ℕ → EuclideanSpace ℝ n}
    (he : ∀ s, e (s + 1) = e s - γ s • (toEuclideanLin A (e s) + w s)) (t : ℕ) :
    ∑ s ∈ range t, e (s + 1) =
      toEuclideanLin (initialGain A γ t) (e 0) -
        ∑ i ∈ range t, toEuclideanLin (gainMatrix A γ t i) (w i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hgain : ∑ i ∈ range (t + 1), toEuclideanLin (gainMatrix A γ (t + 1) i) (w i) =
        ∑ i ∈ range t, toEuclideanLin (gainMatrix A γ t i) (w i) +
          ∑ i ∈ range (t + 1), γ i • toEuclideanLin (stepProduct A γ (i + 1) (t - i)) (w i) := by
      rw [sum_congr rfl fun i hi ↦ by
        rw [gainMatrix_succ (Nat.lt_succ_iff.mp (mem_range.mp hi))], sum_range_succ (n := t),
        gainMatrix_self]
      simp [sum_add_distrib, sum_range_succ (n := t), add_assoc]
    rw [sum_range_succ, ih, error_eq_stepProduct_sub_sum A γ he (t + 1), hgain, initialGain_succ]
    simp only [map_add, LinearMap.add_apply, Nat.add_sub_add_right]
    abel

/-- **The unrolled recursion.** If `x (s + 1) = x s - γ s • (R (x s) + ξ s)` for every `s`, then
`∑_{s < t} (x (s + 1) - x⋆) = B_t (x 0 - x⋆) - ∑_{i < t} B^t_i (ξ i + R (x i) - A (x i - x⋆))`.
The left side is `t` times the error of the average of `x 1, …, x t`. -/
theorem sum_range_sub_eq_initialGain_sub_sum_gainMatrix (A : Matrix n n ℝ) (γ : ℕ → ℝ)
    {R : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {xstar : EuclideanSpace ℝ n}
    {x ξ : ℕ → EuclideanSpace ℝ n} (hrec : ∀ s, x (s + 1) = x s - γ s • (R (x s) + ξ s))
    (t : ℕ) :
    ∑ s ∈ range t, (x (s + 1) - xstar) =
      toEuclideanLin (initialGain A γ t) (x 0 - xstar) -
        ∑ i ∈ range t, toEuclideanLin (gainMatrix A γ t i)
          (ξ i + R (x i) - toEuclideanLin A (x i - xstar)) :=
  sum_range_error_eq A γ (e := fun s ↦ x s - xstar)
    (w := fun i ↦ ξ i + R (x i) - toEuclideanLin A (x i - xstar))
    (fun s ↦ by beta_reduce; rw [hrec, add_sub_cancel, add_comm (ξ s)]; abel) t

/-! ### The gain lemma for a constant step -/

/-- For a constant step the gains differ from `A⁻¹` by `-A⁻¹ (1 - η • A) ^ (t - i)`. -/
theorem gainMatrix_const_sub_inv (hA : IsUnit A) (η : ℝ) (t i : ℕ) :
    gainMatrix A (fun _ ↦ η) t i - A⁻¹ = -(A⁻¹ * (1 - η • A) ^ (t - i)) := by
  simp [gainMatrix_sub_inv hA]

/-- The norms of the powers of a Schur stable matrix are summable, and the sums over the positive
powers below any bound are at most the full sum. -/
private theorem IsSchurStable.sum_range_norm_pow_succ_le {M : Matrix n n ℝ}
    (hM : M.IsSchurStable) (t : ℕ) :
    ∑ m ∈ range t, ‖M ^ (m + 1)‖ ≤ ∑' k, ‖M ^ k‖ := by
  have hs : Summable fun k : ℕ ↦ ‖M ^ k‖ := hM.isTopologicallyNilpotent.summable_norm_pow
  calc ∑ m ∈ range t, ‖M ^ (m + 1)‖ ≤ ∑ k ∈ range (t + 1), ‖M ^ k‖ := by
        rw [sum_range_succ' (fun k ↦ ‖M ^ k‖)]
        exact le_add_of_nonneg_right (norm_nonneg _)
    _ ≤ ∑' k, ‖M ^ k‖ := hs.sum_le_tsum _ fun _ _ ↦ norm_nonneg _

/-- **The gain lemma, uniform bound, constant step.** If `1 - η • A` is Schur stable, the gains
`B^t_i` for the constant schedule `η` are bounded in the `L²` operator norm, uniformly in `t` and
`i`. -/
theorem IsSchurStable.exists_norm_gainMatrix_const_le {η : ℝ} (hM : (1 - η • A).IsSchurStable) :
    ∃ C, ∀ t i, ‖gainMatrix A (fun _ ↦ η) t i‖ ≤ C := by
  have hA := hM.isUnit_of_one_sub_smul
  have hs : Summable fun k : ℕ ↦ ‖(1 - η • A) ^ k‖ := hM.isTopologicallyNilpotent.summable_norm_pow
  refine ⟨‖A⁻¹‖ * (1 + ∑' k, ‖(1 - η • A) ^ k‖), fun t i ↦ ?_⟩
  have h := gainMatrix_const_sub_inv hA η t i
  rw [sub_eq_iff_eq_add, neg_add_eq_sub] at h
  rw [h, mul_one_add]
  refine (norm_sub_le _ _).trans (add_le_add_right ((norm_mul_le _ _).trans ?_) _)
  exact mul_le_mul_of_nonneg_left (hs.le_tsum _ fun _ _ ↦ norm_nonneg _) (norm_nonneg _)

/-- **The gain lemma, initial gains, constant step.** If `1 - η • A` is Schur stable, the initial
gains `B_t` for the constant schedule `η` are bounded in the `L²` operator norm, uniformly in
`t`. -/
theorem IsSchurStable.exists_norm_initialGain_const_le {η : ℝ} (hM : (1 - η • A).IsSchurStable) :
    ∃ C, ∀ t, ‖initialGain A (fun _ ↦ η) t‖ ≤ C := by
  refine ⟨∑' k, ‖(1 - η • A) ^ k‖, fun t ↦ ?_⟩
  rw [initialGain_def]
  simp only [stepProduct_const]
  exact (norm_sum_le _ _).trans (hM.sum_range_norm_pow_succ_le t)

/-- **The gain lemma, Cesàro sums, constant step.** If `1 - η • A` is Schur stable, the sums
`∑_{i < t} ‖B^t_i - A⁻¹‖` of the gains for the constant schedule `η` are bounded in `t`, in the
`L²` operator norm. -/
theorem IsSchurStable.exists_sum_norm_gainMatrix_const_sub_inv_le {η : ℝ}
    (hM : (1 - η • A).IsSchurStable) :
    ∃ C, ∀ t, ∑ i ∈ range t, ‖gainMatrix A (fun _ ↦ η) t i - A⁻¹‖ ≤ C := by
  have hA := hM.isUnit_of_one_sub_smul
  refine ⟨‖A⁻¹‖ * ∑' k, ‖(1 - η • A) ^ k‖, fun t ↦ ?_⟩
  simp only [gainMatrix_const_sub_inv hA, norm_neg]
  calc ∑ i ∈ range t, ‖A⁻¹ * (1 - η • A) ^ (t - i)‖
      ≤ ∑ i ∈ range t, ‖A⁻¹‖ * ‖(1 - η • A) ^ (t - 1 - i + 1)‖ :=
        sum_le_sum fun i hi ↦ by
          rw [show t - 1 - i + 1 = t - i by have := mem_range.mp hi; omega]
          exact norm_mul_le _ _
    _ = ‖A⁻¹‖ * ∑ m ∈ range t, ‖(1 - η • A) ^ (m + 1)‖ := by
        rw [← mul_sum, sum_range_reflect (fun m ↦ ‖(1 - η • A) ^ (m + 1)‖) t]
    _ ≤ ‖A⁻¹‖ * ∑' k, ‖(1 - η • A) ^ k‖ :=
        mul_le_mul_of_nonneg_left (hM.sum_range_norm_pow_succ_le t) (norm_nonneg _)

/-- **The gain lemma, Cesàro limit, constant step.** If `1 - η • A` is Schur stable, the gains
`B^t_i` for the constant schedule `η` tend to `A⁻¹` in Cesàro mean:
`t⁻¹ ∑_{i < t} ‖B^t_i - A⁻¹‖ → 0`, in the `L²` operator norm. -/
theorem IsSchurStable.tendsto_inv_mul_sum_norm_gainMatrix_const_sub_inv {η : ℝ}
    (hM : (1 - η • A).IsSchurStable) :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ i ∈ range t, ‖gainMatrix A (fun _ ↦ η) t i - A⁻¹‖)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hM.exists_sum_norm_gainMatrix_const_sub_inv_le
  refine squeeze_zero (fun t ↦ by positivity) (fun t ↦ ?_)
    (by simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C)
  exact mul_le_mul_of_nonneg_left (hC t) (by positivity)

end Matrix
