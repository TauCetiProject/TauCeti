/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.SchurStable
public import TauCeti.Probability.StochasticApproximation.StepSize
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Step products and gain matrices of averaged stochastic approximation

Linearised at a zero `x⋆` of the mean field with Jacobian `A`, the stochastic approximation
recursion `x (t + 1) = x t - γ t • (R (x t) + ξ t)` becomes, for the error `y t = x t - x⋆`,

  `y (t + 1) = y t - γ t • (A y t + e t)`, with `e t = ξ t + R (x t) - A (x t - x⋆)`.

Unrolling it expresses the iterates and their running sums through products of the step
matrices `1 - γ t • A`. This file defines these products and the gain matrices through which
the initial error and each perturbation `e i` enter the sum `∑_{s < t} y (s + 1)`, that is `t`
times the error of the averaged iterate.

* `Matrix.stepProduct A γ i m = (1 - γ (i + m - 1) • A) * ⋯ * (1 - γ i • A)`, the product of the
  `m` step matrices from index `i` on, later factors on the left.
* `Matrix.gainMatrix A γ t i = γ i • ∑_{m < t - i} stepProduct A γ (i + 1) m`, written `B^t_i`; it
  is `0` for `t ≤ i`.
* `Matrix.initialGain A γ t = ∑_{m < t} stepProduct A γ 0 (m + 1)`, written `B_t`.

The unrolled recursion is `Matrix.sum_eq_toEuclideanLin_initialGain_sub_sum`:

  `∑_{s < t} y (s + 1) = B_t y 0 - ∑_{i < t} B^t_i e i`.

For an invertible `A` the gains compare with `A⁻¹` through the identity
(`Matrix.gainMatrix_sub_inv`)

  `B^t_i - A⁻¹ = -A⁻¹ Φ - ∑_{m < t - i} (γ (i + 1 + m) - γ i) • stepProduct A γ (i + 1) m`,

with `Φ = stepProduct A γ (i + 1) (t - i)`. For a constant step `η` the sum vanishes and
`Φ = (1 - η • A) ^ (t - i)`. When `1 - η • A` is Schur stable, as for an admissible constant step,
its powers decay geometrically, and in the `L²` operator norm

* the gains `B^t_i` are uniformly bounded (`Matrix.exists_norm_gainMatrix_const_le`);
* the initial gains `B_t` are uniformly bounded (`Matrix.exists_norm_initialGain_const_le`);
* the sums `∑_{i < t} ‖B^t_i - A⁻¹‖` are uniformly bounded
  (`Matrix.exists_sum_norm_gainMatrix_const_sub_inv_le`), so the gains tend to `A⁻¹` in Cesàro
  mean (`Matrix.tendsto_cesaro_norm_gainMatrix_const_sub_inv`).

These are the conclusions of the lemma of Polyak and Juditsky on the gain matrices, in the
constant-step regime.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*,
  SIAM J. Control Optim. **30** (1992), 838–855, Lemma 1.
* J. Cutler, M. Díaz and D. Drusvyatskiy, *Stochastic approximation with decision-dependent
  distributions: asymptotic normality and optimality*, arXiv:2207.04173, Appendix B, proof of
  Theorem B.1, display (47).
-/

public section

open Filter Topology Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Step products -/

/-- `A.stepProduct γ i m = (1 - γ (i + m - 1) • A) * ⋯ * (1 - γ i • A)` is the product of the `m`
step matrices of the schedule `γ` from index `i` on, later factors on the left; the empty product
`A.stepProduct γ i 0` is `1`. -/
noncomputable def stepProduct (A : Matrix n n ℝ) (γ : ℕ → ℝ) (i : ℕ) : ℕ → Matrix n n ℝ
  | 0 => 1
  | m + 1 => (1 - γ (i + m) • A) * stepProduct A γ i m

variable (A : Matrix n n ℝ) (γ : ℕ → ℝ)

@[simp]
theorem stepProduct_zero (i : ℕ) : A.stepProduct γ i 0 = 1 := (rfl)

theorem stepProduct_succ (i m : ℕ) :
    A.stepProduct γ i (m + 1) = (1 - γ (i + m) • A) * A.stepProduct γ i m := (rfl)

@[simp]
theorem stepProduct_one (i : ℕ) : A.stepProduct γ i 1 = 1 - γ i • A := by
  simp [stepProduct_succ]

/-- Step products compose: the `m + k` steps from `i` on are the `m` steps from `i` on followed by
the `k` steps from `i + m` on. -/
theorem stepProduct_add (i m k : ℕ) :
    A.stepProduct γ i (m + k) = A.stepProduct γ (i + m) k * A.stepProduct γ i m := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, stepProduct_succ, ih, stepProduct_succ, mul_assoc, add_assoc]

/-- A step product of a constant schedule `η` is a power of the step matrix `1 - η • A`. -/
@[simp]
theorem stepProduct_const (η : ℝ) (i m : ℕ) :
    A.stepProduct (fun _ ↦ η) i m = (1 - η • A) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [stepProduct_succ, ih, pow_succ']

/-- The step-weighted sum of step products telescopes:
`A * ∑_{m < N} γ (i + m) • stepProduct A γ i m = 1 - stepProduct A γ i N`. -/
theorem mul_sum_smul_stepProduct (i N : ℕ) :
    A * ∑ m ∈ range N, γ (i + m) • A.stepProduct γ i m = 1 - A.stepProduct γ i N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, mul_smul_comm, stepProduct_succ, sub_mul, one_mul,
      smul_mul_assoc]
    abel

/-! ### Gain matrices -/

/-- The gain matrix `B^t_i = γ i • ∑_{m < t - i} stepProduct A γ (i + 1) m`, the matrix through
which the perturbation at step `i` enters the sum of the first `t` errors of the linearised
recursion. It is `0` for `t ≤ i`. -/
noncomputable def gainMatrix (A : Matrix n n ℝ) (γ : ℕ → ℝ) (t i : ℕ) : Matrix n n ℝ :=
  γ i • ∑ m ∈ range (t - i), A.stepProduct γ (i + 1) m

theorem gainMatrix_def (t i : ℕ) :
    A.gainMatrix γ t i = γ i • ∑ m ∈ range (t - i), A.stepProduct γ (i + 1) m := (rfl)

theorem gainMatrix_of_le {t i : ℕ} (h : t ≤ i) : A.gainMatrix γ t i = 0 := by
  simp [gainMatrix_def, Nat.sub_eq_zero_of_le h]

@[simp]
theorem gainMatrix_self (t : ℕ) : A.gainMatrix γ t t = 0 :=
  A.gainMatrix_of_le γ le_rfl

/-- Passing from `t` to `t + 1` adds to the gain matrix `B^t_i`, for `i ≤ t`, the contribution
`γ i • stepProduct A γ (i + 1) (t - i)` of the newest error. -/
theorem gainMatrix_succ {t i : ℕ} (h : i ≤ t) :
    A.gainMatrix γ (t + 1) i = A.gainMatrix γ t i + γ i • A.stepProduct γ (i + 1) (t - i) := by
  rw [gainMatrix_def, gainMatrix_def, Nat.sub_add_comm h, sum_range_succ, smul_add]

/-- The gain matrix of a constant schedule `η` is `η • ∑_{m < t - i} (1 - η • A) ^ m`. -/
theorem gainMatrix_const (η : ℝ) (t i : ℕ) :
    A.gainMatrix (fun _ ↦ η) t i = η • ∑ m ∈ range (t - i), (1 - η • A) ^ m := by
  simp [gainMatrix_def]

/-- `A` times the gain matrix `B^t_i` is `1 - stepProduct A γ (i + 1) (t - i)` up to a correction
measuring how far the steps after `i` are from `γ i`. -/
theorem mul_gainMatrix (t i : ℕ) :
    A * A.gainMatrix γ t i = 1 - A.stepProduct γ (i + 1) (t - i) -
      A * ∑ m ∈ range (t - i), (γ (i + 1 + m) - γ i) • A.stepProduct γ (i + 1) m := by
  rw [← A.mul_sum_smul_stepProduct γ (i + 1) (t - i), ← mul_sub, gainMatrix_def, smul_sum,
    ← sum_sub_distrib]
  refine congrArg (A * ·) (sum_congr rfl fun m _ ↦ ?_)
  rw [← sub_smul, sub_sub_cancel]

/-- **The gain identity.** For an invertible `A`, the gain matrix `B^t_i` differs from `A⁻¹` by
`-A⁻¹ * stepProduct A γ (i + 1) (t - i)` and a correction that vanishes for constant steps. -/
theorem gainMatrix_sub_inv (hA : IsUnit A) (t i : ℕ) :
    A.gainMatrix γ t i - A⁻¹ = -(A⁻¹ * A.stepProduct γ (i + 1) (t - i)) -
      ∑ m ∈ range (t - i), (γ (i + 1 + m) - γ i) • A.stepProduct γ (i + 1) m := by
  have h := congrArg (A⁻¹ * ·) (A.mul_gainMatrix γ t i)
  simp only [← mul_assoc, nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hA), one_mul, mul_sub,
    mul_one] at h
  rw [h]
  abel

/-- For an invertible `A` and a constant schedule `η`, the gain matrix `B^t_i` differs from `A⁻¹`
by `-A⁻¹ * (1 - η • A) ^ (t - i)`. -/
theorem gainMatrix_const_sub_inv (hA : IsUnit A) (η : ℝ) (t i : ℕ) :
    A.gainMatrix (fun _ ↦ η) t i - A⁻¹ = -(A⁻¹ * (1 - η • A) ^ (t - i)) := by
  simp [gainMatrix_sub_inv _ _ hA]

/-! ### Initial gains -/

/-- The initial gain `B_t = ∑_{m < t} stepProduct A γ 0 (m + 1)`, the matrix through which the
initial error enters the sum of the first `t` errors of the linearised recursion. -/
noncomputable def initialGain (A : Matrix n n ℝ) (γ : ℕ → ℝ) (t : ℕ) : Matrix n n ℝ :=
  ∑ m ∈ range t, A.stepProduct γ 0 (m + 1)

theorem initialGain_def (t : ℕ) :
    A.initialGain γ t = ∑ m ∈ range t, A.stepProduct γ 0 (m + 1) := (rfl)

@[simp]
theorem initialGain_zero : A.initialGain γ 0 = 0 := by
  simp [initialGain_def]

theorem initialGain_succ (t : ℕ) :
    A.initialGain γ (t + 1) = A.initialGain γ t + A.stepProduct γ 0 (t + 1) := by
  simp [initialGain_def, sum_range_succ]

/-- The initial gain of a constant schedule `η` is `∑_{m < t} (1 - η • A) ^ (m + 1)`. -/
theorem initialGain_const (η : ℝ) (t : ℕ) :
    A.initialGain (fun _ ↦ η) t = ∑ m ∈ range t, (1 - η • A) ^ (m + 1) := by
  simp [initialGain_def]

/-! ### Unrolling the linearised recursion -/

section Unroll

variable {A γ} {y e : ℕ → EuclideanSpace ℝ n}

/-- **Variation of constants.** If `y (t + 1) = y t - γ t • (A y t + e t)` for every `t`, then
`y t = stepProduct A γ 0 t (y 0) - ∑_{i < t} γ i • stepProduct A γ (i + 1) (t - (i + 1)) (e i)`. -/
theorem eq_toEuclideanLin_stepProduct_sub_sum
    (hy : ∀ t, y (t + 1) = y t - γ t • (toEuclideanLin A (y t) + e t)) (t : ℕ) :
    y t = toEuclideanLin (A.stepProduct γ 0 t) (y 0) -
      ∑ i ∈ range t, γ i • toEuclideanLin (A.stepProduct γ (i + 1) (t - (i + 1))) (e i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep (v : EuclideanSpace ℝ n) (i : ℕ) (hi : i < t) :
        toEuclideanLin (1 - γ t • A) (toEuclideanLin (A.stepProduct γ (i + 1) (t - (i + 1))) v) =
          toEuclideanLin (A.stepProduct γ (i + 1) (t + 1 - (i + 1))) v := by
      rw [show t + 1 - (i + 1) = t - (i + 1) + 1 by omega, stepProduct_succ,
        show i + 1 + (t - (i + 1)) = t by omega, toLpLin_mul_same, LinearMap.comp_apply]
    have hy' : y (t + 1) = toEuclideanLin (1 - γ t • A) (y t) - γ t • e t := by
      rw [hy, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toLpLin_one,
        LinearMap.id_apply, smul_add]
      abel
    rw [hy', ih, map_sub, map_sum, stepProduct_succ, zero_add, toLpLin_mul_same,
      LinearMap.comp_apply, sum_range_succ, Nat.sub_self, stepProduct_zero, toLpLin_one,
      LinearMap.id_apply, sum_congr rfl fun i hi ↦ by
        rw [map_smul, hstep _ _ (mem_range.mp hi)]]
    abel

/-- **The unrolled linearised recursion.** If `y (t + 1) = y t - γ t • (A y t + e t)` for every
`t`, then `∑_{s < t} y (s + 1) = B_t (y 0) - ∑_{i < t} B^t_i (e i)`, with the initial gain `B_t`
and the gain matrices `B^t_i`. With `y = x - x⋆` this is `t` times the error of the averaged
iterate. -/
theorem sum_eq_toEuclideanLin_initialGain_sub_sum
    (hy : ∀ t, y (t + 1) = y t - γ t • (toEuclideanLin A (y t) + e t)) (t : ℕ) :
    ∑ s ∈ range t, y (s + 1) = toEuclideanLin (A.initialGain γ t) (y 0) -
      ∑ i ∈ range t, toEuclideanLin (A.gainMatrix γ t i) (e i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hgain : ∑ i ∈ range (t + 1), toEuclideanLin (A.gainMatrix γ (t + 1) i) (e i) =
        ∑ i ∈ range t, toEuclideanLin (A.gainMatrix γ t i) (e i) +
          ∑ i ∈ range (t + 1), γ i • toEuclideanLin (A.stepProduct γ (i + 1) (t - i)) (e i) := by
      calc ∑ i ∈ range (t + 1), toEuclideanLin (A.gainMatrix γ (t + 1) i) (e i)
          = ∑ i ∈ range (t + 1), (toEuclideanLin (A.gainMatrix γ t i) (e i) +
              γ i • toEuclideanLin (A.stepProduct γ (i + 1) (t - i)) (e i)) := by
            refine sum_congr rfl fun i hi ↦ ?_
            rw [A.gainMatrix_succ γ (Nat.lt_succ_iff.mp (mem_range.mp hi)), map_add,
              LinearMap.add_apply, map_smul, LinearMap.smul_apply]
        _ = _ := by
          rw [sum_add_distrib, sum_range_succ (fun i ↦ toEuclideanLin (A.gainMatrix γ t i) (e i)),
            gainMatrix_self, map_zero, LinearMap.zero_apply, add_zero]
    rw [sum_range_succ, ih, eq_toEuclideanLin_stepProduct_sub_sum hy (t + 1), initialGain_succ,
      hgain, map_add, LinearMap.add_apply]
    simp only [Nat.add_sub_add_right]
    abel

end Unroll

/-! ### The constant-step regime -/

open scoped Matrix.Norms.L2Operator

variable {A} {η : ℝ}

/-- The sums `∑_{m < N} ‖(1 - η • A) ^ m‖` are bounded when `1 - η • A` is Schur stable. -/
private theorem exists_sum_norm_pow_le (h : (1 - η • A).IsSchurStable) :
    ∃ C, 0 ≤ C ∧ ∀ N, ∑ m ∈ range N, ‖(1 - η • A) ^ m‖ ≤ C := by
  obtain ⟨C, hC, r, hr0, hr1, hb⟩ := h.exists_norm_pow_le_mul_pow
  refine ⟨C * (1 - r)⁻¹, by have := sub_pos.mpr hr1; positivity, fun N ↦ ?_⟩
  calc ∑ m ∈ range N, ‖(1 - η • A) ^ m‖ ≤ ∑ m ∈ range N, C * r ^ m := sum_le_sum fun m _ ↦ hb m
    _ = C * ∑ m ∈ range N, r ^ m := (mul_sum _ _ _).symm
    _ ≤ C * (1 - r)⁻¹ := by
      gcongr
      have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hr0 hr1
      rwa [← range_eq_Ico, pow_zero, one_div] at this

/-- The sums `∑_{m < N} ‖(1 - η • A) ^ (m + 1)‖` are bounded when `1 - η • A` is Schur stable. -/
private theorem exists_sum_norm_pow_succ_le (h : (1 - η • A).IsSchurStable) :
    ∃ C, ∀ N, ∑ m ∈ range N, ‖(1 - η • A) ^ (m + 1)‖ ≤ C := by
  obtain ⟨C, -, hC⟩ := exists_sum_norm_pow_le h
  refine ⟨C, fun N ↦ ?_⟩
  have := hC (N + 1)
  rw [sum_range_succ'] at this
  linarith [norm_nonneg ((1 - η • A) ^ 0)]

/-- **Bounded gains, constant regime.** If `1 - η • A` is Schur stable, the gain matrices of the
constant schedule `η` are uniformly bounded in the `L²` operator norm. -/
theorem exists_norm_gainMatrix_const_le (h : (1 - η • A).IsSchurStable) :
    ∃ C, ∀ t i, ‖A.gainMatrix (fun _ ↦ η) t i‖ ≤ C := by
  obtain ⟨C, -, hC⟩ := exists_sum_norm_pow_le h
  refine ⟨‖η‖ * C, fun t i ↦ ?_⟩
  rw [gainMatrix_const, norm_smul]
  gcongr
  exact (norm_sum_le _ _).trans (hC _)

/-- **Bounded initial gains, constant regime.** If `1 - η • A` is Schur stable, the initial gains
of the constant schedule `η` are uniformly bounded in the `L²` operator norm. -/
theorem exists_norm_initialGain_const_le (h : (1 - η • A).IsSchurStable) :
    ∃ C, ∀ t, ‖A.initialGain (fun _ ↦ η) t‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_sum_norm_pow_succ_le h
  exact ⟨C, fun t ↦ by rw [initialGain_const]; exact (norm_sum_le _ _).trans (hC t)⟩

/-- **Summable deviations, constant regime.** If `1 - η • A` is Schur stable, the sums
`∑_{i < t} ‖B^t_i - A⁻¹‖` of the deviations of the gain matrices of the constant schedule `η` from
`A⁻¹` are uniformly bounded in the `L²` operator norm. -/
theorem exists_sum_norm_gainMatrix_const_sub_inv_le (h : (1 - η • A).IsSchurStable) :
    ∃ C, ∀ t, ∑ i ∈ range t, ‖A.gainMatrix (fun _ ↦ η) t i - A⁻¹‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_sum_norm_pow_succ_le h
  have hA := isUnit_of_isSchurStable_one_sub_smul h
  refine ⟨‖A⁻¹‖ * C, fun t ↦ ?_⟩
  simp_rw [gainMatrix_const_sub_inv _ hA, norm_neg]
  calc ∑ i ∈ range t, ‖A⁻¹ * (1 - η • A) ^ (t - i)‖
      ≤ ∑ i ∈ range t, ‖A⁻¹‖ * ‖(1 - η • A) ^ (t - 1 - i + 1)‖ :=
        sum_le_sum fun i hi ↦ by
          rw [show t - 1 - i + 1 = t - i by have := mem_range.mp hi; omega]
          exact norm_mul_le _ _
    _ = ‖A⁻¹‖ * ∑ i ∈ range t, ‖(1 - η • A) ^ (i + 1)‖ := by
      rw [← mul_sum, sum_range_reflect (fun i ↦ ‖(1 - η • A) ^ (i + 1)‖) t]
    _ ≤ ‖A⁻¹‖ * C := by gcongr; exact hC t

/-- **Cesàro convergence of the gains, constant regime.** If `1 - η • A` is Schur stable, the gain
matrices of the constant schedule `η` tend to `A⁻¹` in Cesàro mean:
`t⁻¹ * ∑_{i < t} ‖B^t_i - A⁻¹‖ → 0` in the `L²` operator norm. -/
theorem tendsto_cesaro_norm_gainMatrix_const_sub_inv (h : (1 - η • A).IsSchurStable) :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ i ∈ range t, ‖A.gainMatrix (fun _ ↦ η) t i - A⁻¹‖)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_sum_norm_gainMatrix_const_sub_inv_le h
  refine squeeze_zero (fun t ↦ by positivity) (fun t ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [inv_mul_eq_div]
  gcongr
  exact hC t

end Matrix
