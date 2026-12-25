/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Probability.StochasticApproximation.Gain.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Checks of the gain lemma

The gain lemma of Polyak and Juditsky
(`Matrix.IsAdmissibleStepSize.gainMatrix_bounded_and_cesaro_tendsto`) says that for a positively
stable matrix `A` and an admissible step schedule `γ` the gain matrices `Bᵗᵢ` are uniformly bounded
and `t⁻¹ ∑ i < t, ‖Bᵗᵢ - A⁻¹‖ → 0`. This file computes the gains in three cases where everything is
explicit.

* *Scalar matrices with a constant step.* For `A = a • 1` with `a > 0` and a constant step `η`,
  `‖Bᵗᵢ - A⁻¹‖ = |1 - η a| ^ (t - i) / a`, so for `|1 - η a| < 1` the Cesàro means of the gain
  errors are at most `|1 - η a| / (a t (1 - |1 - η a|))`.
* *Harmonic steps.* For `A = 1` and `γ t = 2 / (t + 1)` the gains are `Bᵗᵢ = 2 (1 - i / t)` times
  the identity for `i < t`. They are bounded, but approach `2 (1 - i / t)` instead of `A⁻¹ = 1`:
  the Cesàro means of `‖Bᵗᵢ - 1‖` tend to `1 / 2`, not to `0`. The matrix `1` is positively
  stable, so it is the schedule, whose relative decrements are of the same order as the steps,
  that breaks the gain lemma here.
* *A constant step that is too large.* For `A = diag(1, 10)` and `η = 1` the second diagonal entry
  of `Bᵗᵢ` is `(1 - (-9) ^ (t - i)) / 10`, so the gains are unbounded. The step `η = 1` is below
  `2 / min Re μ = 2`, the constant condition of Cutler, Díaz and Drusvyatskiy, display (41); the
  condition of `Matrix.IsAdmissibleStepSize`, that every `1 - η μ` lie in the open unit disc, fails
  because of the eigenvalue `1 - 10 η = -9`.

All matrix norms are `L²` operator norms.

## Main results

* `TauCeti.Examples.StochasticApproximation.norm_gainMatrix_smul_one_const_sub_inv`: the gain
  errors of a scalar matrix with a constant step.
* `TauCeti.Examples.StochasticApproximation.inv_mul_sum_norm_gainMatrix_smul_one_const_sub_inv_le`:
  their Cesàro bound.
* `TauCeti.Examples.StochasticApproximation.gainMatrix_one_two_div_add_one`: the gains of the
  harmonic steps `2 / (t + 1)`.
* `TauCeti.Examples.StochasticApproximation.tendsto_inv_mul_sum_norm_gainMatrix_one_two_div_add_one_sub_inv`:
  their Cesàro means of the gain errors tend to `1 / 2`.
* `TauCeti.Examples.StochasticApproximation.not_exists_norm_gainMatrix_diagonal_one_ten_one_le`:
  the gains of `diag(1, 10)` with the step `1` are unbounded.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*,
  SIAM J. Control Optim. **30** (1992), 838–855, Lemma 1.
* J. Cutler, M. Díaz and D. Drusvyatskiy, *Stochastic approximation with decision-dependent
  distributions: asymptotic normality and optimality*, arXiv:2207.04173, Appendix B, displays (41)
  and (42).
-/

public section

open Filter Finset Topology Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti.Examples.StochasticApproximation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Scalar matrices with a constant step -/

/-- The `L²` operator norm of a scalar matrix `c • 1` is `|c|`. -/
private theorem norm_smul_one [Nonempty n] (c : ℝ) : ‖(c • 1 : Matrix n n ℝ)‖ = |c| := by
  rw [norm_smul, CStarRing.norm_one, mul_one, Real.norm_eq_abs]

/-- For a scalar matrix `a • 1` with `a ≠ 0` and a constant step `η`, the gain error is the scalar
matrix `-(a⁻¹ (1 - η a) ^ (t - i))`. -/
theorem gainMatrix_smul_one_const_sub_inv {a : ℝ} (ha : a ≠ 0) (η : ℝ) (t i : ℕ) :
    (a • 1 : Matrix n n ℝ).gainMatrix (fun _ ↦ η) t i - (a • 1)⁻¹ =
      (-(a⁻¹ * (1 - η * a) ^ (t - i))) • 1 := by
  have hU : IsUnit (a • 1 : Matrix n n ℝ) :=
    (isUnit_iff_isUnit_det _).mpr (by simp [ha])
  have hstep : (1 - η • (a • 1) : Matrix n n ℝ) = (1 - η * a) • 1 := by
    rw [smul_smul, sub_smul, one_smul]
  rw [gainMatrix_const hU, inv_eq_left_inv (B := a⁻¹ • 1) (by simp [smul_smul, ha]), hstep]
  simp only [smul_pow, one_pow, smul_mul_smul_comm, mul_one, mul_sub]
  module

/-- For a scalar matrix `a • 1` with `a > 0` and a constant step `η`, the gain error has norm
`|1 - η a| ^ (t - i) / a`. -/
theorem norm_gainMatrix_smul_one_const_sub_inv [Nonempty n] {a : ℝ} (ha : 0 < a) (η : ℝ)
    (t i : ℕ) :
    ‖(a • 1 : Matrix n n ℝ).gainMatrix (fun _ ↦ η) t i - (a • 1)⁻¹‖ =
      |1 - η * a| ^ (t - i) / a := by
  rw [gainMatrix_smul_one_const_sub_inv ha.ne', norm_smul_one]
  simp [abs_div, abs_of_pos ha, inv_mul_eq_div]

/-- **The Cesàro bound for a scalar matrix with a constant step.** For `A = a • 1` with `a > 0` and
a constant step `η` with `|1 - η a| < 1`, the Cesàro mean of the gain errors is at most
`|1 - η a| / (a t (1 - |1 - η a|))`. -/
theorem inv_mul_sum_norm_gainMatrix_smul_one_const_sub_inv_le {a η : ℝ} (ha : 0 < a)
    (h : |1 - η * a| < 1) (t : ℕ) :
    (t : ℝ)⁻¹ * ∑ i ∈ range t, ‖(a • 1 : Matrix n n ℝ).gainMatrix (fun _ ↦ η) t i - (a • 1)⁻¹‖ ≤
      |1 - η * a| / (a * t * (1 - |1 - η * a|)) := by
  set r := |1 - η * a|
  have hr0 : 0 ≤ r := abs_nonneg _
  have h1r : 0 < 1 - r := sub_pos.mpr h
  have hrhs : 0 ≤ r / (a * t * (1 - r)) := div_nonneg hr0 (mul_nonneg (by positivity) h1r.le)
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Subsingleton.elim _ (0 : Matrix n n ℝ), hrhs]
  -- `∑ i < t, r ^ (t - i) = ∑ k ∈ [1, t], r ^ k ≤ r / (1 - r)`
  have hgeom : ∑ i ∈ range t, r ^ (t - i) ≤ r / (1 - r) := by
    have hrefl := sum_range_reflect (fun j ↦ r ^ (j + 1)) t
    have hIco := sum_Ico_eq_sum_range (fun k ↦ r ^ k) 1 (t + 1)
    rw [Nat.add_sub_cancel] at hIco
    calc ∑ i ∈ range t, r ^ (t - i) = ∑ j ∈ range t, r ^ (t - 1 - j + 1) :=
          sum_congr rfl fun j hj ↦ by
            have := mem_range.mp hj
            congr 1
            omega
      _ = ∑ k ∈ Ico 1 (t + 1), r ^ k := by
          rw [hrefl, hIco]
          exact sum_congr rfl fun j _ ↦ by rw [Nat.add_comm]
      _ ≤ r ^ 1 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 h
      _ = r / (1 - r) := by rw [pow_one]
  simp_rw [norm_gainMatrix_smul_one_const_sub_inv ha, ← sum_div]
  calc (t : ℝ)⁻¹ * ((∑ i ∈ range t, r ^ (t - i)) / a) ≤ (t : ℝ)⁻¹ * (r / (1 - r) / a) := by
        gcongr
    _ = r / (a * t * (1 - r)) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring

/-! ### Harmonic steps -/

/-- The products of the scalar steps `1 - 2 / (k + 1)` from time `i + 1` on:
`(i + m) (i + m + 1) ∏ k < m, (1 - 2 / (i + 1 + k + 1)) = i (i + 1)`. -/
private theorem mul_prod_one_sub_two_div (i m : ℕ) :
    ((i : ℝ) + m) * (i + m + 1) * ∏ k ∈ range m, (1 - 2 / ((i : ℝ) + 1 + k + 1)) =
      i * (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hq : (1 - 2 / ((i : ℝ) + 1 + m + 1)) * (i + m + 2) = i + m := by
      field_simp
      ring
    rw [prod_range_succ]
    push_cast
    linear_combination ((i : ℝ) + m + 1) * (∏ k ∈ range m, (1 - 2 / ((i : ℝ) + 1 + k + 1))) * hq +
      ih

/-- The sums of the products of the scalar steps `1 - 2 / (k + 1)` from time `i + 1` on:
`(i + n) ∑ m < n, ∏ k < m, (1 - 2 / (i + 1 + k + 1)) = (i + 1) n`. -/
private theorem mul_sum_prod_one_sub_two_div (i n : ℕ) :
    ((i : ℝ) + n) * ∑ m ∈ range n, ∏ k ∈ range m, (1 - 2 / ((i : ℝ) + 1 + k + 1)) =
      (i + 1) * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    rcases Nat.eq_zero_or_pos (i + n) with h0 | hpos
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ n = 0 := by omega
      simp
    have hne : ((i : ℝ) + n) ≠ 0 := by exact_mod_cast hpos.ne'
    refine mul_left_cancel₀ hne ?_
    linear_combination ((i : ℝ) + n + 1) * ih + mul_prod_one_sub_two_div i n

/-- **The gains of the harmonic steps.** For `A = 1` and `γ t = 2 / (t + 1)` the gain matrix is
`Bᵗᵢ = 2 (t - i) / t` times the identity, the difference `t - i` being truncated at `0`. -/
theorem gainMatrix_one_two_div_add_one (t i : ℕ) :
    (1 : Matrix n n ℝ).gainMatrix (fun k ↦ 2 / ((k : ℝ) + 1)) t i =
      (2 * ((t - i : ℕ) : ℝ) / t) • 1 := by
  have h := gainMatrix_smul_one (n := n) (1 : ℝ) (fun k ↦ 2 / ((k : ℝ) + 1)) t i
  rw [one_smul] at h
  rw [h]
  congr 1
  simp only [mul_one, Nat.cast_add, Nat.cast_one]
  rcases le_or_gt t i with hti | hit
  · simp [Nat.sub_eq_zero_of_le hti]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hit
  have hsum := mul_sum_prod_one_sub_two_div i (m + 1)
  rw [show i + m + 1 - i = m + 1 by omega]
  push_cast at hsum ⊢
  rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 2 * hsum

/-- The sums `S t = ∑ i < t, |t - 2 i|` satisfy `t ^ 2 ≤ 2 S t ≤ t ^ 2 + 1`. -/
private theorem sq_le_two_mul_sum_abs_and_two_mul_sum_abs_le (t : ℕ) :
    (t : ℝ) ^ 2 ≤ 2 * ∑ i ∈ range t, |(t : ℝ) - 2 * i| ∧
      2 * ∑ i ∈ range t, |(t : ℝ) - 2 * i| ≤ (t : ℝ) ^ 2 + 1 := by
  induction t using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num
  | more t ih _ =>
    -- `S (t + 2) = S t + 2 t + 2`, by splitting off the first and the last term
    have hS : ∑ i ∈ range (t + 2), |((t + 2 : ℕ) : ℝ) - 2 * i| =
        ∑ i ∈ range t, |(t : ℝ) - 2 * i| + 2 * t + 2 := by
      rw [sum_range_succ', sum_range_succ]
      have hlast : |((t + 2 : ℕ) : ℝ) - 2 * ((t + 1 : ℕ) : ℝ)| = t := by
        push_cast
        rw [show (t : ℝ) + 2 - 2 * (t + 1) = -t by ring, abs_neg, Nat.abs_cast]
      have hfirst : |((t + 2 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ)| = t + 2 := by
        push_cast
        rw [mul_zero, sub_zero, abs_of_nonneg (by positivity)]
      rw [hlast, hfirst]
      have hmid : ∀ i ∈ range t, |((t + 2 : ℕ) : ℝ) - 2 * ((i + 1 : ℕ) : ℝ)| =
          |(t : ℝ) - 2 * i| := fun i _ ↦ by
        push_cast
        ring_nf
      rw [sum_congr rfl hmid]
      ring
    rw [hS]
    push_cast
    constructor <;> nlinarith [ih.1, ih.2]

/-- **The harmonic steps break the gain lemma.** For `A = 1` and `γ t = 2 / (t + 1)` the Cesàro
means of the gain errors `‖Bᵗᵢ - A⁻¹‖` tend to `1 / 2`, not to `0`. -/
theorem tendsto_inv_mul_sum_norm_gainMatrix_one_two_div_add_one_sub_inv [Nonempty n] :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ i ∈ range t,
        ‖(1 : Matrix n n ℝ).gainMatrix (fun k ↦ 2 / ((k : ℝ) + 1)) t i - 1⁻¹‖)
      atTop (𝓝 (1 / 2)) := by
  -- for `t ≥ 1` the Cesàro mean is `S t / t ^ 2` with `S t = ∑ i < t, |t - 2 i|`
  have hmean : ∀ t : ℕ, 1 ≤ t → (t : ℝ)⁻¹ * ∑ i ∈ range t,
      ‖(1 : Matrix n n ℝ).gainMatrix (fun k ↦ 2 / ((k : ℝ) + 1)) t i - 1⁻¹‖ =
        (∑ i ∈ range t, |(t : ℝ) - 2 * i|) / (t : ℝ) ^ 2 := by
    intro t ht
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
    have hterm : ∀ i ∈ range t,
        ‖(1 : Matrix n n ℝ).gainMatrix (fun k ↦ 2 / ((k : ℝ) + 1)) t i - 1⁻¹‖ =
          |(t : ℝ) - 2 * i| / t := fun i hi ↦ by
      have hit : i ≤ t := (mem_range.mp hi).le
      have hscalar : 2 * ((t - i : ℕ) : ℝ) / t - 1 = ((t : ℝ) - 2 * i) / t := by
        rw [Nat.cast_sub hit]
        field_simp
        ring
      have hmat : (2 * ((t - i : ℕ) : ℝ) / t) • (1 : Matrix n n ℝ) - 1 =
          (((t : ℝ) - 2 * i) / t) • 1 := by
        rw [← hscalar]
        module
      rw [gainMatrix_one_two_div_add_one, inv_one, hmat, norm_smul_one, abs_div, abs_of_pos ht0]
    rw [sum_congr rfl hterm, ← sum_div, sq]
    field_simp
  have hupper : Tendsto (fun t : ℕ ↦ 1 / 2 + (t : ℝ)⁻¹) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 1] with t ht <;>
    rw [hmean t ht] <;>
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  · obtain ⟨h1, -⟩ := sq_le_two_mul_sum_abs_and_two_mul_sum_abs_le t
    rw [le_div_iff₀ (by positivity)]
    linarith
  · obtain ⟨-, h2⟩ := sq_le_two_mul_sum_abs_and_two_mul_sum_abs_le t
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    rw [div_le_iff₀ (by positivity), add_mul, inv_mul_eq_div, sq, mul_div_cancel_right₀ _ ht0.ne']
    nlinarith

/-- For `A = 1` and the harmonic steps `γ t = 2 / (t + 1)` the gain errors do not tend to `0` in
Cesàro mean, although `1` is positively stable. -/
theorem not_tendsto_inv_mul_sum_norm_gainMatrix_one_two_div_add_one_sub_inv_zero [Nonempty n] :
    ¬ Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ i ∈ range t,
        ‖(1 : Matrix n n ℝ).gainMatrix (fun k ↦ 2 / ((k : ℝ) + 1)) t i - 1⁻¹‖)
      atTop (𝓝 0) := fun h ↦ by
  have := tendsto_nhds_unique h tendsto_inv_mul_sum_norm_gainMatrix_one_two_div_add_one_sub_inv
  norm_num at this

/-! ### A constant step that is too large -/

/-- For `A = diag(1, 10)` and the constant step `1`, the second diagonal entry of the gain matrix
`Bᵗᵢ` is `(1 - (-9) ^ (t - i)) / 10`. -/
theorem gainMatrix_diagonal_one_ten_one_apply_one_one (t i : ℕ) :
    (diagonal ![1, 10] : Matrix (Fin 2) (Fin 2) ℝ).gainMatrix (fun _ ↦ 1) t i 1 1 =
      (1 - (-9) ^ (t - i)) / 10 := by
  have hU : IsUnit (diagonal ![1, 10] : Matrix (Fin 2) (Fin 2) ℝ) :=
    (isUnit_iff_isUnit_det _).mpr (by simp [det_diagonal, Fin.prod_univ_two])
  have hinv : (diagonal ![1, 10] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = diagonal ![1, 10⁻¹] :=
    inv_eq_left_inv (by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      ext j
      fin_cases j <;> norm_num)
  rw [gainMatrix_const hU, one_smul, hinv, ← diagonal_one, diagonal_sub, diagonal_pow,
    diagonal_sub, diagonal_mul_diagonal, diagonal_apply_eq]
  norm_num
  ring

/-- **A constant step below `2 / min Re μ` can give unbounded gains.** For the positively stable
matrix `A = diag(1, 10)` and the constant step `1 < 2 / min Re μ = 2`, the gain matrices are not
uniformly bounded. -/
theorem not_exists_norm_gainMatrix_diagonal_one_ten_one_le :
    ¬ ∃ C, ∀ t i,
      ‖(diagonal ![1, 10] : Matrix (Fin 2) (Fin 2) ℝ).gainMatrix (fun _ ↦ 1) t i‖ ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (10 * C + 1) (by norm_num : (1 : ℝ) < 9)
  have hentry := (norm_apply_le_l2_opNorm _ 1 1).trans (hC t 0)
  rw [gainMatrix_diagonal_one_ten_one_apply_one_one, Nat.sub_zero, Real.norm_eq_abs, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 10), div_le_iff₀ (by norm_num)] at hentry
  have hlow : (9 : ℝ) ^ t - 1 ≤ |1 - (-9 : ℝ) ^ t| := by
    have := abs_sub_abs_le_abs_sub ((-9 : ℝ) ^ t) 1
    rwa [abs_pow, abs_neg, abs_one, abs_sub_comm, show |(9 : ℝ)| = 9 by norm_num] at this
  linarith

end TauCeti.Examples.StochasticApproximation
