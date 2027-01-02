/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Finset.SquaredDeviation
import TauCeti.Probability.Moments.Covariance.Sum

/-!
# Variance of weighted sums and averages

For a finite family of square-integrable real random variables, the variance of a weighted
sum is the sum of the squared weights times the variances, plus the sum of the pairwise
covariances times the corresponding products of weights over ordered off-diagonal pairs.

When all variances are `v` and all off-diagonal covariances are `c`, this becomes
`c * (∑ i ∈ s, w i) ^ 2 + (v - c) * ∑ i ∈ s, w i ^ 2`. In particular, among affine weights
the uniform average has least variance, namely `c + (v - c) / #s` for nonempty `s`.

* `TauCeti.variance_weightedSum_add_ambiguity` expresses the difference between the average
  variance and the variance of the average through variances of deviations.
* `TauCeti.covariance_mem_Icc_of_equicorrelated` gives the possible range of a common
  off-diagonal covariance.
* `TauCeti.variance_average_eq_zero_iff` characterizes the lower endpoint of this range.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti

private lemma average_eq_weightedSum {Ω ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    (fun ω ↦ (∑ i ∈ s, f i ω) / (s.card : ℝ)) = fun ω ↦ ∑ i ∈ s, (s.card : ℝ)⁻¹ * f i ω := by
  ext ω; rw [div_eq_inv_mul, Finset.mul_sum]

section Weighted

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Covariance expansion of a weighted sum.** The variance of `∑ i ∈ s, w i * f i` splits
into the weighted sum of member variances and the sum of weighted off-diagonal covariances. -/
theorem variance_weightedSum [IsFiniteMeasure μ] {s : Finset ι} (w : ι → ℝ)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    Var[fun ω ↦ ∑ i ∈ s, w i * f i ω; μ] =
      ∑ i ∈ s, w i ^ 2 * Var[f i; μ] +
        ∑ p ∈ s.offDiag, w p.fst * w p.snd * cov[f p.fst, f p.snd; μ] := by
  rw [variance_fun_sum' fun i hi ↦ (hf i hi).const_mul (w i),
    sum_sum_eq_sum_diag_add_sum_offDiag s fun i j ↦
      cov[fun ω ↦ w i * f i ω, fun ω ↦ w j * f j ω; μ]]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_) (Finset.sum_congr rfl fun p _ ↦ ?_)
  · rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_self (hf i hi).aemeasurable]; ring
  · rw [covariance_const_mul_left, covariance_const_mul_right]; ring

/-- **Variance of a weighted equicorrelated family.** Variables with common variance `v` and
common pairwise covariance `c` satisfy
`Var[∑ i ∈ s, w i * f i] = c * (∑ i ∈ s, w i) ^ 2 + (v - c) * ∑ i ∈ s, w i ^ 2`. -/
theorem variance_weightedSum_of_eq [IsFiniteMeasure μ] {s : Finset ι} (w : ι → ℝ)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) {v c : ℝ}
    (hvar : ∀ i ∈ s, Var[f i; μ] = v)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[f i, f j; μ] = c) :
    Var[fun ω ↦ ∑ i ∈ s, w i * f i ω; μ] =
      c * (∑ i ∈ s, w i) ^ 2 + (v - c) * ∑ i ∈ s, w i ^ 2 := by
  rw [variance_weightedSum w f hf]
  have h1 : ∑ i ∈ s, w i ^ 2 * Var[f i; μ] = (∑ i ∈ s, w i ^ 2) * v := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hvar i hi]
  have h2 : ∑ p ∈ s.offDiag, w p.fst * w p.snd * cov[f p.fst, f p.snd; μ] =
      (∑ p ∈ s.offDiag, w p.fst * w p.snd) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.1 hp; rw [hcov p.fst h1 p.snd h2 hne]
  rw [h1, h2, s.sq_sum_eq_sum_sq_add_sum_offDiag w]; ring

/-- **Variance upper bound for a weighted sum.** For nonnegative weights `w` and variables
with variances at most `v` and pairwise covariances at most `c`,
`Var[∑ i ∈ s, w i * f i] ≤ c * (∑ i ∈ s, w i) ^ 2 + (v - c) * ∑ i ∈ s, w i ^ 2`. -/
theorem variance_weightedSum_le [IsFiniteMeasure μ] {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) {v c : ℝ}
    (hvar : ∀ i ∈ s, Var[f i; μ] ≤ v)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[f i, f j; μ] ≤ c) :
    Var[fun ω ↦ ∑ i ∈ s, w i * f i ω; μ] ≤
      c * (∑ i ∈ s, w i) ^ 2 + (v - c) * ∑ i ∈ s, w i ^ 2 := by
  rw [variance_weightedSum w f hf]
  refine (add_le_add
    ((Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hvar i hi) (sq_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm)
    ((Finset.sum_le_sum fun p hp ↦ by
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.1 hp
      exact mul_le_mul_of_nonneg_left (hcov p.fst h1 p.snd h2 hne)
        (mul_nonneg (hw p.fst h1) (hw p.snd h2))).trans_eq (Finset.sum_mul _ _ _).symm)).trans_eq ?_
  rw [s.sq_sum_eq_sum_sq_add_sum_offDiag w]; ring

/-- **Ensemble variance ambiguity decomposition.** For affine weights (`∑ i ∈ s, w i = 1`), the
variance of the weighted sum plus the weighted average of member-to-ensemble disagreement
variances equals the weighted average of member variances. -/
theorem variance_weightedSum_add_ambiguity [IsFiniteMeasure μ] {s : Finset ι} {w : ι → ℝ}
    (hw1 : ∑ i ∈ s, w i = 1) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    Var[fun ω ↦ ∑ i ∈ s, w i * f i ω; μ] +
        ∑ i ∈ s, w i * Var[fun ω ↦ f i ω - ∑ j ∈ s, w j * f j ω; μ] =
      ∑ i ∈ s, w i * Var[f i; μ] := by
  set fbar : Ω → ℝ := fun ω ↦ ∑ j ∈ s, w j * f j ω
  have hbar_lp : MemLp fbar 2 μ := memLp_finsetSum s fun j hj ↦ (hf j hj).const_mul (w j)
  have hcov : ∑ i ∈ s, w i * cov[f i, fbar; μ] = Var[fbar; μ] := by
    rw [← covariance_self hbar_lp.aemeasurable]
    simpa only [covariance_const_mul_left] using
      (covariance_fun_sum_left' (fun i hi ↦ (hf i hi).const_mul (w i)) hbar_lp).symm
  have hdiff : ∑ i ∈ s, w i * Var[fun ω ↦ f i ω - fbar ω; μ] =
      ∑ i ∈ s, (w i * Var[f i; μ] - 2 * (w i * cov[f i, fbar; μ]) + w i * Var[fbar; μ]) :=
    sum_congr rfl fun i hi ↦ by rw [variance_fun_sub (hf i hi) hbar_lp]; ring
  rw [hdiff, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hw1, hcov]
  ring

/-- **Convex averaging never increases variance.** For nonnegative weights summing to `1`, the
variance of the weighted sum is at most the weighted average of member variances. -/
theorem variance_weightedSum_le_sum_variance [IsFiniteMeasure μ] {s : Finset ι} {w : ι → ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    Var[fun ω ↦ ∑ i ∈ s, w i * f i ω; μ] ≤ ∑ i ∈ s, w i * Var[f i; μ] := by
  linarith [variance_weightedSum_add_ambiguity hw1 f hf,
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw0 i hi)
      (variance_nonneg (fun ω ↦ f i ω - ∑ j ∈ s, w j * f j ω) μ)]

end Weighted

/-! ### Uniform averages on a finite index set -/

section Average

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Diagonal and off-diagonal decomposition of a uniform average.** For any finite
index set `s` (including `∅`), `Var[(∑ i ∈ s, f i) / s.card]` equals the sum of member variances
and off-diagonal covariances divided by `s.card ^ 2`. -/
theorem variance_average_eq [IsFiniteMeasure μ] {s : Finset ι} (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    Var[fun ω ↦ (∑ i ∈ s, f i ω) / s.card; μ] =
      ((∑ i ∈ s, Var[f i; μ]) + ∑ p ∈ s.offDiag, cov[f p.fst, f p.snd; μ]) /
        (s.card : ℝ) ^ 2 := by
  rw [average_eq_weightedSum, variance_weightedSum (fun _ ↦ (s.card : ℝ)⁻¹) f hf,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- **Variance of a uniform equicorrelated average.** A nonempty finite family with common
variance `v` and pairwise covariance `c` has average variance `c + (v - c) / s.card`. -/
theorem variance_average_of_eq [IsFiniteMeasure μ] {s : Finset ι} (hs : s.Nonempty)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) {v c : ℝ}
    (hvar : ∀ i ∈ s, Var[f i; μ] = v)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[f i, f j; μ] = c) :
    Var[fun ω ↦ (∑ i ∈ s, f i ω) / s.card; μ] = c + (v - c) / s.card := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_ne_zero
  rw [average_eq_weightedSum,
    variance_weightedSum_of_eq (fun _ ↦ (s.card : ℝ)⁻¹) f hf hvar hcov]
  simp only [Finset.sum_const, nsmul_eq_mul]; field_simp

/-- **Upper bound for a uniform average.** A nonempty finite family with variances at most
`v` and pairwise covariances at most `c` has average variance at most `c + (v - c) / s.card`. -/
theorem variance_average_le [IsFiniteMeasure μ] {s : Finset ι} (hs : s.Nonempty)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) {v c : ℝ}
    (hvar : ∀ i ∈ s, Var[f i; μ] ≤ v)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[f i, f j; μ] ≤ c) :
    Var[fun ω ↦ (∑ i ∈ s, f i ω) / s.card; μ] ≤ c + (v - c) / s.card := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_ne_zero
  rw [average_eq_weightedSum]
  refine (variance_weightedSum_le (fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _)) f hf
    hvar hcov).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul]; field_simp

/-- A lower bound on the off-diagonal covariances gives a lower bound on the variance
of the average, retaining each individual variance on the diagonal. -/
theorem le_variance_average_of_le_covariance [IsFiniteMeasure μ] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) {c : ℝ}
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c ≤ cov[f i, f j; μ]) :
    c + (∑ i ∈ s, (Var[f i; μ] - c)) / (#s : ℝ) ^ 2 ≤
      Var[fun ω ↦ (∑ i ∈ s, f i ω) / s.card; μ] := by
  have hn : (0 : ℝ) < (#s : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.2 hs.card_pos)
  have h : c * (#s : ℝ) ^ 2 = (∑ _i ∈ s, c) + ∑ _p ∈ s.offDiag, c := by
    simpa only [sum_const, nsmul_eq_mul, sq, mul_assoc, mul_comm, mul_left_comm] using
      s.sum_sum_eq_sum_diag_add_sum_offDiag (fun _ _ ↦ c)
  rw [variance_average_eq f hf, le_div_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne', h,
    sum_sub_distrib]
  have hoff : (∑ _p ∈ s.offDiag, c) ≤ ∑ p ∈ s.offDiag, cov[f p.fst, f p.snd; μ] := by
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hi, hj, hne⟩ := mem_offDiag.mp hp
    exact hcov _ hi _ hj hne
  linarith

/-- A common lower bound for member variances and covariances bounds the variance
of the average from below. -/
theorem le_variance_average [IsFiniteMeasure μ] {s : Finset ι} (hs : s.Nonempty)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) {c : ℝ}
    (hvar : ∀ i ∈ s, c ≤ Var[f i; μ])
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c ≤ cov[f i, f j; μ]) :
    c ≤ Var[fun ω ↦ (∑ i ∈ s, f i ω) / s.card; μ] := by
  refine le_trans ?_ (le_variance_average_of_le_covariance hs f hf hcov)
  exact le_add_of_nonneg_right (div_nonneg
    (sum_nonneg fun i hi ↦ sub_nonneg.mpr (hvar i hi)) (sq_nonneg _))

/-- A strict diagonal bound gives a strict bound on the variance of the average. -/
theorem lt_variance_average [IsFiniteMeasure μ] {s : Finset ι} (hs : s.Nonempty)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) {c : ℝ}
    (hvar : ∀ i ∈ s, c < Var[f i; μ])
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c ≤ cov[f i, f j; μ]) :
    c < Var[fun ω ↦ (∑ i ∈ s, f i ω) / s.card; μ] := by
  refine lt_of_lt_of_le ?_ (le_variance_average_of_le_covariance hs f hf hcov)
  exact lt_add_of_pos_right _ (div_pos
    (sum_pos (fun i hi ↦ sub_pos.mpr (hvar i hi)) hs)
    (sq_pos_of_pos (Nat.cast_pos.2 hs.card_pos)))

/-- The common covariance lies between `-v / (#s - 1)` and `v` when at least two
variables have variance `v` and each distinct pair has the same covariance. -/
theorem covariance_mem_Icc_of_equicorrelated [IsFiniteMeasure μ] {s : Finset ι}
    (hs : 2 ≤ s.card) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) {v c : ℝ}
    (hvar : ∀ i ∈ s, Var[f i; μ] = v)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[f i, f j; μ] = c) :
    c ∈ Set.Icc (-v / ((s.card : ℝ) - 1)) v := by
  have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : 0 < (s.card : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < s.card))
  constructor
  · have he := variance_average_of_eq (card_pos.mp (by omega)) f hf hvar hcov
    have H := mul_nonneg ((variance_nonneg _ _).trans_eq he) hn.le
    rw [add_mul, div_mul_cancel₀ _ hn.ne'] at H
    exact (div_le_iff₀ hd).mpr (by linarith)
  · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (by omega : 1 < s.card)
    have H := (le_abs_self _).trans (abs_covariance_le_add_variance (hf i hi) (hf j hj))
    rw [hvar i hi, hvar j hj, hcov i hi j hj hij] at H
    linarith

/-- The average has zero variance precisely at the lower covariance endpoint. -/
theorem variance_average_eq_zero_iff [IsFiniteMeasure μ] {s : Finset ι}
    (hs : 2 ≤ s.card) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) {v c : ℝ}
    (hvar : ∀ i ∈ s, Var[f i; μ] = v)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[f i, f j; μ] = c) :
    Var[fun ω ↦ (∑ i ∈ s, f i ω) / s.card; μ] = 0 ↔ c = -v / ((s.card : ℝ) - 1) := by
  have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : 0 < (s.card : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < s.card))
  rw [variance_average_of_eq (card_pos.mp (by omega)) f hf hvar hcov, ← mul_left_inj' hn.ne',
    add_mul, div_mul_cancel₀ _ hn.ne', zero_mul, eq_div_iff hd.ne']
  constructor <;> intro h <;> linarith

/-- **Excess variance of nonuniform affine weights.** For equicorrelated variables, any affine
combination (`∑ i ∈ s, w i = 1`) exceeds the variance of the uniform average by
`(v - c) * ∑ i ∈ s, (w i - (s.card : ℝ)⁻¹) ^ 2`. -/
theorem variance_weightedSum_sub_average [IsFiniteMeasure μ] {s : Finset ι} {w : ι → ℝ}
    (hw1 : ∑ i ∈ s, w i = 1) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) {v c : ℝ}
    (hvar : ∀ i ∈ s, Var[f i; μ] = v)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[f i, f j; μ] = c) :
    Var[fun ω ↦ ∑ i ∈ s, w i * f i ω; μ] - Var[fun ω ↦ (∑ i ∈ s, f i ω) / s.card; μ] =
      (v - c) * ∑ i ∈ s, (w i - (s.card : ℝ)⁻¹) ^ 2 := by
  have hs := Finset.nonempty_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
  have hn : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have hdev := s.sum_sq_sub_mean w 0
  simp only [sub_zero, hw1, one_div, zero_sub, neg_sq] at hdev
  rw [sq ((s.card : ℝ)⁻¹), mul_inv_cancel_left₀ hn] at hdev
  rw [variance_weightedSum_of_eq w f hf hvar hcov, variance_average_of_eq hs f hf hvar hcov,
    hw1, hdev]
  ring

/-- **Optimality of uniform averaging.** Among all affine combinations (`∑ i ∈ s, w i = 1`) of
equicorrelated variables on a finite measure space, uniform averaging minimizes the variance. -/
theorem variance_average_le_variance_weightedSum [IsFiniteMeasure μ] {s : Finset ι}
    {w : ι → ℝ} (hw1 : ∑ i ∈ s, w i = 1) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ)
    {v c : ℝ} (hvar : ∀ i ∈ s, Var[f i; μ] = v)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[f i, f j; μ] = c) :
    Var[fun ω ↦ (∑ i ∈ s, f i ω) / s.card; μ] ≤ Var[fun ω ↦ ∑ i ∈ s, w i * f i ω; μ] := by
  have hs := Finset.nonempty_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
  have hn : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  let d := fun i ↦ w i - (s.card : ℝ)⁻¹
  have hd : ∑ i ∈ s, d i = 0 := by
    simp only [d, sum_sub_distrib, hw1, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn, sub_self]
  rw [← sub_nonneg, variance_weightedSum_sub_average hw1 f hf hvar hcov]
  have h := variance_nonneg (fun ω ↦ ∑ i ∈ s, d i * f i ω) μ
  rw [variance_weightedSum_of_eq d f hf hvar hcov, hd] at h
  simpa [d] using h

end Average

end TauCeti
