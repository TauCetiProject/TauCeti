/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.Binomial

/-!
# Higher Taylor-jet remainder bounds

For a function `H` holomorphic on a disc of radius `ρ` and bounded by `M` on its boundary sphere,
this file expresses the `j`-th derivative of its Taylor error after terms of degree `< N` as an
exact tail and bounds it at every `q` with `‖q‖ ≤ r < ρ`. Supporting results evaluate shifted
descending-factorial geometric sums and the Taylor series for iterated derivatives.

The main endpoints are `hasSum_iteratedDeriv_taylorRemainder` and
`norm_iteratedDeriv_sub_taylorPolynomial_le`. The closed bound assumes `j ≤ N`; powers use Lean's
convention `0 ^ 0 = 1`.
-/

public section

namespace TauCeti

open scoped BigOperators

noncomputable section

/-- A descending-factorial geometric series with its exponent shifted to start at zero. -/
theorem hasSum_descFactorial_mul_geometric_sub (j : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (n.descFactorial j : ℝ) * t ^ (n - j))
      ((j.factorial : ℝ) / (1 - t) ^ (j + 1)) := by
  rw [← hasSum_nat_add_iff' j]
  convert
    (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) j (by simpa [Real.norm_eq_abs] using ht))
      |>.mul_left (j.factorial : ℝ) using 1
  · funext n
    push_cast [Nat.descFactorial_eq_factorial_mul_choose]
    simp only [Nat.add_sub_cancel_right]
    ring
  · have hz : (∑ n ∈ Finset.range j,
        (n.descFactorial j : ℝ) * t ^ (n - j)) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hn)]
    rw [hz, sub_zero]
    simp [div_eq_mul_inv]

private lemma descFactorial_add (N n j : ℕ) :
    ((N + n).descFactorial j : ℝ) = ∑ ℓ ∈ Finset.range (j + 1),
      j.choose ℓ * N.descFactorial ℓ * n.descFactorial (j - ℓ) := by
  have h := Ring.descPochhammer_smeval_add (R := ℝ) (r := (N : ℝ)) (s := (n : ℝ)) j
    (Commute.all _ _)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [← Polynomial.descPochhammer_smeval_eq_descFactorial (R := ℝ), Nat.cast_add, h]
  simp_rw [Polynomial.descPochhammer_smeval_eq_descFactorial]
  push_cast
  simp [mul_assoc]

/-- Exact closed sum of the descending-factorial geometric tail. -/
theorem hasSum_descFactorial_geometric_tail (N j : ℕ) {t : ℝ} (hN : j ≤ N)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun n : ℕ ↦ ((n + N).descFactorial j : ℝ) * t ^ (n + N - j))
      (∑ ℓ ∈ Finset.range (j + 1),
        j.choose ℓ * N.descFactorial ℓ * (j - ℓ).factorial *
          t ^ (N - ℓ) / (1 - t) ^ (j - ℓ + 1)) := by
  have ht : |t| < 1 := by simpa [abs_of_nonneg ht0] using ht1
  have hs : HasSum (fun n : ℕ ↦ ∑ ℓ ∈ Finset.range (j + 1),
      ((j.choose ℓ * N.descFactorial ℓ : ℕ) : ℝ) * t ^ (N - ℓ) *
        ((n.descFactorial (j - ℓ) : ℝ) * t ^ (n - (j - ℓ))))
      (∑ ℓ ∈ Finset.range (j + 1),
        ((j.choose ℓ * N.descFactorial ℓ : ℕ) : ℝ) * t ^ (N - ℓ) *
          ((j - ℓ).factorial / (1 - t) ^ (j - ℓ + 1))) := by
    exact hasSum_sum fun ℓ _ ↦
      (hasSum_descFactorial_mul_geometric_sub (j - ℓ) ht).mul_left
        (((j.choose ℓ * N.descFactorial ℓ : ℕ) : ℝ) * t ^ (N - ℓ))
  convert hs using 1
  · funext n
    rw [show n + N = N + n by omega, descFactorial_add]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓj : ℓ ≤ j := by simpa using Finset.mem_range.mp hℓ
    by_cases hn : j - ℓ ≤ n
    · have hp : t ^ (N - ℓ) * t ^ (n - (j - ℓ)) = t ^ (N + n - j) := by
        rw [← pow_add]
        congr 1
        omega
      rw [← hp]
      ring
    · have hz : n.descFactorial (j - ℓ) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hn)
      simp [hz]
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    push_cast
    ring

/-- The `j`-th derivative of a holomorphic function is represented by the shifted Taylor
series on the same disc. -/
theorem hasSum_iteratedDeriv_taylorSeries {H : ℂ → ℂ} {ρ : ℝ}
    (hH : DiffContOnCl ℂ H (Metric.ball 0 ρ)) (j : ℕ) {q : ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) ρ) :
    HasSum (fun n : ℕ ↦ iteratedDeriv (n + j) H 0 / n.factorial * q ^ n)
      (iteratedDeriv j H q) := by
  have hd : DifferentiableOn ℂ (iteratedDeriv j H) (Metric.ball 0 ρ) := by
    induction j with
    | zero => simpa using hH.differentiableOn
    | succ j ih =>
      rw [show j + 1 = j + 1 by rfl, iteratedDeriv_succ]
      exact ih.deriv Metric.isOpen_ball
  convert Complex.hasSum_taylorSeries_on_ball hd hq using 1
  funext n
  rw [sub_zero]
  have hcomp : iteratedDeriv n (iteratedDeriv j H) 0 = iteratedDeriv (n + j) H 0 := by
    simp only [iteratedDeriv_eq_iterate]
    rw [Function.iterate_add_apply]
  rw [hcomp]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

/-- The explicit `j`-th derivative of a finite Taylor polynomial. -/
theorem iteratedDeriv_taylorPolynomial (H : ℂ → ℂ) (N j : ℕ) (q : ℂ) :
    iteratedDeriv j
        (fun z : ℂ ↦ ∑ n ∈ Finset.range N, iteratedDeriv n H 0 / n.factorial * z ^ n) q =
      ∑ n ∈ Finset.range N,
        (n.descFactorial j : ℂ) * (iteratedDeriv n H 0 / n.factorial) * q ^ (n - j) := by
  rw [iteratedDeriv_fun_sum]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    ring
  · intro n _
    fun_prop

/-- The Taylor-jet error is exactly the tail of the differentiated Taylor series. -/
theorem hasSum_iteratedDeriv_taylorRemainder {H : ℂ → ℂ} {ρ : ℝ}
    (hH : DiffContOnCl ℂ H (Metric.ball 0 ρ)) {q : ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) ρ) (j N : ℕ) :
    HasSum
      (fun n : ℕ ↦ (((n + N).descFactorial j : ℕ) : ℂ) *
        (iteratedDeriv (n + N) H 0 / (n + N).factorial) * q ^ (n + N - j))
      (iteratedDeriv j H q - iteratedDeriv j
        (fun z : ℂ ↦ ∑ n ∈ Finset.range N,
          iteratedDeriv n H 0 / n.factorial * z ^ n) q) := by
  have hs : HasSum
      (fun n : ℕ ↦ (n.descFactorial j : ℂ) *
        (iteratedDeriv n H 0 / n.factorial) * q ^ (n - j))
      (iteratedDeriv j H q) := by
    rw [← hasSum_nat_add_iff' j]
    convert hasSum_iteratedDeriv_taylorSeries hH j hq using 1
    · funext n
      rw [Nat.add_sub_cancel]
      have hfac : (n + j).factorial = n.factorial * (n + j).descFactorial j := by
        simpa [Nat.add_sub_cancel] using
          (Nat.factorial_mul_descFactorial (Nat.le_add_left j n)).symm
      rw [hfac]
      push_cast
      field_simp
    · have hz : (∑ n ∈ Finset.range j, (n.descFactorial j : ℂ) *
          (iteratedDeriv n H 0 / n.factorial) * q ^ (n - j)) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hn)]
      rw [hz, sub_zero]
  rw [iteratedDeriv_taylorPolynomial]
  exact (hasSum_nat_add_iff' N).mpr hs

private lemma norm_taylorJetTerm_le {H : ℂ → ℂ} {ρ M r : ℝ}
    (hH : DiffContOnCl ℂ H (Metric.ball 0 ρ))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖H z‖ ≤ M)
    (hr0 : 0 ≤ r) (hrρ : r < ρ) {q : ℂ} (hq : ‖q‖ ≤ r)
    (j N : ℕ) (hN : j ≤ N) (n : ℕ) :
    ‖(((n + N).descFactorial j : ℕ) : ℂ) *
        (iteratedDeriv (n + N) H 0 / (n + N).factorial) * q ^ (n + N - j)‖ ≤
      (M / ρ ^ j) * (((n + N).descFactorial j : ℝ) *
        (r / ρ) ^ (n + N - j)) := by
  have hρ : 0 < ρ := hr0.trans_lt hrρ
  have hM0 : 0 ≤ M := by
    have hsphere : (ρ : ℂ) ∈ Metric.sphere (0 : ℂ) ρ := by
      rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact (norm_nonneg (H ρ)).trans (hM ρ hsphere)
  have hn : j ≤ n + N := hN.trans (Nat.le_add_left N n)
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (n + N) hρ hH hM
  have hfac : (0 : ℝ) < (n + N).factorial := Nat.cast_pos.mpr (n + N).factorial_pos
  have hpow : ρ ^ (n + N) = ρ ^ j * ρ ^ (n + N - j) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    _ = ((n + N).descFactorial j : ℝ) *
          (‖iteratedDeriv (n + N) H 0‖ / (n + N).factorial) *
            ‖q‖ ^ (n + N - j) := by simp [norm_pow]
    _ ≤ ((n + N).descFactorial j : ℝ) *
          (((n + N).factorial * M / ρ ^ (n + N)) / (n + N).factorial) *
            r ^ (n + N - j) := by gcongr
    _ = (M / ρ ^ j) * ((n + N).descFactorial j : ℝ) *
          (r / ρ) ^ (n + N - j) := by
            rw [hpow, div_pow]
            field_simp [hρ.ne', hfac.ne']
    _ = _ := by ring

/-- Under the stated disc-holomorphy and boundary bound, for `0 ≤ r < ρ`, each `q` with
`‖q‖ ≤ r` and `j ≤ N` has a summable series of norms for the differentiated Taylor tail. -/
theorem summable_norm_iteratedDeriv_taylorRemainder {H : ℂ → ℂ} {ρ M r : ℝ}
    (hH : DiffContOnCl ℂ H (Metric.ball 0 ρ))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖H z‖ ≤ M)
    (hr0 : 0 ≤ r) (hrρ : r < ρ) {q : ℂ} (hq : ‖q‖ ≤ r)
    (j N : ℕ) (hN : j ≤ N) :
    Summable (fun n : ℕ ↦ ‖(((n + N).descFactorial j : ℕ) : ℂ) *
      (iteratedDeriv (n + N) H 0 / (n + N).factorial) * q ^ (n + N - j)‖) := by
  have hρ : 0 < ρ := hr0.trans_lt hrρ
  have ht0 : 0 ≤ r / ρ := div_nonneg hr0 hρ.le
  have ht1 : r / ρ < 1 := (div_lt_one hρ).mpr hrρ
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦
    norm_taylorJetTerm_le hH hM hr0 hrρ hq j N hN n) ?_
  exact ((hasSum_descFactorial_geometric_tail N j hN ht0 ht1).mul_left
    (M / ρ ^ j)).summable

/-- If `H` is continuous on the closed disc of radius `ρ`, holomorphic inside, and bounded by `M`
on its boundary sphere, then for `0 ≤ r < ρ`, `‖q‖ ≤ r`, and `j ≤ N`, the norm of its `j`-th
derivative minus that of its Taylor polynomial with terms of degree `< N` is bounded by the
displayed binomial/descending-factorial sum. -/
theorem norm_iteratedDeriv_sub_taylorPolynomial_le {H : ℂ → ℂ} {ρ M r : ℝ}
    (hH : DiffContOnCl ℂ H (Metric.ball 0 ρ))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖H z‖ ≤ M)
    (hr0 : 0 ≤ r) (hrρ : r < ρ) {q : ℂ} (hq : ‖q‖ ≤ r)
    (j N : ℕ) (hN : j ≤ N) :
    ‖iteratedDeriv j H q - iteratedDeriv j
        (fun z : ℂ ↦ ∑ n ∈ Finset.range N,
          iteratedDeriv n H 0 / n.factorial * z ^ n) q‖ ≤
      (M / ρ ^ j) * ∑ ℓ ∈ Finset.range (j + 1),
        j.choose ℓ * N.descFactorial ℓ * (j - ℓ).factorial *
          (r / ρ) ^ (N - ℓ) / (1 - r / ρ) ^ (j - ℓ + 1) := by
  have hρ : 0 < ρ := hr0.trans_lt hrρ
  have ht0 : 0 ≤ r / ρ := div_nonneg hr0 hρ.le
  have ht1 : r / ρ < 1 := (div_lt_one hρ).mpr hrρ
  have hqball : q ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hq.trans_lt hrρ
  have htail := hasSum_iteratedDeriv_taylorRemainder hH hqball j N
  have hmajor := (hasSum_descFactorial_geometric_tail N j hN ht0 ht1).mul_left
    (M / ρ ^ j)
  exact htail.norm_le_of_bounded hmajor fun n ↦
    norm_taylorJetTerm_le hH hM hr0 hrρ hq j N hN n

end

end TauCeti
