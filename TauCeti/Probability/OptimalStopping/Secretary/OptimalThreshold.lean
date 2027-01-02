/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Harmonic.Defs
import TauCeti.NumberTheory.Harmonic.Basic
import TauCeti.NumberTheory.Harmonic.Bounds

/-!
# The optimal threshold of the secretary problem

In the secretary problem with `n` candidates, the best rule passes over the first `r - 1`
candidates and then takes the first one that is better than all before it, for the least `r ≥ 1`
with `1/r + 1/(r + 1) + ⋯ + 1/(n - 1) ≤ 1`. This file defines that threshold,
`TauCeti.secretaryThreshold n`, writing the tail sum as `∑_{k=r+1}^{n} 1/(k - 1)`, the form in
which it appears in the increments of the winning probabilities of threshold rules. It proves the
characterisation of the threshold through the tail sum and its asymptotics: the threshold is at
least `n / e` and lies between `(n - 1/2) / e + 1/2 - 1 / (3n)` and `(n - 1/2) / e + 3/2`. So it is
determined up to about one unit, and the optimal fraction of candidates to pass over tends to
`1 / e`. For zero or one candidate the threshold is `1`.

The tail sum is the harmonic difference `H_{n-1} - H_{r-1}`, and the bounds come from logarithmic
bounds on harmonic differences. The tail at the threshold is at most `1` and at least
`log (n / r)`, which gives `r ≥ n / e`. The midpoint rule compares `H_b - H_a` with
`log ((2b + 1) / (2a + 1))` up to an error of order `1 / a²`, and so locates `r - 1/2` relative to
`(n - 1/2) / e`.

## Main definitions

* `TauCeti.secretaryThreshold n`: the least `r ≥ 1` with `∑_{k=r+1}^{n} 1/(k - 1) ≤ 1`.

## Main results

* `TauCeti.secretaryThreshold_zero` and `TauCeti.secretaryThreshold_one` give the boundary values.
* `TauCeti.secretaryThreshold_le_iff`, `TauCeti.lt_secretaryThreshold_iff`: for `r ≥ 1`, the
  threshold is at most `r` exactly when the tail sum from `r` is at most `1`.
* `Nat.exp_neg_one_mul_le_secretaryThreshold`: `n / e ≤ secretaryThreshold n`.
* `Nat.exp_neg_one_mul_sub_half_add_sub_le_secretaryThreshold`:
  `(n - 1/2) / e + 1/2 - 1 / (3n) ≤ secretaryThreshold n`.
* `Nat.secretaryThreshold_lt_exp_neg_one_mul_sub_half_add`:
  `secretaryThreshold n < (n - 1/2) / e + 3/2`.
* `TauCeti.secretaryThreshold_eq_of_lt_of_le`: a criterion for `secretaryThreshold n = m` that reads
  the value off these bounds.
* `TauCeti.tendsto_secretaryThreshold_div`: `secretaryThreshold n / n → 1 / e`.

## References

* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2, §2.1, equation (4), p. 2.3, for
  the optimal threshold, and pp. 2.3–2.4 for its approximation by `n / e`.
* J. P. Gilbert and F. Mosteller, *Recognizing the maximum of a sequence*, J. Amer. Statist.
  Assoc. 61 (1966), 35–73, for the approximation `(n - 1/2) / e + 1/2` of the optimal number
  `r - 1` of candidates to pass over, as reported in the introduction of L. Bayón et al., *A variant
  of the secretary problem: the best or the worst*, arXiv:1603.03928. The original paper was not
  consulted; the explicit bounds here are proved independently from the midpoint rule.
-/

public section

open Filter Finset Topology

namespace TauCeti

/-- The optimal threshold of the secretary problem with `n` candidates: the least `r ≥ 1` with
`∑_{k=r+1}^{n} 1/(k - 1) ≤ 1`, that is `1/r + 1/(r + 1) + ⋯ + 1/(n - 1) ≤ 1`. The best rule
passes over the first `r - 1` candidates. For `n = 0` the sum is empty and the threshold is `1`. -/
noncomputable def secretaryThreshold (n : ℕ) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ ∑ k ∈ Icc (r + 1) n, 1 / ((k : ℝ) - 1) ≤ 1}

variable {n r : ℕ}

/-- The tail sums `∑_{k=r+1}^{n} 1/(k - 1)` decrease in `r`. -/
private lemma sum_Icc_one_div_sub_one_le_of_le {s : ℕ} (hrs : r ≤ s) :
    ∑ k ∈ Icc (s + 1) n, 1 / ((k : ℝ) - 1) ≤ ∑ k ∈ Icc (r + 1) n, 1 / ((k : ℝ) - 1) := by
  refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by omega)) fun k hk _ ↦ ?_
  have hk1 : (1 : ℝ) ≤ k := by
    have := (mem_Icc.1 hk).1
    exact_mod_cast (by omega : 1 ≤ k)
  exact one_div_nonneg.mpr (by linarith)

/-- The tail sum is a harmonic difference: `∑_{k=a+2}^{b+1} 1/(k - 1) = H_b - H_a` for `a ≤ b`. -/
private lemma sum_Icc_one_div_sub_one_eq {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Icc (a + 1 + 1) (b + 1), 1 / ((k : ℝ) - 1) = harmonic b - harmonic a := by
  rw [cast_harmonic_sub_harmonic_eq_sum_Ioc hab, Icc_add_one_left_eq_Ioc, ← map_add_right_Ioc,
    sum_map]
  simp

/-- The threshold set is nonempty and its least element is a threshold: it is at least `1` and
the tail sum from it is at most `1`. -/
private lemma secretaryThreshold_mem (n : ℕ) :
    1 ≤ secretaryThreshold n ∧
      ∑ k ∈ Icc (secretaryThreshold n + 1) n, 1 / ((k : ℝ) - 1) ≤ 1 :=
  Nat.sInf_mem (s := {r : ℕ | 1 ≤ r ∧ ∑ k ∈ Icc (r + 1) n, 1 / ((k : ℝ) - 1) ≤ 1})
    ⟨n + 1, by omega, by simp⟩

/-- The optimal threshold is at least `1`. -/
theorem one_le_secretaryThreshold (n : ℕ) : 1 ≤ secretaryThreshold n :=
  (secretaryThreshold_mem n).1

/-- For `r ≥ 1`, the optimal threshold is at most `r` exactly when
`∑_{k=r+1}^{n} 1/(k - 1) ≤ 1`. -/
theorem secretaryThreshold_le_iff (hr : 1 ≤ r) :
    secretaryThreshold n ≤ r ↔ ∑ k ∈ Icc (r + 1) n, 1 / ((k : ℝ) - 1) ≤ 1 :=
  ⟨fun h ↦ (sum_Icc_one_div_sub_one_le_of_le h).trans (secretaryThreshold_mem n).2,
    fun h ↦ Nat.sInf_le ⟨hr, h⟩⟩

/-- For `r ≥ 1`, the optimal threshold exceeds `r` exactly when `1 < ∑_{k=r+1}^{n} 1/(k - 1)`. -/
theorem lt_secretaryThreshold_iff (hr : 1 ≤ r) :
    r < secretaryThreshold n ↔ 1 < ∑ k ∈ Icc (r + 1) n, 1 / ((k : ℝ) - 1) := by
  simpa only [not_le] using (secretaryThreshold_le_iff (n := n) hr).not

/-- With no candidates, the optimal threshold is `1`. -/
@[simp]
theorem secretaryThreshold_zero : secretaryThreshold 0 = 1 :=
  le_antisymm ((secretaryThreshold_le_iff le_rfl).2 (by simp)) (one_le_secretaryThreshold 0)

/-- For `n ≥ 1` candidates, the optimal threshold is at most `n`. -/
theorem secretaryThreshold_le (hn : n ≠ 0) : secretaryThreshold n ≤ n :=
  (secretaryThreshold_le_iff (Nat.one_le_iff_ne_zero.2 hn)).2 (by simp)

/-- With one candidate the only admissible threshold is one. -/
@[simp]
theorem secretaryThreshold_one : secretaryThreshold 1 = 1 :=
  (secretaryThreshold_le one_ne_zero).antisymm (one_le_secretaryThreshold 1)

/-- The optimal threshold is at least `n / e`. -/
theorem _root_.Nat.exp_neg_one_mul_le_secretaryThreshold (n : ℕ) :
    Real.exp (-1) * n ≤ secretaryThreshold n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (one_le_secretaryThreshold (b + 1))
  have hab : a ≤ b := by have := secretaryThreshold_le (n := b + 1) (by omega); omega
  -- The tail sum from the threshold is `H_b - H_a`, at most `1` and at least `log (n / r)`.
  have h := (secretaryThreshold_mem (b + 1)).2
  rw [ha, sum_Icc_one_div_sub_one_eq hab] at h
  have hlog := (log_add_one_div_add_one_le_harmonic_sub_harmonic hab).trans h
  rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by positivity)] at hlog
  rw [ha]
  push_cast
  rwa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos 1)]

/-- The optimal threshold is at least `(n - 1/2) / e + 1/2 - 1 / (3n)`. For `n ≥ 2` this improves
`Nat.exp_neg_one_mul_le_secretaryThreshold`. Together with
`Nat.secretaryThreshold_lt_exp_neg_one_mul_sub_half_add` it confines the threshold to an
interval of length `1 + 1 / (3n)`. -/
theorem _root_.Nat.exp_neg_one_mul_sub_half_add_sub_le_secretaryThreshold (n : ℕ) :
    Real.exp (-1) * (n - 1 / 2) + 1 / 2 - 1 / (3 * n) ≤ secretaryThreshold n := by
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
    linarith
  have hne := Nat.exp_neg_one_mul_le_secretaryThreshold n
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (one_le_secretaryThreshold (b + 1))
  have hab : a ≤ b := by have := secretaryThreshold_le (n := b + 1) (by omega); omega
  have h := (secretaryThreshold_mem (b + 1)).2
  rw [ha, sum_Icc_one_div_sub_one_eq hab] at h
  rw [ha] at hne ⊢
  -- With `A = 2a + 1` and `B = 2b + 1`, the tail sum is at least `log (B / A) - 1 / (6 A²)`.
  set A : ℝ := 2 * a + 1 with hA
  have hA1 : 1 ≤ A := by simp [hA]
  have hlog : Real.log ((2 * b + 1) / A) ≤ 1 + 1 / (6 * A ^ 2) := by
    have h' := (log_two_mul_add_one_div_sub_le_harmonic_sub_harmonic hab).trans h
    have hB : 0 ≤ 1 / (2 * (b : ℝ) + 1) ^ 2 := by positivity
    have hu : 1 / (6 * A ^ 2) = 1 / A ^ 2 / 6 := by field_simp
    rw [hu]
    linarith
  rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by positivity), Real.exp_add] at hlog
  -- `exp u ≤ 1 / (1 - u)` for `u = 1 / (6 A²) ≤ 1 / 6`.
  have hexp : Real.exp (1 / (6 * A ^ 2)) * A ≤ A + 1 / (5 * A) := by
    have hu : 1 / (6 * A ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    have hx := Real.exp_bound_div_one_sub_of_interval (by positivity) hu
    have hd : 0 < 6 * A ^ 2 - 1 := by nlinarith
    have hq : A / (6 * A ^ 2 - 1) ≤ 1 / (5 * A) := by
      rw [div_le_div_iff₀ hd (by positivity)]
      nlinarith
    calc _ ≤ 1 / (1 - 1 / (6 * A ^ 2)) * A := by gcongr
      _ = A + A / (6 * A ^ 2 - 1) := by field_simp; ring
      _ ≤ _ := by linarith
  have hB : Real.exp (-1) * (2 * b + 1) ≤ A + 1 / (5 * A) := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos 1)]
    refine hlog.trans ?_
    rw [mul_assoc]
    gcongr
  -- The error is at most `1 / (3n)`, because `A ≥ r ≥ n / e` for the threshold `r = a + 1`.
  have herr : 1 / (5 * A) ≤ 2 / (3 * ((b : ℝ) + 1)) := by
    have he : 0.3 < Real.exp (-1) := Real.exp_neg_one_gt_d9.trans' (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast at hne
    nlinarith [a.cast_nonneg (α := ℝ)]
  have h3 : 1 / (3 * ((b : ℝ) + 1)) = 2 / (3 * ((b : ℝ) + 1)) / 2 := by ring
  push_cast
  rw [h3]
  linarith

/-- The optimal threshold is less than `(n - 1/2) / e + 3/2`. -/
theorem _root_.Nat.secretaryThreshold_lt_exp_neg_one_mul_sub_half_add (n : ℕ) :
    (secretaryThreshold n : ℝ) < Real.exp (-1) * (n - 1 / 2) + 3 / 2 := by
  have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  rcases (one_le_secretaryThreshold n).eq_or_lt with hr | hr
  · rw [← hr]
    push_cast
    nlinarith [n.cast_nonneg (α := ℝ)]
  -- For `r = a + 2`, the tail sum from `a + 1` exceeds `1` and is at most
  -- `log ((2n - 1) / (2a + 1))`.
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hr
  have hrn := secretaryThreshold_le hn
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hr
  have hab : a ≤ b := by omega
  have h := (lt_secretaryThreshold_iff (n := b + 1) (r := a + 1) (by omega)).1 (by omega)
  rw [sum_Icc_one_div_sub_one_eq hab] at h
  have hlog := h.trans_le (harmonic_sub_harmonic_le_log_two_mul_add_one_div hab)
  rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ (by positivity),
    ← lt_inv_mul_iff₀ (Real.exp_pos 1), ← Real.exp_neg] at hlog
  rw [ha]
  push_cast
  linarith

/-- The optimal threshold is `m` as soon as `m - 1 < (n - 1/2) / e + 1/2 - 1 / (3n)` and
`(n - 1/2) / e + 1/2 ≤ m`. -/
theorem secretaryThreshold_eq_of_lt_of_le {n m : ℕ}
    (h1 : (m : ℝ) - 1 < Real.exp (-1) * (n - 1 / 2) + 1 / 2 - 1 / (3 * n))
    (h2 : Real.exp (-1) * (n - 1 / 2) + 1 / 2 ≤ m) : secretaryThreshold n = m := by
  have hlo := h1.trans_le (Nat.exp_neg_one_mul_sub_half_add_sub_le_secretaryThreshold n)
  have hhi := Nat.secretaryThreshold_lt_exp_neg_one_mul_sub_half_add n
  have hlo' : m < secretaryThreshold n + 1 := by
    exact_mod_cast (by linarith : (m : ℝ) < secretaryThreshold n + 1)
  have hhi' : secretaryThreshold n < m + 1 := by
    exact_mod_cast (by linarith : (secretaryThreshold n : ℝ) < m + 1)
  omega

/-- The optimal threshold divided by the number of candidates tends to `1 / e`: asymptotically
the best rule passes over a fraction `1 / e` of the candidates. -/
theorem tendsto_secretaryThreshold_div :
    Tendsto (fun n : ℕ ↦ (secretaryThreshold n : ℝ) / n) atTop (𝓝 (Real.exp (-1))) := by
  have hup : Tendsto (fun n : ℕ ↦ Real.exp (-1) + (3 / 2 - Real.exp (-1) / 2) / n) atTop
      (𝓝 (Real.exp (-1))) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_div_atTop_nhds_zero_nat (3 / 2 - Real.exp (-1) / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by exact_mod_cast hn)]
    exact Nat.exp_neg_one_mul_le_secretaryThreshold n
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    linarith [Nat.secretaryThreshold_lt_exp_neg_one_mul_sub_half_add n]

end TauCeti
