/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Bounded backward recurrences

Over a nontrivially normed field, the recurrence `x n = q ^ n • B (x (n + d)) + b n`
has a unique bounded solution in a complete normed space if `‖q‖ < 1`, the delay `d`
is positive, `B` is continuous linear and the forcing term `b` is bounded.
-/

public noncomputable section

open Filter
open scoped BoundedContinuousFunction NNReal Topology

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- A sufficiently late tail of the backward recurrence has a unique bounded solution,
including when the delay is zero. -/
theorem existsUnique_bounded_backwardRecurrence_tail {q : 𝕜} (hq : ‖q‖ < 1)
    (d : ℕ) (B : E →L[𝕜] E) (b : ℕ →ᵇ E) :
    ∃ N : ℕ, ∃! x : ℕ →ᵇ E, ∀ n,
      x n = q ^ (n + N) • B (x (n + d)) + b (n + N) := by
  have ht : Tendsto (fun n : ℕ ↦ ‖q‖ ^ n * ‖B‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖B‖
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))
  have hc (n : ℕ) : ‖q‖ ^ (n + N) * ‖B‖ ≤ 1/2 := (hN _ (by omega)).le
  have hmul (n : ℕ) (v : E) : ‖q ^ (n + N) • B v‖ ≤ (1/2 : ℝ) * ‖v‖ := by
    rw [norm_smul, norm_pow]
    calc
      _ ≤ ‖q‖ ^ (n + N) * (‖B‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (B.le_opNorm v) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)
  let F (x : ℕ →ᵇ E) : ℕ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n ↦ q ^ (n + N) • B (x (n + d)) + b (n + N)) (‖x‖ / 2 + ‖b‖) fun n ↦ by
      refine (norm_add_le ..).trans (add_le_add ?_ (b.norm_coe_le_norm _))
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact (hmul n _).trans (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm _)
        (by norm_num : (0 : ℝ) ≤ 1/2))
  have hF (x : ℕ →ᵇ E) (n : ℕ) : F x n = q ^ (n + N) • B (x (n + d)) + b (n + N) :=
    by simp [F]
  have hcon : ContractingWith (1/2) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun n ↦ ?_
    simp only [sub_apply, hF, add_sub_add_right_eq_sub,
      ← smul_sub, ← map_sub]
    exact (hmul n _).trans (mul_le_mul_of_nonneg_left ((x - y).norm_coe_le_norm _) (by norm_num))
  refine ⟨N, hcon.fixedPoint F, fun n ↦ ?_, fun x hx ↦ hcon.fixedPoint_unique ?_⟩
  · rw [← hF, hcon.fixedPoint_isFixedPt.eq]
  · ext n
    exact (hF x n).trans (hx n).symm

/-- Fill the finite prefix of a contracting tail using the backward recurrence. -/
private def extendBackward (q : 𝕜) (d : ℕ) (hd : 0 < d) (B : E →L[𝕜] E)
    (b : ℕ →ᵇ E) (N : ℕ) (tail : ℕ →ᵇ E) (n : ℕ) : E :=
  if n < N then q ^ n • B (extendBackward q d hd B b N tail (n + d)) + b n
  else tail (n - N)
termination_by N - n
decreasing_by omega

omit [CompleteSpace E] in
private theorem extendBackward_of_lt (q : 𝕜) (d : ℕ) (hd : 0 < d) (B : E →L[𝕜] E)
    (b : ℕ →ᵇ E) (N : ℕ) (tail : ℕ →ᵇ E) {n : ℕ} (hn : n < N) :
    extendBackward q d hd B b N tail n =
      q ^ n • B (extendBackward q d hd B b N tail (n + d)) + b n := by
  rw [extendBackward, ite_eq_left hn]

omit [CompleteSpace E] in
private theorem extendBackward_of_not_lt (q : 𝕜) (d : ℕ) (hd : 0 < d) (B : E →L[𝕜] E)
    (b : ℕ →ᵇ E) (N : ℕ) (tail : ℕ →ᵇ E) {n : ℕ} (hn : ¬ n < N) :
    extendBackward q d hd B b N tail n = tail (n - N) := by
  rw [extendBackward, ite_eq_right hn]

omit [CompleteSpace E] in
private theorem extendBackward_eq (q : 𝕜) (d : ℕ) (hd : 0 < d) (B : E →L[𝕜] E)
    (b : ℕ →ᵇ E) (N : ℕ) (tail : ℕ →ᵇ E)
    (ht : ∀ n, tail n = q ^ (n + N) • B (tail (n + d)) + b (n + N)) (n : ℕ) :
    extendBackward q d hd B b N tail n =
      q ^ n • B (extendBackward q d hd B b N tail (n + d)) + b n := by
  by_cases hn : n < N
  · exact extendBackward_of_lt q d hd B b N tail hn
  · have hnd : ¬ n + d < N := by omega
    have hshift : n - N + d = n + d - N := by omega
    rw [extendBackward_of_not_lt q d hd B b N tail hn,
      extendBackward_of_not_lt q d hd B b N tail hnd,
      ht (n - N), Nat.sub_add_cancel (by omega : N ≤ n), hshift]

/-- With bounded forcing, the entire backward recurrence has one bounded solution. -/
theorem existsUnique_bounded_backwardRecurrence {q : 𝕜} (hq : ‖q‖ < 1)
    {d : ℕ} (hd : 0 < d) (B : E →L[𝕜] E) (b : ℕ →ᵇ E) :
    ∃! x : ℕ →ᵇ E, ∀ n, x n = q ^ n • B (x (n + d)) + b n := by
  obtain ⟨N, tail, ht, hu⟩ := existsUnique_bounded_backwardRecurrence_tail hq d B b
  let x := extendBackward q d hd B b N tail
  have hb (n : ℕ) : ‖x n‖ ≤ ‖tail‖ + ∑ k ∈ Finset.range N, ‖x k‖ := by
    by_cases hn : n < N
    · exact (Finset.single_le_sum (f := fun k ↦ ‖x k‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr hn)).trans (le_add_of_nonneg_left (norm_nonneg tail))
    · have he : x n = tail (n - N) := extendBackward_of_not_lt q d hd B b N tail hn
      rw [he]
      exact (tail.norm_coe_le_norm _).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  let X := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete x _ hb
  have hX (n : ℕ) : X n = q ^ n • B (X (n + d)) + b n := by
    simpa only [X, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, x]
      using extendBackward_eq q d hd B b N tail ht n
  refine ⟨X, hX, fun y hy ↦ ?_⟩
  have htail : ∀ n, y (n + N) = tail n := by
    let shift := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun n ↦ y (n + N)) ‖y‖ (fun _ ↦ y.norm_coe_le_norm _)
    have hs (n : ℕ) : shift n = q ^ (n + N) • B (shift (n + d)) + b (n + N) := by
      simpa [shift, Nat.add_right_comm] using hy (n + N)
    exact fun n ↦ congrArg (fun z : ℕ →ᵇ E ↦ z n) (hu shift hs)
  ext n
  suffices ∀ k m : ℕ, N - m = k → y m = X m from this (N - n) n rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    by_cases h : m < N
    · rw [hy m, hX m, ih (N - (m + d)) (by omega) (m + d) rfl]
    · have he : X m = tail (m - N) := by
        simp only [X, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, x]
        exact extendBackward_of_not_lt q d hd B b N tail h
      rw [he, ← htail, Nat.sub_add_cancel (by omega)]

omit [CompleteSpace E] in
/-- Rescaling by powers of a nonzero weight turns the shifted coefficient equation into a
backward recurrence. -/
private theorem weighted_backwardRecurrence_iff {q r : 𝕜} (hr : r ≠ 0) (d n : ℕ) (C : E ≃L[𝕜] E)
    (u v w : E) :
    r ^ n • u = q ^ n • ((q ^ d / r ^ d) • C.symm.toContinuousLinearMap) (r ^ (n + d) • v) +
      (-(r ^ d)⁻¹) • C.symm (r ^ (n + d) • w) ↔ q ^ (n + d) • v - C u = w := by
  have hc : (r ^ d)⁻¹ * r ^ (n + d) = r ^ n := by
    rw [pow_add]
    field_simp [pow_ne_zero d hr]
  have hq : q ^ n * (r ^ (n + d) * (q ^ d / r ^ d)) = r ^ n * q ^ (n + d) := by
    simp only [pow_add]
    field_simp [pow_ne_zero d hr]
  have hweighted :
      q ^ n • ((q ^ d / r ^ d) • C.symm.toContinuousLinearMap) (r ^ (n + d) • v) +
        (-(r ^ d)⁻¹) • C.symm (r ^ (n + d) • w) =
        r ^ n • C.symm (q ^ (n + d) • v - w) := by
    simp [smul_apply, map_smul, sub_eq_add_neg, smul_smul, hq, neg_mul, hc, neg_smul]
  rw [hweighted, smul_right_inj (pow_ne_zero n hr), C.eq_symm_apply]
  constructor <;> intro h <;> linear_combination (norm := abel) -h

/-- A geometrically bounded forcing sequence gives a geometrically bounded solution
to the shifted coefficient equation with invertible continuous linear coefficient. -/
theorem exists_weighted_backwardRecurrence {q r : 𝕜} (hq : ‖q‖ < 1) (hr : r ≠ 0)
    {d : ℕ} (hd : 0 < d) (C : E ≃L[𝕜] E) (y : ℕ → E)
    {M : ℝ} (hy : ∀ n, ‖r ^ n • y n‖ ≤ M) :
    ∃ x : ℕ → E, ∃ A : ℝ, (∀ n, ‖r ^ n • x n‖ ≤ A) ∧
      ∀ n, q ^ (n + d) • x (n + d) - C (x n) = y (n + d) := by
  let B := (q ^ d / r ^ d) • C.symm.toContinuousLinearMap
  let b := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n ↦ (-(r ^ d)⁻¹) • C.symm (r ^ (n + d) • y (n + d)))
    (‖(r ^ d)⁻¹‖ * (‖C.symm.toContinuousLinearMap‖ * M)) fun n ↦ by
      rw [norm_smul, norm_neg]
      gcongr
      exact (C.symm.toContinuousLinearMap.le_opNorm _).trans (by gcongr; exact hy _)
  obtain ⟨X, hX, _⟩ := existsUnique_bounded_backwardRecurrence hq hd B b
  let x (n : ℕ) := (r ^ n)⁻¹ • X n
  have hx (n : ℕ) : r ^ n • x n = X n := by
    simp [x, smul_smul, pow_ne_zero n hr]
  refine ⟨x, ‖X‖, fun n ↦ by rw [hx]; exact X.norm_coe_le_norm _, fun n ↦ ?_⟩
  apply (weighted_backwardRecurrence_iff hr d n C ..).mp
  simpa only [hx, B, b, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete] using hX n

omit [CompleteSpace E] in
/-- A geometrically bounded solution of the homogeneous shifted coefficient equation is zero. -/
theorem eq_zero_of_weighted_backwardRecurrence {q r : 𝕜} (hq : ‖q‖ < 1) (hr : r ≠ 0)
    {d : ℕ} (hd : 0 < d) (C : E ≃L[𝕜] E) {x : ℕ → E} {M : ℝ}
    (hx : ∀ n, ‖r ^ n • x n‖ ≤ M)
    (he : ∀ n, q ^ (n + d) • x (n + d) - C (x n) = 0) : x = 0 := by
  let B := (q ^ d / r ^ d) • C.symm.toContinuousLinearMap
  have ht : Tendsto (fun n : ℕ ↦ ‖q‖ ^ n * ‖B‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖B‖
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let y (n : ℕ) := r ^ n • x n
  have hy (n : ℕ) : y n = q ^ n • B (y (n + d)) := by
    simpa [y, B] using (weighted_backwardRecurrence_iff hr d n C (x n) (x (n + d)) 0).2 (he n)
  let Y := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n ↦ y (n + N))
    M fun n ↦ hx (n + N)
  have hY : ‖Y‖ ≤ (1 / 2 : ℝ) * ‖Y‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun n ↦ ?_
    have hnext : ‖y (n + N + d)‖ ≤ ‖Y‖ := by
      simpa only [Y, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
        Nat.add_right_comm n N d] using Y.norm_coe_le_norm (n + d)
    simp only [Y, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
    rw [hy (n + N), norm_smul, norm_pow]
    calc
      _ ≤ ‖q‖ ^ (n + N) * (‖B‖ * ‖Y‖) := by
        gcongr
        exact (B.le_opNorm _).trans (by gcongr)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hN _ (by omega)).le (norm_nonneg _)
  have hY0 : ‖Y‖ = 0 := by have := norm_nonneg Y; linarith
  have htail (n : ℕ) (hn : N ≤ n) : y n = 0 := by
    have := Y.norm_coe_le_norm (n - N)
    rw [hY0, norm_le_zero_iff] at this
    simpa only [Y, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
      Nat.sub_add_cancel hn] using this
  have hall (n : ℕ) : y n = 0 := by
    induction n using (measure fun n : ℕ ↦ N - n).wf.induction with
    | h n ih =>
      by_cases hn : N ≤ n
      · exact htail n hn
      · have hmeasure : N - (n + d) < N - n := by omega
        rw [hy n, ih (n + d) hmeasure, map_zero, smul_zero]
  funext n
  exact (smul_eq_zero.mp (hall n)).resolve_left (pow_ne_zero n hr)

end TauCeti
