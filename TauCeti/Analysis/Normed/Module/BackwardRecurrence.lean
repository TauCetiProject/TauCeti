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
theorem existsUnique_bounded_backward_tail {q : 𝕜} (hq : ‖q‖ < 1)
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
theorem existsUnique_bounded_backward {q : 𝕜} (hq : ‖q‖ < 1)
    {d : ℕ} (hd : 0 < d) (B : E →L[𝕜] E) (b : ℕ →ᵇ E) :
    ∃! x : ℕ →ᵇ E, ∀ n, x n = q ^ n • B (x (n + d)) + b n := by
  obtain ⟨N, tail, ht, hu⟩ := existsUnique_bounded_backward_tail hq d B b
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
  have hX (n : ℕ) : X n = q ^ n • B (X (n + d)) + b n :=
    extendBackward_eq q d hd B b N tail ht n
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

end TauCeti
