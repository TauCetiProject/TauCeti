/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.LargeTree
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.GaltonWatson.PoissonExtinction
import TauCeti.Probability.GaltonWatson.Regeneration

/-!
# Examples: the heights of one large critical tree

Let `ν` be a critical offspring law of finite variance `σ² > 0`, let `S` be the walk of a sequence
of independent letters of law `ν` and `H` its height process. Conditionally on `S` being nonnegative
before time `n`, which means that the first tree has at least `n` vertices, `H` is close to
`(2 / σ²) S` at scale `√n`, over the whole tree.

* For geometric offspring of parameter `½`, of variance `2`, the heights are close to the walk
  itself. For Poisson offspring of mean `1`, of variance `1`, they are close to twice the walk.
* The same holds for `n` independent letters, instead of an infinite sequence.
* For the point mass at `1`, which has mean `1` and variance `0`, the walk is `0` and the vertex `k`
  has height `k`: the estimate fails, so the hypothesis on the variance cannot be dropped.
* For the tree conditioned to have exactly `n` vertices and its vertices `k ≤ a n`, with `a < 1`,
  the estimate is deduced from the one for the forest, which is a hypothesis of the example.
-/

public section

open Filter Finset MeasureTheory Measure ProbabilityTheory TauCeti
open TauCeti.Probability
open unitInterval (half)
open scoped ENNReal Topology

namespace TauCeti.Examples.GaltonWatsonLargeTree

open GaltonWatsonLocalLimit

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- Geometric offspring of parameter `½`: for a tree with at least `n` vertices, the heights are
close to the walk itself, over the whole tree. -/
example {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (infinitePi fun _ : ℕ ↦ geometricMeasure half)[|{x | ∀ j < n, 0 ≤ forestWalk x j}]
        {x | ∃ k, (∀ j ≤ k, 0 ≤ forestWalk x j) ∧
          ε * √n < |(forestHeight x k : ℝ) - forestWalk x k|}) atTop (𝓝 0) := by
  simpa [variance_geometricMeasure_half] using
    tendsto_cond_exists_forall_nonneg_lt_abs_forestHeight_sub offspringMean_geometricMeasure_half
      (by rw [variance_geometricMeasure_half]; exact two_pos) hε

/-- Poisson offspring of mean `1`: for a tree with at least `n` vertices, the heights are close to
twice the walk, over the whole tree. -/
example {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (infinitePi fun _ : ℕ ↦ poissonMeasure 1)[|{x | ∀ j < n, 0 ≤ forestWalk x j}]
        {x | ∃ k, (∀ j ≤ k, 0 ≤ forestWalk x j) ∧
          ε * √n < |(forestHeight x k : ℝ) - 2 * forestWalk x k|}) atTop (𝓝 0) := by
  simpa [variance_natCast_poissonMeasure] using
    tendsto_cond_exists_forall_nonneg_lt_abs_forestHeight_sub
      (ν := poissonMeasure 1) (by simp [offspringMean_poissonMeasure])
      (by simp [variance_natCast_poissonMeasure]) hε

/-- Geometric offspring of parameter `½`: for `n` independent letters whose Łukasiewicz path is
conditioned to be nonnegative before time `n`, the heights are close to this path. -/
example {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ geometricMeasure half)[|{w | ∀ k < n,
        0 ≤ (List.ofFn w).lukasiewiczPath k}] {w | ∃ k < n, ε * √n <
          |(forestHeight (fun j ↦ (List.ofFn w).getD j 0) k : ℝ) -
            (List.ofFn w).lukasiewiczPath k|}) atTop (𝓝 0) := by
  simpa only [variance_geometricMeasure_half, div_self (two_ne_zero' ℝ), one_mul] using
    tendsto_cond_pi_exists_lt_abs_forestHeight_sub offspringMean_geometricMeasure_half
      (by rw [variance_geometricMeasure_half]; exact two_pos) hε

/-- For the offspring law `δ₁`, critical but of variance `0`, the walk is `0` and the vertex `k` has
height `k`, so the estimate fails for every constant in place of `2 / σ²`. -/
example (c : ℝ) : ¬ Tendsto (fun n : ℕ ↦
    (infinitePi fun _ : ℕ ↦ dirac 1)[|{x | ∀ j < n, 0 ≤ forestWalk x j}]
      {x | ∃ k < n, √n < |(forestHeight x k : ℝ) - c * forestWalk x k|}) atTop (𝓝 0) := by
  intro h
  have hwalk (k : ℕ) : forestWalk (fun _ ↦ 1) k = 0 := by simp [forestWalk_eq_sum]
  have hheight (k : ℕ) : forestHeight (fun _ ↦ 1) k = k :=
    forestHeight_eq_self_iff.2 (by simp)
  rw [infinitePi_dirac] at h
  refine zero_ne_one (tendsto_nhds_unique (h.congr' ?_) tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop 3] with n hn
  -- The vertex `n - 1` has height `n - 1`, which is larger than `√n`.
  have hlt : √(n : ℝ) < (n - 1 : ℕ) := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_sub (by omega), Nat.cast_one, Real.sqrt_lt' (by linarith)]
    nlinarith
  rw [cond_apply measurableSet_setOf_forall_lt_le_forestWalk, dirac_apply_of_mem,
    dirac_apply_of_mem]
  · simp
  · exact ⟨by simp [hwalk], n - 1, by omega, by simpa [hwalk, hheight] using hlt⟩
  · simp [hwalk]

/-- If the height process of the forest is close to `(2 / σ²) (S - I)` before time `2 n`, at scale
`√n` and in probability, then the height function of the tree conditioned to have `n` vertices is
close to `2 / σ²` times its Łukasiewicz path up to time `a n`, for `a < 1`. -/
example (hcrit : ν.offspringMean = 1) (hσ : Var[fun k : ℕ ↦ (k : ℝ); ν] ≠ 0) {a ε : ℝ}
    (ha : a < 1)
    (hforest : Tendsto (fun n : ℕ ↦ infinitePi (fun _ : ℕ ↦ ν) {x | ∃ k < 2 * n,
      ε * √n < |forestHeight x k - 2 / Var[fun k : ℕ ↦ (k : ℝ); ν] *
        (forestWalk x k - (range (k + 1)).inf' nonempty_range_add_one (forestWalk x))|})
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ν.sizeConditionedLaw n {t | ∃ k : ℕ, (k : ℝ) ≤ a * n ∧ ε * √n <
      |(t.heights.getD k 0 : ℝ) - 2 / Var[fun k : ℕ ↦ (k : ℝ); ν] * t.degrees.lukasiewiczPath k|})
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_sizeConditionedLaw_heights_sub_le hcrit
    (memLp_two_of_variance_ne_zero .of_discrete hσ) ha
  have h := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) hforest (.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun n ↦ hC n _ _

end TauCeti.Examples.GaltonWatsonLargeTree
