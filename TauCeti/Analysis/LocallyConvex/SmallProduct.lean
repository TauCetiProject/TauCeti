/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Infinite products `∏ (1 - b n • A)` with small coefficients

Let `A` be a linear endomorphism of a complete space `W` whose topology is given by a sequence of
seminorms. No continuity of `A` is needed: for each initial vector `w₀` there are positive bounds
`τ n`, depending on the seminorms of the vectors `A ^ k w₀`, such that the partial products of
`∏ (1 - b n • A)` applied to `w₀` converge as soon as `0 < b n ≤ τ n`. The bounds do not depend on
the coefficients chosen earlier, so they can be fixed before the coefficients are constructed.

This is the choice of parameters in the Dixmier–Malliavin factorization, where `W` is the space of
smooth vectors and `A` is the action of an element of the Lie algebra.

## Main results

* `WithSeminorms.exists_pos_forall_exists_tendsto_of_eq_sub_smul`: convergence for small
  coefficients.

## References

* J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), 307–330, Theorem 3.3.
-/

public section

open Filter Finset Topology

namespace WithSeminorms

variable {𝕜 W : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [AddCommGroup W] [Module 𝕜 W]
  [Module ℝ W] [IsScalarTower ℝ 𝕜 W]

/-- For coefficients in `(0, 1]`, a power of `A` applied to the `n`-th partial product is bounded,
in any seminorm, by `2 ^ n` times the sum of the seminorms of the powers of `A` applied to the
initial vector. -/
private theorem seminorm_pow_apply_le {A : W →ₗ[𝕜] W} {b : ℕ → ℝ} (hb : ∀ n, 0 < b n ∧ b n ≤ 1)
    {w : ℕ → W} (hw : ∀ n, w (n + 1) = w n - b n • A (w n)) (p : Seminorm 𝕜 W) (n i : ℕ) :
    p ((A ^ i) (w n)) ≤ 2 ^ n * ∑ k ∈ range (i + n + 1), p ((A ^ k) (w 0)) := by
  induction n generalizing i with
  | zero =>
    simpa using single_le_sum (f := fun k ↦ p ((A ^ k) (w 0))) (fun _ _ ↦ apply_nonneg _ _)
      (self_mem_range_succ i)
  | succ n ih =>
    have hA : (A ^ i) (w (n + 1)) = (A ^ i) (w n) - b n • (A ^ (i + 1)) (w n) := by
      rw [hw, map_sub, pow_succ, mul_apply_eq_comp, LinearMap.map_smul_of_tower]
    have h1 : ∑ k ∈ range (i + n + 1), p ((A ^ k) (w 0)) ≤
        ∑ k ∈ range (i + (n + 1) + 1), p ((A ^ k) (w 0)) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ ↦ apply_nonneg _ _
    have h2 := ih (i + 1)
    rw [show i + 1 + n + 1 = i + (n + 1) + 1 by ring] at h2
    calc p ((A ^ i) (w (n + 1))) ≤ p ((A ^ i) (w n)) + b n * p ((A ^ (i + 1)) (w n)) := by
          rw [hA]
          refine (map_sub_le_add p _ _).trans_eq ?_
          congr 1
          simpa only [Seminorm.coe_restrictScalars, Real.norm_of_nonneg (hb n).1.le] using
            map_smul_eq_mul (p.restrictScalars ℝ) (b n) ((A ^ (i + 1)) (w n))
      _ ≤ 2 ^ n * (∑ k ∈ range (i + (n + 1) + 1), p ((A ^ k) (w 0))) +
          2 ^ n * ∑ k ∈ range (i + (n + 1) + 1), p ((A ^ k) (w 0)) :=
        add_le_add ((ih i).trans (by gcongr))
          ((mul_le_of_le_one_left (apply_nonneg _ _) (hb n).2).trans h2)
      _ = _ := by ring

/-- **Convergence of products `∏ (1 - b n • A)` with small coefficients.** Let `W` be a complete
space whose topology is given by a sequence of seminorms, `A` a linear endomorphism of `W`, not
assumed continuous, and `w₀ : W`. There are positive bounds `τ n` such that for all coefficients
`0 < b n ≤ τ n` the sequence `w 0 = w₀`, `w (n + 1) = (1 - b n • A) (w n)` converges in `W`. -/
theorem exists_pos_forall_exists_tendsto_of_eq_sub_smul [UniformSpace W] [IsUniformAddGroup W]
    [CompleteSpace W] {p : SeminormFamily 𝕜 W ℕ} (hp : WithSeminorms p) (A : W →ₗ[𝕜] W) (w₀ : W) :
    ∃ τ : ℕ → ℝ, (∀ n, 0 < τ n) ∧ ∀ (b : ℕ → ℝ) (w : ℕ → W), (∀ n, 0 < b n ∧ b n ≤ τ n) →
      w 0 = w₀ → (∀ n, w (n + 1) = w n - b n • A (w n)) → ∃ η, Tendsto w atTop (𝓝 η) := by
  let S (n : ℕ) : ℝ := ∑ m ∈ range (n + 1), ∑ k ∈ range (1 + n + 1), p m ((A ^ k) w₀)
  have hS (n : ℕ) : 0 ≤ S n := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ apply_nonneg _ _
  have hpos (n : ℕ) : 0 < 1 + 2 ^ n * S n := by have := hS n; positivity
  refine ⟨fun n ↦ min 1 ((1 / 2) ^ n / (1 + 2 ^ n * S n)),
    fun n ↦ lt_min one_pos (div_pos (by positivity) (hpos n)), fun b w hb h0 hw ↦ ?_⟩
  have hstep {m n : ℕ} (hmn : m ≤ n) : p m (w (n + 1) - w n) ≤ (1 / 2) ^ n := by
    have h1 := seminorm_pow_apply_le (fun n ↦ ⟨(hb n).1, (hb n).2.trans (min_le_left _ _)⟩) hw
      (p m) n 1
    rw [pow_one, h0] at h1
    have h2 : ∑ k ∈ range (1 + n + 1), p m ((A ^ k) w₀) ≤ S n :=
      single_le_sum (f := fun m ↦ ∑ k ∈ range (1 + n + 1), p m ((A ^ k) w₀))
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ apply_nonneg _ _) (mem_range.2 (by omega))
    have h3 : p m (b n • A (w n)) = b n * p m (A (w n)) := by
      simpa only [Seminorm.coe_restrictScalars, Real.norm_of_nonneg (hb n).1.le] using
        map_smul_eq_mul ((p m).restrictScalars ℝ) (b n) (A (w n))
    rw [hw, sub_sub_cancel_left, map_neg_eq_map, h3]
    calc b n * p m (A (w n)) ≤ (1 / 2) ^ n / (1 + 2 ^ n * S n) * (1 + 2 ^ n * S n) := by
          refine mul_le_mul ((hb n).2.trans (min_le_right _ _)) (h1.trans ?_) (apply_nonneg _ _)
            (div_nonneg (by positivity) (hpos n).le)
          have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ n)
          linarith
      _ = (1 / 2) ^ n := div_mul_cancel₀ _ (hpos n).ne'
  have hsum : Summable fun n ↦ w (n + 1) - w n := hp.summable_of_summable_seminorm fun m ↦
    summable_geometric_two.of_norm_bounded_eventually_nat <| (eventually_ge_atTop m).mono
      fun n hn ↦ by simpa only [Real.norm_of_nonneg (apply_nonneg _ _)] using hstep hn
  refine ⟨w 0 + ∑' n, (w (n + 1) - w n), (hsum.hasSum.tendsto_sum_nat.const_add (w 0)).congr
    fun n ↦ ?_⟩
  rw [sum_range_sub, add_sub_cancel]

end WithSeminorms
