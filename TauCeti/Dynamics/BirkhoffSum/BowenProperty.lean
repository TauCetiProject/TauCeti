/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bowen property of observables

An observable has the Bowen property when sufficiently close finite orbit segments
have uniformly bounded differences of their Birkhoff sums. A Hölder observable has a
uniform distortion bound whenever a third orbit tracks one segment with geometric
forward error and the other with geometric backward error.

## References

* R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*,
  Lecture Notes in Mathematics, vol. 470, Springer, 1975, Chapter 1.
-/

public section

namespace TauCeti

open Function Finset
open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X]

/-- Uniformly bounded variation of Birkhoff sums along close orbit segments. -/
def HasBowenProperty (f : X → X) (φ : X → ℝ) : Prop :=
  ∃ ε > 0, ∃ K ≥ 0, ∀ (n : ℕ) ⦃x y : X⦄,
    (∀ j < n, dist (f^[j] x) (f^[j] y) < ε) →
      |birkhoffSum f φ n x - birkhoffSum f φ n y| ≤ K

theorem hasBowenProperty_iff {f : X → X} {φ : X → ℝ} :
    HasBowenProperty f φ ↔
      ∃ ε > 0, ∃ K ≥ 0, ∀ (n : ℕ) ⦃x y : X⦄,
        (∀ j < n, dist (f^[j] x) (f^[j] y) < ε) →
          |birkhoffSum f φ n x - birkhoffSum f φ n y| ≤ K :=
  (Iff.rfl)

/-- Forward and backward geometric tracking of two orbit segments by a third
gives a bound for the difference of a Hölder observable's Birkhoff sums. -/
theorem abs_birkhoffSum_sub_le_of_holder_of_geometric_tracking {f : X → X} {φ : X → ℝ}
    {C θ : ℝ≥0} (hφ : HolderWith C θ φ) (hθ : 0 < (θ : ℝ))
    {B r : ℝ} (hB : 0 ≤ B) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (n : ℕ) {x y z : X}
    (hx : ∀ j < n, dist (f^[j] x) (f^[j] z) ≤ B * r ^ j)
    (hy : ∀ j < n, dist (f^[j] z) (f^[j] y) ≤ B * r ^ (n - 1 - j)) :
    |birkhoffSum f φ n x - birkhoffSum f φ n y| ≤
      2 * (C : ℝ) * B ^ (θ : ℝ) / (1 - r ^ (θ : ℝ)) := by
  let q := r ^ (θ : ℝ)
  let A := (C : ℝ) * B ^ (θ : ℝ)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg hr₀ _
  have hq₁ : q < 1 := Real.rpow_lt_one hr₀ hr₁ hθ
  have hA : 0 ≤ A := mul_nonneg C.coe_nonneg (Real.rpow_nonneg hB _)
  have hpow (j : ℕ) : (C : ℝ) * (B * r ^ j) ^ (θ : ℝ) = A * q ^ j := by
    rw [Real.mul_rpow hB (pow_nonneg hr₀ _), ← Real.rpow_natCast_mul hr₀,
      mul_comm (j : ℝ), Real.rpow_mul_natCast hr₀, mul_assoc]
  have hsum : (∑ j ∈ range n, q ^ j) ≤ (1 - q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq₀ hq₁]
    exact (summable_geometric_of_lt_one hq₀ hq₁).sum_le_tsum _ (fun _ _ ↦ pow_nonneg hq₀ _)
  rw [birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range n, |φ (f^[j] x) - φ (f^[j] y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range n, (A * q ^ j + A * q ^ (n - 1 - j)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hk := mem_range.mp hj
      rw [← Real.dist_eq, ← hpow j, ← hpow (n - 1 - j)]
      exact (dist_triangle _ (φ (f^[j] z)) _).trans
        (add_le_add (hφ.dist_le_of_le (hx j hk)) (hφ.dist_le_of_le (hy j hk)))
    _ = 2 * (A * ∑ j ∈ range n, q ^ j) := by
      rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun j ↦ A * q ^ j) n,
        ← Finset.mul_sum, two_mul]
    _ ≤ 2 * (A * (1 - q)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hA) (by norm_num)
    _ = _ := by rw [div_eq_mul_inv]; dsimp only [A, q]; ring

end TauCeti
