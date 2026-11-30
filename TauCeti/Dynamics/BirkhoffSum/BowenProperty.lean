/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Algebra.Order.Field.GeomSum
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
    (∀ j < n, dist (f^[j] x) (f^[j] y) ≤ ε) →
      |birkhoffSum f φ n x - birkhoffSum f φ n y| ≤ K

/-- The defining property of `HasBowenProperty`, for use in importing modules, which do not see
the unexposed body of the definition. -/
theorem hasBowenProperty_iff {f : X → X} {φ : X → ℝ} :
    HasBowenProperty f φ ↔ ∃ ε > 0, ∃ K ≥ 0, ∀ (n : ℕ) ⦃x y : X⦄,
      (∀ j < n, dist (f^[j] x) (f^[j] y) ≤ ε) →
        |birkhoffSum f φ n x - birkhoffSum f φ n y| ≤ K :=
  Iff.rfl

/-- A constant observable has the Bowen property. -/
theorem hasBowenProperty_const (f : X → X) (c : ℝ) : HasBowenProperty f fun _ ↦ c :=
  ⟨1, one_pos, 0, le_rfl, fun n x y _ ↦ by simp⟩

namespace HasBowenProperty

variable {f : X → X} {φ ψ : X → ℝ}

/-- The sum of two observables with the Bowen property has the Bowen property. -/
theorem add (hφ : HasBowenProperty f φ) (hψ : HasBowenProperty f ψ) :
    HasBowenProperty f (φ + ψ) := by
  obtain ⟨ε₁, hε₁, K₁, hK₁, h₁⟩ := hφ
  obtain ⟨ε₂, hε₂, K₂, hK₂, h₂⟩ := hψ
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, K₁ + K₂, add_nonneg hK₁ hK₂, fun n x y hxy ↦ ?_⟩
  rw [birkhoffSum_add_apply, birkhoffSum_add_apply, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h₁ n fun j hj ↦ (hxy j hj).trans (min_le_left _ _))
    (h₂ n fun j hj ↦ (hxy j hj).trans (min_le_right _ _)))

/-- The negation of an observable with the Bowen property has the Bowen property. -/
theorem neg (hφ : HasBowenProperty f φ) : HasBowenProperty f (-φ) := by
  obtain ⟨ε, hε, K, hK, h⟩ := hφ
  refine ⟨ε, hε, K, hK, fun n x y hxy ↦ ?_⟩
  rw [birkhoffSum_neg_apply, birkhoffSum_neg_apply, neg_sub_neg, abs_sub_comm]
  exact h n hxy

/-- The difference of two observables with the Bowen property has the Bowen property. -/
theorem sub (hφ : HasBowenProperty f φ) (hψ : HasBowenProperty f ψ) :
    HasBowenProperty f (φ - ψ) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- A scalar multiple of an observable with the Bowen property has the Bowen property. -/
theorem const_smul (hφ : HasBowenProperty f φ) (c : ℝ) : HasBowenProperty f (c • φ) := by
  obtain ⟨ε, hε, K, hK, h⟩ := hφ
  refine ⟨ε, hε, |c| * K, mul_nonneg (abs_nonneg c) hK, fun n x y hxy ↦ ?_⟩
  simp only [birkhoffSum, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h n hxy) (abs_nonneg c)

end HasBowenProperty

end TauCeti

namespace HolderWith

open Function Finset TauCeti
open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X]

/-- Forward and backward geometric tracking of two orbit segments by a third
gives a bound for the difference of a Hölder observable's Birkhoff sums. -/
theorem abs_birkhoffSum_sub_le_of_geometric_tracking {f : X → X} {φ : X → ℝ}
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
    rw [Real.mul_rpow hB (pow_nonneg hr₀ _), ← Real.rpow_pow_comm hr₀, mul_assoc]
  have hsum : (∑ j ∈ range n, q ^ j) ≤ (1 - q)⁻¹ := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hq₀ hq₁
    rwa [← range_eq_Ico, pow_zero, one_div] at this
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

/-- A Hölder observable has the Bowen property when every pair of `ε`-close orbit segments
is tracked by a third orbit with geometric forward and backward errors. -/
theorem hasBowenProperty_of_geometric_tracking {f : X → X} {φ : X → ℝ}
    {C θ : ℝ≥0} (hφ : HolderWith C θ φ) (hθ : 0 < (θ : ℝ))
    {B r ε : ℝ} (hB : 0 ≤ B) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hε : 0 < ε)
    (htrack : ∀ (n : ℕ) ⦃x y : X⦄, (∀ j < n, dist (f^[j] x) (f^[j] y) ≤ ε) →
      ∃ z, (∀ j < n, dist (f^[j] x) (f^[j] z) ≤ B * r ^ j) ∧
        ∀ j < n, dist (f^[j] z) (f^[j] y) ≤ B * r ^ (n - 1 - j)) :
    HasBowenProperty f φ := by
  have hq : 0 < 1 - r ^ (θ : ℝ) := sub_pos.2 (Real.rpow_lt_one hr₀ hr₁ hθ)
  refine ⟨ε, hε, 2 * C * B ^ (θ : ℝ) / (1 - r ^ (θ : ℝ)), by positivity, fun n x y hxy ↦ ?_⟩
  obtain ⟨z, hx, hy⟩ := htrack n hxy
  exact hφ.abs_birkhoffSum_sub_le_of_geometric_tracking hθ hB hr₀ hr₁ n hx hy

/-- A Hölder observable has the Bowen property for a Lipschitz map with constant below one. -/
theorem hasBowenProperty_of_lipschitzWith_of_lt_one {f : X → X} {φ : X → ℝ}
    {C θ K : ℝ≥0} (hφ : HolderWith C θ φ) (hθ : 0 < (θ : ℝ))
    (hf : LipschitzWith K f) (hK : K < 1) :
    HasBowenProperty f φ := by
  refine hφ.hasBowenProperty_of_geometric_tracking hθ zero_le_one K.coe_nonneg hK one_pos
    fun n x y hxy ↦ ⟨y, fun j hj ↦ ?_, fun j _ ↦ ?_⟩
  · have h₀ := hxy 0 (by omega)
    simp only [iterate_zero, id_eq] at h₀
    calc dist (f^[j] x) (f^[j] y) ≤ (K : ℝ) ^ j * dist x y := by
          simpa using (hf.iterate j).dist_le_mul x y
      _ ≤ 1 * (K : ℝ) ^ j := by rw [one_mul]; exact mul_le_of_le_one_right (by positivity) h₀
  · rw [dist_self]
    positivity

end HolderWith
