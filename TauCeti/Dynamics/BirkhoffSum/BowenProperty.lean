/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Dynamics.TopologicalEntropy.DynamicalEntourage
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import TauCeti.Dynamics.BirkhoffSum.Basic

/-!
# Bowen property of observables

An observable has the Bowen property when sufficiently close finite orbit segments
have uniformly bounded differences of their Birkhoff sums. The property is closed under the
linear operations and invariant under adding a bounded coboundary `ψ ∘ f - ψ` and a constant.
Two Birkhoff sums differ by a bounded amount when their summands get geometrically closer towards
the end of the orbit segment, or towards both ends. A Hölder observable has a uniform distortion
bound whenever two orbit segments are exponentially close towards both ends, or a third orbit
tracks one segment with geometric forward error and the other with geometric backward error.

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

/-- The Bowen property in terms of the closed dynamical entourages
`Dynamics.dynEntourage f {p | dist p.1 p.2 ≤ ε} n` used by the pressure API. -/
theorem hasBowenProperty_iff_dynEntourage {f : X → X} {φ : X → ℝ} :
    HasBowenProperty f φ ↔ ∃ ε > 0, ∃ K ≥ 0, ∀ (n : ℕ) ⦃x y : X⦄,
      (x, y) ∈ Dynamics.dynEntourage f {p | dist p.1 p.2 ≤ ε} n →
        |birkhoffSum f φ n x - birkhoffSum f φ n y| ≤ K := by
  simp only [Dynamics.mem_dynEntourage, Set.mem_ofPred_eq]
  rfl

/-- A constant observable has the Bowen property. -/
@[simp]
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
  simp only [birkhoffSum_smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h n hxy) (abs_nonneg c)

end HasBowenProperty

section

variable {f : X → X} {φ : X → ℝ}

/-- An observable has the Bowen property if and only if its negation does. -/
@[simp]
theorem hasBowenProperty_neg_iff : HasBowenProperty f (-φ) ↔ HasBowenProperty f φ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, HasBowenProperty.neg⟩

/-- A bounded coboundary `ψ ∘ f - ψ` has the Bowen property. -/
theorem hasBowenProperty_comp_sub_self {ψ : X → ℝ} {M : ℝ} (hψ : ∀ x, |ψ x| ≤ M) :
    HasBowenProperty f (ψ ∘ f - ψ) := by
  refine ⟨1, one_pos, 4 * |M|, by positivity, fun n x y _ ↦ ?_⟩
  have h (z : X) := abs_le.mp ((hψ z).trans (le_abs_self M))
  rw [birkhoffSum_comp_sub_self_apply, birkhoffSum_comp_sub_self_apply, abs_le]
  obtain ⟨h₁, h₂⟩ := h (f^[n] x)
  obtain ⟨h₃, h₄⟩ := h x
  obtain ⟨h₅, h₆⟩ := h (f^[n] y)
  obtain ⟨h₇, h₈⟩ := h y
  constructor <;> linarith

/-- Adding a bounded coboundary `ψ ∘ f - ψ` and a constant does not change the Bowen
property. -/
theorem hasBowenProperty_add_comp_sub_self_add_const_iff {ψ : X → ℝ} {M : ℝ}
    (hψ : ∀ x, |ψ x| ≤ M) (c : ℝ) :
    HasBowenProperty f (φ + (ψ ∘ f - ψ) + fun _ ↦ c) ↔ HasBowenProperty f φ := by
  have hg := (hasBowenProperty_comp_sub_self (f := f) hψ).add (hasBowenProperty_const f c)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [add_assoc, add_sub_cancel_right] using h.sub hg
  · simpa only [add_assoc] using h.add hg

end

/-- Two Birkhoff sums differ by at most the sum of bounds for the differences of their summands. -/
private theorem abs_birkhoffSum_sub_le_sum {α : Type*} {f : α → α} {φ : α → ℝ} {g : ℕ → ℝ} {n : ℕ}
    {x y : α} (h : ∀ j < n, |φ (f^[j] x) - φ (f^[j] y)| ≤ g j) :
    |birkhoffSum f φ n x - birkhoffSum f φ n y| ≤ ∑ j ∈ range n, g j := by
  rw [← Real.dist_eq]
  exact (dist_birkhoffSum_birkhoffSum_le f φ n x y).trans
    (Finset.sum_le_sum fun j hj ↦ (Real.dist_eq _ _).trans_le (h j (mem_range.mp hj)))

/-- A partial sum of a geometric series with nonnegative terms is at most the full sum. -/
private theorem sum_range_mul_pow_le {A q : ℝ} (hA : 0 ≤ A) (hq₀ : 0 ≤ q) (hq₁ : q < 1) (n : ℕ) :
    ∑ j ∈ range n, A * q ^ j ≤ A / (1 - q) := by
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hq₀ hq₁
  rw [← range_eq_Ico, pow_zero, one_div] at h
  rw [← Finset.mul_sum, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left h hA

/-- Two Birkhoff sums differ by at most `A / (1 - q)` when, for `0 ≤ q < 1`, their summands at
each time `j < n` differ by at most `A * q ^ (n - 1 - j)`. -/
theorem abs_birkhoffSum_sub_le_of_abs_sub_le_pow_sub {α : Type*} {f : α → α} {φ : α → ℝ}
    {A q : ℝ} (hA : 0 ≤ A) (hq₀ : 0 ≤ q) (hq₁ : q < 1) {n : ℕ} {x y : α}
    (h : ∀ j < n, |φ (f^[j] x) - φ (f^[j] y)| ≤ A * q ^ (n - 1 - j)) :
    |birkhoffSum f φ n x - birkhoffSum f φ n y| ≤ A / (1 - q) := by
  refine (abs_birkhoffSum_sub_le_sum h).trans ?_
  rw [Finset.sum_range_reflect (fun j ↦ A * q ^ j) n]
  exact sum_range_mul_pow_le hA hq₀ hq₁ n

/-- Two Birkhoff sums differ by at most `2 * A / (1 - q)` when, for `0 ≤ q < 1`, their summands
at each time `j < n` differ by at most `A * q ^ j + A * q ^ (n - 1 - j)`. -/
theorem abs_birkhoffSum_sub_le_of_abs_sub_le_geom {α : Type*} {f : α → α} {φ : α → ℝ} {A q : ℝ}
    (hA : 0 ≤ A) (hq₀ : 0 ≤ q) (hq₁ : q < 1) {n : ℕ} {x y : α}
    (h : ∀ j < n, |φ (f^[j] x) - φ (f^[j] y)| ≤ A * q ^ j + A * q ^ (n - 1 - j)) :
    |birkhoffSum f φ n x - birkhoffSum f φ n y| ≤ 2 * A / (1 - q) := by
  refine (abs_birkhoffSum_sub_le_sum h).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun j ↦ A * q ^ j) n, ← two_mul,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sum_range_mul_pow_le hA hq₀ hq₁ n) zero_le_two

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
  have hpow (j : ℕ) :
      (C : ℝ) * (B * r ^ j) ^ (θ : ℝ) = C * B ^ (θ : ℝ) * (r ^ (θ : ℝ)) ^ j := by
    rw [Real.mul_rpow hB (pow_nonneg hr₀ _), ← Real.rpow_pow_comm hr₀, mul_assoc]
  refine (abs_birkhoffSum_sub_le_of_abs_sub_le_geom (A := C * B ^ (θ : ℝ)) (by positivity)
    (Real.rpow_nonneg hr₀ _) (Real.rpow_lt_one hr₀ hr₁ hθ) fun j hj ↦ ?_).trans_eq (by ring)
  rw [← Real.dist_eq, ← hpow, ← hpow]
  exact (dist_triangle _ (φ (f^[j] z)) _).trans
    (add_le_add (hφ.dist_le_of_le (hx j hj)) (hφ.dist_le_of_le (hy j hj)))

/-- Two orbit segments that are exponentially close towards both ends give a bound for the
difference of a Hölder observable's Birkhoff sums. -/
theorem abs_birkhoffSum_sub_le_of_dist_le_pow_min {f : X → X} {φ : X → ℝ}
    {C θ : ℝ≥0} (hφ : HolderWith C θ φ) (hθ : 0 < (θ : ℝ))
    {B r : ℝ} (hB : 0 ≤ B) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (n : ℕ) {x y : X}
    (hxy : ∀ j < n, dist (f^[j] x) (f^[j] y) ≤ B * r ^ min j (n - 1 - j)) :
    |birkhoffSum f φ n x - birkhoffSum f φ n y| ≤
      2 * (C : ℝ) * B ^ (θ : ℝ) / (1 - r ^ (θ : ℝ)) := by
  have hq₀ : 0 ≤ r ^ (θ : ℝ) := Real.rpow_nonneg hr₀ _
  refine (abs_birkhoffSum_sub_le_of_abs_sub_le_geom (A := C * B ^ (θ : ℝ)) (by positivity) hq₀
    (Real.rpow_lt_one hr₀ hr₁ hθ) fun j hj ↦ ?_).trans_eq (by ring)
  rw [← Real.dist_eq]
  refine (hφ.dist_le_of_le (hxy j hj)).trans ?_
  rw [Real.mul_rpow hB (pow_nonneg hr₀ _), ← Real.rpow_pow_comm hr₀, ← mul_assoc]
  rcases min_choice j (n - 1 - j) with h | h <;> rw [h]
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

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

/-- A Hölder observable has the Bowen property when `ε`-closeness of orbit segments forces
them to be exponentially close towards both ends. -/
theorem hasBowenProperty_of_dist_le_pow_min {f : X → X} {φ : X → ℝ}
    {C θ : ℝ≥0} (hφ : HolderWith C θ φ) (hθ : 0 < (θ : ℝ))
    {B r ε : ℝ} (hB : 0 ≤ B) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hε : 0 < ε)
    (hclose : ∀ (n : ℕ) ⦃x y : X⦄, (∀ j < n, dist (f^[j] x) (f^[j] y) ≤ ε) →
      ∀ j < n, dist (f^[j] x) (f^[j] y) ≤ B * r ^ min j (n - 1 - j)) :
    HasBowenProperty f φ := by
  have hq : 0 < 1 - r ^ (θ : ℝ) := sub_pos.2 (Real.rpow_lt_one hr₀ hr₁ hθ)
  exact ⟨ε, hε, 2 * C * B ^ (θ : ℝ) / (1 - r ^ (θ : ℝ)), by positivity, fun n x y hxy ↦
    hφ.abs_birkhoffSum_sub_le_of_dist_le_pow_min hθ hB hr₀ hr₁ n (hclose n hxy)⟩

/-- A Hölder observable has the Bowen property for a Lipschitz map with constant below one. -/
theorem hasBowenProperty_of_lipschitzWith_of_lt_one {f : X → X} {φ : X → ℝ}
    {C θ K : ℝ≥0} (hφ : HolderWith C θ φ) (hθ : 0 < (θ : ℝ))
    (hf : LipschitzWith K f) (hK : K < 1) :
    HasBowenProperty f φ := by
  refine hφ.hasBowenProperty_of_geometric_tracking hθ zero_le_one K.coe_nonneg hK one_pos
    fun n x y hxy ↦ ⟨y, fun j hj ↦ ?_, fun j _ ↦ ?_⟩
  · have h₀ := hxy 0 (by omega)
    simp only [iterate_zero, id_eq] at h₀
    simpa only [NNReal.coe_pow, mul_one, one_mul] using (hf.iterate j).dist_le_mul_of_le h₀
  · rw [dist_self]
    positivity

end HolderWith
