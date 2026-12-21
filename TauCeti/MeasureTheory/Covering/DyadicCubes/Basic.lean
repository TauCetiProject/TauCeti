/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Dyadic systems on pseudometric measure spaces

A **dyadic system** (`TauCeti.DyadicSystem`) on a pseudometric measurable space `(X, d, μ)`
consists of a scale parameter `δ ∈ (0, 1)`, geometric constants `0 < c₀ ≤ C₀`, small-boundary
parameters `κ > 0` and `Cbd ≥ 0`, and for every level `k : ℤ` a countable set of centres
`centers k` indexing a measurable partition `cube k` of `X` such that:

* `B(z, c₀ δᵏ) ⊆ cube k z ⊆ B(z, C₀ δᵏ)` for every `z ∈ centers k`,
* each cube at level `k + 1` lies in its parent cube at level `k` (`cube_subset_parent`), and
* every cube satisfies Christ's small-boundary estimate
  `μ {x ∈ Q | infEDist x Qᶜ ≤ t δᵏ} ≤ Cbd t ^ κ μ(Q)` for `0 < t ≤ 1`.

## Main results

* `TauCeti.DyadicSystem`: structure packaging a dyadic system on `(X, d, μ)`.
* `TauCeti.DyadicSystem.partition`, `TauCeti.DyadicSystem.centerOf`: the level-`k` indexed
  partition and the unique centre whose cube contains a given point.
* `TauCeti.DyadicSystem.mem_cube_iff_eq_centerOf`: uniqueness of the level-`k` cube containing a
  given point.
* `TauCeti.DyadicSystem.parent_eq_centerOf`, `TauCeti.DyadicSystem.parent_centerOf`:
  characterization of `parent` in terms of `centerOf`.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal

/-- A **dyadic system** on a pseudometric measurable space `(X, d, μ)` in the sense of Christ
(1990) and Hytönen–Kairema (2012): for each level `k : ℤ`, a countable measurable partition of `X`
into nested cubes comparable to balls of radius `δ ^ k` with small boundaries. -/
structure DyadicSystem (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X) where
  /-- The scale parameter `δ ∈ (0, 1)`. -/
  δ : ℝ
  /-- The inner ball radius constant `c₀ > 0`. -/
  c₀ : ℝ
  /-- The outer ball radius constant `C₀ ≥ c₀`. -/
  C₀ : ℝ
  /-- The small-boundary exponent `κ > 0`. -/
  κ : ℝ
  /-- The small-boundary constant `Cbd ≥ 0`. -/
  Cbd : ℝ
  /-- Positivity of the scale parameter `δ`. -/
  δ_pos : 0 < δ
  /-- Strict upper bound `δ < 1`. -/
  δ_lt_one : δ < 1
  /-- Positivity of the inner radius constant `c₀`. -/
  c₀_pos : 0 < c₀
  /-- The inner radius constant is at most the outer radius constant `C₀`. -/
  c₀_le_C₀ : c₀ ≤ C₀
  /-- Positivity of the small-boundary exponent `κ`. -/
  κ_pos : 0 < κ
  /-- Nonnegativity of the small-boundary constant `Cbd`. -/
  Cbd_nonneg : 0 ≤ Cbd
  /-- The set of cube centres at level `k : ℤ`. -/
  centers : ℤ → Set X
  /-- Each level has countably many cube centres. -/
  countable_centers : ∀ k, (centers k).Countable
  /-- The dyadic cube at level `k` with centre `z`. -/
  cube : ∀ k, centers k → Set X
  /-- Every dyadic cube is measurable. -/
  measurableSet_cube : ∀ k z, MeasurableSet (cube k z)
  /-- Cubes at the same level are pairwise disjoint. -/
  pairwiseDisjoint_cube : ∀ k, Pairwise (Function.onFun Disjoint (cube k))
  /-- Cubes at each level cover `X`. -/
  iUnion_cube : ∀ k, ⋃ z, cube k z = univ
  /-- Inner ball inclusion `B(z, c₀ δ ^ k) ⊆ Q(k, z)`. -/
  ball_subset_cube : ∀ k z, ball z.val (c₀ * δ ^ k) ⊆ cube k z
  /-- Outer ball inclusion `Q(k, z) ⊆ B(z, C₀ δ ^ k)`. -/
  cube_subset_ball : ∀ k z, cube k z ⊆ ball z.val (C₀ * δ ^ k)
  /-- The parent centre at level `k` of a centre at level `k + 1`. -/
  parent : ∀ k, centers (k + 1) → centers k
  /-- Each cube at level `k + 1` is contained in its parent cube at level `k`. -/
  cube_subset_parent : ∀ k w, cube (k + 1) w ⊆ cube k (parent k w)
  /-- Christ's small-boundary estimate: for `Q ∈ 𝒟_k` and `0 < t ≤ 1`,
  `μ({x ∈ Q | infEDist x Qᶜ ≤ t δᵏ}) ≤ Cbd t ^ κ μ(Q)`. -/
  small_boundary : ∀ k z {t : ℝ}, 0 < t → t ≤ 1 →
    μ {x ∈ cube k z | Metric.infEDist x (cube k z)ᶜ ≤ ENNReal.ofReal (t * δ ^ k)} ≤
      ENNReal.ofReal (Cbd * t ^ κ) * μ (cube k z)

namespace DyadicSystem

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
variable (𝒟 : DyadicSystem X μ)

/-- `0 < C₀`. -/
theorem C₀_pos : 0 < 𝒟.C₀ := 𝒟.c₀_pos.trans_le 𝒟.c₀_le_C₀

/-- `0 < δ ^ k` for every `k : ℤ`. -/
theorem δ_zpow_pos (k : ℤ) : 0 < 𝒟.δ ^ k := zpow_pos 𝒟.δ_pos k

/-- Every cube contains its centre. -/
@[simp]
theorem center_mem_cube (k : ℤ) (z : 𝒟.centers k) : z.val ∈ 𝒟.cube k z :=
  𝒟.ball_subset_cube k z (mem_ball_self (mul_pos 𝒟.c₀_pos (𝒟.δ_zpow_pos k)))

/-- The cubes at level `k` form an indexed partition of `X`, indexed by the level-`k` centres. -/
noncomputable def partition (k : ℤ) : IndexedPartition (𝒟.cube k) :=
  .mk' _ (𝒟.pairwiseDisjoint_cube k) (fun z ↦ ⟨_, 𝒟.center_mem_cube k z⟩)
    (iUnion_eq_univ_iff.1 (𝒟.iUnion_cube k))

/-- The unique centre at level `k` whose cube contains `x`: the index of `x` in
`TauCeti.DyadicSystem.partition`. -/
noncomputable def centerOf (k : ℤ) (x : X) : 𝒟.centers k :=
  (𝒟.partition k).index x

/-- The index of `x` in `partition k` is `centerOf k x`. -/
@[simp]
theorem partition_index (k : ℤ) (x : X) : (𝒟.partition k).index x = 𝒟.centerOf k x := (rfl)

/-- Every point belongs to the cube of its `centerOf`. -/
@[simp]
theorem mem_cube_centerOf (k : ℤ) (x : X) : x ∈ 𝒟.cube k (𝒟.centerOf k x) :=
  (𝒟.partition k).mem_index x

/-- Uniqueness of `centerOf`: `x ∈ cube k z ↔ z = centerOf k x`. -/
theorem mem_cube_iff_eq_centerOf {k : ℤ} {x : X} {z : 𝒟.centers k} :
    x ∈ 𝒟.cube k z ↔ z = 𝒟.centerOf k x :=
  (𝒟.partition k).mem_iff_index_eq.trans eq_comm

/-- The level-`k` centre of `z.val` is `z` itself. -/
@[simp]
theorem centerOf_center (k : ℤ) (z : 𝒟.centers k) : 𝒟.centerOf k z.val = z :=
  (𝒟.mem_cube_iff_eq_centerOf.1 (𝒟.center_mem_cube k z)).symm

/-- The parent of `w` is the level-`k` centre whose cube contains `w.val`. -/
theorem parent_eq_centerOf (k : ℤ) (w : 𝒟.centers (k + 1)) :
    𝒟.parent k w = 𝒟.centerOf k w.val :=
  𝒟.mem_cube_iff_eq_centerOf.1 (𝒟.cube_subset_parent k w (𝒟.center_mem_cube (k + 1) w))

/-- The parent of the level-`(k + 1)` centre of `x` is the level-`k` centre of `x`. -/
@[simp]
theorem parent_centerOf (k : ℤ) (x : X) :
    𝒟.parent k (𝒟.centerOf (k + 1) x) = 𝒟.centerOf k x :=
  𝒟.mem_cube_iff_eq_centerOf.1 (𝒟.cube_subset_parent k _ (𝒟.mem_cube_centerOf (k + 1) x))

end DyadicSystem

end TauCeti
