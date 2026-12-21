/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
public import TauCeti.MeasureTheory.Measure.Doubling
public import Mathlib.Order.Setoid.Partition
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-!
# Dyadic systems on spaces of homogeneous type

A **dyadic system** (`TauCeti.DyadicSystem`) on a pseudometric measure space `(X, d, μ)` consists
of a scale parameter `δ ∈ (0, 1)`, geometric constants `0 < c₀ ≤ C₀`, small-boundary parameters
`κ > 0` and `Cbd ≥ 0`, and for every level `k : ℤ` a countable set of centres `centers k`
indexing a Borel partition `cube k` of `X` such that:

* `B(z, c₀ δᵏ) ⊆ cube k z ⊆ B(z, C₀ δᵏ)` for every `z ∈ centers k`,
* each cube at level `k + 1` lies in its parent cube at level `k` (`cube_subset_parent`), and
* every cube satisfies Christ's small-boundary estimate
  `μ {x ∈ Q | infEDist x Qᶜ ≤ t δᵏ} ≤ Cbd t ^ κ μ(Q)` for `0 < t ≤ 1`.

Existence on every space of homogeneous type is proved in
`TauCeti.MeasureTheory.Covering.DyadicCubes.Exists`.

## Main results

* `TauCeti.DyadicSystem.cube_eq_biUnion_children`: every cube is the union of its children.
* `TauCeti.DyadicSystem.disjoint_or_subset`: any two cubes in the system are either disjoint or
  nested.
* `TauCeti.DyadicSystem.measure_parent_le`: for a doubling measure `μ` with constant `D`,
  `μ(Q̂) ≤ D (2 C₀ / (c₀ δ)) ^ (log₂ D) μ(Q)` for every cube `Q` and its parent `Q̂`.
* `TauCeti.DyadicSystem.ncard_centers_inter_ball_le`: on a space of homogeneous type, for any
  ball `B(x, r)` and level `k` with `r ≤ δ ^ k`, at most
  `D (1 + 4 (1 + C₀) / c₀) ^ (log₂ D)` cubes at level `k` meet `B(x, r)`.
* `TauCeti.DyadicSystem.dyadicMaximalFunction`: the dyadic maximal function `M_𝒟 f`, with its
  characteristic API, pointwise comparison `M_𝒟 f ≤ C(D, c₀, C₀) M_u f`
  (`TauCeti.DyadicSystem.dyadicMaximalFunction_le_mul_uncenteredMaximalFunction`), and weak-type
  `(1, 1)` bound `t μ({M_𝒟 f > t}) ≤ ∫⁻ ‖f‖ₑ`
  (`TauCeti.DyadicSystem.mul_meas_lt_dyadicMaximalFunction_le`).

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal

/-- A **dyadic system** on a pseudometric measure space `(X, d, μ)` in the sense of Christ (1990)
and Hytönen–Kairema (2012): for each level `k : ℤ`, a countable Borel partition of `X` into
nested cubes comparable to balls of radius `δ ^ k` with small boundaries. -/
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

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
variable (𝒟 : DyadicSystem X μ)

/-- `0 < C₀`. -/
theorem C₀_pos : 0 < 𝒟.C₀ := 𝒟.c₀_pos.trans_le 𝒟.c₀_le_C₀

/-- `0 < δ ^ k` for every `k : ℤ`. -/
theorem zpow_δ_pos (k : ℤ) : 0 < 𝒟.δ ^ k := zpow_pos 𝒟.δ_pos k

/-- Every cube contains its centre. -/
theorem center_mem_cube (k : ℤ) (z : 𝒟.centers k) : z.val ∈ 𝒟.cube k z :=
  𝒟.ball_subset_cube k z (mem_ball_self (mul_pos 𝒟.c₀_pos (𝒟.zpow_δ_pos k)))

/-- The cubes at level `k` form an indexed partition of `X`, indexed by the level-`k` centres. -/
noncomputable def partition (k : ℤ) : IndexedPartition (𝒟.cube k) :=
  .mk' _ (𝒟.pairwiseDisjoint_cube k) (fun z ↦ ⟨_, 𝒟.center_mem_cube k z⟩)
    (fun _ ↦ mem_iUnion.1 ((𝒟.iUnion_cube k).symm ▸ trivial))

/-- The unique centre at level `k` whose cube contains `x`: the index of `x` in
`TauCeti.DyadicSystem.partition`. -/
noncomputable def centerOf (k : ℤ) (x : X) : 𝒟.centers k :=
  (𝒟.partition k).index x

/-- Every point belongs to the cube of its `centerOf`. -/
theorem mem_cube_centerOf (k : ℤ) (x : X) : x ∈ 𝒟.cube k (𝒟.centerOf k x) :=
  (𝒟.partition k).mem_index x

/-- Uniqueness of `centerOf`: `x ∈ cube k z ↔ z = centerOf k x`. -/
theorem mem_cube_iff_eq_centerOf {k : ℤ} {x : X} {z : 𝒟.centers k} :
    x ∈ 𝒟.cube k z ↔ z = 𝒟.centerOf k x :=
  (𝒟.partition k).mem_iff_index_eq.trans eq_comm

/-- Every cube at level `l ≥ k` lies inside the unique level-`k` cube containing its centre. -/
theorem cube_subset_cube_centerOf {k l : ℤ} (hkl : k ≤ l) (w : 𝒟.centers l) :
    𝒟.cube l w ⊆ 𝒟.cube k (𝒟.centerOf k w.val) := by
  suffices ∀ (n : ℕ) (k l : ℤ), l - k = n → ∀ w : 𝒟.centers l,
      𝒟.cube l w ⊆ 𝒟.cube k (𝒟.centerOf k w.val) from
    this (l - k).toNat k l (by omega) w
  intro n
  induction n with
  | zero =>
    intro k l h w
    have hlk : l = k := by omega
    subst hlk
    rw [← 𝒟.mem_cube_iff_eq_centerOf.1 (𝒟.center_mem_cube l w)]
  | succ n ih =>
    intro k l h w
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have hsub : 𝒟.cube (l' + 1) w ⊆ 𝒟.cube k (𝒟.centerOf k (𝒟.parent l' w).val) :=
      (𝒟.cube_subset_parent l' w).trans (ih k l' (by omega) (𝒟.parent l' w))
    have heq : 𝒟.centerOf k (𝒟.parent l' w).val = 𝒟.centerOf k w.val :=
      𝒟.mem_cube_iff_eq_centerOf.1 (hsub (𝒟.center_mem_cube (l' + 1) w))
    rwa [heq] at hsub

/-- **Exact child decomposition:** every cube at level `k` is the union of its children at level
`k + 1`. -/
theorem cube_eq_biUnion_children (k : ℤ) (z : 𝒟.centers k) :
    𝒟.cube k z = ⋃ w ∈ {w : 𝒟.centers (k + 1) | 𝒟.parent k w = z}, 𝒟.cube (k + 1) w := by
  ext x
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · intro hx
    refine ⟨𝒟.centerOf (k + 1) x, ?_, 𝒟.mem_cube_centerOf (k + 1) x⟩
    have hx' : x ∈ 𝒟.cube k (𝒟.parent k (𝒟.centerOf (k + 1) x)) :=
      𝒟.cube_subset_parent k _ (𝒟.mem_cube_centerOf (k + 1) x)
    exact (𝒟.mem_cube_iff_eq_centerOf.1 hx').trans (𝒟.mem_cube_iff_eq_centerOf.1 hx).symm
  · rintro ⟨w, rfl, hxw⟩
    exact 𝒟.cube_subset_parent k w hxw

/-- **Nestedness:** for `k ≤ l`, a cube at level `l` and a cube at level `k` are either disjoint
or the level-`l` cube lies inside the level-`k` cube. -/
theorem disjoint_or_subset_of_le {k l : ℤ} (hkl : k ≤ l) (z : 𝒟.centers k) (w : 𝒟.centers l) :
    Disjoint (𝒟.cube l w) (𝒟.cube k z) ∨ 𝒟.cube l w ⊆ 𝒟.cube k z := by
  by_cases h : 𝒟.centerOf k w.val = z
  · exact Or.inr (h ▸ 𝒟.cube_subset_cube_centerOf hkl w)
  · exact Or.inl ((𝒟.pairwiseDisjoint_cube k h).mono_left (𝒟.cube_subset_cube_centerOf hkl w))

/-- **Nestedness (symmetric form):** any two cubes in a dyadic system are either disjoint or one is
contained in the other. -/
theorem disjoint_or_subset {k l : ℤ} (z : 𝒟.centers k) (w : 𝒟.centers l) :
    Disjoint (𝒟.cube k z) (𝒟.cube l w) ∨ 𝒟.cube k z ⊆ 𝒟.cube l w ∨ 𝒟.cube l w ⊆ 𝒟.cube k z := by
  rcases le_total k l with hkl | hlk
  · rcases 𝒟.disjoint_or_subset_of_le hkl z w with hd | hs
    · exact Or.inl hd.symm
    · exact Or.inr (Or.inr hs)
  · rcases 𝒟.disjoint_or_subset_of_le hlk w z with hd | hs
    · exact Or.inl hd
    · exact Or.inr (Or.inl hs)

/-- **Parent doubling:** for a doubling measure `μ` with constant `D`, the parent of every cube
`Q` satisfies `μ(Q̂) ≤ D (2 C₀ / (c₀ δ)) ^ (log₂ D) μ(Q)`. -/
-- nolint: placement
theorem measure_parent_le {D : ℝ≥0} (hD : IsDoubling μ D) (k : ℤ) (w : 𝒟.centers (k + 1)) :
    μ (𝒟.cube k (𝒟.parent k w)) ≤
      ENNReal.ofReal ((D : ℝ) * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) *
        μ (𝒟.cube (k + 1) w) := by
  have hδk : 0 < 𝒟.δ ^ k := 𝒟.zpow_δ_pos k
  have hδk1 : 0 < 𝒟.δ ^ (k + 1) := 𝒟.zpow_δ_pos (k + 1)
  have hw_mem : w.val ∈ ball (𝒟.parent k w).val (𝒟.C₀ * 𝒟.δ ^ k) :=
    𝒟.cube_subset_ball k _ (𝒟.cube_subset_parent k w (𝒟.center_mem_cube (k + 1) w))
  have hsub : 𝒟.cube k (𝒟.parent k w) ⊆ ball w.val (2 * 𝒟.C₀ * 𝒟.δ ^ k) := fun y hy ↦ by
    have hy' : y ∈ ball (𝒟.parent k w).val (𝒟.C₀ * 𝒟.δ ^ k) := 𝒟.cube_subset_ball k _ hy
    rw [mem_ball] at hy' hw_mem ⊢
    linarith [dist_triangle y (𝒟.parent k w).val w.val, dist_comm w.val (𝒟.parent k w).val]
  have hr_pos : 0 < 𝒟.c₀ * 𝒟.δ ^ (k + 1) := mul_pos 𝒟.c₀_pos hδk1
  have hr_le : 𝒟.c₀ * 𝒟.δ ^ (k + 1) ≤ 2 * 𝒟.C₀ * 𝒟.δ ^ k := by
    rw [zpow_add_one₀ 𝒟.δ_pos.ne']
    have : 𝒟.c₀ * 𝒟.δ ≤ 2 * 𝒟.C₀ := by nlinarith [𝒟.c₀_le_C₀, 𝒟.δ_lt_one, 𝒟.c₀_pos]
    nlinarith
  have hratio : (2 * 𝒟.C₀ * 𝒟.δ ^ k) / (𝒟.c₀ * 𝒟.δ ^ (k + 1)) = 2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ) := by
    rw [zpow_add_one₀ 𝒟.δ_pos.ne']
    have h1 : 𝒟.δ ^ k ≠ 0 := hδk.ne'
    have h2 : 𝒟.δ ≠ 0 := 𝒟.δ_pos.ne'
    have h3 : 𝒟.c₀ ≠ 0 := 𝒟.c₀_pos.ne'
    field_simp
  calc μ (𝒟.cube k (𝒟.parent k w)) ≤ μ (ball w.val (2 * 𝒟.C₀ * 𝒟.δ ^ k)) := measure_mono hsub
    _ ≤ ENNReal.ofReal ((D : ℝ) * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) *
          μ (ball w.val (𝒟.c₀ * 𝒟.δ ^ (k + 1))) := by
        simpa only [hratio] using hD.measure_ball_le_of_le w.val hr_pos hr_le
    _ ≤ ENNReal.ofReal ((D : ℝ) * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) *
          μ (𝒟.cube (k + 1) w) := by
        gcongr
        exact 𝒟.ball_subset_cube (k + 1) w

/-- Centres of distinct cubes at level `k` are at distance at least `c₀ δ ^ k`. -/
theorem c₀_mul_zpow_le_dist {k : ℤ} {z₁ z₂ : 𝒟.centers k} (hne : z₁ ≠ z₂) :
    𝒟.c₀ * 𝒟.δ ^ k ≤ dist z₁.val z₂.val := by
  by_contra! hlt
  have hmem : z₁.val ∈ 𝒟.cube k z₂ := 𝒟.ball_subset_cube k z₂ (mem_ball.2 hlt)
  exact Set.disjoint_left.1 (𝒟.pairwiseDisjoint_cube k hne) (𝒟.center_mem_cube k z₁) hmem

/-- The centres at level `k` whose cubes meet `B(x, r)` lie in `B(x, (1 + C₀) δ ^ k)` and are
pairwise `c₀ δ ^ k`-separated, when `r ≤ δ ^ k`. -/
private theorem centers_inter_ball_subset_and_pairwise {x : X} {r : ℝ} {k : ℤ}
    (hr : r ≤ 𝒟.δ ^ k) :
    {z : X | ∃ hz : z ∈ 𝒟.centers k, (𝒟.cube k ⟨z, hz⟩ ∩ ball x r).Nonempty} ⊆
        ball x ((1 + 𝒟.C₀) * 𝒟.δ ^ k) ∧
      {z : X | ∃ hz : z ∈ 𝒟.centers k, (𝒟.cube k ⟨z, hz⟩ ∩ ball x r).Nonempty}.Pairwise
        fun a b ↦ 𝒟.c₀ * 𝒟.δ ^ k ≤ dist a b := by
  refine ⟨?_, ?_⟩
  · rintro z ⟨hz, y, hyQ, hyB⟩
    have hyz : y ∈ ball z (𝒟.C₀ * 𝒟.δ ^ k) := 𝒟.cube_subset_ball k ⟨z, hz⟩ hyQ
    rw [mem_ball] at hyz hyB ⊢
    linarith [dist_triangle z y x, dist_comm y z]
  · rintro a ⟨ha, _⟩ b ⟨hb, _⟩ hab
    exact 𝒟.c₀_mul_zpow_le_dist (z₁ := ⟨a, ha⟩) (z₂ := ⟨b, hb⟩)
      (fun h ↦ hab (congrArg Subtype.val h))

/-- **Finitely many cubes meet a ball:** on a space of homogeneous type, for any ball
`B(x, r)` and level `k` with `r ≤ δ ^ k`, only finitely many cube centres at level `k` have
cube meeting `B(x, r)`. -/
-- nolint: placement
theorem finite_centers_inter_ball [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {D : ℝ≥0} (hD : IsDoubling μ D) {x : X} {r : ℝ} {k : ℤ}
    (hr : r ≤ 𝒟.δ ^ k) :
    {z : X | ∃ hz : z ∈ 𝒟.centers k, (𝒟.cube k ⟨z, hz⟩ ∩ ball x r).Nonempty}.Finite := by
  obtain ⟨hsub, hsep⟩ := 𝒟.centers_inter_ball_subset_and_pairwise (x := x) hr
  exact hD.finite_of_pairwise_le_dist (mul_pos 𝒟.c₀_pos (𝒟.zpow_δ_pos k)) hsub hsep

/-- **Bounded number of cubes meeting a ball:** on a space of homogeneous type, for any ball
`B(x, r)` and level `k` with `r ≤ δ ^ k`, the set of cube centres at level `k` whose cube
meets `B(x, r)` has cardinality at most `D (1 + 4 (1 + C₀) / c₀) ^ (log₂ D)`. -/
-- nolint: placement
theorem ncard_centers_inter_ball_le [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {D : ℝ≥0} (hD : IsDoubling μ D) {x : X} {r : ℝ} {k : ℤ}
    (hr : r ≤ 𝒟.δ ^ k) :
    ({z : X | ∃ hz : z ∈ 𝒟.centers k, (𝒟.cube k ⟨z, hz⟩ ∩ ball x r).Nonempty}.ncard : ℝ) ≤
      (D : ℝ) * (1 + 4 * (1 + 𝒟.C₀) / 𝒟.c₀) ^ Real.logb 2 D := by
  have hδk : 0 < 𝒟.δ ^ k := 𝒟.zpow_δ_pos k
  obtain ⟨hsub, hsep⟩ := 𝒟.centers_inter_ball_subset_and_pairwise (x := x) hr
  have hle := hD.ncard_le_of_pairwise_le_dist (mul_pos 𝒟.c₀_pos hδk)
    (mul_nonneg (by linarith [𝒟.C₀_pos]) hδk.le) hsub hsep
  have hratio : 4 * ((1 + 𝒟.C₀) * 𝒟.δ ^ k) / (𝒟.c₀ * 𝒟.δ ^ k) = 4 * (1 + 𝒟.C₀) / 𝒟.c₀ := by
    have h1 : 𝒟.δ ^ k ≠ 0 := hδk.ne'
    have h2 : 𝒟.c₀ ≠ 0 := 𝒟.c₀_pos.ne'
    field_simp
  rwa [hratio] at hle

/-- **Dyadic maximal function:** for `f : X → F` with an extended norm,
`M_𝒟 f x = ⨆_{Q ∈ 𝒟, x ∈ Q} ⨍⁻_Q ‖f‖ₑ`. -/
noncomputable def dyadicMaximalFunction [ENorm F] (f : X → F) (x : X) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (z : 𝒟.centers k) (_ : x ∈ 𝒟.cube k z), ⨍⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂μ

/-- Definitional unfolding of `TauCeti.DyadicSystem.dyadicMaximalFunction`. -/
theorem dyadicMaximalFunction_def [ENorm F] (f : X → F) (x : X) :
    𝒟.dyadicMaximalFunction f x =
      ⨆ (k : ℤ) (z : 𝒟.centers k) (_ : x ∈ 𝒟.cube k z), ⨍⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂μ := (rfl)

/-- Every dyadic average over a cube containing `x` is at most `M_𝒟 f x`. -/
theorem setLAverage_le_dyadicMaximalFunction [ENorm F] (f : X → F) {k : ℤ} {z : 𝒟.centers k}
    {x : X} (hx : x ∈ 𝒟.cube k z) :
    ⨍⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂μ ≤ 𝒟.dyadicMaximalFunction f x :=
  le_iSup_of_le k (le_iSup_of_le z (le_iSup_of_le hx le_rfl))

/-- Upper bound for `M_𝒟 f x`. -/
theorem dyadicMaximalFunction_le [ENorm F] {f : X → F} {x : X} {a : ℝ≥0∞}
    (h : ∀ (k : ℤ) (z : 𝒟.centers k), x ∈ 𝒟.cube k z → ⨍⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂μ ≤ a) :
    𝒟.dyadicMaximalFunction f x ≤ a :=
  iSup_le fun k ↦ iSup_le fun z ↦ iSup_le (h k z)

/-- Characterization of `t < M_𝒟 f x`. -/
theorem lt_dyadicMaximalFunction_iff [ENorm F] {f : X → F} {x : X} {t : ℝ≥0∞} :
    t < 𝒟.dyadicMaximalFunction f x ↔
      ∃ (k : ℤ) (z : 𝒟.centers k), x ∈ 𝒟.cube k z ∧ t < ⨍⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂μ := by
  simp only [dyadicMaximalFunction, lt_iSup_iff, exists_prop]

/-- `M_𝒟 0 = 0`. -/
@[simp]
theorem dyadicMaximalFunction_zero [TopologicalSpace F] [ESeminormedAddMonoid F] (x : X) :
    𝒟.dyadicMaximalFunction (0 : X → F) x = 0 := by
  refine le_antisymm (𝒟.dyadicMaximalFunction_le fun k z _ ↦ ?_) zero_le
  simp

/-- `M_𝒟 (const c) ≤ ‖c‖ₑ`. -/
theorem dyadicMaximalFunction_const_le [ENorm F] (c : F) (x : X) :
    𝒟.dyadicMaximalFunction (fun _ ↦ c) x ≤ ‖c‖ₑ :=
  𝒟.dyadicMaximalFunction_le fun k z _ ↦ by
    rw [setLAverage_eq, setLIntegral_const, mul_div_assoc]
    exact mul_le_of_le_one_right' ENNReal.div_self_le_one

/-- For a locally finite, open-positive measure, `M_𝒟 (const c) = ‖c‖ₑ`. -/
@[simp]
theorem dyadicMaximalFunction_const [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] [ENorm F]
    (c : F) (x : X) :
    𝒟.dyadicMaximalFunction (fun _ ↦ c) x = ‖c‖ₑ := by
  refine le_antisymm (𝒟.dyadicMaximalFunction_const_le c x) ?_
  obtain ⟨s, hs, hμs⟩ := μ.finiteAt_nhds x
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  have htend : Tendsto (fun n : ℕ ↦ 2 * 𝒟.C₀ * 𝒟.δ ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one 𝒟.δ_pos.le 𝒟.δ_lt_one).const_mul (2 * 𝒟.C₀)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  let k : ℤ := n
  have hle := 𝒟.setLAverage_le_dyadicMaximalFunction (fun _ ↦ c) (𝒟.mem_cube_centerOf k x)
  have hpos : μ (𝒟.cube k (𝒟.centerOf k x)) ≠ 0 :=
    ((measure_ball_pos μ _ (mul_pos 𝒟.c₀_pos (𝒟.zpow_δ_pos k))).trans_le
      (measure_mono (𝒟.ball_subset_cube k _))).ne'
  have hsub : 𝒟.cube k (𝒟.centerOf k x) ⊆ ball x ε := fun y hy ↦ by
    have hxB : x ∈ ball (𝒟.centerOf k x).val (𝒟.C₀ * 𝒟.δ ^ k) :=
      𝒟.cube_subset_ball k _ (𝒟.mem_cube_centerOf k x)
    have hyB : y ∈ ball (𝒟.centerOf k x).val (𝒟.C₀ * 𝒟.δ ^ k) := 𝒟.cube_subset_ball k _ hy
    rw [mem_ball] at hxB hyB ⊢
    rw [zpow_natCast] at hxB hyB
    linarith [dist_triangle y (𝒟.centerOf k x).val x, dist_comm x (𝒟.centerOf k x).val]
  have hfin : μ (𝒟.cube k (𝒟.centerOf k x)) ≠ ∞ :=
    ((measure_mono (hsub.trans hεs)).trans_lt hμs).ne
  rwa [setLAverage_const hpos hfin] at hle

/-- Homogeneity of `M_𝒟` under scalar multiplication: `M_𝒟 (c • f) x = ‖c‖ₑ * M_𝒟 f x`. -/
@[simp]
theorem dyadicMaximalFunction_const_smul {𝕜 : Type*} [NNNorm 𝕜] [ENorm F] [SMul 𝕜 F]
    [ENormSMulClass 𝕜 F] (c : 𝕜) (f : X → F) (x : X) :
    𝒟.dyadicMaximalFunction (c • f) x = ‖c‖ₑ * 𝒟.dyadicMaximalFunction f x := by
  simp only [dyadicMaximalFunction, Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
  congr 1; ext k; congr 1; ext z; congr 1; ext _
  rw [setLAverage_eq, setLAverage_eq, lintegral_const_mul' _ _ (by simp),
    div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

/-- **Comparison with the uncentred maximal function:** for a doubling measure `μ` with constant
`D`, `M_𝒟 f ≤ D (C₀ / c₀) ^ (log₂ D) M_u f` everywhere. -/
theorem dyadicMaximalFunction_le_mul_uncenteredMaximalFunction [ENorm F] {D : ℝ≥0}
    (hD : IsDoubling μ D) (f : X → F) (x : X) :
    𝒟.dyadicMaximalFunction f x ≤
      ENNReal.ofReal ((D : ℝ) * (𝒟.C₀ / 𝒟.c₀) ^ Real.logb 2 D) *
        uncenteredMaximalFunction μ f x := by
  set K : ℝ≥0∞ := ENNReal.ofReal ((D : ℝ) * (𝒟.C₀ / 𝒟.c₀) ^ Real.logb 2 D)
  refine 𝒟.dyadicMaximalFunction_le fun k z hx ↦ ?_
  have hδk : 0 < 𝒟.δ ^ k := 𝒟.zpow_δ_pos k
  have hxB : x ∈ ball z.val (𝒟.C₀ * 𝒟.δ ^ k) := 𝒟.cube_subset_ball k z hx
  have hratio : (𝒟.C₀ * 𝒟.δ ^ k) / (𝒟.c₀ * 𝒟.δ ^ k) = 𝒟.C₀ / 𝒟.c₀ := by
    have h1 : 𝒟.δ ^ k ≠ 0 := hδk.ne'
    have h2 : 𝒟.c₀ ≠ 0 := 𝒟.c₀_pos.ne'
    field_simp
  have hμ : μ (ball z.val (𝒟.C₀ * 𝒟.δ ^ k)) ≤ K * μ (𝒟.cube k z) := by
    calc μ (ball z.val (𝒟.C₀ * 𝒟.δ ^ k))
        ≤ K * μ (ball z.val (𝒟.c₀ * 𝒟.δ ^ k)) := by
            simpa only [K, hratio] using
              hD.measure_ball_le_of_le z.val (mul_pos 𝒟.c₀_pos hδk)
                (mul_le_mul_of_nonneg_right 𝒟.c₀_le_C₀ hδk.le)
      _ ≤ K * μ (𝒟.cube k z) := by gcongr; exact 𝒟.ball_subset_cube k z
  refine le_trans ?_ (mul_le_mul_right (setLAverage_le_uncenteredMaximalFunction μ f hxB) K)
  rcases eq_or_ne (μ (𝒟.cube k z)) ∞ with htop | hfin
  · rw [setLAverage_eq, htop, ENNReal.div_top]; exact zero_le
  rcases eq_or_ne (μ (𝒟.cube k z)) 0 with hzero | hpos
  · rw [setLAverage_eq, setLIntegral_measure_zero (𝒟.cube k z) (fun y ↦ ‖f y‖ₑ) hzero,
      ENNReal.zero_div]
    exact zero_le
  have hBfin : μ (ball z.val (𝒟.C₀ * 𝒟.δ ^ k)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hμ
  rw [setLAverage_eq, setLAverage_eq, ENNReal.div_le_iff hpos hfin, mul_assoc]
  have hBpos : μ (ball z.val (𝒟.C₀ * 𝒟.δ ^ k)) ≠ 0 :=
    (pos_iff_ne_zero.2 hpos |>.trans_le (measure_mono (𝒟.cube_subset_ball k z))).ne'
  calc ∫⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂μ
      ≤ ∫⁻ y in ball z.val (𝒟.C₀ * 𝒟.δ ^ k), ‖f y‖ₑ ∂μ :=
        lintegral_mono_set (𝒟.cube_subset_ball k z)
    _ = (∫⁻ y in ball z.val (𝒟.C₀ * 𝒟.δ ^ k), ‖f y‖ₑ ∂μ) *
          (μ (ball z.val (𝒟.C₀ * 𝒟.δ ^ k)) / μ (ball z.val (𝒟.C₀ * 𝒟.δ ^ k))) := by
        rw [ENNReal.div_self hBpos hBfin, mul_one]
    _ ≤ (∫⁻ y in ball z.val (𝒟.C₀ * 𝒟.δ ^ k), ‖f y‖ₑ ∂μ) *
          ((K * μ (𝒟.cube k z)) / μ (ball z.val (𝒟.C₀ * 𝒟.δ ^ k))) := by gcongr
    _ = K * ((∫⁻ y in ball z.val (𝒟.C₀ * 𝒟.δ ^ k), ‖f y‖ₑ ∂μ) /
          μ (ball z.val (𝒟.C₀ * 𝒟.δ ^ k)) * μ (𝒟.cube k z)) := by
        simp only [div_eq_mul_inv]; ring

/-- A cube at level `-(N : ℤ) + n` is *maximal* for a predicate `bad` on levels `≥ -N` if it
satisfies `bad` and none of its strict ancestors at levels `-(N : ℤ) + m` (`m < n`) does. -/
private def IsMaximalAt (N : ℕ) (bad : ∀ k : ℤ, 𝒟.centers k → Prop)
    (n : ℕ) (z : 𝒟.centers (-(N : ℤ) + n)) : Prop :=
  bad (-(N : ℤ) + n) z ∧ ∀ m < n, ¬bad (-(N : ℤ) + m) (𝒟.centerOf (-(N : ℤ) + m) z.val)

/-- Distinct maximal cubes for any predicate on levels `≥ -N` are pairwise disjoint. -/
private lemma pairwiseDisjoint_isMaximalAt (N : ℕ) (bad : ∀ k : ℤ, 𝒟.centers k → Prop) :
    Pairwise (Function.onFun Disjoint fun p : {p : Σ n : ℕ, 𝒟.centers (-(N : ℤ) + n) //
        𝒟.IsMaximalAt N bad p.fst p.snd} ↦ 𝒟.cube (-(N : ℤ) + p.val.fst) p.val.snd) := by
  have hlt_disj : ∀ {n₁ n₂ : ℕ} (z₁ : 𝒟.centers (-(N : ℤ) + n₁)) (z₂ : 𝒟.centers (-(N : ℤ) + n₂)),
      n₁ < n₂ → 𝒟.IsMaximalAt N bad n₁ z₁ → 𝒟.IsMaximalAt N bad n₂ z₂ →
      Disjoint (𝒟.cube (-(N : ℤ) + n₁) z₁) (𝒟.cube (-(N : ℤ) + n₂) z₂) := by
    intro n₁ n₂ z₁ z₂ hlt h₁ h₂
    rcases 𝒟.disjoint_or_subset_of_le (by omega : -(N : ℤ) + n₁ ≤ -(N : ℤ) + n₂) z₁ z₂ with
      hd | hs
    · exact hd.symm
    · exfalso
      have heq_z : z₁ = 𝒟.centerOf (-(N : ℤ) + n₁) z₂.val :=
        𝒟.mem_cube_iff_eq_centerOf.1 (hs (𝒟.center_mem_cube _ z₂))
      exact h₂.2 n₁ hlt (heq_z ▸ h₁.1)
  rintro ⟨⟨n₁, z₁⟩, h₁⟩ ⟨⟨n₂, z₂⟩, h₂⟩ hne
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact hlt_disj z₁ z₂ hlt h₁ h₂
  · exact 𝒟.pairwiseDisjoint_cube _ fun heq ↦ hne (Subtype.ext (by subst heq; rfl))
  · exact (hlt_disj z₂ z₁ hgt h₂ h₁).symm

/-- Every point belonging to some `bad` cube at level `≥ -N` belongs to a maximal `bad` cube. -/
private lemma subset_iUnion_isMaximalAt (N : ℕ) (bad : ∀ k : ℤ, 𝒟.centers k → Prop) :
    {x | ∃ (k : ℤ) (_ : -(N : ℤ) ≤ k) (z : 𝒟.centers k), x ∈ 𝒟.cube k z ∧ bad k z} ⊆
      ⋃ p : {p : Σ n : ℕ, 𝒟.centers (-(N : ℤ) + n) // 𝒟.IsMaximalAt N bad p.fst p.snd},
        𝒟.cube (-(N : ℤ) + p.val.fst) p.val.snd := by
  intro x ⟨k, hk, z, hxz, hbad⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(N : ℤ) + n := ⟨(k + N).toNat, by omega⟩
  have hex : ∃ n : ℕ, bad (-(N : ℤ) + n) (𝒟.centerOf (-(N : ℤ) + n) x) :=
    ⟨n, (𝒟.mem_cube_iff_eq_centerOf.1 hxz) ▸ hbad⟩
  classical
  let n₀ := Nat.find hex
  have hmin : 𝒟.IsMaximalAt N bad n₀ (𝒟.centerOf (-(N : ℤ) + n₀) x) := by
    refine ⟨Nat.find_spec hex, fun m hm hbadm ↦ Nat.find_min hex hm ?_⟩
    have hsub := 𝒟.cube_subset_cube_centerOf (by omega : -(N : ℤ) + m ≤ -(N : ℤ) + n₀)
      (𝒟.centerOf (-(N : ℤ) + n₀) x)
    have heq : 𝒟.centerOf (-(N : ℤ) + m) (𝒟.centerOf (-(N : ℤ) + n₀) x).val =
        𝒟.centerOf (-(N : ℤ) + m) x :=
      𝒟.mem_cube_iff_eq_centerOf.1 (hsub (𝒟.mem_cube_centerOf _ x))
    rwa [← heq]
  exact mem_iUnion.2 ⟨⟨⟨n₀, 𝒟.centerOf (-(N : ℤ) + n₀) x⟩, hmin⟩, 𝒟.mem_cube_centerOf _ x⟩

/-- Truncated weak-type `(1, 1)` bound for cubes at levels `k ≥ -N`. -/
private lemma mul_meas_truncated_dyadic_le [ENorm F] (f : X → F) (t : ℝ≥0∞) (N : ℕ) :
    t * μ {x | ∃ (k : ℤ) (_ : -(N : ℤ) ≤ k) (z : 𝒟.centers k),
        x ∈ 𝒟.cube k z ∧ t < ⨍⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂μ} ≤
      ∫⁻ x, ‖f x‖ₑ ∂μ := by
  let bad (k : ℤ) (z : 𝒟.centers k) : Prop := t < ⨍⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂μ
  let I := {p : Σ n : ℕ, 𝒟.centers (-(N : ℤ) + n) // 𝒟.IsMaximalAt N bad p.fst p.snd}
  have : ∀ n : ℕ, Countable (𝒟.centers (-(N : ℤ) + n)) :=
    fun n ↦ (𝒟.countable_centers _).to_subtype
  have hdisj := 𝒟.pairwiseDisjoint_isMaximalAt N bad
  calc t * μ {x | ∃ (k : ℤ) (_ : -(N : ℤ) ≤ k) (z : 𝒟.centers k), x ∈ 𝒟.cube k z ∧ bad k z}
      ≤ t * μ (⋃ p : I, 𝒟.cube (-(N : ℤ) + p.val.fst) p.val.snd) := by
          gcongr; exact 𝒟.subset_iUnion_isMaximalAt N bad
    _ = t * ∑' p : I, μ (𝒟.cube (-(N : ℤ) + p.val.fst) p.val.snd) := by
          rw [measure_iUnion hdisj (fun p ↦ 𝒟.measurableSet_cube _ _)]
    _ = ∑' p : I, t * μ (𝒟.cube (-(N : ℤ) + p.val.fst) p.val.snd) := by rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' p : I, ∫⁻ y in 𝒟.cube (-(N : ℤ) + p.val.fst) p.val.snd, ‖f y‖ₑ ∂μ := by
          refine tsum_le_tsum fun p ↦ ?_
          have hbadp : t < ⨍⁻ y in 𝒟.cube (-(N : ℤ) + p.val.fst) p.val.snd, ‖f y‖ₑ ∂μ :=
            p.property.1
          rw [setLAverage_eq] at hbadp
          rcases eq_or_ne (μ (𝒟.cube (-(N : ℤ) + p.val.fst) p.val.snd)) ∞ with htop | hfin
          · rw [htop, ENNReal.div_top] at hbadp; exact absurd hbadp not_lt_bot
          rcases eq_or_ne (μ (𝒟.cube (-(N : ℤ) + p.val.fst) p.val.snd)) 0 with hzero | hpos
          · simp [hzero]
          exact (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hfin)).1 hbadp.le
    _ = ∫⁻ y in ⋃ p : I, 𝒟.cube (-(N : ℤ) + p.val.fst) p.val.snd, ‖f y‖ₑ ∂μ := by
          rw [lintegral_iUnion (fun p ↦ 𝒟.measurableSet_cube _ _) hdisj]
    _ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := setLIntegral_le_lintegral _ _

/-- **Weak-type `(1, 1)` inequality for the dyadic maximal function:** for every `f` and `t`,
`t * μ {x | t < M_𝒟 f x} ≤ ∫⁻ x, ‖f x‖ₑ ∂μ`. No doubling or measurability hypothesis is
needed. -/
theorem mul_meas_lt_dyadicMaximalFunction_le [ENorm F] (f : X → F) (t : ℝ≥0∞) :
    t * μ {x | t < 𝒟.dyadicMaximalFunction f x} ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
  let E (N : ℕ) : Set X :=
    {x | ∃ (k : ℤ) (_ : -(N : ℤ) ≤ k) (z : 𝒟.centers k),
      x ∈ 𝒟.cube k z ∧ t < ⨍⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂μ}
  have hmono : Monotone E := by
    intro m n hmn x ⟨k, hk, z, hxz, hlt⟩
    exact ⟨k, le_trans (by omega) hk, z, hxz, hlt⟩
  have hEq : {x | t < 𝒟.dyadicMaximalFunction f x} = ⋃ N : ℕ, E N := by
    ext x
    simp only [mem_ofPred_eq, 𝒟.lt_dyadicMaximalFunction_iff, mem_iUnion, E]
    constructor
    · rintro ⟨k, z, hxz, hlt⟩
      exact ⟨k.natAbs, k, by omega, z, hxz, hlt⟩
    · rintro ⟨N, k, _, z, hxz, hlt⟩
      exact ⟨k, z, hxz, hlt⟩
  rw [hEq, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun N ↦ 𝒟.mul_meas_truncated_dyadic_le f t N

end DyadicSystem

end TauCeti
