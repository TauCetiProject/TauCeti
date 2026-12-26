/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Connected.LocallyPathConnected
import TauCeti.Topology.Connected.OverlapChain

/-!
# The union of the balls of a configuration and its connected components

In the Boolean model of continuum percolation with random radii, a configuration is a measure
`μ` on `E × ℝ`, read as a family of open balls `ball c r` with centre `c` and radius `r`; a radius
`r ≤ 0` gives the empty ball. Its *ball union* `μ.ballUnion` is the set of points `x` for which
the pairs `(c, r)` with `dist x c < r`, that is the balls containing `x`, have positive mass. For
a sum of Dirac masses it is the union of the balls of the atoms
(`MeasureTheory.Measure.ballUnion_sum'`, `MeasureTheory.Measure.ballUnion_dirac`). The clusters of
the model are the connected components of the ball union, and this file describes them by chains
of balls.

## Main results

* `MeasureTheory.Measure.isOpen_ballUnion`: the ball union is open.
* `MeasureTheory.Measure.ballUnion_eq_biUnion_support`: when `E` is second countable, the ball
  union is the union of the balls `ball p.1 p.2` over the points `p` of the support of `μ`. The
  support may contain points of mass `0`, for instance a limit of atoms, but these do not enlarge
  the union.
* `MeasureTheory.Measure.ballUnion_eq_biUnion_of_dense`: the ball union is the union of those
  balls `ball c s`, with centre in a fixed dense set and rational radius, which lie with a margin
  in a set of balls of positive mass. In a separable space this writes every ball union as a union
  of members of one countable family.
* `MeasureTheory.Measure.mem_connectedComponentIn_ballUnion_iff`: in a second countable real normed
  space, the connected component of `x` in the ball union contains `y` exactly when a finite chain
  of support points, consecutive balls meeting, leads from a ball containing `x` to a ball
  containing `y`. For a sum of Dirac masses the chains run through the atoms themselves
  (`MeasureTheory.Measure.mem_connectedComponentIn_ballUnion_sum_dirac_iff`).
* `MeasureTheory.Measure.isPathConnected_connectedComponentIn_ballUnion`: in a locally
  path-connected space, such as a real normed space, the component of a point of the ball union is
  path-connected.
* `MeasureTheory.Measure.ballUnion_mono`,
  `MeasureTheory.Measure.connectedComponentIn_ballUnion_mono`: the ball union and its components
  grow with the configuration.
* `MeasureTheory.Measure.ballUnion_map_prodMap_isometryEquiv`: moving the centres by an isometry
  moves the ball union.

## References

* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220: the Boolean model with random radii and the cluster of the
  origin.
* The definition and the description of the components by chains are adapted from the unmerged
  Tau Ceti pull request 62474 by the GitHub user blakeyoung1983.
-/

public section

open Set Metric Relation

namespace MeasureTheory.Measure

variable {E : Type*} [MeasurableSpace E]

section PseudoMetric

variable [PseudoMetricSpace E] {μ ν : Measure (E × ℝ)} {x : E}

/-- The **ball union** of a configuration `μ` on `E × ℝ`, read as the open balls `ball c r` of its
points `(c, r)`: the points `x` for which the set `{(c, r) | dist x c < r}` of balls containing
`x` has positive `μ`-mass. For a sum of Dirac masses it is the union of the balls of the atoms. -/
def ballUnion (μ : Measure (E × ℝ)) : Set E :=
  {x | μ {p | dist x p.1 < p.2} ≠ 0}

/-- A point lies in the ball union when the balls containing it have positive mass. -/
theorem mem_ballUnion_iff : x ∈ μ.ballUnion ↔ μ {p | dist x p.1 < p.2} ≠ 0 := Iff.rfl

/-- The ball union grows with the configuration. -/
@[gcongr]
theorem ballUnion_mono (h : μ ≤ ν) : μ.ballUnion ⊆ ν.ballUnion := fun x hx ↦ by
  rw [mem_ballUnion_iff] at hx ⊢
  exact fun h0 ↦ hx (nonpos_iff_eq_zero.1 ((h _).trans_eq h0))

/-- Covering the whole space is an upper set of configurations: it persists when balls are
added. -/
theorem isUpperSet_setOf_ballUnion_eq_univ :
    IsUpperSet {μ : Measure (E × ℝ) | μ.ballUnion = univ} :=
  fun _ _ h hμ ↦ eq_univ_of_univ_subset (hμ ▸ ballUnion_mono h)

@[simp]
theorem ballUnion_zero : (0 : Measure (E × ℝ)).ballUnion = ∅ := by
  ext x
  simp [mem_ballUnion_iff]

@[simp]
theorem ballUnion_add (μ ν : Measure (E × ℝ)) :
    (μ + ν).ballUnion = μ.ballUnion ∪ ν.ballUnion := by
  ext x
  simp only [mem_ballUnion_iff, add_apply, ne_eq, add_eq_zero, not_and_or, mem_union]

/-- The ball union of a countable sum is the union of the ball unions. See `ballUnion_sum'` for an
arbitrary index type when open sets are measurable. -/
@[simp]
theorem ballUnion_sum {ι : Type*} [Countable ι] (μ : ι → Measure (E × ℝ)) :
    (sum μ).ballUnion = ⋃ i, (μ i).ballUnion := by
  ext x
  simp [mem_ballUnion_iff, sum_apply_eq_zero]

omit [MeasurableSpace E] in
/-- For centres and radii `(c, r)`, the condition `x ∈ ball c r` is open. -/
private theorem isOpen_setOf_dist_lt (x : E) : IsOpen {p : E × ℝ | dist x p.1 < p.2} :=
  isOpen_lt (continuous_const.dist continuous_fst) continuous_snd

/-- When open sets are measurable, the ball union of a sum over an arbitrary index type is the
union of the ball unions. See `ballUnion_sum` for a countable index type without measurability. -/
theorem ballUnion_sum' [OpensMeasurableSpace (E × ℝ)] {ι : Type*} (μ : ι → Measure (E × ℝ)) :
    (sum μ).ballUnion = ⋃ i, (μ i).ballUnion := by
  ext x
  simp [mem_ballUnion_iff, sum_apply_eq_zero' (isOpen_setOf_dist_lt x).measurableSet]

/-- The ball union of a single point `(c, r)` is its ball `ball c r`, empty when `r ≤ 0`. -/
@[simp]
theorem ballUnion_dirac [OpensMeasurableSpace (E × ℝ)] (p : E × ℝ) :
    (dirac p).ballUnion = ball p.1 p.2 := by
  ext x
  simp [mem_ballUnion_iff, dirac_apply' _ (isOpen_setOf_dist_lt x).measurableSet, indicator_apply]

/-- If the balls `ball c r` with `dist x c + s < r` have positive mass, then the ball union contains
`ball x s`, which lies in each of them. -/
theorem ball_subset_ballUnion {s : ℝ} (h : μ {p | dist x p.1 + s < p.2} ≠ 0) :
    ball x s ⊆ μ.ballUnion := fun y hy ↦ by
  rw [mem_ballUnion_iff]
  refine fun h0 ↦ h (measure_mono_null (fun p (hp : dist x p.1 + s < p.2) ↦ ?_) h0)
  have := dist_triangle y x p.1
  rw [mem_ball] at hy
  rw [mem_ofPred_eq]
  linarith

/-- A point of the ball union of `μ` lies in the ball union of `μ.restrict s` when the balls outside
`s` which contain it have mass `0`. -/
theorem mem_ballUnion_restrict_of_measure_sdiff_eq_zero {s : Set (E × ℝ)} (hx : x ∈ μ.ballUnion)
    (h : μ ({p | dist x p.1 < p.2} \ s) = 0) : x ∈ (μ.restrict s).ballUnion := by
  rw [mem_ballUnion_iff] at hx ⊢
  refine fun h0 ↦ hx (measure_mono_null (inter_union_sdiff _ s).ge (measure_union_null ?_ h))
  exact nonpos_iff_eq_zero.1 ((le_restrict_apply s _).trans h0.le)

/-- Moving the centres of the balls by an isometry moves the ball union. -/
@[simp]
theorem ballUnion_map_prodMap_isometryEquiv {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F]
    [BorelSpace E] [BorelSpace F] (e : E ≃ᵢ F) (μ : Measure (E × ℝ)) :
    (μ.map (Prod.map e id)).ballUnion = e '' μ.ballUnion := by
  let f : E × ℝ ≃ᵐ F × ℝ := e.toHomeomorph.toMeasurableEquiv.prodCongr (.refl ℝ)
  have hf : ⇑f = Prod.map e id := rfl
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image, mem_ballUnion_iff, mem_ballUnion_iff, ← hf, f.map_apply, hf]
  simp [preimage_ofPred_eq, e.dist_eq]

/-- A point `x` lies in the ball union exactly when, for some `ε > 0`, the balls containing `x` with
margin `ε` have positive mass. -/
theorem mem_ballUnion_iff_exists_pos :
    x ∈ μ.ballUnion ↔ ∃ ε > 0, μ {p | dist x p.1 + ε < p.2} ≠ 0 := by
  refine ⟨fun hx ↦ ?_, fun ⟨ε, hε, h⟩ ↦ ball_subset_ballUnion h (mem_ball_self hε)⟩
  rw [mem_ballUnion_iff] at hx
  have hsub : {p : E × ℝ | dist x p.1 < p.2} ⊆
      ⋃ n : ℕ, {p | dist x p.1 + 1 / ((n : ℝ) + 1) < p.2} := fun p (hp : dist x p.1 < p.2) ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hp)
    exact mem_iUnion.2 ⟨n, by rw [mem_ofPred_eq]; linarith⟩
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null
    fun h0 ↦ hx (measure_mono_null hsub h0)
  exact ⟨1 / (n + 1), by positivity, hn.ne'⟩

/-- The ball union is open. -/
theorem isOpen_ballUnion (μ : Measure (E × ℝ)) : IsOpen μ.ballUnion := by
  refine Metric.isOpen_iff.2 fun x hx ↦ ?_
  obtain ⟨ε, hε, h⟩ := mem_ballUnion_iff_exists_pos.1 hx
  exact ⟨ε, hε, ball_subset_ballUnion h⟩

/-- A point `x` in the closure of a set `D` lies in the ball union exactly when it lies in a ball
`ball c s`, with centre `c ∈ D` and rational radius `s`, for which the balls `ball c' r` with
`dist c c' + s < r` have positive mass. For countable `D` the pairs `(c, s)` form a countable set,
which does not depend on `μ`. -/
theorem mem_ballUnion_iff_of_mem_closure {D : Set E} (hx : x ∈ closure D) :
    x ∈ μ.ballUnion ↔ ∃ i : D × ℚ,
      μ {p | dist (i.1 : E) p.1 + i.2 < p.2} ≠ 0 ∧ x ∈ ball (i.1 : E) i.2 := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi, hxi⟩ ↦ ball_subset_ballUnion hi hxi⟩
  obtain ⟨ε, hε, h⟩ := mem_ballUnion_iff_exists_pos.1 h
  obtain ⟨c, hcD, hc⟩ := Metric.mem_closure_iff.1 hx (ε / 2) (half_pos hε)
  obtain ⟨s, hs, hs'⟩ := exists_rat_btwn (x := dist x c) (y := ε - dist x c) (by linarith)
  refine ⟨(⟨c, hcD⟩, s), fun h0 ↦ h (measure_mono_null (fun p hp ↦ ?_) h0), hs⟩
  have := dist_triangle_left c p.1 x
  rw [mem_ofPred_eq] at hp ⊢
  linarith

/-- For a dense set `D`, the ball union is the union of the balls `ball c s`, with centre `c ∈ D`
and rational radius `s`, for which the balls `ball c' r` with `dist c c' + s < r` have positive
mass. -/
theorem ballUnion_eq_biUnion_of_dense {D : Set E} (hD : Dense D) (μ : Measure (E × ℝ)) :
    μ.ballUnion = ⋃ i ∈ {i : D × ℚ | μ {p | dist (i.1 : E) p.1 + i.2 < p.2} ≠ 0},
      ball (i.1 : E) i.2 := by
  ext x
  simp only [mem_ballUnion_iff_of_mem_closure (hD x), mem_iUnion₂, mem_ofPred_eq, exists_prop]

/-- In a locally connected space, such as a real normed space, the connected components of the
ball union are open. -/
theorem isOpen_connectedComponentIn_ballUnion [LocallyConnectedSpace E] (μ : Measure (E × ℝ))
    (x : E) : IsOpen (connectedComponentIn μ.ballUnion x) :=
  (isOpen_ballUnion μ).connectedComponentIn

/-- In a locally path-connected space, such as a real normed space, the connected component of a
point of the ball union is path-connected. -/
theorem isPathConnected_connectedComponentIn_ballUnion [LocallyPathConnectedSpace E]
    (hx : x ∈ μ.ballUnion) : IsPathConnected (connectedComponentIn μ.ballUnion x) :=
  (isOpen_connectedComponentIn_ballUnion μ x).isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 hx)

/-- The connected components of the ball union grow with the configuration. -/
theorem connectedComponentIn_ballUnion_mono (h : μ ≤ ν) (x : E) :
    connectedComponentIn μ.ballUnion x ⊆ connectedComponentIn ν.ballUnion x :=
  connectedComponentIn_mono x (ballUnion_mono h)

/-! ### The ball union through the support -/

variable [SecondCountableTopology E]

/-- In a second countable space, `x` lies in the ball union exactly when it lies in the ball of
a point of the support. -/
theorem mem_ballUnion_iff_exists_mem_support :
    x ∈ μ.ballUnion ↔ ∃ p ∈ μ.support, x ∈ ball p.1 p.2 := by
  rw [mem_ballUnion_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨p, hp, hxp⟩ ↦ ?_⟩
  · obtain ⟨p, hxp, hp⟩ := nonempty_inter_support_of_pos (pos_iff_ne_zero.2 hx)
    exact ⟨p, hp, mem_ball.2 hxp⟩
  · exact ((mem_support_iff_forall p).1 hp _
      ((isOpen_setOf_dist_lt x).mem_nhds (mem_ball.1 hxp))).ne'

/-- In a second countable space, the ball union is the union of the balls of the points of the
support. -/
theorem ballUnion_eq_biUnion_support (μ : Measure (E × ℝ)) :
    μ.ballUnion = ⋃ p ∈ μ.support, ball p.1 p.2 := by
  ext x
  simp only [mem_ballUnion_iff_exists_mem_support, mem_iUnion₂, exists_prop]

end PseudoMetric

/-! ### Connected components of the ball union -/

section Normed

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (E × ℝ)} {x y : E}

/-- **Components of the ball union.** In a second countable real normed space, `y` lies in the
connected component of `x` in the ball union of `μ` exactly when there is a finite chain of points
of the support of `μ`, consecutive balls meeting, from a point whose ball contains `x` to a point
whose ball contains `y`. -/
theorem mem_connectedComponentIn_ballUnion_iff [SecondCountableTopology E] :
    y ∈ connectedComponentIn μ.ballUnion x ↔
      ∃ p ∈ μ.support, ∃ q ∈ μ.support, x ∈ ball p.1 p.2 ∧ y ∈ ball q.1 q.2 ∧
        ReflTransGen (fun p q : E × ℝ ↦ p ∈ μ.support ∧ q ∈ μ.support ∧
          (ball p.1 p.2 ∩ ball q.1 q.2).Nonempty) p q := by
  rw [ballUnion_eq_biUnion_support]
  exact TauCeti.mem_connectedComponentIn_biUnion_iff (fun _ _ ↦ isOpen_ball)
    fun p _ ↦ (convex_ball p.1 p.2).isPreconnected

/-- **Components of the ball union of a sum of Dirac masses.** For a family of points
`p i = (c i, r i)`, `y` lies in the connected component of `x` in the union of the balls
`ball (c i) (r i)` exactly when a finite chain of indices, consecutive balls meeting, leads from a
ball containing `x` to a ball containing `y`. -/
theorem mem_connectedComponentIn_ballUnion_sum_dirac_iff [OpensMeasurableSpace (E × ℝ)]
    {ι : Type*} (p : ι → E × ℝ) :
    y ∈ connectedComponentIn (sum fun i ↦ dirac (p i)).ballUnion x ↔
      ∃ i j, x ∈ ball (p i).1 (p i).2 ∧ y ∈ ball (p j).1 (p j).2 ∧
        ReflTransGen (fun i j ↦ (ball (p i).1 (p i).2 ∩ ball (p j).1 (p j).2).Nonempty) i j := by
  simp only [ballUnion_sum', ballUnion_dirac]
  exact TauCeti.mem_connectedComponentIn_iUnion_iff (fun _ ↦ isOpen_ball)
    fun i ↦ (convex_ball (p i).1 (p i).2).isPreconnected

end Normed

end MeasureTheory.Measure
