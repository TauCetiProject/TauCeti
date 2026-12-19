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
(`MeasureTheory.Measure.ballUnion_sum`, `MeasureTheory.Measure.ballUnion_dirac`). The clusters of
the model are the connected components of the ball union, and this file describes them by chains
of balls.

When `E` is second countable, the ball union is the union of the balls `ball p.1 p.2` over the
points `p` of the support of `μ` (`MeasureTheory.Measure.ballUnion_eq_biUnion_support`): an open
set of pairs disjoint from the support is null. The support may contain points of mass `0`, a
limit of radii of atoms for instance, but each condition `dist x c < r` is open, so they do not
enlarge the union.

In a real normed space balls are preconnected, and the connected component of `x` in the ball
union contains `y` exactly when a finite chain of support points, consecutive balls meeting, leads
from a ball containing `x` to a ball containing `y`
(`MeasureTheory.Measure.mem_connectedComponentIn_ballUnion_iff`). For a countable sum of Dirac
masses the chains run through the atoms themselves
(`MeasureTheory.Measure.mem_connectedComponentIn_ballUnion_sum_dirac_iff`).

The ball union is open in every pseudometric space (`MeasureTheory.Measure.isOpen_ballUnion`), so
in a locally path-connected space, such as a real normed space, its components are open and each
nonempty one is path-connected
(`MeasureTheory.Measure.isPathConnected_connectedComponentIn_ballUnion`). The ball union and its
components grow with the configuration (`MeasureTheory.Measure.ballUnion_mono`,
`MeasureTheory.Measure.connectedComponentIn_ballUnion_mono`).

## References

* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220: the Boolean model with random radii and the cluster of the
  origin.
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
theorem ballUnion_mono (h : μ ≤ ν) : μ.ballUnion ⊆ ν.ballUnion := fun _ hx ↦
  ((pos_iff_ne_zero.2 hx).trans_le (le_iff'.1 h _)).ne'

@[simp]
theorem ballUnion_zero : (0 : Measure (E × ℝ)).ballUnion = ∅ := by
  ext x
  simp [mem_ballUnion_iff]

@[simp]
theorem ballUnion_add (μ ν : Measure (E × ℝ)) :
    (μ + ν).ballUnion = μ.ballUnion ∪ ν.ballUnion := by
  ext x
  simp only [mem_ballUnion_iff, add_apply, ne_eq, add_eq_zero, not_and_or, mem_union]

@[simp]
theorem ballUnion_sum {ι : Type*} [Countable ι] (μ : ι → Measure (E × ℝ)) :
    (sum μ).ballUnion = ⋃ i, (μ i).ballUnion := by
  ext x
  simp [mem_ballUnion_iff, sum_apply_eq_zero]

/-- The ball union of a single point `(c, r)` is its ball `ball c r`, empty when `r ≤ 0`. -/
@[simp]
theorem ballUnion_dirac [OpensMeasurableSpace (E × ℝ)] (p : E × ℝ) :
    (dirac p).ballUnion = ball p.1 p.2 := by
  ext x
  have hm : MeasurableSet {q : E × ℝ | dist x q.1 < q.2} :=
    (isOpen_lt (continuous_const.dist continuous_fst) continuous_snd).measurableSet
  simp [mem_ballUnion_iff, dirac_apply' _ hm, indicator_apply]

/-- The ball union is open: a set of balls of positive mass containing `x` contains, up to a
null set, the balls containing `x` with some margin `ε > 0`, and these contain every point within
`ε` of `x`. -/
theorem isOpen_ballUnion (μ : Measure (E × ℝ)) : IsOpen μ.ballUnion := by
  refine Metric.isOpen_iff.2 fun x hx ↦ ?_
  -- The balls containing `x` with margin `1 / (n + 1)` increase to the balls containing `x`.
  set A : ℕ → Set (E × ℝ) := fun n ↦ {p | dist x p.1 < p.2 - 1 / (n + 1)}
  have hA : Monotone A := fun m n hmn p hp ↦ by
    have : (1 : ℝ) / (n + 1) ≤ 1 / (m + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    simp only [A, mem_ofPred_eq] at hp ⊢
    linarith
  have hUA : ⋃ n, A n = {p | dist x p.1 < p.2} := by
    ext p
    simp only [A, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ hn.trans_le (sub_le_self _ (by positivity)), fun hp ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hp)
    exact ⟨n, by linarith⟩
  have hx' : ⨆ n, μ (A n) ≠ 0 := by rwa [← hA.measure_iUnion, hUA]
  obtain ⟨n, hn⟩ : ∃ n, μ (A n) ≠ 0 := by
    by_contra! h
    simp [h] at hx'
  refine ⟨1 / (n + 1), by positivity, fun y hy ↦ ?_⟩
  refine fun h0 ↦ hn (measure_mono_null (fun p hp ↦ ?_) h0)
  simp only [A, mem_ofPred_eq] at hp ⊢
  have := dist_triangle y x p.1
  rw [mem_ball] at hy
  linarith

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
  have ho : IsOpen {p : E × ℝ | dist x p.1 < p.2} :=
    isOpen_lt (continuous_const.dist continuous_fst) continuous_snd
  refine ⟨fun hx ↦ ?_, fun ⟨p, hp, hxp⟩ ↦ ?_⟩
  · obtain ⟨p, hxp, hp⟩ := nonempty_inter_support_of_pos (pos_iff_ne_zero.2 hx)
    exact ⟨p, hp, mem_ball.2 hxp⟩
  · exact ((mem_support_iff_forall p).1 hp _ (ho.mem_nhds (mem_ball.1 hxp))).ne'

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

/-- **Components of the ball union of a sum of Dirac masses.** For a countable family of points
`p i = (c i, r i)`, `y` lies in the connected component of `x` in the union of the balls
`ball (c i) (r i)` exactly when a finite chain of indices, consecutive balls meeting, leads from a
ball containing `x` to a ball containing `y`. -/
theorem mem_connectedComponentIn_ballUnion_sum_dirac_iff [OpensMeasurableSpace (E × ℝ)]
    {ι : Type*} [Countable ι] (p : ι → E × ℝ) :
    y ∈ connectedComponentIn (sum fun i ↦ dirac (p i)).ballUnion x ↔
      ∃ i j, x ∈ ball (p i).1 (p i).2 ∧ y ∈ ball (p j).1 (p j).2 ∧
        ReflTransGen (fun i j ↦ (ball (p i).1 (p i).2 ∩ ball (p j).1 (p j).2).Nonempty) i j := by
  rw [ballUnion_sum]
  simp only [ballUnion_dirac]
  exact TauCeti.mem_connectedComponentIn_iUnion_iff (fun _ ↦ isOpen_ball)
    fun i ↦ (convex_ball (p i).1 (p i).2).isPreconnected

end Normed

end MeasureTheory.Measure
