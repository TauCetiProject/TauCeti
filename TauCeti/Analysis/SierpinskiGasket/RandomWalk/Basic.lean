/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.SierpinskiGasket.Neighbors
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.Process.HittingTime.Disjoint
public import TauCeti.Probability.Process.Markov.Chain
import TauCeti.Probability.MarkovChain.Reachability
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Random walks on the level graphs of the Sierpiński gasket

The simple random walk on the level-`n` graph of the Sierpiński gasket moves from a vertex to each
of its neighbours with the same probability. It is the walk of the electrical network
`levelNetwork n`, whose conductance is the same on every edge
(`levelNetwork_walk_apply_singleton`), and `walkLaw n x` is the law of its path from `x`.

The vertices of level `m ≤ n` are vertices of level `n`. This file introduces the set
`levelSet m n` that they form, on which the walk of level `n` is watched to compare it with the walk
of level `m`, and the *crossing time* `crossingTime n`, the first time at which a path on the
level-`n` graph is at the corner `p₁` or at the corner `p₂`. For the walk started at `p₀` it is the
time needed to cross the triangle. To compare the crossing times of different levels one divides
them by `5^n`, which gives `scaledCrossingTime n`.

## Main definitions

* `TauCeti.SierpinskiGasket.walkLaw n x`: the path law of the simple random walk on the level-`n`
  graph started at `x`.
* `TauCeti.SierpinskiGasket.levelSet m n`: the points of `V_m` as a set of vertices of level `n`.
* `TauCeti.SierpinskiGasket.crossingTime`, `TauCeti.SierpinskiGasket.scaledCrossingTime`: the
  crossing time and its multiple by `5^(-n)`.

## Main results

* `TauCeti.SierpinskiGasket.levelNetwork_walk_apply_singleton`: the walk moves from `x` to each
  neighbour of `x` with probability one over the number of neighbours.
* `TauCeti.SierpinskiGasket.ae_walkLaw_mem_neighbors`: almost surely the walk moves to a neighbour
  at every step.
* `TauCeti.SierpinskiGasket.ae_walkLaw_disjointHits_levelSet_self`: watched on all the vertices of
  its own level, the walk makes its successive disjoint hits at the times `0, 1, 2, …`.
* `TauCeti.SierpinskiGasket.ae_walkLaw_crossingTime_zero`: at level `0` the crossing time is `1`.

## References

* M. T. Barlow, *Diffusions on fractals*, in *Lectures on probability theory and statistics*
  (Saint-Flour, 1995), Lecture Notes in Mathematics 1690, Springer, 1998, §2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal

namespace TauCeti.SierpinskiGasket

/-! ### The walk -/

/-- **The walk of the level network is the simple random walk.** From a vertex `x` of level `n` it
moves to each neighbour of `x` with the same probability, one over the number of neighbours, and
nowhere else. -/
theorem levelNetwork_walk_apply_singleton (n : ℕ) (x y : ↥(vertices n)) :
    (levelNetwork n).walk x {y} =
      if (y : Plane) ∈ neighbors n x then ((neighbors n x).card : ℝ≥0∞)⁻¹ else 0 := by
  have hcard : (0 : ℝ) < (neighbors n x).card := Nat.cast_pos.2 (card_neighbors_pos x.property)
  have hweight : 0 < (levelNetwork n).weight x := by
    rw [levelNetwork_weight]
    positivity
  rw [ElectricalNetwork.walk_apply_singleton _ hweight, levelNetwork_weight, levelNetwork_cond]
  simp only [mem_neighbors]
  split_ifs with h
  · rw [div_mul_cancel_left₀ (by positivity), ENNReal.ofReal_inv_of_pos hcard,
      ENNReal.ofReal_natCast]
  · simp

/-- The path law of the simple random walk on the level-`n` graph started at `x`: the law of the
Markov chain whose kernel is the walk of `levelNetwork n`. -/
def walkLaw (n : ℕ) (x : ↥(vertices n)) : Measure (ℕ → ↥(vertices n)) :=
  markovChainLaw (Measure.dirac x) (levelNetwork n).walk

theorem walkLaw_def (n : ℕ) (x : ↥(vertices n)) :
    walkLaw n x = markovChainLaw (Measure.dirac x) (levelNetwork n).walk := (rfl)

instance (n : ℕ) (x : ↥(vertices n)) : IsProbabilityMeasure (walkLaw n x) := by
  rw [walkLaw_def]
  infer_instance

/-- The walk started at `x` is at `x` at time `0`. -/
theorem ae_walkLaw_apply_zero (n : ℕ) (x : ↥(vertices n)) : ∀ᵐ ω ∂walkLaw n x, ω 0 = x := by
  rw [walkLaw_def]
  exact markovChainLaw_dirac_ae_apply_zero _ x

/-- Almost surely the walk moves to a neighbour at every step. -/
theorem ae_walkLaw_mem_neighbors (n : ℕ) (x : ↥(vertices n)) :
    ∀ᵐ ω ∂walkLaw n x, ∀ k, (ω (k + 1) : Plane) ∈ neighbors n (ω k) := by
  rw [walkLaw_def]
  filter_upwards [(levelNetwork n).walk.ae_forall_apply_singleton_ne_zero (Measure.dirac x)]
    with ω hω k
  by_contra h
  exact hω k (by rw [levelNetwork_walk_apply_singleton, ite_eq_right h])

/-! ### The vertices of a lower level -/

/-- The points of `V_m` as a set of vertices of the level-`n` graph. -/
def levelSet (m n : ℕ) : Set ↥(vertices n) :=
  {y | (y : Plane) ∈ vertices m}

@[simp]
theorem mem_levelSet {m n : ℕ} {y : ↥(vertices n)} :
    y ∈ levelSet m n ↔ (y : Plane) ∈ vertices m := .rfl

/-- The sets `V_m`, read among the vertices of level `n`, increase with `m`. -/
theorem monotone_levelSet (n : ℕ) : Monotone fun m ↦ levelSet m n :=
  fun _ _ h _ hy ↦ monotone_vertices h hy

/-- Every vertex of level `n` is a vertex of each higher level `m`. -/
theorem levelSet_eq_univ {m n : ℕ} (h : n ≤ m) : levelSet m n = univ :=
  eq_univ_of_forall fun y ↦ monotone_vertices h y.property

@[simp]
theorem levelSet_self (n : ℕ) : levelSet n n = univ :=
  levelSet_eq_univ le_rfl

/-- The corners are in every `levelSet m n`. -/
theorem cornerVertex_mem_levelSet (m n : ℕ) (i : Fin 3) : cornerVertex n i ∈ levelSet m n := by
  simp

/-- **The walk watched on its own level.** Since every step moves to a different vertex, the
successive disjoint hits of the set of all vertices are the times `0, 1, 2, …`, almost surely. -/
theorem ae_walkLaw_disjointHits_levelSet_self (n : ℕ) (x : ↥(vertices n)) :
    ∀ᵐ ω ∂walkLaw n x, ∀ k, disjointHits (levelSet n n) ω k = k := by
  filter_upwards [ae_walkLaw_mem_neighbors n x] with ω hω
  refine disjointHits_eq_natCast (fun k ↦ by simp) fun k h ↦ ?_
  exact notMem_neighbors_self n (ω k) (h ▸ hω k)

/-! ### The crossing time -/

/-- The crossing time of the level-`n` graph: the first time at which a path is at the corner `p₁`
or at the corner `p₂`, and `⊤` if there is none. -/
def crossingTime (n : ℕ) (ω : ℕ → ↥(vertices n)) : WithTop ℕ :=
  Function.hittingAfter ω {cornerVertex n 1, cornerVertex n 2} 0

theorem crossingTime_def (n : ℕ) (ω : ℕ → ↥(vertices n)) :
    crossingTime n ω = Function.hittingAfter ω {cornerVertex n 1, cornerVertex n 2} 0 := (rfl)

/-- The crossing time is a stopping time of the coordinate filtration. -/
theorem isStoppingTime_crossingTime (n : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ↥(vertices n))) (crossingTime n) := by
  rw [funext (crossingTime_def n)]
  exact Filtration.adapted_piLE.isStoppingTime_hittingAfter (toFinite _).measurableSet

theorem measurable_crossingTime (n : ℕ) : Measurable (crossingTime n) :=
  (isStoppingTime_crossingTime n).measurable'

/-- The crossing time divided by `5^n`, read as `0` when the crossing time is `⊤`. -/
def scaledCrossingTime (n : ℕ) (ω : ℕ → ↥(vertices n)) : ℝ :=
  ((crossingTime n ω).untopD 0 : ℕ) / 5 ^ n

theorem scaledCrossingTime_def (n : ℕ) (ω : ℕ → ↥(vertices n)) :
    scaledCrossingTime n ω = ((crossingTime n ω).untopD 0 : ℕ) / 5 ^ n := (rfl)

theorem measurable_scaledCrossingTime (n : ℕ) : Measurable (scaledCrossingTime n) := by
  rw [funext (scaledCrossingTime_def n)]
  exact (measurable_of_countable fun t : WithTop ℕ ↦ ((t.untopD 0 : ℕ) : ℝ) / 5 ^ n).comp
    (measurable_crossingTime n)

/-- On the triangle, the graph of level `0`, the walk started at `p₀` is at `p₁` or `p₂` after one
step. -/
theorem ae_walkLaw_crossingTime_zero :
    ∀ᵐ ω ∂walkLaw 0 (cornerVertex 0 0), crossingTime 0 ω = 1 := by
  filter_upwards [ae_walkLaw_apply_zero 0 (cornerVertex 0 0),
    ae_walkLaw_mem_neighbors 0 (cornerVertex 0 0)] with ω h0 hω
  have h1 := hω 0
  rw [h0, coe_cornerVertex, neighbors_zero_corner] at h1
  rw [crossingTime_def, ← Nat.cast_one, Function.hittingAfter_eq_natCast_iff]
  refine ⟨zero_le_one, ?_, fun j hj ↦ ?_⟩
  · simpa [Subtype.ext_iff] using h1
  · obtain rfl : j = 0 := Nat.lt_one_iff.1 hj.2
    simp [h0, Subtype.ext_iff, corner_injective.eq_iff]

end TauCeti.SierpinskiGasket
