/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.SierpinskiGasket.Neighbors
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic
public import TauCeti.Probability.MarkovChain.Reachability
public import TauCeti.Probability.Process.HittingTime.Disjoint
import TauCeti.Combinatorics.ElectricalNetwork.GreenFunction

/-!
# The simple random walk on the level graphs of the Sierpiński gasket

The level network `levelNetwork n` puts the same conductance `(5/3)^n` on every edge of the
level-`n` graph and has no loops, so its random walk is the simple random walk on that graph:
from a vertex `x` it moves to each of the neighbours of `x` with probability one over their
number (`levelNetwork_walk_apply_singleton`), which is `1/2` at the three corners and `1/4` at
every other vertex. `walkLaw n x` is the law of its path started at `x`, a probability measure on
paths `ℕ → V_n`. Almost every path moves along an edge at every step
(`ae_walkLaw_forall_mem_edges`), in particular to a different vertex.

The vertices of level `m ≤ n` are vertices of level `n`. They form the set `levelSet m n`, on which
the walk of level `n` is watched to compare it with the walk of level `m`. Watched on all the
vertices of its own level, the walk makes its successive disjoint hits at the times `0, 1, 2, …`
(`ae_walkLaw_disjointHits_levelSet_self`). For any levels `m` and `n`, every disjoint hit of
`V_m` by the walk of level `n` is almost surely finite
(`ae_walkLaw_forall_disjointHits_levelSet_ne_top`).

`crossingTime n ω` is the first time at which the path `ω` is at the corner `p₁` or at the corner
`p₂`, or `⊤` if there is none. Its mean under the path law is the mean hitting time of
`{p₁, p₂}` by the walk (`lintegral_crossingTime`). On the triangle `G₀`, the walk started at `p₀`
crosses in one step (`ae_walkLaw_crossingTime_zero`, `map_crossingTime_zero`). To compare the
crossing times of different levels one divides them by `5^n`, which gives `scaledCrossingTime n`.

These walks are the objects of Barlow's construction of Brownian motion on the gasket from its
graph approximations. There (Barlow, Lemma 2.15 and Proposition 2.17), watched on the vertices
of a lower level, the walk on a finer graph is the walk on the coarser one slowed down by
independent crossing times, and the crossing time of the level-`n` graph from `p₀` has the law of
generation `n` of the Galton–Watson process whose offspring law is
`TauCeti.SierpinskiGasket.crossingLaw`.

## Main definitions

* `TauCeti.SierpinskiGasket.walkLaw n x`: the path law of the simple random walk on the level-`n`
  graph started at `x`.
* `TauCeti.SierpinskiGasket.levelSet m n`: the points of `V_m` as a set of vertices of level `n`.
* `TauCeti.SierpinskiGasket.crossingTime n ω`: the first time at which `ω` is at `p₁` or `p₂`.
* `TauCeti.SierpinskiGasket.scaledCrossingTime n ω`: the crossing time divided by `5^n`.

## Main results

* `TauCeti.SierpinskiGasket.levelNetwork_walk_apply_singleton`: the transition probabilities of
  the walk of the level network.
* `TauCeti.SierpinskiGasket.integral_levelNetwork_walk`: one step of the walk averages a function
  over the neighbours.
* `TauCeti.SierpinskiGasket.walkLaw_real_apply_one_eq`: after one step the walk is at each neighbour
  of its starting point with the same probability.
* `TauCeti.SierpinskiGasket.ae_walkLaw_forall_mem_edges`: almost surely the walk moves along an
  edge at every step.
* `TauCeti.SierpinskiGasket.ae_walkLaw_disjointHits_levelSet_self`: watched on all the vertices of
  its own level, the walk makes its successive disjoint hits at the times `0, 1, 2, …`.
* `TauCeti.SierpinskiGasket.ae_walkLaw_forall_disjointHits_levelSet_ne_top`: watched on the
  vertices of any level, the walk almost surely has infinitely many disjoint hits.
* `TauCeti.SierpinskiGasket.isStoppingTime_crossingTime`: the crossing time is a stopping time.
* `TauCeti.SierpinskiGasket.ae_walkLaw_crossingTime_zero` and
  `TauCeti.SierpinskiGasket.map_crossingTime_zero`: on the triangle the crossing time from `p₀`
  is `1`.

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, §2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal

namespace TauCeti.SierpinskiGasket

variable {n : ℕ}

/-! ### The walk of the level network -/

/-- The walk of the level network moves from `x` to each neighbour `y` of `x` with probability
one over the number of neighbours of `x`, and to no other vertex: it is the simple random walk on
the level-`n` graph. -/
theorem levelNetwork_walk_apply_singleton (x y : ↥(vertices n)) :
    (levelNetwork n).walk x {y} =
      if s((x : Plane), y) ∈ edges n then ((neighbors n x).card : ℝ≥0∞)⁻¹ else 0 := by
  have hcard : (0 : ℝ) < (neighbors n x).card := Nat.cast_pos.2 (card_neighbors_pos x.property)
  have hpos : 0 < (levelNetwork n).weight x := by
    rw [levelNetwork_weight]
    positivity
  rw [ElectricalNetwork.walk_apply_singleton _ hpos, levelNetwork_cond, levelNetwork_weight]
  split_ifs
  · rw [div_mul_cancel_left₀ (by positivity), ENNReal.ofReal_inv_of_pos hcard,
      ENNReal.ofReal_natCast]
  · simp

/-- The walk of the level network never stays at a vertex. -/
@[simp↓]
theorem levelNetwork_walk_apply_singleton_self (x : ↥(vertices n)) :
    (levelNetwork n).walk x {x} = 0 := by
  rw [levelNetwork_walk_apply_singleton]
  simp [mk_self_notMem_edges]

/-- The mean of a function of the plane after one step of the walk of the level network from `x` is
its mean over the neighbours of `x`. -/
theorem integral_levelNetwork_walk (n : ℕ) (f : Plane → ℝ) (x : ↥(vertices n)) :
    ∫ y, f y ∂(levelNetwork n).walk x =
      (∑ y ∈ neighbors n x, f y) / (neighbors n x).card := by
  classical
  have hc : (0 : ℝ) < (neighbors n x).card := Nat.cast_pos.2 (card_neighbors_pos x.property)
  rw [(levelNetwork n).integral_walk (fun y : ↥(vertices n) ↦ f y)
    (by rw [levelNetwork_weight]; positivity), levelNetwork_weight, finsum_eq_sum_of_fintype]
  simp only [levelNetwork_cond, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum, sum_filter_mem_edges_eq_sum_neighbors,
    mul_div_mul_left _ _ (by positivity)]

/-! ### The path law -/

/-- The path law of the simple random walk on the level-`n` graph started at `x`: the law of the
Markov chain started at `x` whose transition kernel is the walk of `levelNetwork n`. -/
def walkLaw (n : ℕ) (x : ↥(vertices n)) : Measure (ℕ → ↥(vertices n)) :=
  markovChainLaw (Measure.dirac x) (levelNetwork n).walk

theorem walkLaw_def (n : ℕ) (x : ↥(vertices n)) :
    walkLaw n x = markovChainLaw (Measure.dirac x) (levelNetwork n).walk :=
  (rfl)

instance (n : ℕ) (x : ↥(vertices n)) : IsProbabilityMeasure (walkLaw n x) := by
  rw [walkLaw_def]
  infer_instance

/-- The walk started at `x` is almost surely at `x` at time `0`. -/
theorem ae_walkLaw_apply_zero (x : ↥(vertices n)) : ∀ᵐ ω ∂walkLaw n x, ω 0 = x := by
  rw [walkLaw_def]
  exact markovChainLaw_dirac_ae_apply_zero _ x

/-- After one step, the walk started at `x` is at each neighbour `z` of `x` with the same
probability, one over the number of neighbours. -/
theorem walkLaw_real_apply_one_eq {x : ↥(vertices n)} {z : Plane} (hz : z ∈ neighbors n x) :
    (walkLaw n x).real {ω | (ω 1 : Plane) = z} = ((neighbors n x).card : ℝ)⁻¹ := by
  have hzn : z ∈ vertices n := mem_vertices_of_mem_neighbors (mem_neighbors_comm.1 hz)
  have hpre : {ω : ℕ → ↥(vertices n) | (ω 1 : Plane) = z} = (fun ω ↦ ω 1) ⁻¹' {⟨z, hzn⟩} := by
    ext ω
    simp [Subtype.ext_iff]
  rw [hpre, ← map_measureReal_apply (measurable_pi_apply 1) (measurableSet_singleton _),
    walkLaw_def, markovChainLaw_dirac_map_eval_one, measureReal_def,
    levelNetwork_walk_apply_singleton]
  simp [mem_neighbors.1 hz]

/-- Almost surely the walk moves along an edge of the level-`n` graph at every step. -/
theorem ae_walkLaw_forall_mem_edges (x : ↥(vertices n)) :
    ∀ᵐ ω ∂walkLaw n x, ∀ k, s((ω k : Plane), ω (k + 1)) ∈ edges n := by
  rw [walkLaw_def]
  filter_upwards [(levelNetwork n).walk.ae_forall_apply_singleton_ne_zero (Measure.dirac x)]
    with ω hω k
  have h := hω k
  rw [levelNetwork_walk_apply_singleton] at h
  by_contra hk
  exact h (by simp [hk])

/-- Almost surely the walk moves to a different vertex at every step. -/
theorem ae_walkLaw_forall_apply_succ_ne (x : ↥(vertices n)) :
    ∀ᵐ ω ∂walkLaw n x, ∀ k, ω (k + 1) ≠ ω k := by
  filter_upwards [ae_walkLaw_forall_mem_edges x] with ω hω k hk
  exact mk_self_notMem_edges n _ (hk ▸ hω k)

/-! ### The vertices of a lower level -/

/-- The points of `V_m` as a set of vertices of the level-`n` graph. -/
def levelSet (m n : ℕ) : Set ↥(vertices n) :=
  {y | (y : Plane) ∈ vertices m}

@[simp]
theorem mem_levelSet {m n : ℕ} {y : ↥(vertices n)} :
    y ∈ levelSet m n ↔ (y : Plane) ∈ vertices m := .rfl

/-- The set `levelSet m n` consists of the vertices of level `n` that lie in `V_m`. -/
theorem levelSet_def (m n : ℕ) : levelSet m n = {y : ↥(vertices n) | (y : Plane) ∈ vertices m} :=
  (rfl)

/-- The inclusion of a vertex of level `n` into level `n + 1` lands in the points of `V_n`. -/
theorem inclusion_mem_levelSet (x : ↥(vertices n)) :
    inclusion (vertices_subset_vertices_succ n) x ∈ levelSet n (n + 1) :=
  mem_levelSet.2 x.property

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
theorem ae_walkLaw_disjointHits_levelSet_self (x : ↥(vertices n)) :
    ∀ᵐ ω ∂walkLaw n x, ∀ k, disjointHits (levelSet n n) ω k = k := by
  filter_upwards [ae_walkLaw_forall_apply_succ_ne x] with ω hω
  exact disjointHits_eq_natCast (fun k ↦ by simp) hω

/-- **Every disjoint hit exists.** The walk on the level-`n` graph is recurrent and is at each of
the corners infinitely often. So almost surely it has infinitely many disjoint hits of `V_m`, from
any starting point and for any `m`. -/
theorem ae_walkLaw_forall_disjointHits_levelSet_ne_top (m : ℕ) (x : ↥(vertices n)) :
    ∀ᵐ ω ∂walkLaw n x, ∀ k, disjointHits (levelSet m n) ω k ≠ ⊤ := by
  have := (levelNetwork n).isIrreducible_walk (connected_levelNetwork n).preconnected
    (ElectricalNetwork.isLocallyFiniteNetwork_of_finite _).tsum_ofReal_cond_ne_top
  rw [walkLaw_def]
  have hrec := ((levelNetwork n).isPositiveRecurrent_walk x).isRecurrent
  filter_upwards [hrec.ae_forall_infinite_setOf_eq (Measure.dirac x)] with ω hω
  exact disjointHits_ne_top_of_infinite (cornerVertex_mem_levelSet m n 0)
    (cornerVertex_mem_levelSet m n 1) (by simp [Subtype.ext_iff, corner_injective.eq_iff])
    (hω _) (hω _)

/-! ### The crossing time -/

/-- The crossing time of the level-`n` graph: the first time `t ≥ 0` at which the path `ω` is at
the corner `p₁` or at the corner `p₂`, and `⊤` if there is none. -/
def crossingTime (n : ℕ) (ω : ℕ → ↥(vertices n)) : WithTop ℕ :=
  Function.hittingAfter ω {cornerVertex n 1, cornerVertex n 2} 0

theorem crossingTime_def (n : ℕ) (ω : ℕ → ↥(vertices n)) :
    crossingTime n ω = Function.hittingAfter ω {cornerVertex n 1, cornerVertex n 2} 0 :=
  (rfl)

/-- The crossing time is a stopping time of the coordinate filtration. -/
theorem isStoppingTime_crossingTime (n : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ↥(vertices n))) (crossingTime n) := by
  rw [funext (crossingTime_def n)]
  exact Filtration.adapted_piLE.isStoppingTime_hittingAfter (toFinite _).measurableSet

@[fun_prop]
theorem measurable_crossingTime (n : ℕ) : Measurable (crossingTime n) :=
  (isStoppingTime_crossingTime n).measurable'

/-- The crossing time divided by `5^n`, read as `0` when the crossing time is `⊤`. -/
def scaledCrossingTime (n : ℕ) (ω : ℕ → ↥(vertices n)) : ℝ :=
  ((crossingTime n ω).untopD 0 : ℕ) / 5 ^ n

theorem scaledCrossingTime_def (n : ℕ) (ω : ℕ → ↥(vertices n)) :
    scaledCrossingTime n ω = ((crossingTime n ω).untopD 0 : ℕ) / 5 ^ n :=
  (rfl)

/-- The scaled crossing time is nonnegative. -/
theorem scaledCrossingTime_nonneg (n : ℕ) (ω : ℕ → ↥(vertices n)) :
    0 ≤ scaledCrossingTime n ω := by
  rw [scaledCrossingTime_def]
  positivity

@[fun_prop]
theorem measurable_scaledCrossingTime (n : ℕ) : Measurable (scaledCrossingTime n) := by
  rw [funext (scaledCrossingTime_def n)]
  exact (measurable_of_countable fun t : WithTop ℕ ↦ ((t.untopD 0 : ℕ) : ℝ) / 5 ^ n).comp
    (measurable_crossingTime n)

/-- The mean crossing time of the walk started at `x` is the mean hitting time of `{p₁, p₂}`. -/
theorem lintegral_crossingTime (n : ℕ) (x : ↥(vertices n)) :
    ∫⁻ ω, ENat.toENNReal (crossingTime n ω) ∂walkLaw n x =
      (levelNetwork n).walk.meanHittingTime (Measure.dirac x)
        {cornerVertex n 1, cornerVertex n 2} := by
  simp_rw [Kernel.meanHittingTime_def, walkLaw_def, crossingTime_def]

/-- On the triangle, the walk started at `p₀` is almost surely at `p₁` or `p₂` after one step. -/
theorem ae_walkLaw_crossingTime_zero :
    ∀ᵐ ω ∂walkLaw 0 (cornerVertex 0 0), crossingTime 0 ω = 1 := by
  filter_upwards [ae_walkLaw_apply_zero (cornerVertex 0 0),
    ae_walkLaw_forall_mem_edges (cornerVertex 0 0)] with ω h0 hω
  have h1 := mem_neighbors.2 (hω 0)
  rw [h0, coe_cornerVertex, neighbors_zero_corner] at h1
  rw [crossingTime_def, ← Nat.cast_one, Function.hittingAfter_eq_natCast_iff]
  refine ⟨zero_le_one, ?_, fun j hj ↦ ?_⟩
  · simpa [Subtype.ext_iff] using h1
  · obtain rfl : j = 0 := Nat.lt_one_iff.1 hj.2
    simp [h0, Subtype.ext_iff, corner_injective.eq_iff]

/-- On the triangle, the crossing time of the walk started at `p₀` has the point mass at `1` as
law. -/
theorem map_crossingTime_zero :
    (walkLaw 0 (cornerVertex 0 0)).map (crossingTime 0) = Measure.dirac 1 := by
  rw [Measure.map_congr ae_walkLaw_crossingTime_zero, Measure.map_const, measure_univ, one_smul]

end TauCeti.SierpinskiGasket
