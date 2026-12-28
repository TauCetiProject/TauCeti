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

/-!
# The simple random walk on the level graphs of the Sierpiński gasket

The level network `levelNetwork n` puts the same conductance `(5/3)^n` on every edge of the
level-`n` graph and has no loops, so its random walk is the simple random walk on that graph:
from a vertex `x` it moves to each of the neighbours of `x` with probability one over their
number (`levelNetwork_walk_apply_singleton`), which is `1/2` at the three corners and `1/4` at
every other vertex. So one step of the walk averages a function over the neighbours
(`integral_levelNetwork_walk`). `walkLaw n x` is the law of its path started at `x`, a probability
measure on paths `ℕ → V_n`. Almost every path moves along an edge at every step
(`ae_walkLaw_forall_mem_edges`), in particular to a different vertex.

`crossingTime n ω` is the first time at which the path `ω` is at the corner `p₁` or at the corner
`p₂`, or `⊤` if there is none. Its mean under the path law is the mean hitting time of
`{p₁, p₂}` by the walk (`lintegral_crossingTime`). On the triangle `G₀`, the walk started at `p₀`
crosses in one step (`map_crossingTime_zero`).

These walks are the objects of Barlow's construction of Brownian motion on the gasket from its
graph approximations. There (Barlow, Lemma 2.15 and Proposition 2.17), watched on the vertices
of a lower level, the walk on a finer graph is the walk on the coarser one slowed down by
independent crossing times, and the crossing time of the level-`n` graph from `p₀` has the law of
generation `n` of the Galton–Watson process whose offspring law is
`TauCeti.SierpinskiGasket.crossingLaw`.

## Main definitions

* `TauCeti.SierpinskiGasket.walkLaw n x`: the path law of the simple random walk on the level-`n`
  graph started at `x`.
* `TauCeti.SierpinskiGasket.crossingTime n ω`: the first time at which `ω` is at `p₁` or `p₂`.

## Main results

* `TauCeti.SierpinskiGasket.levelNetwork_walk_apply_singleton`: the transition probabilities of
  the walk of the level network.
* `TauCeti.SierpinskiGasket.integral_levelNetwork_walk`: one step of the walk averages a function
  over the neighbours.
* `TauCeti.SierpinskiGasket.ae_walkLaw_forall_mem_edges`: almost surely the walk moves along an
  edge at every step.
* `TauCeti.SierpinskiGasket.map_crossingTime_zero`: on the triangle the crossing time from `p₀`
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

/-! ### The crossing time -/

/-- The crossing time of the level-`n` graph: the first time `t ≥ 0` at which the path `ω` is at
the corner `p₁` or at the corner `p₂`, and `⊤` if there is none. -/
def crossingTime (n : ℕ) (ω : ℕ → ↥(vertices n)) : WithTop ℕ :=
  Function.hittingAfter ω {cornerVertex n 1, cornerVertex n 2} 0

theorem crossingTime_def (n : ℕ) (ω : ℕ → ↥(vertices n)) :
    crossingTime n ω = Function.hittingAfter ω {cornerVertex n 1, cornerVertex n 2} 0 :=
  (rfl)

@[fun_prop]
theorem measurable_crossingTime (n : ℕ) : Measurable (crossingTime n) := by
  rw [funext (crossingTime_def n)]
  exact measurable_hittingAfter_coord (Set.toFinite _).measurableSet 0

/-- The mean crossing time of the walk started at `x` is the mean hitting time of `{p₁, p₂}`. -/
theorem lintegral_crossingTime (n : ℕ) (x : ↥(vertices n)) :
    ∫⁻ ω, ENat.toENNReal (crossingTime n ω) ∂walkLaw n x =
      (levelNetwork n).walk.meanHittingTime (Measure.dirac x)
        {cornerVertex n 1, cornerVertex n 2} := by
  simp_rw [Kernel.meanHittingTime_def, walkLaw_def, crossingTime_def]

/-- On the triangle, the walk started at `p₀` reaches `p₁` or `p₂` at time `1`. -/
theorem map_crossingTime_zero :
    (walkLaw 0 (cornerVertex 0 0)).map (crossingTime 0) = Measure.dirac 1 := by
  have h : ∀ᵐ ω ∂walkLaw 0 (cornerVertex 0 0), crossingTime 0 ω = 1 := by
    filter_upwards [ae_walkLaw_apply_zero (cornerVertex 0 0),
      ae_walkLaw_forall_apply_succ_ne (cornerVertex 0 0)] with ω h0 hne
    -- The only vertices of `G₀` are the three corners, and the first step leaves `p₀`.
    have h1 : ω 1 ∈ ({cornerVertex 0 1, cornerVertex 0 2} : Set ↥(vertices 0)) := by
      obtain ⟨i, hi⟩ := exists_cornerVertex_eq_iff.2 (ω 1).property
      have hi0 : i ≠ 0 := by
        rintro rfl
        exact hne 0 (by rw [zero_add, h0, hi])
      rw [← hi, Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases i <;> simp at hi0 ⊢
    have h0' : ω 0 ∉ ({cornerVertex 0 1, cornerVertex 0 2} : Set ↥(vertices 0)) := by
      simp [h0, Subtype.ext_iff, corner_injective.eq_iff]
    rw [crossingTime_def]
    refine le_antisymm
      ((Function.hittingAfter_le_of_mem zero_le_one h1).trans_eq WithTop.coe_one)
      (Function.le_hittingAfter_iff.2 fun s _ hs => ?_)
    rcases Nat.eq_zero_or_pos s with rfl | hs'
    · exact absurd hs h0'
    · exact WithTop.one_le_coe.2 hs'
  rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]

end TauCeti.SierpinskiGasket
