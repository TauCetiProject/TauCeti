/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Harmonic
public import TauCeti.MeasureTheory.MeasurableSpace.Subtype
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.Kernel.Invariance
import TauCeti.Data.ENNReal.Weights
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The random walk of an electrical network

The random walk of an electrical network on an arbitrary (possibly infinite) vertex type `V`
normalizes the conductances `ENNReal.ofReal (c x ·)` by their `ℝ≥0∞`-sum
`∑' y, ENNReal.ofReal (c x y)` when that sum is nonzero and finite, and stays at `x` (point mass
`PMF.pure x`) when that sum is `0` or `∞`. In terms of the weight `c x`, the walk steps from `x` to
`y` with probability `c x y / c x` when `c x > 0` and stays at `x` when `c x = 0`. The walk is not
made lazy: from a vertex of positive weight it stays at `x` only through a loop.

On a connected network with finite weights, in particular on every connected locally finite network,
the walk is irreducible, every vertex reaching every other along the edges of the graph of the
network.
On a finite vertex type, the walk is reversible with respect to the measure `π {x} = c x / c_G`,
where `c_G` is the total weight: the flow `π {x} * P(x, y) = c x y / c_G` from `x` to `y` is
symmetric in `x` and `y`. Hence `π` is invariant, and it is a probability measure as soon as
`c_G > 0`.

On a network with finite weights, the walk is reversible with respect to counting measure weighted
by `c x`. This measure is not normalized and need not be finite. Conversely, on a countable state
space, every Markov kernel that is reversible with respect to a measure `π` giving every point a
positive finite mass is the walk of the network with conductances `c x y = π {x} * κ x {y}`, whose
weights are the masses of the points under `π`. Every such reversible Markov chain is thus the walk
of an electrical network, which is what lets voltages and effective resistances describe hitting
probabilities and hitting times of reversible chains.

## Main definitions

* `TauCeti.ElectricalNetwork.walkPMF`: the transition law of the walk from a vertex.
* `TauCeti.ElectricalNetwork.walk`: the random walk, a Markov kernel.
* `TauCeti.ElectricalNetwork.stationaryMeasure`: the measure `π {x} = c x / c_G`.
* `TauCeti.ElectricalNetwork.ofIsReversible`: the network of a kernel reversible with respect to a
  measure.

## Main results

* `TauCeti.ElectricalNetwork.walk_apply_singleton`: `P(x, y) = c x y / c x` when `c x > 0`.
* `TauCeti.ElectricalNetwork.map_walk_equiv`: a bijection of the vertices that preserves the
  conductances carries the walk of one network to that of the other.
* `TauCeti.ElectricalNetwork.integral_walk`: the mean of a potential after one step from a vertex of
  positive weight, and `TauCeti.ElectricalNetwork.sub_integral_walk_eq_iff`: there, for a potential
  `f` with `∑' y, c x y * f y` convergent (automatic on a finite vertex type), the eigenvalue
  equations of the walk and of the network agree.
* `TauCeti.ElectricalNetwork.hasSum_cond_mul_sub_integral_walk`: at a vertex with summable
  conductances, the currents that such a potential drives out of `x` sum to `c x` times the
  difference of `f x` and the mean of `f` after one step of the walk.
* `TauCeti.ElectricalNetwork.isReversible_walk`: on a finite vertex type, the walk is reversible
  with respect to `stationaryMeasure`, so (`TauCeti.ElectricalNetwork.invariant_walk`) this measure
  is invariant.
* `TauCeti.ElectricalNetwork.ofReal_weight_mul_walk_apply_singleton`: at a vertex `x` with summable
  conductances, `c x * P(x, y) = c x y`.
* `TauCeti.ElectricalNetwork.isReversible_walk_withDensity_weight`: the walk of a network with
  finite weights is reversible with respect to counting measure weighted by `c x`.
* `TauCeti.ElectricalNetwork.integral_stationaryMeasure`: on a finite vertex type, the integral of
  `f` under `stationaryMeasure` is the weighted average `(∑ x, c x * f x) / c_G`.
* `TauCeti.ElectricalNetwork.isClosedSet_walk_setOf_reachable`: the walk never leaves a connected
  component in one step.
* `TauCeti.ElectricalNetwork.walk_induce`: on a set of vertices that no edge leaves, the walk of the
  induced network is the restriction of the walk.
* `TauCeti.ElectricalNetwork.isIrreducible_walk`: on a connected network with finite
  `ℝ≥0∞`-sums of conductances at every vertex the walk is irreducible.
* `TauCeti.ElectricalNetwork.walk_ofIsReversible`: on a countable vertex type, a Markov kernel
  reversible with respect to a measure that gives every point a positive finite mass is the walk of
  a network, whose weights are these masses (`TauCeti.ElectricalNetwork.weight_ofIsReversible`).
* `TauCeti.ElectricalNetwork.stationaryMeasure_ofIsReversible`: on a finite vertex type, the
  network of a Markov kernel reversible with respect to a probability measure has this measure as
  its stationary measure.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, §9.1.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §2.1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

namespace ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-- The transition law of the random walk from `x`: the conductances `c x ·` normalized by their
sum `∑' y, c x y` in `ℝ≥0∞` when this sum is nonzero and finite, and the point mass at `x`
otherwise. In terms of the weight, it moves to `y` with probability `c x y / c x` when `c x > 0`
(`walkPMF_apply`) and stays at `x` when `c x = 0` (`walkPMF_of_weight_eq_zero`). -/
noncomputable def walkPMF (x : V) : PMF V :=
  if h : (∑' y, ENNReal.ofReal (N.cond x y)) ≠ 0 ∧ (∑' y, ENNReal.ofReal (N.cond x y)) ≠ ∞ then
    PMF.normalize (fun y => ENNReal.ofReal (N.cond x y)) h.1 h.2
  else PMF.pure x

/-- When the `ℝ≥0∞`-sum of the conductances at `x` is nonzero and finite, the transition law is
their normalization. -/
theorem walkPMF_of_tsum_ne_zero_of_ne_top {x : V} (h0 : ∑' y, ENNReal.ofReal (N.cond x y) ≠ 0)
    (htop : ∑' y, ENNReal.ofReal (N.cond x y) ≠ ∞) :
    N.walkPMF x = PMF.normalize (fun y => ENNReal.ofReal (N.cond x y)) h0 htop :=
  dite_eq_left ⟨h0, htop⟩

/-- When the `ℝ≥0∞`-sum of the conductances at `x` is nonzero and finite, the transition
probability from `x` to `y` is `c x y / ∑' z, c x z` in `ℝ≥0∞`. -/
theorem walkPMF_apply_of_tsum_ne_zero_of_ne_top {x : V}
    (h0 : ∑' z, ENNReal.ofReal (N.cond x z) ≠ 0)
    (htop : ∑' z, ENNReal.ofReal (N.cond x z) ≠ ∞) (y : V) :
    N.walkPMF x y = ENNReal.ofReal (N.cond x y) * (∑' z, ENNReal.ofReal (N.cond x z))⁻¹ := by
  rw [N.walkPMF_of_tsum_ne_zero_of_ne_top h0 htop, PMF.normalize_apply]

/-- When the `ℝ≥0∞`-sum of the conductances at `x` vanishes, the walk stays at `x`. -/
@[simp]
theorem walkPMF_of_tsum_eq_zero {x : V} (h : ∑' y, ENNReal.ofReal (N.cond x y) = 0) :
    N.walkPMF x = PMF.pure x :=
  dite_eq_right fun h' => h'.1 h

/-- When the `ℝ≥0∞`-sum of the conductances at `x` is infinite, the walk stays at `x`. -/
@[simp]
theorem walkPMF_of_tsum_eq_top {x : V} (h : ∑' y, ENNReal.ofReal (N.cond x y) = ∞) :
    N.walkPMF x = PMF.pure x :=
  dite_eq_right fun h' => h'.2 h

/-- From a vertex `x` of positive weight the walk moves to `y` with probability `c x y / c x`.
Positive weight implies that the conductances at `x` are summable, so no separate summability
hypothesis is needed. -/
@[simp]
theorem walkPMF_apply {x : V} (hx : 0 < N.weight x) (y : V) :
    N.walkPMF x y = ENNReal.ofReal (N.cond x y / N.weight x) := by
  have hsum := tsum_ofReal_cond_eq_ofReal_weight (N.summable_cond_of_weight_pos hx)
  have h0 : ∑' z, ENNReal.ofReal (N.cond x z) ≠ 0 := by
    rw [hsum, ENNReal.ofReal_ne_zero_iff]; exact hx
  rw [N.walkPMF_apply_of_tsum_ne_zero_of_ne_top h0 (hsum ▸ ENNReal.ofReal_ne_top),
    hsum, ENNReal.ofReal_div_of_pos hx, div_eq_mul_inv]

/-- From a vertex of weight zero the walk does not move. This also holds when the weight is the junk
value `0`: then the `ℝ≥0∞`-sum of the conductances is infinite. -/
@[simp]
theorem walkPMF_of_weight_eq_zero {x : V} (hx : N.weight x = 0) : N.walkPMF x = PMF.pure x := by
  by_cases htop : ∑' y, ENNReal.ofReal (N.cond x y) = ∞
  · exact N.walkPMF_of_tsum_eq_top htop
  · refine N.walkPMF_of_tsum_eq_zero ?_
    rw [tsum_ofReal_cond_eq_ofReal_weight ((ENNReal.tsum_ofReal_ne_top_iff (N.nonneg x)).1 htop),
      hx, ENNReal.ofReal_zero]

/-- **Isomorphic networks have the same walk.** If a bijection `e` of the vertices preserves the
conductances at `x`, the walk moves from `e x` to `e y` with the probability with which it moves
from `x` to `y`. -/
theorem walkPMF_equiv_apply {W : Type*} {N' : ElectricalNetwork W}
    (e : V ≃ W) {x : V} (h : ∀ y, N'.cond (e x) (e y) = N.cond x y) (y : V) :
    N'.walkPMF (e x) (e y) = N.walkPMF x y := by
  classical
  have hsum : ∑' z, ENNReal.ofReal (N'.cond (e x) z) = ∑' z, ENNReal.ofReal (N.cond x z) := by
    simp only [← e.tsum_eq fun z => ENNReal.ofReal (N'.cond (e x) z), h]
  by_cases h0 : ∑' z, ENNReal.ofReal (N.cond x z) = 0
  · rw [N.walkPMF_of_tsum_eq_zero h0, N'.walkPMF_of_tsum_eq_zero (hsum.trans h0),
      PMF.pure_apply, PMF.pure_apply]
    exact if_congr e.apply_eq_iff_eq rfl rfl
  by_cases htop : ∑' z, ENNReal.ofReal (N.cond x z) = ∞
  · rw [N.walkPMF_of_tsum_eq_top htop, N'.walkPMF_of_tsum_eq_top (hsum.trans htop),
      PMF.pure_apply, PMF.pure_apply]
    exact if_congr e.apply_eq_iff_eq rfl rfl
  rw [N.walkPMF_apply_of_tsum_ne_zero_of_ne_top h0 htop,
    N'.walkPMF_apply_of_tsum_ne_zero_of_ne_top (hsum.trans_ne h0) (hsum.trans_ne htop), hsum, h]

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- The random walk of a network on a discrete measurable vertex type, the Markov kernel whose row
at `x` is `walkPMF x`. -/
noncomputable def walk : Kernel V V :=
  Kernel.ofPMF N.walkPMF

/-- The row of the walk at `x` is the measure of its transition law. -/
theorem walk_apply (x : V) : N.walk x = (N.walkPMF x).toMeasure :=
  Kernel.ofPMF_apply N.walkPMF x

instance : IsMarkovKernel N.walk :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF N.walkPMF))

/-- The walk steps from `x` to `y` with the probability its transition law gives `y`. -/
@[simp]
theorem walk_apply_singleton_eq_walkPMF (x y : V) : N.walk x {y} = N.walkPMF x y :=
  Kernel.ofPMF_apply_singleton N.walkPMF x y

/-- **Isomorphic networks have the same walk**, for the kernels: a bijection `e` of the vertices
that preserves the conductances at `x` carries the step of the walk from `x` to that from `e x`. -/
theorem map_walk_equiv {W : Type*} [MeasurableSpace W] [DiscreteMeasurableSpace W]
    {N' : ElectricalNetwork W} (e : V ≃ W) {x : V}
    (h : ∀ y, N'.cond (e x) (e y) = N.cond x y) : (N.walk x).map e = N'.walk (e x) := by
  rw [walk_apply, walk_apply, PMF.toMeasure_map e _ .of_discrete]
  congr 1
  ext w
  obtain ⟨y, rfl⟩ := e.surjective w
  rw [N.walkPMF_equiv_apply e h, PMF.map_apply,
    tsum_eq_single y fun z hz => ite_eq_right (e.injective.ne hz.symm), ite_eq_left rfl]

/-- The walk steps from a vertex `x` of positive weight to `y` with probability `c x y / c x`. -/
theorem walk_apply_singleton {x : V} (hx : 0 < N.weight x) (y : V) :
    N.walk x {y} = ENNReal.ofReal (N.cond x y / N.weight x) := by
  rw [walk_apply_singleton_eq_walkPMF, N.walkPMF_apply hx]

/-- The real transition probability from a vertex `x` of positive weight to `y` is
`c x y / c x`. -/
theorem toReal_walk_apply_singleton {x : V} (hx : 0 < N.weight x) (y : V) :
    (N.walk x {y}).toReal = N.cond x y / N.weight x := by
  rw [N.walk_apply_singleton hx, ENNReal.toReal_ofReal (div_nonneg (N.nonneg x y) hx.le)]

/-- At a vertex of weight zero the one-step transition measure is the point mass at that vertex. -/
@[simp]
theorem walk_apply_of_weight_eq_zero {x : V} (hx : N.weight x = 0) :
    N.walk x = Measure.dirac x := by
  rw [walk_apply, N.walkPMF_of_weight_eq_zero hx, PMF.toMeasure_pure]

/-- From a vertex `x` whose conductances have finite `ℝ≥0∞`-sum (automatic on a finite vertex
type), the walk steps to `y` with positive probability when `c x y > 0`. -/
theorem walk_apply_singleton_pos {x y : V} (hxy : 0 < N.cond x y)
    (htop : ∑' z, ENNReal.ofReal (N.cond x z) ≠ ∞ := by
      exact IsLocallyFiniteNetwork.tsum_ofReal_cond_ne_top (isLocallyFiniteNetwork_of_finite _) _) :
    0 < N.walk x {y} := by
  have h0 : ∑' z, ENNReal.ofReal (N.cond x z) ≠ 0 := fun h =>
    (ENNReal.ofReal_pos.2 hxy).ne' (tsum_eq_zero_iff.1 h y)
  rw [walk_apply_singleton_eq_walkPMF, N.walkPMF_apply_of_tsum_ne_zero_of_ne_top h0 htop]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hxy).ne' (ENNReal.inv_ne_zero.2 htop)

/-- The walk never steps from `x` to another vertex `y` with `c x y = 0`. -/
theorem walk_apply_singleton_eq_zero_of_cond_eq_zero {x y : V} (hne : y ≠ x)
    (hc : N.cond x y = 0) : N.walk x {y} = 0 := by
  rw [walk_apply_singleton_eq_walkPMF]
  by_cases h0 : ∑' z, ENNReal.ofReal (N.cond x z) = 0
  · simp [N.walkPMF_of_tsum_eq_zero h0, hne]
  by_cases htop : ∑' z, ENNReal.ofReal (N.cond x z) = ∞
  · simp [N.walkPMF_of_tsum_eq_top htop, hne]
  · simp [N.walkPMF_apply_of_tsum_ne_zero_of_ne_top h0 htop, hc]

/-- The walk leaves a vertex only along an edge of the graph of the network: if it steps from
`x` to a different vertex `y` with nonzero probability, then `x` and `y` are adjacent. -/
theorem adj_of_walk_apply_singleton_ne_zero {x y : V} (hxy : x ≠ y) (h : N.walk x {y} ≠ 0) :
    N.graph.Adj x y := by
  refine N.graph_adj.2 ⟨hxy, ?_⟩
  rw [walk_apply_singleton_eq_walkPMF] at h
  -- Where the walk stays put, it gives `y ≠ x` probability `0`.
  have hpure : N.walkPMF x ≠ PMF.pure x := fun hx => h (by simp [hx, hxy.symm])
  have h0 : ∑' z, ENNReal.ofReal (N.cond x z) ≠ 0 := fun h0 => hpure (N.walkPMF_of_tsum_eq_zero h0)
  have htop : ∑' z, ENNReal.ofReal (N.cond x z) ≠ ∞ := fun ht => hpure (N.walkPMF_of_tsum_eq_top ht)
  rw [N.walkPMF_apply_of_tsum_ne_zero_of_ne_top h0 htop] at h
  exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 (left_ne_zero_of_mul h))

/-- If the conductances at every vertex have finite `ℝ≥0∞`-sum (automatic on a finite vertex
type), a vertex reaches, for the walk, every vertex joined to it by a walk in the graph of the
network. -/
theorem reaches_walk_of_reachable {x y : V} (h : N.graph.Reachable x y)
    (htop : ∀ z, ∑' w, ENNReal.ofReal (N.cond z w) ≠ ∞ := by
      exact IsLocallyFiniteNetwork.tsum_ofReal_cond_ne_top (isLocallyFiniteNetwork_of_finite _)) :
    N.walk.Reaches x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Kernel.Reaches.refl x
  | tail _ hyz ih =>
    exact ih.trans
      (Kernel.reaches_of_pos (N.walk_apply_singleton_pos (N.cond_pos_of_adj hyz) (htop _)))

/-- The connected component of a vertex `x` in the graph of the network is closed for the walk: from
each of its vertices, the walk stays in it with probability `1`. -/
theorem isClosedSet_walk_setOf_reachable (x : V) :
    N.walk.IsClosedSet {y | N.graph.Reachable x y} := by
  refine (Kernel.isClosedSet_def _ _).2 fun y hy => ?_
  rw [walk_apply, PMF.toMeasure_apply_eq_zero_iff _ .of_discrete, Set.disjoint_right]
  intro z hxz
  have hyz : ¬N.graph.Reachable y z := fun h => hxz (SimpleGraph.Reachable.trans hy h)
  have hne : z ≠ y := fun h => hyz (h ▸ .refl _)
  have hc : N.cond y z = 0 :=
    ((N.nonneg y z).eq_or_lt.resolve_right fun h => hyz (N.reachable_of_cond_pos h)).symm
  rw [PMF.mem_support_iff, not_not, ← walk_apply_singleton_eq_walkPMF]
  exact N.walk_apply_singleton_eq_zero_of_cond_eq_zero hne hc

/-- If no edge of positive conductance leaves the set of vertices `S`, the walk of the induced
network `N.induce S` is the restriction of the walk of `N` to `S`. -/
theorem walk_induce {S : Set V} (hS : ∀ x ∈ S, ∀ y, 0 < N.cond x y → y ∈ S) :
    (N.induce S).walk = N.walk.subtype (.of_discrete : MeasurableSet S) := by
  -- Pushed forward along the inclusion, the transition laws agree.
  have hmap (x : S) : ((N.induce S).walkPMF x).map Subtype.val = N.walkPMF x := by
    have hsum : ∑' y, ENNReal.ofReal ((N.induce S).cond x y) =
        ∑' y, ENNReal.ofReal (N.cond x y) := by
      simp only [induce_cond]
      exact tsum_subtype_eq_of_support_subset (f := fun y => ENNReal.ofReal (N.cond x y))
        fun y hy => hS x x.property y (ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hy))
    by_cases h0 : ∑' y, ENNReal.ofReal (N.cond x y) = 0
    · rw [walkPMF_of_tsum_eq_zero _ (hsum.trans h0), walkPMF_of_tsum_eq_zero _ h0, PMF.pure_map]
    by_cases htop : ∑' y, ENNReal.ofReal (N.cond x y) = ∞
    · rw [walkPMF_of_tsum_eq_top _ (hsum.trans htop), walkPMF_of_tsum_eq_top _ htop, PMF.pure_map]
    ext y
    rw [PMF.map_apply, N.walkPMF_apply_of_tsum_ne_zero_of_ne_top h0 htop]
    by_cases hy : y ∈ S
    · rw [tsum_eq_single ⟨y, hy⟩ fun z hz => ite_eq_right fun h => hz (Subtype.ext h.symm),
        ite_eq_left rfl,
        walkPMF_apply_of_tsum_ne_zero_of_ne_top _ (hsum.trans_ne h0) (hsum.trans_ne htop), hsum,
        induce_cond]
    · have hc : N.cond x y = 0 :=
        (not_lt.1 fun h => hy (hS x x.property y h)).antisymm (N.nonneg x y)
      rw [hc, ENNReal.ofReal_zero, zero_mul]
      exact tsum_eq_zero_iff.2 fun z => ite_eq_right fun h : y = z => hy (h ▸ z.property)
  refine Kernel.ext fun x => ?_
  rw [Kernel.subtype_apply, walk_apply, walk_apply, ← hmap x,
    ← PMF.toMeasure_map _ _ measurable_subtypeVal,
    (MeasurableEmbedding.subtypeVal .of_discrete).comap_map]

/-- **Irreducibility of the walk**: on a preconnected network, in particular on a connected one,
whose conductances have finite `ℝ≥0∞`-sum at every vertex (automatic on a finite vertex type),
the walk is irreducible with respect to the counting measure, that is, every vertex reaches every
vertex. -/
theorem isIrreducible_walk (hN : N.graph.Preconnected)
    (htop : ∀ z, ∑' w, ENNReal.ofReal (N.cond z w) ≠ ∞ := by
      exact IsLocallyFiniteNetwork.tsum_ofReal_cond_ne_top (isLocallyFiniteNetwork_of_finite _)) :
    Kernel.IsIrreducible Measure.count N.walk :=
  Kernel.isIrreducible_count_iff_forall_reaches.2 fun x y =>
    N.reaches_walk_of_reachable (hN x y) htop

/-- On a locally finite preconnected network, the random walk is irreducible with respect to the
counting measure. -/
theorem IsLocallyFiniteNetwork.isIrreducible_walk {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) (hN : N.graph.Preconnected) :
    Kernel.IsIrreducible Measure.count N.walk :=
  N.isIrreducible_walk hN hlf.tsum_ofReal_cond_ne_top

/-- The walk stays at a vertex of weight zero, so the mean of a function after one step from there
is its value at the vertex. -/
theorem integral_walk_of_weight_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : V → E) {x : V} (hx : N.weight x = 0) :
    ∫ y, f y ∂N.walk x = f x := by
  rw [N.walk_apply_of_weight_eq_zero hx, integral_dirac]

/-- The mean of a potential after one step of the walk from a vertex of positive weight. If the
potential is not integrable, that is, if the series on the right does not converge, both sides are
the junk value `0`. -/
theorem integral_walk (f : V → ℝ) {x : V} (hx : 0 < N.weight x) :
    ∫ y, f y ∂N.walk x = (∑' y, N.cond x y * f y) / N.weight x := by
  rw [walk_apply, PMF.integral_eq_tsum_of_finiteDimensional, ← tsum_div_const]
  refine tsum_congr fun y => ?_
  rw [N.walkPMF_apply hx, ENNReal.toReal_ofReal (div_nonneg (N.nonneg x y) hx.le), smul_eq_mul,
    div_mul_eq_mul_div]

/-- At a vertex `x` with summable conductances, let `f` be a potential with `∑' y, c x y * f y`
convergent (both automatic on a finite vertex type). Then the currents `c x y * (f x - f y)` out of
`x` are summable, and their sum is `c x` times the difference of `f x` and the mean of `f` after one
step of the walk from `x`. -/
theorem hasSum_cond_mul_sub_integral_walk {f : V → ℝ} {x : V}
    (hsum : Summable (N.cond x) := by exact .of_finite)
    (hf : Summable fun y => N.cond x y * f y := by exact .of_finite) :
    HasSum (fun y => N.cond x y * (f x - f y)) (N.weight x * (f x - ∫ y, f y ∂N.walk x)) := by
  rcases (N.weight_nonneg x).eq_or_lt with hx | hx
  · simp [← hx, (N.weight_eq_zero_iff hsum).1 hx.symm]
  · convert (hsum.hasSum.mul_right (f x)).sub hf.hasSum using 1
    · ext y
      ring
    · rw [N.integral_walk f hx, ← N.weight_def, mul_sub, mul_div_cancel₀ _ hx.ne']

/-- **The eigenvalue equations of the walk and of the network.** At a vertex `x` of positive weight,
a potential `f` with `∑' y, c x y * f y` convergent (automatic on a finite vertex type) satisfies
`f x - (P f) x = l * f x`, for the transition operator `P` of the walk, exactly when
`∑' y, c x y * (f x - f y) = l * c x * f x`. -/
theorem sub_integral_walk_eq_iff {f : V → ℝ} {x : V} (hx : 0 < N.weight x) (l : ℝ)
    (hf : Summable fun y => N.cond x y * f y := by exact .of_finite) :
    f x - ∫ y, f y ∂N.walk x = l * f x ↔
      ∑' y, N.cond x y * (f x - f y) = l * N.weight x * f x := by
  rw [(N.hasSum_cond_mul_sub_integral_walk (N.summable_cond_of_weight_pos hx) hf).tsum_eq,
    mul_comm l (N.weight x), mul_assoc, mul_right_inj' hx.ne']

/-- **Detailed balance** for the weights: at a vertex `x` with summable conductances (automatic on a
finite vertex type), the flow `c x * P(x, y)` from `x` to `y` is the conductance `c x y`. -/
theorem ofReal_weight_mul_walk_apply_singleton (x y : V)
    (hsum : Summable (N.cond x) := by exact .of_finite) :
    ENNReal.ofReal (N.weight x) * N.walk x {y} = ENNReal.ofReal (N.cond x y) := by
  rcases (N.weight_nonneg x).eq_or_lt with hx | hx
  · simp [← hx, (N.weight_eq_zero_iff hsum).1 hx.symm y]
  · rw [N.walk_apply_singleton hx, ← ENNReal.ofReal_mul hx.le, mul_div_cancel₀ _ hx.ne']

/-- On a network with finite weights, the random walk is reversible with respect to the measure that
gives each vertex `x` its weight `c x`. The vertex type may be uncountable. -/
theorem isReversible_walk_withDensity_weight (hsum : ∀ x, Summable (N.cond x)) :
    N.walk.IsReversible (Measure.count.withDensity fun x => ENNReal.ofReal (N.weight x)) :=
  (Kernel.isReversible_ofPMF_withDensity_count_iff _ _).2 fun x y => by
    simp only [← walk_apply_singleton_eq_walkPMF,
      N.ofReal_weight_mul_walk_apply_singleton _ _ (hsum _), N.symm x y]

/-! ### The network of a reversible kernel -/

/-- The network of a kernel `κ` reversible with respect to a measure `π`: the conductance between
`x` and `y` is the flow `π {x} * κ x {y}` as a real number, symmetric by detailed balance. An
infinite flow gives conductance `0`, the junk value of `ENNReal.toReal`. On a countable vertex type,
when `κ` is Markov and `π` gives every point a positive finite mass, its walk is `κ`
(`TauCeti.ElectricalNetwork.walk_ofIsReversible`). -/
noncomputable def ofIsReversible (κ : Kernel V V) (π : Measure V) (hκ : κ.IsReversible π) :
    ElectricalNetwork V where
  cond x y := (π {x} * κ x {y}).toReal
  symm x y := by rw [hκ.mul_apply_singleton x y]
  nonneg _ _ := ENNReal.toReal_nonneg

/-- The conductance between `x` and `y` in the network of a reversible kernel is the flow
`π {x} * κ x {y}` as a real number, which is `0` for an infinite flow. -/
@[simp]
theorem ofIsReversible_cond {κ : Kernel V V} {π : Measure V} (hκ : κ.IsReversible π) (x y : V) :
    (ofIsReversible κ π hκ).cond x y = (π {x} * κ x {y}).toReal := (rfl)

/-- On a countable vertex type, in the network of a Markov kernel reversible with respect to a
measure `π`, the weight of a vertex is the real part of its mass under `π` (which is `0` for an
infinite mass). -/
@[simp]
theorem weight_ofIsReversible [Countable V] {κ : Kernel V V} [IsMarkovKernel κ] {π : Measure V}
    (hκ : κ.IsReversible π) (x : V) : (ofIsReversible κ π hκ).weight x = (π {x}).toReal := by
  simp only [weight_def, ofIsReversible_cond, ENNReal.toReal_mul, tsum_mul_left]
  rw [← ENNReal.tsum_toReal_eq fun y => measure_ne_top (κ x) {y}, Measure.tsum_apply_singleton,
    measure_univ, ENNReal.toReal_one, mul_one]

/-- **Reversible kernels are walks of networks**: on a countable vertex type, a Markov kernel
reversible with respect to a measure `π` that gives every point a positive finite mass is the walk
of the network with conductances `c x y = π {x} * κ x {y}`. -/
theorem walk_ofIsReversible [Countable V] {κ : Kernel V V} [IsMarkovKernel κ] {π : Measure V}
    (hκ : κ.IsReversible π) (h0 : ∀ x, π {x} ≠ 0) (htop : ∀ x, π {x} ≠ ∞) :
    (ofIsReversible κ π hκ).walk = κ := by
  refine Kernel.ext fun x => Measure.ext_of_singleton fun y => ?_
  have hx : 0 < (π {x}).toReal := ENNReal.toReal_pos (h0 x) (htop x)
  rw [walk_apply_singleton _ (by rwa [weight_ofIsReversible])]
  simp [ENNReal.toReal_mul, hx.ne', measure_ne_top]

variable [Fintype V]

/-- On a finite network, a potential is harmonic at a vertex exactly when it equals its mean after
one step of the walk. At a vertex of weight zero the walk stays put, so this also holds there. -/
theorem harmonicAt_iff_integral_walk {f : V → ℝ} {x : V} :
    N.HarmonicAt f x ↔ ∫ y, f y ∂N.walk x = f x := by
  rcases (N.weight_nonneg x).eq_or_lt with hx | hx
  · simp [hx.symm]
  rw [N.harmonicAt_iff, N.integral_walk f hx, tsum_fintype,
    div_eq_iff hx.ne', mul_comm (f x)]

/-- The stationary measure of the walk, `π {x} = c x / c_G`. It is a probability measure when the
total weight is positive (`TauCeti.ElectricalNetwork.isProbabilityMeasure_stationaryMeasure`),
and the zero measure when the total weight vanishes. -/
noncomputable def stationaryMeasure : Measure V :=
  ∑ x, ENNReal.ofReal (N.weight x / N.totalWeight) • Measure.dirac x

/-- The stationary measure gives the vertex `x` the mass `c x / c_G`. -/
@[simp]
theorem stationaryMeasure_singleton (x : V) :
    N.stationaryMeasure {x} = ENNReal.ofReal (N.weight x / N.totalWeight) := by
  classical
  simp [stationaryMeasure, Set.indicator_apply]

/-- On a network of positive total weight the stationary measure is a probability measure. -/
theorem isProbabilityMeasure_stationaryMeasure (h : 0 < N.totalWeight) :
    IsProbabilityMeasure N.stationaryMeasure := by
  refine ⟨?_⟩
  rw [← Finset.coe_univ, ← sum_measure_singleton]
  simp_rw [stationaryMeasure_singleton]
  exact ENNReal.sum_ofReal_div_eq_one (fun x _ => N.weight_nonneg x) N.totalWeight_def.symm h

/-- The stationary measure of a finite network is finite, also when the total weight vanishes. -/
instance isFiniteMeasure_stationaryMeasure : IsFiniteMeasure N.stationaryMeasure := by
  refine ⟨?_⟩
  rw [← Finset.coe_univ, ← sum_measure_singleton]
  simp [ENNReal.sum_lt_top]

/-- The real mass of the vertex `x` under the stationary measure is `c x / c_G`. -/
@[simp]
theorem measureReal_stationaryMeasure_singleton (x : V) :
    N.stationaryMeasure.real {x} = N.weight x / N.totalWeight := by
  rw [measureReal_def, stationaryMeasure_singleton,
    ENNReal.toReal_ofReal (div_nonneg (N.weight_nonneg x) N.totalWeight_nonneg)]

/-- The integral of `f` under the stationary measure is its weighted average
`(∑ x, c x * f x) / c_G`. -/
theorem integral_stationaryMeasure (f : V → ℝ) :
    ∫ x, f x ∂N.stationaryMeasure = (∑ x, N.weight x * f x) / N.totalWeight := by
  simp [integral_fintype Integrable.of_finite, Finset.sum_div, div_mul_eq_mul_div]

/-- **Detailed balance**: under the stationary measure the flow `π {x} * P(x, y)` from `x` to `y`
is `c x y / c_G`. -/
theorem stationaryMeasure_singleton_mul_walk_apply_singleton (x y : V) :
    N.stationaryMeasure {x} * N.walk x {y} = ENNReal.ofReal (N.cond x y / N.totalWeight) := by
  rw [stationaryMeasure_singleton, div_eq_mul_inv (N.weight x),
    ENNReal.ofReal_mul (N.weight_nonneg x), mul_right_comm,
    N.ofReal_weight_mul_walk_apply_singleton x y, ← ENNReal.ofReal_mul (N.nonneg x y),
    ← div_eq_mul_inv]

/-- **Reversibility of the walk**: the walk of a finite network is reversible with respect to its
stationary measure `π {x} = c x / c_G`. -/
theorem isReversible_walk : N.walk.IsReversible N.stationaryMeasure :=
  Kernel.isReversible_iff_singleton.2 fun x y => by
    rw [stationaryMeasure_singleton_mul_walk_apply_singleton,
      stationaryMeasure_singleton_mul_walk_apply_singleton, N.symm]

/-- The stationary measure `π {x} = c x / c_G` of a finite network is invariant under the walk. -/
theorem invariant_walk : N.walk.Invariant N.stationaryMeasure :=
  N.isReversible_walk.invariant

section OfIsReversible

variable {κ : Kernel V V} {π : Measure V}

/-- The network of a Markov kernel reversible with respect to a probability measure has total
weight `1`. -/
@[simp]
theorem totalWeight_ofIsReversible [IsMarkovKernel κ] [IsProbabilityMeasure π]
    (hκ : κ.IsReversible π) : (ofIsReversible κ π hκ).totalWeight = 1 := by
  simp [totalWeight_def, ← measureReal_def]

/-- The stationary measure of the network of a Markov kernel reversible with respect to a
probability measure `π` is `π`. -/
@[simp]
theorem stationaryMeasure_ofIsReversible [IsMarkovKernel κ] [IsProbabilityMeasure π]
    (hκ : κ.IsReversible π) : (ofIsReversible κ π hκ).stationaryMeasure = π := by
  refine Measure.ext_of_singleton fun x => ?_
  rw [stationaryMeasure_singleton, totalWeight_ofIsReversible, div_one, weight_ofIsReversible,
    ENNReal.ofReal_toReal (measure_ne_top π {x})]

end OfIsReversible

end ElectricalNetwork

end TauCeti
