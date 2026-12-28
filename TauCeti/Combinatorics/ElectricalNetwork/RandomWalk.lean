/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Harmonic
public import TauCeti.Data.ENNReal.Weights
public import TauCeti.MeasureTheory.MeasurableSpace.Subtype
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.Kernel.Invariance

/-!
# The random walk of an electrical network

The random walk of an electrical network on an arbitrary (possibly infinite) vertex type `V`
normalizes the conductances `ENNReal.ofReal (c x ·)` by their `ℝ≥0∞`-sum
`∑' y, ENNReal.ofReal (c x y)` when that sum is nonzero and finite, and stays at `x` (point mass
`PMF.pure x`) when that sum is `0` or `∞`. At a vertex `x` with finitely many nonzero conductances
(always the case on a finite vertex type), this agrees with stepping from `x` to `y` with
probability `c x y / c x` when `c x > 0` and staying at `x` when `c x = 0`. The walk is not made
lazy: from a vertex with positive finite total conductance it stays at `x` only through a loop.

On a locally finite (in particular, finite) connected network the walk is irreducible, every vertex
reaching every other along the edges of the graph of the network. On a finite vertex type, the walk
is reversible with respect to the measure `π {x} = c x / c_G`, where `c_G` is the total weight:
the flow `π {x} * P(x, y) = c x y / c_G` from `x` to `y` is symmetric in `x` and `y`. Hence
`π` is invariant, and it is a probability measure as soon as `c_G > 0`. Conversely, on a finite
state space, every Markov kernel that is reversible with respect to a probability measure charging
every point is the walk of the network with conductances `c x y = π {x} * κ x {y}`, whose
invariant measure is `π`. Every such reversible Markov chain on a finite state space is thus the
walk of an electrical network, which is what lets voltages and effective resistances describe
hitting probabilities and hitting times of reversible chains.

On a locally finite network with countably many vertices, the walk is reversible with respect to the
measure `x ↦ c x`, which is not normalized and may be infinite.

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
  positive weight, and `TauCeti.ElectricalNetwork.sub_integral_walk_eq_iff`: there the eigenvalue
  equations of the walk and of the network agree.
* `TauCeti.ElectricalNetwork.isReversible_walk`: the walk is reversible with respect to
  `stationaryMeasure`, so (`TauCeti.ElectricalNetwork.invariant_walk`) this measure is invariant.
* `TauCeti.ElectricalNetwork.ofReal_weight_mul_walk_apply_singleton`: at a vertex `x` with finitely
  many nonzero conductances, `c x * P(x, y) = c x y`.
* `TauCeti.ElectricalNetwork.IsLocallyFiniteNetwork.isReversible_walk`: on countably many vertices,
  the walk of a locally finite network is reversible with respect to the measure `x ↦ c x`.
* `TauCeti.ElectricalNetwork.integral_stationaryMeasure`: the integral of `f` under
  `stationaryMeasure` is the weighted average `(∑ x, c x * f x) / c_G`.
* `TauCeti.ElectricalNetwork.isClosedSet_walk_setOf_reachable`: the walk never leaves a connected
  component in one step.
* `TauCeti.ElectricalNetwork.walk_induce`: on a set of vertices that no edge leaves, the walk of the
  induced network is the restriction of the walk.
* `TauCeti.ElectricalNetwork.isIrreducible_walk`: on a connected network with finite
  `ℝ≥0∞`-sums of conductances at every vertex the walk is irreducible.
* `TauCeti.ElectricalNetwork.walk_ofIsReversible` and
  `TauCeti.ElectricalNetwork.stationaryMeasure_ofIsReversible`: a Markov kernel reversible with
  respect to a probability measure charging every point is the walk of a network, with that
  measure as its stationary measure.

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
otherwise. The normalization uses this `ℝ≥0∞`-sum rather than `N.weight x`, so it also covers
vertices with infinitely many summable positive conductances, at which `N.weight x = 0`. At a
vertex with finitely many nonzero conductances (always the case on a finite vertex type) it moves to
`y` with probability `c x y / c x` when `c x > 0` and stays at `x` when `c x = 0`. -/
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

/-- If `N.cond x` has finite support, the `ℝ≥0∞`-sum of the conductances at `x` is
`ENNReal.ofReal (N.weight x)`. -/
theorem tsum_ofReal_cond_eq_ofReal_weight {N : ElectricalNetwork V} {x : V}
    (hfin : (Function.support (N.cond x)).Finite) :
    ∑' y, ENNReal.ofReal (N.cond x y) = ENNReal.ofReal (N.weight x) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (N.nonneg x) (summable_of_hasFiniteSupport hfin),
    tsum_eq_finsum hfin, weight_def]

/-- In a locally finite network, the `ℝ≥0∞`-sum of the conductances at every vertex is finite. -/
theorem IsLocallyFiniteNetwork.tsum_ofReal_cond_ne_top {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) (x : V) :
    ∑' y, ENNReal.ofReal (N.cond x y) ≠ ∞ :=
  (tsum_ofReal_cond_eq_ofReal_weight (N.isLocallyFiniteNetwork_def.1 hlf x)).trans_ne
    ENNReal.ofReal_ne_top

/-- From a vertex of positive weight the walk moves to `y` with probability `c x y / c x`. A
positive weight forces `N.cond x` to have finite support, so no finiteness hypothesis is needed. -/
@[simp]
theorem walkPMF_apply {x : V} (hx : 0 < N.weight x) (y : V) :
    N.walkPMF x y = ENNReal.ofReal (N.cond x y / N.weight x) := by
  have hsum := tsum_ofReal_cond_eq_ofReal_weight
    (hasFiniteSupport_of_finsum_ne_zero (f := N.cond x) (N.weight_def x ▸ hx.ne'))
  have h0 : ∑' z, ENNReal.ofReal (N.cond x z) ≠ 0 := by
    rw [hsum, ENNReal.ofReal_ne_zero_iff]; exact hx
  rw [N.walkPMF_apply_of_tsum_ne_zero_of_ne_top h0 (hsum ▸ ENNReal.ofReal_ne_top),
    hsum, ENNReal.ofReal_div_of_pos hx, div_eq_mul_inv]

/-- From a vertex of weight zero with finitely many nonzero conductances (automatic on a finite
vertex type) the walk does not move. -/
@[simp]
theorem walkPMF_of_weight_eq_zero {x : V} (hx : N.weight x = 0)
    (hfin : (Function.support (N.cond x)).Finite := by exact Set.toFinite _) :
    N.walkPMF x = PMF.pure x :=
  N.walkPMF_of_tsum_eq_zero <| by
    rw [tsum_ofReal_cond_eq_ofReal_weight hfin, hx, ENNReal.ofReal_zero]

/-- **Isomorphic networks have the same walk.** If a bijection `e` of the vertices preserves the
conductances at `x`, the walk moves from `e x` to `e y` with the probability with which it moves
from `x` to `y`. -/
theorem walkPMF_equiv_apply {W : Type*} {N : ElectricalNetwork V} {N' : ElectricalNetwork W}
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
    {N : ElectricalNetwork V} {N' : ElectricalNetwork W} (e : V ≃ W) {x : V}
    (h : ∀ y, N'.cond (e x) (e y) = N.cond x y) : (N.walk x).map e = N'.walk (e x) := by
  rw [walk_apply, walk_apply, PMF.toMeasure_map e _ .of_discrete]
  congr 1
  ext w
  obtain ⟨y, rfl⟩ := e.surjective w
  rw [walkPMF_equiv_apply e h, PMF.map_apply,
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

/-- The walk stays forever at a vertex of weight zero with finitely many nonzero conductances
(automatic on a finite vertex type). -/
@[simp]
theorem walk_apply_of_weight_eq_zero {x : V} (hx : N.weight x = 0)
    (hfin : (Function.support (N.cond x)).Finite := by exact Set.toFinite _) :
    N.walk x = Measure.dirac x := by
  rw [walk_apply, N.walkPMF_of_weight_eq_zero hx hfin, PMF.toMeasure_pure]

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

/-- The walk stays at a vertex of weight zero with finitely many nonzero conductances (automatic on
a finite vertex type), so a potential keeps its value there. -/
theorem integral_walk_of_weight_eq_zero (f : V → ℝ) {x : V} (hx : N.weight x = 0)
    (hfin : (Function.support (N.cond x)).Finite := by exact Set.toFinite _) :
    ∫ y, f y ∂N.walk x = f x := by
  rw [N.walk_apply_of_weight_eq_zero hx hfin, integral_dirac]

/-- The mean of a potential after one step of the walk from a vertex of positive weight. A positive
weight forces `N.cond x` to have finite support, so no finiteness hypothesis is needed. -/
theorem integral_walk (f : V → ℝ) {x : V} (hx : 0 < N.weight x) :
    ∫ y, f y ∂N.walk x = (∑ᶠ y, N.cond x y * f y) / N.weight x := by
  have hfin : (Function.support (N.cond x)).Finite :=
    hasFiniteSupport_of_finsum_ne_zero (f := N.cond x) (N.weight_def x ▸ hx.ne')
  -- The walk steps into the finite set of the `y` with `c x y ≠ 0`.
  have hae : ∀ᵐ y ∂N.walk x, y ∈ (hfin.toFinset : Set V) := by
    rw [ae_iff, walk_apply, PMF.toMeasure_apply_eq_zero_iff _ .of_discrete, Set.disjoint_right]
    intro y hy
    have hc : N.cond x y = 0 := by simpa using hy
    simp [N.walkPMF_apply hx, hc]
  rw [← Measure.restrict_eq_self_of_ae_mem hae, setIntegral_finset _ IntegrableOn.finset,
    finsum_eq_sum_of_support_subset (s := hfin.toFinset) _
      (by simp), Finset.sum_div]
  simp_rw [smul_eq_mul, measureReal_def, N.toReal_walk_apply_singleton hx, div_mul_eq_mul_div]

/-- **The eigenvalue equations of the walk and of the network.** At a vertex `x` of positive weight,
a potential `f` satisfies `f x - (P f) x = l * f x`, for the transition operator `P` of the walk,
exactly when `∑ y, c x y * (f x - f y) = l * c x * f x`. -/
theorem sub_integral_walk_eq_iff {f : V → ℝ} {x : V} (hx : 0 < N.weight x) (l : ℝ) :
    f x - ∫ y, f y ∂N.walk x = l * f x ↔
      ∑ᶠ y, N.cond x y * (f x - f y) = l * N.weight x * f x := by
  have hfin : (Function.support (N.cond x)).Finite :=
    hasFiniteSupport_of_finsum_ne_zero (f := N.cond x) (N.weight_def x ▸ hx.ne')
  have hc := hx.ne'
  simp only [N.integral_walk f hx, mul_sub]
  rw [finsum_sub_distrib (hfin.subset (Function.support_mul_subset_left _ _))
    (hfin.subset (Function.support_mul_subset_left _ _)), ← finsum_mul, ← N.weight_def]
  field_simp

/-- **Detailed balance** for the weights: at a vertex `x` with finitely many nonzero conductances
(automatic on a finite vertex type), the flow `c x * P(x, y)` from `x` to `y` is the conductance
`c x y`. -/
theorem ofReal_weight_mul_walk_apply_singleton (x y : V)
    (hfin : (Function.support (N.cond x)).Finite := by exact Set.toFinite _) :
    ENNReal.ofReal (N.weight x) * N.walk x {y} = ENNReal.ofReal (N.cond x y) := by
  rcases (N.weight_nonneg x).eq_or_lt with hx | hx
  · simp [← hx, (N.weight_eq_zero_iff hfin).1 hx.symm y]
  · rw [N.walk_apply_singleton hx, ← ENNReal.ofReal_mul hx.le, mul_div_cancel₀ _ hx.ne']

/-- On a locally finite network with countably many vertices, the random walk is reversible with
respect to the measure that gives each vertex `x` its weight `c x`. -/
theorem IsLocallyFiniteNetwork.isReversible_walk [Countable V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) :
    N.walk.IsReversible (Measure.count.withDensity fun x => ENNReal.ofReal (N.weight x)) := by
  -- The flow from `x` to `y` is the conductance `c x y`.
  have hflow (x y : V) :=
    N.ofReal_weight_mul_walk_apply_singleton x y (N.isLocallyFiniteNetwork_def.1 hlf x)
  refine Kernel.isReversible_iff_singleton.2 fun x y => ?_
  simp only [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
    Measure.count_singleton, mul_one, hflow, N.symm x y]

variable [Fintype V]

/-- A potential is harmonic at a vertex exactly when it equals its mean after one step of the
walk. At a vertex of weight zero the walk stays put, so this also holds there. -/
theorem harmonicAt_iff_integral_walk {f : V → ℝ} {x : V} :
    N.HarmonicAt f x ↔ ∫ y, f y ∂N.walk x = f x := by
  rcases (N.weight_nonneg x).eq_or_lt with hx | hx
  · simp [N.integral_walk_of_weight_eq_zero f hx.symm, hx.symm]
  rw [N.harmonicAt_iff, N.integral_walk f hx, finsum_eq_sum_of_fintype,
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

/-- **Reversibility of the walk**: the walk of a network is reversible with respect to its
stationary measure `π {x} = c x / c_G`. -/
theorem isReversible_walk : N.walk.IsReversible N.stationaryMeasure :=
  Kernel.isReversible_iff_singleton.2 fun x y => by
    rw [stationaryMeasure_singleton_mul_walk_apply_singleton,
      stationaryMeasure_singleton_mul_walk_apply_singleton, N.symm]

/-- The stationary measure `π {x} = c x / c_G` is invariant under the walk. -/
theorem invariant_walk : N.walk.Invariant N.stationaryMeasure :=
  N.isReversible_walk.invariant

section OfIsReversible

variable {κ : Kernel V V} {π : Measure V}

/-- The network of a kernel `κ` reversible with respect to a measure `π`: the conductance between
`x` and `y` is the flow `π {x} * κ x {y}`, symmetric by detailed balance. When `κ` is Markov and
`π` is a finite measure charging every point, its walk is `κ`
(`TauCeti.ElectricalNetwork.walk_ofIsReversible`). -/
noncomputable def ofIsReversible (κ : Kernel V V) (π : Measure V) (hκ : κ.IsReversible π) :
    ElectricalNetwork V where
  cond x y := (π {x} * κ x {y}).toReal
  symm x y := by rw [Kernel.isReversible_iff_singleton.1 hκ x y]
  nonneg _ _ := ENNReal.toReal_nonneg

/-- The conductance between `x` and `y` in the network of a reversible kernel is the flow
`π {x} * κ x {y}`. -/
@[simp]
theorem ofIsReversible_cond (hκ : κ.IsReversible π) (x y : V) :
    (ofIsReversible κ π hκ).cond x y = (π {x} * κ x {y}).toReal := (rfl)

/-- In the network of a Markov kernel reversible with respect to a measure `π`, the weight of a
vertex is the real part of its mass under `π` (which is `0` for an infinite mass). -/
@[simp]
theorem weight_ofIsReversible [IsMarkovKernel κ] (hκ : κ.IsReversible π) (x : V) :
    (ofIsReversible κ π hκ).weight x = (π {x}).toReal := by
  simp [weight_eq_sum, ENNReal.toReal_mul, ← Finset.mul_sum, ← measureReal_def]

/-- The network of a Markov kernel reversible with respect to a probability measure has total
weight `1`. -/
@[simp]
theorem totalWeight_ofIsReversible [IsMarkovKernel κ] [IsProbabilityMeasure π]
    (hκ : κ.IsReversible π) : (ofIsReversible κ π hκ).totalWeight = 1 := by
  simp [totalWeight_def, ← measureReal_def]

/-- **Reversible kernels are walks of networks**: a Markov kernel reversible with respect to a
finite measure `π` charging every point is the walk of the network with conductances
`c x y = π {x} * κ x {y}`. -/
theorem walk_ofIsReversible [IsMarkovKernel κ] [IsFiniteMeasure π] (hκ : κ.IsReversible π)
    (hπ : ∀ x, π {x} ≠ 0) : (ofIsReversible κ π hκ).walk = κ := by
  refine Kernel.ext fun x => Measure.ext_of_singleton fun y => ?_
  have hx : 0 < (π {x}).toReal := ENNReal.toReal_pos (hπ x) (measure_ne_top π {x})
  rw [walk_apply_singleton _ (by rwa [weight_ofIsReversible])]
  simp [ENNReal.toReal_mul, hx.ne', measure_ne_top]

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
