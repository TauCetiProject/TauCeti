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
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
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

On a network with finite weights, in particular on every locally finite network, a vertex reaches,
for the walk, exactly the vertices of its connected component in the graph of the network. So the
walk is irreducible exactly when this graph is preconnected.
On a finite vertex type, the walk is reversible with respect to the measure `π {x} = c x / c_G`,
where `c_G` is the total weight: the flow `π {x} * P(x, y) = c x y / c_G` from `x` to `y` is
symmetric in `x` and `y`. Hence `π` is invariant, and it is a probability measure as soon as
`c_G > 0`.

On a network with finite weights, the walk is reversible with respect to counting measure weighted
by `c x`. This measure is not normalized and need not be finite. Conversely, on every discrete
measurable space, possibly uncountable, every Markov kernel that is reversible with respect to a
measure `π` giving every point a positive finite mass is the walk of the network with conductances
`c x y = π {x} * κ x {y}`, whose weights are the masses of the points under `π`. Every such
reversible Markov chain is thus the walk of an electrical network, which is what lets voltages and
effective resistances describe hitting probabilities and hitting times of reversible chains. The
definition of this network needs only that the points are measurable, as in `ℝ` with its Borel sets;
the walk of a network is defined on discrete measurable spaces. In the other direction, the walk of
a network `N` with finite weights, with the measure given by these weights, leads back to the
network `N`.

## Main definitions

* `TauCeti.ElectricalNetwork.walkPMF`: the transition law of the walk from a vertex.
* `TauCeti.ElectricalNetwork.walk`: the random walk, a Markov kernel.
* `TauCeti.ElectricalNetwork.stationaryMeasure`: the measure `π {x} = c x / c_G`.
* `TauCeti.ElectricalNetwork.ofIsReversible`: the network of a kernel reversible with respect to a
  measure, on a measurable space whose points are measurable.

## Main results

* `TauCeti.ElectricalNetwork.walk_apply_singleton`: `P(x, y) = c x y / c x` when `c x > 0`.
* `TauCeti.ElectricalNetwork.map_walkPMF`: a map of the vertices, not necessarily injective, that
  adds up the conductances at `x` carries the step of the walk from `x` to that from its image.
* `TauCeti.ElectricalNetwork.map_walk_equiv`: a bijection of the vertices that preserves the
  conductances carries the walk of one network to that of the other.
* `TauCeti.ElectricalNetwork.integral_walk`: the mean of a potential after one step from a vertex of
  positive weight, and `TauCeti.ElectricalNetwork.sub_integral_walk_eq_iff`: there, for a potential
  `f` with `∑' y, c x y * f y` convergent (automatic on a finite vertex type), the eigenvalue
  equations of the walk and of the network agree.
* `TauCeti.ElectricalNetwork.weight_mul_integral_walk`: at a vertex with summable conductances, the
  mean of `f` after one step of the walk, multiplied by `c x`, is `∑' y, c x y * f y`.
* `TauCeti.ElectricalNetwork.hasSum_cond_mul_sub_integral_walk`: at a vertex with summable
  conductances, for a potential as in `TauCeti.ElectricalNetwork.sub_integral_walk_eq_iff` and every
  real number `r`, the sum of `c x y * (r - f y)` is `c x` times the difference of `r` and the mean
  of `f` after one step of the walk. For `r = f x` these are the currents that `f` drives out of
  `x`.
* `TauCeti.ElectricalNetwork.integral_walk_eq_self_iff`: at a vertex with summable conductances, the
  mean of `f` after one step of the walk is `f x` exactly when `∑' y, c x y * f y = c x * f x`.
* `TauCeti.ElectricalNetwork.isReversible_walk`: on a finite vertex type, the walk is reversible
  with respect to `stationaryMeasure`, so (`TauCeti.ElectricalNetwork.invariant_walk`) this measure
  is invariant.
* `TauCeti.ElectricalNetwork.ofReal_weight_mul_walk_apply_singleton`: at a vertex `x` with summable
  conductances, `c x * P(x, y) = c x y`.
* `TauCeti.ElectricalNetwork.isReversible_walk_withDensity_weight` and
  `TauCeti.ElectricalNetwork.invariant_walk_withDensity_weight`: counting measure weighted by `c x`
  is reversible and invariant for the walk of a network with finite weights.
* `TauCeti.ElectricalNetwork.integral_stationaryMeasure`: on a finite vertex type, the integral of
  `f` under `stationaryMeasure` is the weighted average `(∑ x, c x * f x) / c_G`.
* `TauCeti.ElectricalNetwork.isClosedSet_walk`: the walk never leaves a set of vertices that no edge
  leaves, for instance a connected component
  (`TauCeti.ElectricalNetwork.isClosedSet_walk_setOf_reachable`).
* `TauCeti.ElectricalNetwork.walk_induce`: on a set of vertices that no edge leaves, the walk of the
  induced network is the restriction of the walk.
* `TauCeti.ElectricalNetwork.reaches_walk_iff_reachable`: if the conductances at every vertex joined
  to `x`, except possibly `y`, are summable, `x` reaches `y` for the walk exactly when they are
  joined in the graph. One direction, `TauCeti.ElectricalNetwork.reachable_of_reaches_walk`, holds
  on every network.
* `TauCeti.ElectricalNetwork.isIrreducible_walk_iff`: on a network with finite weights, the walk is
  irreducible exactly when the graph is preconnected.
* `TauCeti.ElectricalNetwork.walk_ofIsReversible`: a Markov kernel reversible with respect to a
  measure that gives every point a positive finite mass is the walk of a network, whose weights are
  these masses (`TauCeti.ElectricalNetwork.weight_ofIsReversible_of_tsum_eq_one`).
  `TauCeti.ElectricalNetwork.walk_ofIsReversible_apply` is the statement at one vertex.
* `TauCeti.ElectricalNetwork.ofIsReversible_walk_withDensity_weight`: the network of the walk of a
  network `N` with finite weights, for the measure given by the weights, is `N`.
* `TauCeti.ElectricalNetwork.stationaryMeasure_ofIsReversible`: on a finite vertex type, the
  network of a Markov kernel reversible with respect to a finite measure has this measure, divided
  by its total mass, as its stationary measure.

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

/-- Let the conductance from `f x` to each vertex `w` be the sum, in `ℝ≥0∞`, of the conductances
from `x` to the vertices that `f` maps to `w`. Then `f` carries the transition law of the walk from
`x` to that of the walk from `f x`. -/
theorem map_walkPMF {W : Type*} {N' : ElectricalNetwork W} {f : V → W} {x : V}
    (h : ∀ w, ENNReal.ofReal (N'.cond (f x) w) = ∑' y : f ⁻¹' {w}, ENNReal.ofReal (N.cond x y)) :
    (N.walkPMF x).map f = N'.walkPMF (f x) := by
  have hsum : ∑' w, ENNReal.ofReal (N'.cond (f x) w) = ∑' y, ENNReal.ofReal (N.cond x y) :=
    (tsum_congr h).trans (tsum_fiberwise (fun y => ENNReal.ofReal (N.cond x y)) f)
  by_cases h0 : ∑' y, ENNReal.ofReal (N.cond x y) = 0
  · rw [walkPMF_of_tsum_eq_zero _ h0, walkPMF_of_tsum_eq_zero _ (hsum.trans h0), PMF.pure_map]
  by_cases htop : ∑' y, ENNReal.ofReal (N.cond x y) = ∞
  · rw [walkPMF_of_tsum_eq_top _ htop, walkPMF_of_tsum_eq_top _ (hsum.trans htop), PMF.pure_map]
  ext w
  rw [PMF.map_apply,
    N'.walkPMF_apply_of_tsum_ne_zero_of_ne_top (hsum.trans_ne h0) (hsum.trans_ne htop), hsum, h,
    tsum_subtype (f ⁻¹' {w}) fun y => ENNReal.ofReal (N.cond x y), ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [N.walkPMF_apply_of_tsum_ne_zero_of_ne_top h0 htop]
  obtain rfl | hy := eq_or_ne w (f y)
  · simp
  · simp [hy, hy.symm]

/-- Let an injective map `f` of the vertices preserve the conductances at `x`, and let its range
contain every vertex to which `f x` has positive conductance. Then it carries the transition law of
the walk from `x` to that of the walk from `f x`. -/
theorem map_walkPMF_of_injective {W : Type*} {N' : ElectricalNetwork W} {f : V → W}
    (hf : Function.Injective f) {x : V} (h : ∀ y, N'.cond (f x) (f y) = N.cond x y)
    (hrange : ∀ w, 0 < N'.cond (f x) w → w ∈ Set.range f) :
    (N.walkPMF x).map f = N'.walkPMF (f x) := by
  refine N.map_walkPMF fun w => ?_
  by_cases hw : w ∈ Set.range f
  · obtain ⟨y, rfl⟩ := hw
    have hy : f ⁻¹' {f y} = {y} := Set.ext fun z => by simp [hf.eq_iff]
    rw [hy, tsum_singleton y fun z => ENNReal.ofReal (N.cond x z), h]
  · have hc : N'.cond (f x) w = 0 :=
      (not_lt.1 fun hpos => hw (hrange w hpos)).antisymm (N'.nonneg _ w)
    rw [hc, ENNReal.ofReal_zero, Set.preimage_singleton_eq_empty.2 hw, tsum_empty]

/-- **Isomorphic networks have the same walk.** If a bijection `e` of the vertices preserves the
conductances at `x`, the walk moves from `e x` to `e y` with the probability with which it moves
from `x` to `y`. -/
theorem walkPMF_equiv_apply {W : Type*} {N' : ElectricalNetwork W}
    (e : V ≃ W) {x : V} (h : ∀ y, N'.cond (e x) (e y) = N.cond x y) (y : V) :
    N'.walkPMF (e x) (e y) = N.walkPMF x y := by
  rw [← N.map_walkPMF_of_injective e.injective h fun w _ => e.surjective w, PMF.map_apply,
    tsum_eq_single y fun z hz => ite_eq_right (e.injective.ne hz.symm), ite_eq_left rfl]

/-! ### The network of a reversible kernel -/

section ReversibleKernel

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The network of a kernel `κ` reversible with respect to a measure `π`, on a measurable space
whose points are measurable: the conductance between `x` and `y` is the flow `π {x} * κ x {y}` as a
real number, symmetric by detailed balance. Only the masses of single points enter. An infinite flow
gives conductance `0`, the junk value of `ENNReal.toReal`. On a discrete measurable space, when `κ`
is Markov and `π` gives every point a positive finite mass, the walk of this network is `κ`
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

/-- In the network of a kernel reversible with respect to a measure `π`, the weight of a vertex `x`
from which the kernel steps to the vertices with probabilities of sum `1` is the real part of the
mass of `x` under `π` (which is `0` for an infinite mass). On a countable vertex type, this is every
vertex if the kernel is Markov. -/
theorem weight_ofIsReversible_of_tsum_eq_one {κ : Kernel V V} {π : Measure V}
    (hκ : κ.IsReversible π) {x : V} (h1 : ∑' y, κ x {y} = 1) :
    (ofIsReversible κ π hκ).weight x = (π {x}).toReal := by
  simp only [weight_def, ofIsReversible_cond, ENNReal.toReal_mul, tsum_mul_left]
  rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top (h1.trans_ne ENNReal.one_ne_top)), h1,
    ENNReal.toReal_one, mul_one]

/-- On a countable vertex type, in the network of a kernel `κ` reversible with respect to a measure
`π`, the weight of a vertex `x` at which `κ x` is a probability measure, as at every vertex for a
Markov kernel, is the real part of the mass of `x` under `π` (which is `0` for an infinite mass). -/
@[simp]
theorem weight_ofIsReversible [Countable V] {κ : Kernel V V} {π : Measure V}
    (hκ : κ.IsReversible π) (x : V) [IsProbabilityMeasure (κ x)] :
    (ofIsReversible κ π hκ).weight x = (π {x}).toReal :=
  weight_ofIsReversible_of_tsum_eq_one hκ (by rw [Measure.tsum_apply_singleton, measure_univ])

end ReversibleKernel

/-! ### The walk as a kernel -/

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
  rw [walk_apply, walk_apply, PMF.toMeasure_map e _ .of_discrete,
    N.map_walkPMF_of_injective e.injective h fun w _ => e.surjective w]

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

/-- From a vertex `x` with summable conductances (automatic on a finite vertex type), the walk steps
to `y` with positive probability when `c x y > 0`. -/
theorem walk_apply_singleton_pos {x y : V} (hxy : 0 < N.cond x y)
    (hsum : Summable (N.cond x) := by exact .of_finite) : 0 < N.walk x {y} := by
  have hx : 0 < N.weight x := hxy.trans_le (N.cond_le_weight x y hsum)
  rw [N.walk_apply_singleton hx]
  exact ENNReal.ofReal_pos.2 (div_pos hxy hx)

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

/-- A vertex `x` reaches, for the walk, every vertex `y` joined to it in the graph of the network,
if the conductances at each of the vertices joined to `x`, except possibly `y`, are summable
(automatic on a finite vertex type). -/
theorem reaches_walk_of_reachable {x y : V} (h : N.graph.Reachable x y)
    (hsum : ∀ z, N.graph.Reachable x z → z ≠ y → Summable (N.cond z) := by
      exact fun _ _ _ => .of_finite) :
    N.walk.Reaches x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  revert hsum
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => Kernel.Reaches.refl y
  | @head x z hxz _ ih =>
    intro hsum
    -- The walk takes the first edge of the path, unless it starts at `y`.
    obtain rfl | hxy := eq_or_ne x y
    · exact Kernel.Reaches.refl x
    · exact (Kernel.reaches_of_pos (N.walk_apply_singleton_pos (N.cond_pos_of_adj hxz)
        (hsum x (.refl x) hxy))).trans (ih fun w hw => hsum w (hxz.reachable.trans hw))

/-- A set of vertices that no edge of positive conductance leaves is closed for the walk: from each
of its vertices, the walk stays in it with probability `1`. -/
theorem isClosedSet_walk {S : Set V} (hS : ∀ x ∈ S, ∀ y, 0 < N.cond x y → y ∈ S) :
    N.walk.IsClosedSet S := by
  refine (Kernel.isClosedSet_def _ _).2 fun y hy => ?_
  rw [walk_apply, PMF.toMeasure_apply_eq_zero_iff _ .of_discrete, Set.disjoint_right]
  intro z hz
  have hne : z ≠ y := fun h => hz (h ▸ hy)
  have hc : N.cond y z = 0 :=
    ((N.nonneg y z).eq_or_lt.resolve_right fun h => hz (hS y hy z h)).symm
  rw [PMF.mem_support_iff, not_not, ← walk_apply_singleton_eq_walkPMF]
  exact N.walk_apply_singleton_eq_zero_of_cond_eq_zero hne hc

/-- The connected component of a vertex `x` in the graph of the network is closed for the walk: from
each of its vertices, the walk stays in it with probability `1`. -/
theorem isClosedSet_walk_setOf_reachable (x : V) :
    N.walk.IsClosedSet {y | N.graph.Reachable x y} :=
  N.isClosedSet_walk fun _ hy _ hyz =>
    SimpleGraph.Reachable.trans hy (N.reachable_of_cond_pos hyz)

/-- A vertex reaches, for the walk, only vertices joined to it in the graph of the network. This
needs no summability. -/
theorem reachable_of_reaches_walk {x y : V} (h : N.walk.Reaches x y) : N.graph.Reachable x y :=
  (N.isClosedSet_walk_setOf_reachable x).mem_of_reaches .of_discrete
    (SimpleGraph.Reachable.refl x) h

/-- If the conductances at every vertex joined to `x`, except possibly `y`, are summable (automatic
on a finite vertex type), then `x` reaches `y` for the walk exactly when they are joined in the
graph of the network. -/
theorem reaches_walk_iff_reachable {x y : V}
    (hsum : ∀ z, N.graph.Reachable x z → z ≠ y → Summable (N.cond z) := by
      exact fun _ _ _ => .of_finite) :
    N.walk.Reaches x y ↔ N.graph.Reachable x y :=
  ⟨N.reachable_of_reaches_walk, fun h => N.reaches_walk_of_reachable h hsum⟩

/-- If no edge of positive conductance leaves the set of vertices `S`, the walk of the induced
network `N.induce S` is the restriction of the walk of `N` to `S`. -/
theorem walk_induce {S : Set V} (hS : ∀ x ∈ S, ∀ y, 0 < N.cond x y → y ∈ S) :
    (N.induce S).walk = N.walk.subtype (.of_discrete : MeasurableSet S) := by
  refine Kernel.ext fun x => ?_
  -- Pushed forward along the inclusion, the transition laws agree.
  have hmap : ((N.induce S).walkPMF x).map Subtype.val = N.walkPMF x :=
    (N.induce S).map_walkPMF_of_injective Subtype.val_injective
      (fun y => (N.induce_cond S x y).symm) fun y hy => ⟨⟨y, hS x x.property y hy⟩, rfl⟩
  rw [Kernel.subtype_apply, walk_apply, walk_apply, ← hmap,
    ← PMF.toMeasure_map _ _ measurable_subtypeVal,
    (MeasurableEmbedding.subtypeVal .of_discrete).comap_map]

/-- **Irreducibility of the walk**: on a network with finite weights (automatic on a finite vertex
type), the walk is irreducible with respect to the counting measure, that is, every vertex reaches
every vertex, exactly when the graph of the network is preconnected. -/
theorem isIrreducible_walk_iff
    (hsum : ∀ z, Summable (N.cond z) := by exact fun _ => .of_finite) :
    Kernel.IsIrreducible Measure.count N.walk ↔ N.graph.Preconnected :=
  Kernel.isIrreducible_count_iff_forall_reaches.trans <| forall₂_congr fun _ _ =>
    N.reaches_walk_iff_reachable fun z _ _ => hsum z

/-- On a preconnected network with finite weights (automatic on a finite vertex type), the walk is
irreducible with respect to the counting measure. -/
theorem isIrreducible_walk (hN : N.graph.Preconnected)
    (hsum : ∀ z, Summable (N.cond z) := by exact fun _ => .of_finite) :
    Kernel.IsIrreducible Measure.count N.walk :=
  (N.isIrreducible_walk_iff hsum).2 hN

/-- On a locally finite preconnected network, the random walk is irreducible with respect to the
counting measure. -/
theorem IsLocallyFiniteNetwork.isIrreducible_walk {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) (hN : N.graph.Preconnected) :
    Kernel.IsIrreducible Measure.count N.walk :=
  N.isIrreducible_walk hN hlf.summable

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

/-- At a vertex `x` with summable conductances (automatic on a finite vertex type), `c x` times the
mean of a potential `f` after one step of the walk is `∑' y, c x y * f y`. If this series does not
converge, both sides are `0`. -/
theorem weight_mul_integral_walk (f : V → ℝ) {x : V}
    (hsum : Summable (N.cond x) := by exact .of_finite) :
    N.weight x * ∫ y, f y ∂N.walk x = ∑' y, N.cond x y * f y := by
  rcases (N.weight_nonneg x).eq_or_lt with hx | hx
  · simp [← hx, (N.weight_eq_zero_iff hsum).1 hx.symm]
  · rw [N.integral_walk f hx, mul_div_cancel₀ _ hx.ne']

/-- At a vertex `x` with summable conductances, let `f` be a potential with `∑' y, c x y * f y`
convergent (both automatic on a finite vertex type). Then for every real number `r` the series of
`c x y * (r - f y)` converges, and its sum is `c x` times the difference of `r` and the mean of `f`
after one step of the walk from `x`. For `r = f x` its terms are the currents out of `x`. -/
theorem hasSum_cond_mul_sub_integral_walk {f : V → ℝ} {x : V} (r : ℝ)
    (hsum : Summable (N.cond x) := by exact .of_finite)
    (hf : Summable fun y => N.cond x y * f y := by exact .of_finite) :
    HasSum (fun y => N.cond x y * (r - f y)) (N.weight x * (r - ∫ y, f y ∂N.walk x)) := by
  rw [mul_sub, N.weight_mul_integral_walk f hsum, N.weight_def]
  simpa only [mul_sub] using (hsum.hasSum.mul_right r).sub hf.hasSum

/-- **The eigenvalue equations of the walk and of the network.** At a vertex `x` of positive weight,
a potential `f` with `∑' y, c x y * f y` convergent (automatic on a finite vertex type) satisfies
`f x - (P f) x = l * f x`, for the transition operator `P` of the walk, exactly when
`∑' y, c x y * (f x - f y) = l * c x * f x`. -/
theorem sub_integral_walk_eq_iff {f : V → ℝ} {x : V} (hx : 0 < N.weight x) (l : ℝ)
    (hf : Summable fun y => N.cond x y * f y := by exact .of_finite) :
    f x - ∫ y, f y ∂N.walk x = l * f x ↔
      ∑' y, N.cond x y * (f x - f y) = l * N.weight x * f x := by
  rw [(N.hasSum_cond_mul_sub_integral_walk (f x) (N.summable_cond_of_weight_pos hx) hf).tsum_eq,
    mul_comm l (N.weight x), mul_assoc, mul_right_inj' hx.ne']

/-- At a vertex `x` with summable conductances (automatic on a finite vertex type), the mean of a
potential `f` after one step of the walk is `f x` exactly when `∑' y, c x y * f y = c x * f x`. At a
vertex of weight zero the walk stays put, and both equations hold. -/
theorem integral_walk_eq_self_iff {f : V → ℝ} {x : V}
    (hsum : Summable (N.cond x) := by exact .of_finite) :
    ∫ y, f y ∂N.walk x = f x ↔ ∑' y, N.cond x y * f y = N.weight x * f x := by
  rw [← N.weight_mul_integral_walk f hsum]
  rcases eq_or_ne (N.weight x) 0 with hx | hx
  · simp [hx]
  · exact (mul_right_inj' hx).symm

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

/-- On a network with finite weights, the measure that gives each vertex `x` its weight `c x` is
invariant under the walk. The vertex type may be uncountable. -/
theorem invariant_walk_withDensity_weight (hsum : ∀ x, Summable (N.cond x)) :
    N.walk.Invariant (Measure.count.withDensity fun x => ENNReal.ofReal (N.weight x)) :=
  (N.isReversible_walk_withDensity_weight hsum).invariant

/-! ### The walk of the network of a reversible kernel -/

/-- Let a kernel `κ` be reversible with respect to a measure `π`, and let `x` be a vertex of
positive finite mass at which `κ x` is a probability measure that gives the vertices masses of sum
`1`, as every probability measure on a countable type does. Then `κ` and the walk of the network
with conductances `c x y = π {x} * κ x {y}` have the same law of a step from `x`. -/
theorem walk_ofIsReversible_apply {κ : Kernel V V} {π : Measure V} (hκ : κ.IsReversible π) {x : V}
    [IsProbabilityMeasure (κ x)] (h1 : ∑' y, κ x {y} = 1) (h0 : π {x} ≠ 0) (htop : π {x} ≠ ∞) :
    (ofIsReversible κ π hκ).walk x = κ x := by
  have hw := weight_ofIsReversible_of_tsum_eq_one hκ h1
  have hx : 0 < (π {x}).toReal := ENNReal.toReal_pos h0 htop
  refine Measure.ext_of_singleton_of_tsum_eq_one h1 (fun y => ?_) fun _ => rfl
  rw [walk_apply_singleton _ (hw ▸ hx), hw, ofIsReversible_cond, ENNReal.toReal_mul,
    mul_div_cancel_left₀ _ hx.ne', ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **Reversible kernels are walks of networks**: a Markov kernel reversible with respect to a
measure `π` that gives every point a positive finite mass is the walk of the network with
conductances `c x y = π {x} * κ x {y}`. The vertex type may be uncountable: detailed balance implies
that the kernel steps from each vertex to countably many others. -/
theorem walk_ofIsReversible {κ : Kernel V V} [IsMarkovKernel κ] {π : Measure V}
    (hκ : κ.IsReversible π) (h0 : ∀ x, π {x} ≠ 0) (htop : ∀ x, π {x} ≠ ∞) :
    (ofIsReversible κ π hκ).walk = κ :=
  Kernel.ext fun x => walk_ofIsReversible_apply hκ
    ((hκ.tsum_apply_singleton (h0 x) fun y _ => h0 y).trans measure_univ) (h0 x) (htop x)

/-- The network of the walk of a network `N` with finite weights, for the measure that gives each
vertex its weight, is `N` itself. -/
theorem ofIsReversible_walk_withDensity_weight (hsum : ∀ x, Summable (N.cond x)) :
    ofIsReversible N.walk _ (N.isReversible_walk_withDensity_weight hsum) = N := by
  ext x y
  rw [ofIsReversible_cond, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
    Measure.count_singleton, mul_one, N.ofReal_weight_mul_walk_apply_singleton x y (hsum x),
    ENNReal.toReal_ofReal (N.nonneg x y)]

variable [Fintype V]

/-- On a finite network, a potential is harmonic at a vertex exactly when it equals its mean after
one step of the walk. At a vertex of weight zero the walk stays put, so this also holds there. -/
theorem harmonicAt_iff_integral_walk {f : V → ℝ} {x : V} :
    N.HarmonicAt f x ↔ ∫ y, f y ∂N.walk x = f x := by
  rw [N.harmonicAt_iff, N.integral_walk_eq_self_iff, tsum_fintype]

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

/-- The stationary measure is counting measure weighted by `c x`, divided by the total weight. If
the total weight vanishes, both sides are zero. -/
theorem stationaryMeasure_eq_smul_withDensity_weight :
    N.stationaryMeasure = (ENNReal.ofReal N.totalWeight)⁻¹ •
      Measure.count.withDensity fun x => ENNReal.ofReal (N.weight x) := by
  refine Measure.ext_of_singleton fun x => ?_
  rw [stationaryMeasure_singleton, smul_apply, withDensity_apply _ (measurableSet_singleton x),
    lintegral_singleton, Measure.count_singleton, mul_one, smul_eq_mul]
  rcases N.totalWeight_nonneg.eq_or_lt with h | h
  · simp [N.totalWeight_eq_zero_iff.1 h.symm x]
  · rw [ENNReal.ofReal_div_of_pos h, mul_comm, div_eq_mul_inv]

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
theorem isReversible_walk : N.walk.IsReversible N.stationaryMeasure := by
  rw [stationaryMeasure_eq_smul_withDensity_weight]
  exact (N.isReversible_walk_withDensity_weight fun _ => .of_finite).smul _

/-- The stationary measure `π {x} = c x / c_G` of a finite network is invariant under the walk. -/
theorem invariant_walk : N.walk.Invariant N.stationaryMeasure :=
  N.isReversible_walk.invariant

section OfIsReversible

variable {κ : Kernel V V} {π : Measure V}

/-- The network of a Markov kernel reversible with respect to a finite measure has the total mass of
this measure as its total weight. -/
@[simp]
theorem totalWeight_ofIsReversible [IsMarkovKernel κ] [IsFiniteMeasure π]
    (hκ : κ.IsReversible π) : (ofIsReversible κ π hκ).totalWeight = π.real Set.univ := by
  simp [totalWeight_def, ← measureReal_def]

/-- The stationary measure of the network of a Markov kernel reversible with respect to a finite
measure `π` is `π` divided by its total mass. For a probability measure it is `π`. -/
@[simp]
theorem stationaryMeasure_ofIsReversible [IsMarkovKernel κ] [IsFiniteMeasure π]
    (hκ : κ.IsReversible π) :
    (ofIsReversible κ π hκ).stationaryMeasure = (π Set.univ)⁻¹ • π := by
  rw [stationaryMeasure_eq_smul_withDensity_weight, totalWeight_ofIsReversible, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top π Set.univ)]
  simp only [weight_ofIsReversible, ENNReal.ofReal_toReal (measure_ne_top π _)]
  rw [count_withDensity, π.sum_smul_dirac]

end OfIsReversible

end ElectricalNetwork

end TauCeti
