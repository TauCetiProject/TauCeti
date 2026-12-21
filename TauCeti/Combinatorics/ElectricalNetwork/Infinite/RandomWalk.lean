/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Current
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.Recurrence
import TauCeti.Combinatorics.ElectricalNetwork.EscapeProbability
import TauCeti.Probability.MarkovChain.Cylinder

/-!
# Random walks on infinite electrical networks, Green's function, and T. Lyons's criterion

For an electrical network `N : ElectricalNetwork V` on a possibly infinite vertex type `V`, we
define the vertex weight `N.vertexWeight x = ∑ᶠ y, N.cond x y`, the transition law
`N.randomWalkPMF x`, and (when `V` is countable) the Markov kernel `N.randomWalk`.

We couple the random walk on a locally finite connected infinite network with the finite wired
networks `N.wired S` along an exhaustion of `V`, obtaining the escape probability
`(c(a) * R(a ↔ ∞))⁻¹`, the Green function identity `G(a, x) = c(x) * R(a ↔ ∞) * P_x(τ_a < ∞)`,
and Lyons–Peres Theorem 2.3 (transience iff `R(a ↔ ∞) < ∞`). Restricting to the connected
component of `a` yields T. Lyons's criterion (Lyons–Peres Theorem 2.11): on any locally finite
network on a countable type, the walk is transient at `a` iff there exists a unit flow from `a` to
infinity of finite energy.

## Main definitions

* `TauCeti.ElectricalNetwork.vertexWeight`: the total conductance `∑ᶠ y, N.cond x y` at a vertex.
* `TauCeti.ElectricalNetwork.randomWalkPMF`: the transition PMF of the random walk from a vertex.
* `TauCeti.ElectricalNetwork.randomWalk`: the Markov kernel of the random walk on a countable
  vertex type.

## Main results

* `TauCeti.ElectricalNetwork.markovChainLaw_hittingAfter_one_eq_top`: on a locally finite
  connected network on an infinite countable type, the escape probability is
  `(c(a) * R(a ↔ ∞))⁻¹`.
* `TauCeti.ElectricalNetwork.tsum_pow_randomWalk_apply_singleton`: on a locally finite connected
  network on an infinite countable type, the Green function satisfies
  `G(a, x) = c(x) * R(a ↔ ∞) * P_x(τ_a < ∞)`.
* `TauCeti.ElectricalNetwork.isTransient_randomWalk_iff_resistanceToInfty_lt_top`: on a locally
  finite connected network on an infinite countable type, the walk is transient at `a` iff
  `N.resistanceToInfty a < ∞`.
* `TauCeti.ElectricalNetwork.exists_flowEnergyToInfty_lt_top`: T. Lyons's criterion (transience
  implies a finite-energy unit flow to infinity) on any locally finite network on a countable type.
* `TauCeti.ElectricalNetwork.isTransient_randomWalk_iff_exists_flowEnergyToInfty_lt_top`: full
  equivalence of transience and existence of a finite-energy unit flow to infinity.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §2.2, Theorem 2.3, Theorem 2.11, and Proposition 2.12.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-! ### Vertex weight and the random walk kernel -/

/-- The weight `c(x) = ∑ᶠ y, N.cond x y` of a vertex in a possibly infinite electrical network. -/
noncomputable def vertexWeight (x : V) : ℝ :=
  ∑ᶠ y, N.cond x y

/-- Definitional characterization of `vertexWeight`. -/
theorem vertexWeight_def (x : V) : N.vertexWeight x = ∑ᶠ y, N.cond x y := (rfl)

/-- Every vertex has nonnegative weight. -/
theorem vertexWeight_nonneg (x : V) : 0 ≤ N.vertexWeight x :=
  finsum_nonneg fun y => N.nonneg x y

/-- On a finite vertex type, `vertexWeight` agrees with `weight`. -/
theorem vertexWeight_eq_weight [Fintype V] (x : V) : N.vertexWeight x = N.weight x := by
  rw [vertexWeight_def, weight_def, finsum_eq_sum_of_fintype]

/-- `vertexWeight x` equals the sum of `N.cond x y` over any finset containing the support of
`N.cond x`. -/
theorem vertexWeight_eq_sum {N : ElectricalNetwork V} {x : V} {S : Finset V}
    (hS : Function.support (N.cond x) ⊆ (S : Set V)) :
    N.vertexWeight x = ∑ y ∈ S, N.cond x y :=
  finsum_eq_sum_of_support_subset _ hS

/-- On a locally finite network, the `ℝ≥0∞`-sum of `N.cond x y` equals
`ENNReal.ofReal (N.vertexWeight x)`. -/
theorem tsum_ofReal_cond_eq_ofReal_vertexWeight {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (x : V) :
    ∑' y, ENNReal.ofReal (N.cond x y) = ENNReal.ofReal (N.vertexWeight x) := by
  classical
  have hfin : (Function.support (N.cond x)).Finite := N.isLocallyFinite_def.1 hlf x
  have hsupp : Function.support (fun y => ENNReal.ofReal (N.cond x y)) ⊆ hfin.toFinset := by
    intro y hy
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hy
    exact hfin.mem_toFinset.2 hy.ne'
  rw [tsum_eq_sum (s := hfin.toFinset) fun y hy => by
        by_contra hne; exact hy (hsupp hne),
    ← ENNReal.ofReal_sum_of_nonneg fun y _ => N.nonneg x y,
    vertexWeight_eq_sum fun y hy => hfin.mem_toFinset.2 hy]

/-- On a locally finite network, a vertex with a positive-conductance pair has positive weight. -/
theorem vertexWeight_pos_of_cond_pos {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite) {x y : V}
    (hxy : 0 < N.cond x y) : 0 < N.vertexWeight x := by
  classical
  have hfin := N.isLocallyFinite_def.1 hlf x
  rw [vertexWeight_eq_sum (S := hfin.toFinset) fun z hz => hfin.mem_toFinset.2 hz]
  exact Finset.sum_pos' (fun z _ => N.nonneg x z) ⟨y, hfin.mem_toFinset.2 hxy.ne', hxy⟩

/-- On a locally finite preconnected network on a nontrivial vertex type, every vertex has positive
weight. -/
theorem vertexWeight_pos_of_preconnected [Nontrivial V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (hN : N.graph.Preconnected) (x : V) : 0 < N.vertexWeight x := by
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨p⟩ := hN x y
  cases p with
  | nil => exact absurd rfl hy
  | cons hadj _ => exact vertexWeight_pos_of_cond_pos hlf (N.cond_pos_of_adj hadj)

/-- On a locally finite network, the weight of `some x` in `N.wired S` equals
`N.vertexWeight x.1`. -/
theorem wired_weight_some {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite) (S : Finset V)
    (x : S) : (N.wired S).weight (some x) = N.vertexWeight x.val := by
  classical
  have hfin := N.isLocallyFinite_def.1 hlf x.val
  set T : Finset V := S ∪ hfin.toFinset
  have hT : Function.support (N.cond x.val) ⊆ (T : Set V) := fun y hy =>
    Finset.mem_coe.2 (Finset.mem_union_right S (hfin.mem_toFinset.2 hy))
  have hTdiff : Function.support (N.cond x.val) \ (S : Set V) ⊆ (T : Set V) :=
    Set.sdiff_subset.trans hT
  rw [weight_def, Fintype.sum_option, add_comm, wired_cond_some_none_eq_sum S x hTdiff,
    vertexWeight_eq_sum hT]
  have hS : ∑ y : S, (N.wired S).cond (some x) (some y) = ∑ y ∈ T with y ∈ S, N.cond x.val y := by
    have hfilt : T.filter (· ∈ S) = S := by ext y; simp [T]
    rw [hfilt, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun y _ => wired_cond_some_some N S x y
  rw [hS, Finset.sum_filter_add_sum_filter_not]

/-- The transition law of the random walk from `x`: the conductances `N.cond x ·` normalized when
their sum is positive and finite, and the point mass at `x` otherwise. -/
noncomputable def randomWalkPMF (x : V) : PMF V :=
  if h : (∑' y, ENNReal.ofReal (N.cond x y)) ≠ 0 ∧ (∑' y, ENNReal.ofReal (N.cond x y)) ≠ ∞ then
    PMF.normalize (fun y => ENNReal.ofReal (N.cond x y)) h.1 h.2
  else PMF.pure x

/-- On a locally finite network, the transition PMF from a positive-weight vertex `x` assigns
mass `N.cond x y / N.vertexWeight x` to `y`. -/
theorem randomWalkPMF_apply {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite) {x : V}
    (hx : 0 < N.vertexWeight x) (y : V) :
    N.randomWalkPMF x y = ENNReal.ofReal (N.cond x y / N.vertexWeight x) := by
  have hsum := tsum_ofReal_cond_eq_ofReal_vertexWeight hlf x
  have h0 : (∑' z, ENNReal.ofReal (N.cond x z)) ≠ 0 := by
    rw [hsum, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hx
  have htop : (∑' z, ENNReal.ofReal (N.cond x z)) ≠ ∞ := by
    rw [hsum]; exact ENNReal.ofReal_ne_top
  rw [randomWalkPMF, dite_eq_left ⟨h0, htop⟩, PMF.normalize_apply, hsum,
    ENNReal.ofReal_div_of_pos hx, div_eq_mul_inv, mul_comm]

/-- On a locally finite network, the transition PMF from a zero-weight vertex is the point mass at
that vertex. -/
theorem randomWalkPMF_of_vertexWeight_eq_zero {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    {x : V} (hx : N.vertexWeight x = 0) : N.randomWalkPMF x = PMF.pure x := by
  have hsum : ∑' z, ENNReal.ofReal (N.cond x z) = 0 := by
    rw [tsum_ofReal_cond_eq_ofReal_vertexWeight hlf x, hx, ENNReal.ofReal_zero]
  simp [randomWalkPMF, hsum]

/-- On a finite vertex type, `randomWalkPMF` agrees with `walkPMF`. -/
theorem randomWalkPMF_eq_walkPMF [Fintype V] (x : V) : N.randomWalkPMF x = N.walkPMF x := by
  have hlf : N.IsLocallyFinite := N.isLocallyFinite_def.2 fun _ => Set.toFinite _
  rcases (N.vertexWeight_nonneg x).eq_or_lt with hx | hx
  · rw [randomWalkPMF_of_vertexWeight_eq_zero hlf hx.symm,
      N.walkPMF_of_weight_eq_zero (by rw [← N.vertexWeight_eq_weight]; exact hx.symm)]
  · ext y
    have hxw : 0 < N.weight x := by rwa [← N.vertexWeight_eq_weight]
    rw [randomWalkPMF_apply hlf hx, N.walkPMF_apply hxw, N.vertexWeight_eq_weight]

variable [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]

/-- The random walk of a possibly infinite network on a countable vertex type, the Markov kernel
whose row at `x` is `N.randomWalkPMF x`. -/
noncomputable def randomWalk : Kernel V V :=
  Kernel.ofPMF N.randomWalkPMF

/-- The row of the random walk at `x` is the measure of `N.randomWalkPMF x`. -/
theorem randomWalk_apply (x : V) : N.randomWalk x = (N.randomWalkPMF x).toMeasure :=
  Kernel.ofPMF_apply N.randomWalkPMF x

instance : IsMarkovKernel N.randomWalk :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF N.randomWalkPMF))

/-- On a locally finite network, the walk steps from a positive-weight vertex `x` to `y` with
probability `N.cond x y / N.vertexWeight x`. -/
theorem randomWalk_apply_singleton {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite) {x : V}
    (hx : 0 < N.vertexWeight x) (y : V) :
    N.randomWalk x {y} = ENNReal.ofReal (N.cond x y / N.vertexWeight x) := by
  rw [randomWalk, Kernel.ofPMF_apply_singleton, randomWalkPMF_apply hlf hx]

/-- On a locally finite network, from a zero-weight vertex the walk stays put. -/
theorem randomWalk_apply_of_vertexWeight_eq_zero {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) {x : V} (hx : N.vertexWeight x = 0) :
    N.randomWalk x = Measure.dirac x := by
  rw [randomWalk_apply, randomWalkPMF_of_vertexWeight_eq_zero hlf hx, PMF.toMeasure_pure]

/-- On a finite vertex type, `randomWalk` agrees with `walk`. -/
theorem randomWalk_eq_walk [Fintype V] : N.randomWalk = N.walk := by
  ext x : 1
  rw [randomWalk_apply, walk_apply, randomWalkPMF_eq_walkPMF]

/-! ### Detailed balance and irreducibility -/

/-- One-step detailed balance for `N.randomWalk`: `c(x) P(x, y) = c(y) P(y, x)`. -/
theorem vertexWeight_mul_randomWalk {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite) (x y : V) :
    ENNReal.ofReal (N.vertexWeight x) * N.randomWalk x {y} =
      ENNReal.ofReal (N.vertexWeight y) * N.randomWalk y {x} := by
  have h1 : ∀ u v, ENNReal.ofReal (N.vertexWeight u) * N.randomWalk u {v} =
      ENNReal.ofReal (N.cond u v) := fun u v => by
    rcases (N.vertexWeight_nonneg u).eq_or_lt with hu | hu
    · have hc : N.cond u v = 0 := by
        by_contra hne
        exact (vertexWeight_pos_of_cond_pos hlf ((N.nonneg u v).lt_of_ne' hne)).ne' hu.symm
      simp [← hu, hc]
    · rw [randomWalk_apply_singleton hlf hu, ← ENNReal.ofReal_mul hu.le,
        mul_div_cancel₀ _ hu.ne']
  rw [h1 x y, h1 y x, N.symm]

/-- Multi-step detailed balance for `N.randomWalk`: `c(x) Pⁿ(x, y) = c(y) Pⁿ(y, x)`. -/
theorem vertexWeight_mul_pow_randomWalk {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (n : ℕ) (x y : V) :
    ENNReal.ofReal (N.vertexWeight x) * (N.randomWalk ^ n) x {y} =
      ENNReal.ofReal (N.vertexWeight y) * (N.randomWalk ^ n) y {x} := by
  induction n generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst h; rfl
    · simp [pow_zero, Kernel.one_apply, Measure.dirac_apply' _ (measurableSet_singleton _), h,
        Ne.symm h]
  | succ n ih =>
    have hstep : ∀ u v, (N.randomWalk ^ (n + 1)) u {v} =
        ∑' z, (N.randomWalk ^ n) u {z} * N.randomWalk z {v} := fun u v => by
      rw [pow_succ', Kernel.mul_def, Kernel.comp_apply' _ _ _ (measurableSet_singleton _),
        lintegral_countable']
      simp [mul_comm]
    have hstep' : ∀ u v, (N.randomWalk ^ (n + 1)) u {v} =
        ∑' z, N.randomWalk u {z} * (N.randomWalk ^ n) z {v} := fun u v => by
      rw [pow_succ, Kernel.mul_def, Kernel.comp_apply' _ _ _ (measurableSet_singleton _),
        lintegral_countable']
      simp [mul_comm]
    rw [hstep x y, hstep' y x, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    calc ENNReal.ofReal (N.vertexWeight x) * ((N.randomWalk ^ n) x {z} * N.randomWalk z {y})
        = (ENNReal.ofReal (N.vertexWeight x) * (N.randomWalk ^ n) x {z}) * N.randomWalk z {y} := by
          ring
      _ = (ENNReal.ofReal (N.vertexWeight z) * (N.randomWalk ^ n) z {x}) * N.randomWalk z {y} := by
          rw [ih x z]
      _ = (N.randomWalk ^ n) z {x} * (ENNReal.ofReal (N.vertexWeight z) * N.randomWalk z {y}) := by
          ring
      _ = (N.randomWalk ^ n) z {x} * (ENNReal.ofReal (N.vertexWeight y) * N.randomWalk y {z}) := by
          rw [vertexWeight_mul_randomWalk hlf z y]
      _ = ENNReal.ofReal (N.vertexWeight y) * (N.randomWalk y {z} * (N.randomWalk ^ n) z {x}) := by
          ring

/-- On a locally finite preconnected network, the random walk is irreducible with respect to
counting measure. -/
theorem isIrreducible_randomWalk {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (hN : N.graph.Preconnected) :
    ProbabilityTheory.Kernel.IsIrreducible Measure.count N.randomWalk := by
  rw [ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_communicates]
  have hreach : ∀ x y : V, N.randomWalk.Reaches x y := fun x y => by
    obtain ⟨p⟩ := hN x y
    induction p with
    | nil => exact ProbabilityTheory.Kernel.Reaches.refl _
    | @cons u v w huv _ ih =>
      have hpos : 0 < N.randomWalk u {v} := by
        have hc : 0 < N.cond u v := N.cond_pos_of_adj huv
        have hw : 0 < N.vertexWeight u := vertexWeight_pos_of_cond_pos hlf hc
        rw [randomWalk_apply_singleton hlf hw]
        exact ENNReal.ofReal_pos.2 (div_pos hc hw)
      exact (ProbabilityTheory.Kernel.reaches_of_pos hpos).trans ih
  exact fun x y => (ProbabilityTheory.Kernel.communicates_def x y).2 ⟨hreach x y, hreach y x⟩

/-! ### Coupling with the wired network -/

/-- For `x, y ∈ S`, the transition probability from `some x` to `some y` in `N.wired S` equals
the transition probability from `x.1` to `y.1` in `N`. -/
private theorem wired_walk_some_some {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (S : Finset V) [MeasurableSpace (Option S)] [MeasurableSingletonClass (Option S)] (x y : S) :
    (N.wired S).walk (some x) {some y} = N.randomWalk x.val {y.val} := by
  have hw : (N.wired S).weight (some x) = N.vertexWeight x.val := wired_weight_some hlf S x
  rcases (N.vertexWeight_nonneg x.val).eq_or_lt with h0 | hpos
  · have hw0 : (N.wired S).weight (some x) = 0 := hw.trans h0.symm
    rw [walk_apply, (N.wired S).walkPMF_of_weight_eq_zero hw0, PMF.toMeasure_pure,
      randomWalk_apply_of_vertexWeight_eq_zero hlf h0.symm,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
      simp [hxy, hne]
  · rw [(N.wired S).walk_apply_singleton (by rwa [hw]),
      randomWalk_apply_singleton hlf hpos, hw, wired_cond_some_some]

/-- For `x ∈ S`, the transition probability from `some x` to `none` in `N.wired S` equals
the probability of stepping from `x.1` outside `S` in `N`. -/
private theorem wired_walk_some_none {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (S : Finset V) [MeasurableSpace (Option S)] [MeasurableSingletonClass (Option S)] (x : S) :
    (N.wired S).walk (some x) {none} = N.randomWalk x.val (S : Set V)ᶜ := by
  classical
  have hw : (N.wired S).weight (some x) = N.vertexWeight x.val := wired_weight_some hlf S x
  rcases (N.vertexWeight_nonneg x.val).eq_or_lt with h0 | hpos
  · -- Zero-weight vertex: both walks stay put, so neither leaves `S`.
    have hw0 : (N.wired S).weight (some x) = 0 := hw.trans h0.symm
    rw [walk_apply, (N.wired S).walkPMF_of_weight_eq_zero hw0, PMF.toMeasure_pure,
      randomWalk_apply_of_vertexWeight_eq_zero hlf h0.symm,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ S.measurableSet.compl]
    simp
  · -- Positive-weight vertex: express `(S : Set V)ᶜ` as a disjoint union of singletons.
    have hfin := N.isLocallyFinite_def.1 hlf x.val
    set T : Finset V := S ∪ hfin.toFinset
    have hTdiff : Function.support (N.cond x.val) \ (S : Set V) ⊆ (T : Set V) :=
      Set.sdiff_subset.trans fun y hy =>
        Finset.mem_coe.2 (Finset.mem_union_right S (hfin.mem_toFinset.2 hy))
    have hcompl_eq : (S : Set V)ᶜ = ⋃ y : {z : V // z ∉ S}, ({y.val} : Set V) := by
      ext y; simp
    rw [(N.wired S).walk_apply_singleton (by rwa [hw]), hw,
      wired_cond_some_none_eq_sum S x hTdiff, Finset.sum_div,
      ENNReal.ofReal_sum_of_nonneg fun y _ => div_nonneg (N.nonneg x.val y) hpos.le,
      hcompl_eq,
      measure_iUnion (fun _ _ h => Set.disjoint_singleton.2 (fun hEq => h (Subtype.ext hEq)))
        fun _ => measurableSet_singleton _]
    -- Restrict the `tsum` to the finite support inside `T \ S`.
    let F : Finset {z : V // z ∉ S} :=
      (T.filter (fun z => z ∉ S)).attach.image fun y =>
        ⟨y.val, ((Finset.mem_filter (s := T) (p := fun z => z ∉ S)).mp y.property).2⟩
    have hsupp : Function.support (fun y : {z : V // z ∉ S} => N.randomWalk x.val {y.val}) ⊆ F := by
      intro y hy
      rw [Function.mem_support, randomWalk_apply_singleton hlf hpos] at hy
      have hc : N.cond x.val y.val ≠ 0 := fun h => by simp [h] at hy
      have hyT : y.val ∈ T.filter (· ∉ S) :=
        Finset.mem_filter.2 ⟨Finset.mem_union_right S (hfin.mem_toFinset.2 hc), y.property⟩
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨y.val, hyT⟩, Finset.mem_attach _ _, rfl⟩)
    rw [tsum_eq_sum (s := F) fun y hy => by by_contra hne; exact hy (hsupp hne)]
    dsimp only [F]
    rw [Finset.sum_image (f := fun b : {z : V // z ∉ S} => N.randomWalk x.val {b.val})
        (g := fun y : {z // z ∈ T.filter (fun z => z ∉ S)} =>
          ⟨y.val, ((Finset.mem_filter (s := T) (p := fun z => z ∉ S)).mp y.property).2⟩)
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : {z : V // z ∉ S} → V) h)),
      ← Finset.sum_coe_sort (T.filter (fun z => z ∉ S))]
    exact Finset.sum_congr rfl fun y _ => (randomWalk_apply_singleton hlf hpos y.val).symm

/-- Measurability of a finite-prefix cylinder set. -/
private theorem measurableSet_prefixCylinder {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (m : ℕ) (w : Fin (m + 1) → α) :
    MeasurableSet {ω : ℕ → α | ∀ k : Fin (m + 1), ω k.val = w k} := by
  have : {ω : ℕ → α | ∀ k : Fin (m + 1), ω k.val = w k} =
      ⋂ k : Fin (m + 1), (fun ω : ℕ → α => ω k.val) ⁻¹' {w k} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun k => measurable_pi_apply k.val (measurableSet_singleton _)

/-- Prefix cylinder probability for a Markov chain started at `w 0`. -/
private theorem markovChainLaw_cylinder_stay {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] (m : ℕ)
    (w : Fin (m + 1) → α) :
    markovChainLaw (Measure.dirac (w 0)) κ {ω | ∀ k : Fin (m + 1), ω k.val = w k} =
      ∏ i : Fin m, κ (w i.castSucc) {w i.succ} := by
  have h := Measure.markovChainLaw_setOf_forall_apply_eq (Measure.dirac (w 0)) κ m
    (t := fun i : Fin (m + 1) => i.val) (fun _ _ hij => hij) w
  have h0 : ((κ ^ 0 : Kernel α α) ∘ₘ Measure.dirac (w 0)) {w 0} = 1 := by
    rw [pow_zero, Measure.dirac_bind (Kernel.measurable _), Kernel.one_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl, Pi.one_apply]
  have h0' : ((1 : Kernel α α) ∘ₘ Measure.dirac (w 0)) {w 0} = 1 := by simpa [pow_zero] using h0
  simpa [h0'] using h

/-- Cylinder probability for a Markov chain following `w 0, …, w m` and then landing in `B` at
time `m + 1`. -/
private theorem markovChainLaw_cylinder_exit {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] (m : ℕ)
    (w : Fin (m + 1) → α) {B : Set α} (hB : MeasurableSet B) :
    markovChainLaw (Measure.dirac (w 0)) κ
        {ω | (∀ k : Fin (m + 1), ω k.val = w k) ∧ ω (m + 1) ∈ B} =
      (∏ i : Fin m, κ (w i.castSucc) {w i.succ}) * κ (w (Fin.last m)) B := by
  set C : Set (ℕ → α) := {ω | ∀ k : Fin (m + 1), ω k.val = w k}
  have hC : MeasurableSet[Filtration.piLE m] C := by
    have : C = ⋂ k : Fin (m + 1), (fun ω : ℕ → α => ω k.val) ⁻¹' {w k} := by
      ext ω; simp [C]
    rw [this]
    exact MeasurableSet.iInter fun k =>
      (Filtration.adapted_piLE k.val).mono (Filtration.piLE.mono (Nat.lt_succ_iff.1 k.isLt)) le_rfl
        (measurableSet_singleton _)
  have hset : {ω : ℕ → α | (∀ k : Fin (m + 1), ω k.val = w k) ∧ ω (m + 1) ∈ B} =
      C ∩ (fun ω : ℕ → α => ω (m + 1)) ⁻¹' B := rfl
  rw [hset, Measure.markovChainLaw_inter_preimage_eval_add (Measure.dirac (w 0)) κ m 1 hC hB,
    pow_one, setLIntegral_congr_fun (Filtration.piLE.le m _ hC) (fun ω hω => by
      have hm := hω (Fin.last m); simp only [Fin.val_last] at hm; rw [hm]),
    setLIntegral_const, markovChainLaw_cylinder_stay κ m w, mul_comm]

/-- Decomposition of `hittingAfter ω B 0 < hittingAfter ω {a} 1` (when `ω 0 = a ∉ B`) by the
first exit time `m + 1`. -/
private theorem hittingAfter_lt_iff_exists_exit {α : Type*} {a : α} {B : Set α} (haB : a ∉ B)
    {ω : ℕ → α} (h0 : ω 0 = a) :
    Function.hittingAfter ω B 0 < Function.hittingAfter ω {a} 1 ↔
      ∃ m : ℕ, (∀ k : Fin (m + 1), ω k.val ∉ B ∧ (0 < k.val → ω k.val ≠ a)) ∧ ω (m + 1) ∈ B := by
  constructor
  · intro hlt
    have hne : Function.hittingAfter ω B 0 ≠ ⊤ := hlt.ne_top
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
    have hn_eq : Function.hittingAfter ω B 0 = (n : WithTop ℕ) := hn.symm
    have hmem : ω n ∈ B := by
      have h := Function.hittingAfter_mem_of_ne_top hne
      rw [hn_eq] at h
      exact h
    have hn0 : n ≠ 0 := fun h => haB (h0 ▸ h ▸ hmem)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    refine ⟨m, fun k => ⟨?_, fun hk0 hka => ?_⟩, hmem⟩
    · exact Function.notMem_of_lt_hittingAfter (Nat.zero_le _)
        (by rw [hn_eq]; exact WithTop.coe_lt_coe.2 k.isLt)
    · have hle : Function.hittingAfter ω {a} 1 ≤ (k.val : WithTop ℕ) :=
        Function.hittingAfter_le_of_mem hk0 hka
      have hlt' : ((m + 1 : ℕ) : WithTop ℕ) < Function.hittingAfter ω {a} 1 := by
        rwa [← hn_eq]
      exact not_lt.2 (hle.trans (WithTop.coe_le_coe.2 k.isLt.le)) hlt'
  · rintro ⟨m, hpre, hexit⟩
    have hB_le : Function.hittingAfter ω B 0 ≤ ((m + 1 : ℕ) : WithTop ℕ) :=
      Function.hittingAfter_le_of_mem (Nat.zero_le _) hexit
    refine lt_of_le_of_lt hB_le ?_
    rw [← not_le, Nat.cast_withTop, Function.hittingAfter_le_iff]
    rintro ⟨k, ⟨hk1, hkle⟩, hka⟩
    rcases hkle.eq_or_lt with rfl | hlt
    · exact haB (hka ▸ hexit)
    · exact (hpre ⟨k, hlt⟩).2 hk1 hka

/-- Level-`m` exit coupling: for any finite set of valid `m`-step prefixes `P`, the probability of
following some `w ∈ P` and exiting `S` at time `m + 1` in `N` equals the probability of
following `some ∘ w` and hitting `none` at time `m + 1` in `N.wired S`. -/
private theorem markovChainLaw_escape_wired_level {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (S : Finset V) [MeasurableSpace (Option S)]
    [MeasurableSingletonClass (Option S)] {a : V} (ha : a ∈ S) (m : ℕ)
    (P : Finset (Fin (m + 1) → S)) (hP0 : ∀ w ∈ P, w 0 = ⟨a, ha⟩) :
    markovChainLaw (Measure.dirac a) N.randomWalk
        (⋃ w ∈ P, {ω | (∀ k : Fin (m + 1), ω k.val = (w k).val) ∧ ω (m + 1) ∈ (S : Set V)ᶜ}) =
      markovChainLaw (Measure.dirac (some ⟨a, ha⟩)) (N.wired S).walk
        (⋃ w ∈ P, {ω | (∀ k : Fin (m + 1), ω k.val = some (w k)) ∧
          ω (m + 1) ∈ ({none} : Set (Option S))}) := by
  have hpwN : (P : Set (Fin (m + 1) → S)).PairwiseDisjoint
      (fun w => {ω : ℕ → V | (∀ k : Fin (m + 1), ω k.val = (w k).val) ∧
        ω (m + 1) ∈ (S : Set V)ᶜ}) :=
    fun w₁ _ w₂ _ hne => Set.disjoint_left.2 fun ω h₁ h₂ => hne <| funext fun k =>
      Subtype.ext ((h₁.1 k).symm.trans (h₂.1 k))
  have hpwW : (P : Set (Fin (m + 1) → S)).PairwiseDisjoint
      (fun w => {ω : ℕ → Option S | (∀ k : Fin (m + 1), ω k.val = some (w k)) ∧
        ω (m + 1) ∈ ({none} : Set (Option S))}) :=
    fun w₁ _ w₂ _ hne => Set.disjoint_left.2 fun ω h₁ h₂ => hne <| funext fun k =>
      Option.some.inj ((h₁.1 k).symm.trans (h₂.1 k))
  rw [measure_biUnion_finset hpwN (fun w _ =>
      (measurableSet_prefixCylinder m fun k => (w k).val).inter
        (measurable_pi_apply (m + 1) S.measurableSet.compl)),
    measure_biUnion_finset hpwW (fun w _ =>
      (measurableSet_prefixCylinder m fun k => some (w k)).inter
        (measurable_pi_apply (m + 1) (measurableSet_singleton none)))]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw0 : w 0 = ⟨a, ha⟩ := hP0 w hw
  have hNcyl := markovChainLaw_cylinder_exit N.randomWalk m (fun k => (w k).val)
    S.measurableSet.compl
  have hWcyl := markovChainLaw_cylinder_exit (N.wired S).walk m (fun k => some (w k))
    (measurableSet_singleton none)
  simp only [hw0] at hNcyl hWcyl
  rw [hNcyl, hWcyl, wired_walk_some_none hlf S (w (Fin.last m))]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (wired_walk_some_some hlf S _ _).symm

/-- Finite set of `(m + 1)`-step vertex prefixes inside `S` starting at `a` and not returning to
`a` at positive times `≤ m`. -/
private noncomputable def avoidPrefix (S : Finset V) {a : V} (ha : a ∈ S) (m : ℕ) :
    Finset (Fin (m + 1) → S) := by
  classical
  exact Finset.univ.filter fun w => w 0 = ⟨a, ha⟩ ∧ ∀ k : Fin (m + 1), 0 < k.val → w k ≠ ⟨a, ha⟩

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
/-- Monotonicity of `Function.hittingAfter` in the target set: enlarging the target set can only
decrease the hitting time. -/
private theorem hittingAfter_anti_set {α : Type*} {s t : Set α} (hst : s ⊆ t) (ω : ℕ → α)
    (m : ℕ) : Function.hittingAfter ω t m ≤ Function.hittingAfter ω s m := by
  by_cases htop : Function.hittingAfter ω s m = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 htop
    have hle : Function.hittingAfter ω s m ≤ (k : WithTop ℕ) := hk.symm.le
    obtain ⟨j, ⟨hmj, hjk⟩, hjs⟩ := (Nat.cast_withTop (n := k) ▸ Function.hittingAfter_le_iff).1 hle
    rw [← hk]
    exact (Function.hittingAfter_le_of_mem hmj (hst hjs)).trans (WithTop.coe_le_coe.2 hjk)

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
/-- The finite-horizon stay cylinders indexed by `avoidPrefix S ha m` are antitone in `m`. -/
private theorem antitone_avoidPrefix_iUnion {α : Type*} (S : Finset V) {a : V} (ha : a ∈ S)
    (g : S → α) :
    Antitone fun m =>
      ⋃ w ∈ avoidPrefix S ha m, {ω : ℕ → α | ∀ k : Fin (m + 1), ω k.val = g (w k)} := by
  intro m₁ m₂ hle ω hω
  simp only [avoidPrefix, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  obtain ⟨w, ⟨hw0, hne⟩, hpre⟩ := hω
  exact ⟨fun k => w (Fin.castLE (Nat.succ_le_succ hle) k), ⟨hw0, fun k hk => hne _ hk⟩,
    fun k => by simpa using hpre (Fin.castLE (Nat.succ_le_succ hle) k)⟩

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
/-- Exit events indexed by the first exit time `m + 1` are pairwise disjoint whenever the range of
`g : S → α` is disjoint from the exit set `B`. -/
private theorem pairwise_disjoint_escape_iUnion {α : Type*} (S : Finset V) {a : V} (ha : a ∈ S)
    (g : S → α) {B : Set α} (hdisj : ∀ s : S, g s ∉ B) :
    Pairwise fun m₁ m₂ => Disjoint
      (⋃ w ∈ avoidPrefix S ha m₁, {ω : ℕ → α | (∀ k : Fin (m₁ + 1), ω k.val = g (w k)) ∧
        ω (m₁ + 1) ∈ B})
      (⋃ w ∈ avoidPrefix S ha m₂, {ω : ℕ → α | (∀ k : Fin (m₂ + 1), ω k.val = g (w k)) ∧
        ω (m₂ + 1) ∈ B}) := by
  intro m₁ m₂ hne
  refine Set.disjoint_left.2 fun ω h₁ h₂ => ?_
  simp only [Set.mem_iUnion] at h₁ h₂
  obtain ⟨w₁, _, hpre₁, hex₁⟩ := h₁; obtain ⟨w₂, _, hpre₂, hex₂⟩ := h₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hdisj (w₂ ⟨m₁ + 1, by omega⟩) (hpre₂ ⟨m₁ + 1, by omega⟩ ▸ hex₁)
  · exact hdisj (w₁ ⟨m₂ + 1, by omega⟩) (hpre₁ ⟨m₂ + 1, by omega⟩ ▸ hex₂)

/-- Coupling of escape probabilities: for `a ∈ S`, the probability that `N.randomWalk` started at
`a` leaves `S` before returning to `a` equals the probability that `(N.wired S).walk` started at
`some ⟨a, ha⟩` reaches `none` before returning to `some ⟨a, ha⟩`. -/
private theorem markovChainLaw_escape_wired {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (S : Finset V) [MeasurableSpace (Option S)] [MeasurableSingletonClass (Option S)]
    {a : V} (ha : a ∈ S) :
    markovChainLaw (Measure.dirac a) N.randomWalk
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 < Function.hittingAfter ω {a} 1} =
      markovChainLaw (Measure.dirac (some ⟨a, ha⟩)) (N.wired S).walk
        {ω | Function.hittingAfter ω {none} 0 < Function.hittingAfter ω {some ⟨a, ha⟩} 1} := by
  classical
  let EN (m : ℕ) : Set (ℕ → V) := ⋃ w ∈ avoidPrefix S ha m,
    {ω | (∀ k : Fin (m + 1), ω k.val = (w k).val) ∧ ω (m + 1) ∈ (S : Set V)ᶜ}
  let EW (m : ℕ) : Set (ℕ → Option S) := ⋃ w ∈ avoidPrefix S ha m,
    {ω | (∀ k : Fin (m + 1), ω k.val = some (w k)) ∧ ω (m + 1) ∈ ({none} : Set (Option S))}
  -- Identify both escape events a.s. with `⋃ m, EN m` and `⋃ m, EW m`.
  have hN_ae : markovChainLaw (Measure.dirac a) N.randomWalk
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 < Function.hittingAfter ω {a} 1} =
      markovChainLaw (Measure.dirac a) N.randomWalk (⋃ m, EN m) := by
    refine measure_congr ?_
    filter_upwards [markovChainLaw_dirac_ae_apply_zero N.randomWalk a] with ω h0
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, EN, avoidPrefix, Finset.mem_filter,
      Finset.mem_univ, true_and,
      hittingAfter_lt_iff_exists_exit (by simp [ha] : a ∉ (S : Set V)ᶜ) h0]
    exact ⟨fun ⟨m, hpre, hexit⟩ => ⟨m, fun k => ⟨ω k.val, Classical.not_not.1 (hpre k).1⟩,
        ⟨Subtype.ext h0, fun k hk hEq => (hpre k).2 hk (congrArg Subtype.val hEq)⟩,
        fun _ => rfl, hexit⟩,
      fun ⟨m, w, ⟨_, hne⟩, hpre, hexit⟩ => ⟨m, fun k => ⟨by simp [hpre k],
        fun hk hEq => hne k hk (Subtype.ext ((hpre k).symm.trans hEq))⟩, hexit⟩⟩
  have hW_ae : markovChainLaw (Measure.dirac (some ⟨a, ha⟩)) (N.wired S).walk
        {ω | Function.hittingAfter ω {none} 0 < Function.hittingAfter ω {some ⟨a, ha⟩} 1} =
      markovChainLaw (Measure.dirac (some ⟨a, ha⟩)) (N.wired S).walk (⋃ m, EW m) := by
    refine measure_congr ?_
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (N.wired S).walk (some ⟨a, ha⟩)] with ω h0
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, EW, avoidPrefix, Finset.mem_filter,
      Finset.mem_univ, true_and,
      hittingAfter_lt_iff_exists_exit (by simp : some ⟨a, ha⟩ ∉ ({none} : Set (Option S))) h0]
    exact ⟨fun ⟨m, hpre, hexit⟩ =>
        let hsome : ∀ k : Fin (m + 1), ∃ s : S, ω k.val = some s := fun k =>
          Option.ne_none_iff_exists'.1 (hpre k).1
        ⟨m, fun k => (hsome k).choose,
          ⟨Option.some.inj ((hsome 0).choose_spec.symm.trans h0),
            fun k hk hEq => (hpre k).2 hk ((hsome k).choose_spec.trans (congrArg some hEq))⟩,
          fun k => (hsome k).choose_spec, hexit⟩,
      fun ⟨m, w, ⟨_, hne⟩, hpre, hexit⟩ => ⟨m, fun k => ⟨by simp [hpre k],
        fun hk hEq => hne k hk (Option.some.inj ((hpre k).symm.trans hEq))⟩, hexit⟩⟩
  -- Pairwise disjointness across exit times `m` and word-by-word comparison.
  rw [hN_ae, hW_ae,
    measure_iUnion
      (pairwise_disjoint_escape_iUnion S ha Subtype.val (B := (S : Set V)ᶜ) fun s h => h s.property)
      (fun m => MeasurableSet.biUnion (avoidPrefix S ha m).countable_toSet fun w _ =>
        (measurableSet_prefixCylinder m fun k => (w k).val).inter
          (measurable_pi_apply (m + 1) S.measurableSet.compl)),
    measure_iUnion
      (pairwise_disjoint_escape_iUnion S ha some (B := ({none} : Set (Option S)))
        fun s => Option.some_ne_none s)
      (fun m => MeasurableSet.biUnion (avoidPrefix S ha m).countable_toSet fun w _ =>
        (measurableSet_prefixCylinder m fun k => some (w k)).inter
          (measurable_pi_apply (m + 1) (measurableSet_singleton none)))]
  exact tsum_congr fun m => markovChainLaw_escape_wired_level hlf S ha m (avoidPrefix S ha m)
    fun w hw => by simp only [avoidPrefix, Finset.mem_filter] at hw; exact hw.2.1

/-- Level-`m` stay coupling: for any finite set of prefixes `P` starting at `⟨a, ha⟩`, the
probability of following some `w ∈ P` in `N` equals that of following `some ∘ w` in
`N.wired S`. -/
private theorem markovChainLaw_stay_wired_level {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (S : Finset V) [MeasurableSpace (Option S)]
    [MeasurableSingletonClass (Option S)] {a : V} (ha : a ∈ S) (m : ℕ)
    (P : Finset (Fin (m + 1) → S)) (hP0 : ∀ w ∈ P, w 0 = ⟨a, ha⟩) :
    markovChainLaw (Measure.dirac a) N.randomWalk
        (⋃ w ∈ P, {ω | ∀ k : Fin (m + 1), ω k.val = (w k).val}) =
      markovChainLaw (Measure.dirac (some ⟨a, ha⟩)) (N.wired S).walk
        (⋃ w ∈ P, {ω | ∀ k : Fin (m + 1), ω k.val = some (w k)}) := by
  have hpwN : (P : Set (Fin (m + 1) → S)).PairwiseDisjoint
      (fun w => {ω : ℕ → V | ∀ k : Fin (m + 1), ω k.val = (w k).val}) :=
    fun w₁ _ w₂ _ hne => Set.disjoint_left.2 fun ω h₁ h₂ => hne <| funext fun k =>
      Subtype.ext ((h₁ k).symm.trans (h₂ k))
  have hpwW : (P : Set (Fin (m + 1) → S)).PairwiseDisjoint
      (fun w => {ω : ℕ → Option S | ∀ k : Fin (m + 1), ω k.val = some (w k)}) :=
    fun w₁ _ w₂ _ hne => Set.disjoint_left.2 fun ω h₁ h₂ => hne <| funext fun k =>
      Option.some.inj ((h₁ k).symm.trans (h₂ k))
  rw [measure_biUnion_finset hpwN (fun w _ => measurableSet_prefixCylinder m fun k => (w k).val),
    measure_biUnion_finset hpwW (fun w _ => measurableSet_prefixCylinder m fun k => some (w k))]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw0 : w 0 = ⟨a, ha⟩ := hP0 w hw
  have hNcyl := markovChainLaw_cylinder_stay N.randomWalk m (fun k => (w k).val)
  have hWcyl := markovChainLaw_cylinder_stay (N.wired S).walk m (fun k => some (w k))
  simp only [hw0] at hNcyl hWcyl
  rw [hNcyl, hWcyl]
  exact Finset.prod_congr rfl fun i _ => (wired_walk_some_some hlf S _ _).symm

/-- Staying inside a finite set `S` forever without returning to `a ∈ S` has probability `0`. -/
private theorem markovChainLaw_stay_in_finset_zero [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) (S : Finset V) {a : V} (ha : a ∈ S) :
    markovChainLaw (Measure.dirac a) N.randomWalk
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 = ⊤ ∧
          Function.hittingAfter ω {a} 1 = ⊤} = 0 := by
  classical
  let _ : MeasurableSpace (Option S) := ⊤
  have _ : MeasurableSingletonClass (Option S) := ⟨fun _ => trivial⟩
  let μN := markovChainLaw (Measure.dirac a) N.randomWalk
  let μW := markovChainLaw (Measure.dirac (some ⟨a, ha⟩)) (N.wired S).walk
  let BN (m : ℕ) : Set (ℕ → V) :=
    ⋃ w ∈ avoidPrefix S ha m, {ω | ∀ k : Fin (m + 1), ω k.val = (w k).val}
  let BW (m : ℕ) : Set (ℕ → Option S) :=
    ⋃ w ∈ avoidPrefix S ha m, {ω | ∀ k : Fin (m + 1), ω k.val = some (w k)}
  -- Pass from finite-horizon coupling to the decreasing intersection `⋂ m, BN m`.
  have hinter_eq : μN (⋂ m, BN m) = μW (⋂ m, BW m) :=
    tendsto_nhds_unique
      (tendsto_measure_iInter_atTop (fun m => (MeasurableSet.biUnion
        (avoidPrefix S ha m).countable_toSet fun w _ =>
          measurableSet_prefixCylinder m fun k => (w k).val).nullMeasurableSet)
        (antitone_avoidPrefix_iUnion S ha Subtype.val) ⟨0, measure_ne_top μN _⟩)
      ((tendsto_measure_iInter_atTop (fun m => (MeasurableSet.biUnion
        (avoidPrefix S ha m).countable_toSet fun w _ =>
          measurableSet_prefixCylinder m fun k => some (w k)).nullMeasurableSet)
        (antitone_avoidPrefix_iUnion S ha some) ⟨0, measure_ne_top μW _⟩).congr fun m =>
          (markovChainLaw_stay_wired_level hlf S ha m (avoidPrefix S ha m)
            (fun w hw => (by simp only [avoidPrefix, Finset.mem_filter] at hw; exact hw.2.1 :
              w 0 = ⟨a, ha⟩))).symm)
  -- The wired walk on finite connected `N.wired S` is recurrent, so `μW (⋂ m, BW m) = 0`.
  have hW_zero : μW (⋂ m, BW m) = 0 := by
    have _ := (N.wired S).isIrreducible_walk (N.wired_connected hlf hconn S).preconnected
    have hrec : (N.wired S).walk.IsRecurrent (some ⟨a, ha⟩) :=
      ProbabilityTheory.Kernel.isRecurrent_of_finite (κ := (N.wired S).walk) (some ⟨a, ha⟩)
    have hret0 : μW {ω | Function.hittingAfter ω {some ⟨a, ha⟩} 1 = ⊤} = 0 := by
      simpa [ae_iff] using hrec.ae_hittingAfter_one_ne_top
    refine le_antisymm ((measure_mono fun ω hω => ?_).trans hret0.le) zero_le
    simp only [Set.mem_ofPred_eq, Function.hittingAfter_eq_top_iff]
    intro k hk
    have hm := Set.mem_iInter.1 hω k
    simp only [BW, avoidPrefix, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨w, ⟨_, hne⟩, hpre⟩ := hm
    exact fun hEq => hne ⟨k, Nat.lt_succ_self k⟩ hk
      (Option.some.inj ((hpre ⟨k, Nat.lt_succ_self k⟩).symm.trans hEq))
  refine le_antisymm ((measure_mono_ae ?_).trans (hinter_eq.trans hW_zero).le) zero_le
  filter_upwards [markovChainLaw_dirac_ae_apply_zero N.randomWalk a] with ω h0 hω
  refine Set.mem_iInter.2 fun m => ?_
  have hS : ∀ k : Fin (m + 1), ω k.val ∈ S := fun k =>
    Classical.not_not.1 (Function.hittingAfter_eq_top_iff.1 hω.1 k.val (Nat.zero_le _))
  simp only [BN, avoidPrefix, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun k => ⟨ω k.val, hS k⟩, ⟨Subtype.ext h0, fun k hk hEq => ?_⟩, fun _ => rfl⟩
  exact Function.hittingAfter_eq_top_iff.1 hω.2 k.val hk (congrArg Subtype.val hEq)

/-! ### The Green function formula (§2.1) -/

/-- For a finite set `S ∋ a` on a locally finite connected infinite network, the probability of
escaping `S` before returning to `a` is `(c(a) * R_S(a))⁻¹`. -/
private theorem markovChainLaw_escape_finset [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) (S : Finset V) {a : V} (ha : a ∈ S) :
    markovChainLaw (Measure.dirac a) N.randomWalk
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 < Function.hittingAfter ω {a} 1} =
      (ENNReal.ofReal (N.vertexWeight a) * ENNReal.ofReal (N.wiredResistance S a))⁻¹ := by
  classical
  let _ : MeasurableSpace (Option S) := ⊤
  have _ : MeasurableSingletonClass (Option S) := ⟨fun _ => trivial⟩
  have hW := (N.wired S).escapeProb_eq (N.wired_connected hlf hconn S).preconnected
    (a := some ⟨a, ha⟩) (z := none) (Option.some_ne_none _)
  rw [escapeProb_def, measureReal_def, wired_weight_some hlf S ⟨a, ha⟩,
    ← N.wiredResistance_of_mem ha] at hW
  rw [markovChainLaw_escape_wired hlf S ha, ← ENNReal.ofReal_toReal (measure_ne_top _ _), hW,
    ENNReal.ofReal_inv_of_pos (mul_pos (vertexWeight_pos_of_preconnected hlf hconn.preconnected a)
      (by rw [N.wiredResistance_of_mem ha]
          exact (N.wired S).effResistance_pos
            (N.wired_connected hlf hconn S).preconnected (Option.some_ne_none _))),
    ENNReal.ofReal_mul (N.vertexWeight_nonneg a)]

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
/-- Any path that escapes every set `S n` of an exhaustion before returning to `a` never returns
to `a`. -/
private theorem iInter_escape_subset_hittingAfter_eq_top {S : ℕ → Finset V} (hmono : Monotone S)
    (hcov : ∀ x, ∃ n, x ∈ S n) (a : V) :
    (⋂ n, {ω : ℕ → V | Function.hittingAfter ω (S n : Set V)ᶜ 0 <
        Function.hittingAfter ω {a} 1}) ⊆
      {ω | Function.hittingAfter ω {a} 1 = ⊤} := by
  intro ω hω
  by_contra hne
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hne
  have hpref : ∀ m : ℕ, ∃ n, ∀ i ≤ m, ω i ∈ S n := fun m => by
    induction m with
    | zero =>
      obtain ⟨n, hn⟩ := hcov (ω 0)
      exact ⟨n, fun i hi => by simp [Nat.le_zero.1 hi, hn]⟩
    | succ m ih =>
      obtain ⟨n₁, hn₁⟩ := ih
      obtain ⟨n₂, hn₂⟩ := hcov (ω (m + 1))
      refine ⟨max n₁ n₂, fun i hi => ?_⟩
      rcases Nat.le_succ_iff.1 hi with hle | rfl
      · exact hmono (le_max_left _ _) (hn₁ i hle)
      · exact hmono (le_max_right _ _) hn₂
  obtain ⟨n, hn⟩ := hpref k
  have hlt : Function.hittingAfter ω (S n : Set V)ᶜ 0 < (k : WithTop ℕ) := by
    have h := Set.mem_iInter.1 hω n
    dsimp only [Set.mem_ofPred_eq] at h
    rwa [← hk] at h
  have hge : (k : WithTop ℕ) < Function.hittingAfter ω (S n : Set V)ᶜ 0 := by
    rw [← not_le, Nat.cast_withTop, Function.hittingAfter_le_iff]
    rintro ⟨i, ⟨_, hik⟩, hiS⟩
    exact hiS (hn i hik)
  exact not_lt.2 hge.le hlt

/-- On a locally finite connected network on an infinite countable vertex type, the probability of
never returning to `a` is `(c(a) * R(a ↔ ∞))⁻¹` in `ℝ≥0∞`. -/
theorem markovChainLaw_hittingAfter_one_eq_top [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) (a : V) :
    markovChainLaw (Measure.dirac a) N.randomWalk {ω | Function.hittingAfter ω {a} 1 = ⊤} =
      (ENNReal.ofReal (N.vertexWeight a) * N.resistanceToInfty a)⁻¹ := by
  classical
  let μ := markovChainLaw (Measure.dirac a) N.randomWalk
  have _ : Nonempty V := ⟨a⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat V
  let S : ℕ → Finset V := fun n => insert a ((Finset.range n).image f)
  have hS_a : ∀ n, a ∈ S n := fun n => Finset.mem_insert_self a _
  have hS_mono : Monotone S := fun m n hmn =>
    Finset.insert_subset_insert a (Finset.image_subset_image (Finset.range_mono hmn))
  have hS_cov : ∀ x, ∃ n, x ∈ S n := fun x =>
    let ⟨k, hk⟩ := hf x
    ⟨k + 1, Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k), hk⟩)⟩
  let E (n : ℕ) : Set (ℕ → V) :=
    {ω | Function.hittingAfter ω (S n : Set V)ᶜ 0 < Function.hittingAfter ω {a} 1}
  -- Continuity from above along `E n` gives `μ (⋂ n, E n) = (c(a) * R(a ↔ ∞))⁻¹`.
  have hanti : Antitone E := fun m n hmn ω hω =>
    lt_of_le_of_lt (hittingAfter_anti_set
      (Set.compl_subset_compl.2 (Finset.coe_subset.2 (hS_mono hmn))) ω 0) hω
  have hinter : μ (⋂ n, E n) = (ENNReal.ofReal (N.vertexWeight a) * N.resistanceToInfty a)⁻¹ :=
    tendsto_nhds_unique
      (tendsto_measure_iInter_atTop (fun n =>
        (TauCeti.Probability.measurableSet_hittingAfter_coord_lt
          (S n).measurableSet.compl (measurableSet_singleton a) 0 1).nullMeasurableSet)
        hanti ⟨0, measure_ne_top μ _⟩)
      ((ENNReal.Tendsto.const_mul (N.tendsto_wiredResistance hlf hconn a hS_mono hS_cov).2
        (Or.inr ENNReal.ofReal_ne_top)).inv.congr fun n =>
          (markovChainLaw_escape_finset hlf hconn (S n) (hS_a n)).symm)
  -- The difference `{τ_a⁺ = ∞} \ ⋂ n, E n` is covered by the null events of staying in `S n`.
  have hdiff0 : μ ({ω | Function.hittingAfter ω {a} 1 = ⊤} \ ⋂ n, E n) = 0 := by
    refine le_antisymm ?_ zero_le
    have hcov : {ω | Function.hittingAfter ω {a} 1 = ⊤} \ ⋂ n, E n ⊆
        ⋃ n, {ω | Function.hittingAfter ω (S n : Set V)ᶜ 0 = ⊤ ∧
          Function.hittingAfter ω {a} 1 = ⊤} := by
      rintro ω ⟨hret, hnot⟩
      simp only [Set.mem_iInter, not_forall] at hnot
      obtain ⟨n, hn⟩ := hnot
      refine Set.mem_iUnion.2 ⟨n, ?_, hret⟩
      by_contra hne
      exact hn (lt_of_lt_of_eq (lt_top_iff_ne_top.2 hne) hret.symm)
    calc μ ({ω | Function.hittingAfter ω {a} 1 = ⊤} \ ⋂ n, E n)
        ≤ ∑' n, μ {ω | Function.hittingAfter ω (S n : Set V)ᶜ 0 = ⊤ ∧
            Function.hittingAfter ω {a} 1 = ⊤} :=
          (measure_mono hcov).trans (measure_iUnion_le _)
      _ = 0 := by simp [μ, markovChainLaw_stay_in_finset_zero hlf hconn (S _) (hS_a _)]
  rw [← hinter]
  exact le_antisymm
    ((measure_mono (t := (⋂ n, E n) ∪ ({ω | Function.hittingAfter ω {a} 1 = ⊤} \ ⋂ n, E n))
        fun ω hω => if h : ω ∈ ⋂ n, E n then Or.inl h else Or.inr ⟨hω, h⟩).trans
      ((measure_union_le _ _).trans (by rw [hdiff0, add_zero])))
    (measure_mono (iInter_escape_subset_hittingAfter_eq_top hS_mono hS_cov a))

/-- On a locally finite connected network on an infinite countable vertex type, the expected number
of visits to `a` starting at `a` is `c(a) * R(a ↔ ∞)` in `ℝ≥0∞`. -/
theorem tsum_pow_randomWalk_apply_singleton_self [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) (a : V) :
    ∑' n, (N.randomWalk ^ n) a {a} =
      ENNReal.ofReal (N.vertexWeight a) * N.resistanceToInfty a := by
  have hmeas : MeasurableSet {ω : ℕ → V | Function.hittingAfter ω {a} 1 ≠ ⊤} :=
    TauCeti.Probability.measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton a) 1
  have hcompl : 1 - markovChainLaw (Measure.dirac a) N.randomWalk
        {ω | Function.hittingAfter ω {a} 1 ≠ ⊤} =
      markovChainLaw (Measure.dirac a) N.randomWalk {ω | Function.hittingAfter ω {a} 1 = ⊤} := by
    rw [← prob_compl_eq_one_sub hmeas]
    congr 1; ext ω; simp
  rw [ProbabilityTheory.Kernel.tsum_pow_apply_singleton_self, hcompl,
    markovChainLaw_hittingAfter_one_eq_top hlf hconn a, inv_inv]

/-- **The Green function formula (§2.1; Lyons–Peres Proposition 2.12 and Theorem 2.3)**: on a
locally finite connected network on an infinite countable vertex type, the expected number of visits
to `x` of the random walk started at `a` is `c(x) * R(a ↔ ∞) * P_x(τ_a < ∞)` in `ℝ≥0∞`. -/
theorem tsum_pow_randomWalk_apply_singleton [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) (a x : V) :
    ∑' n, (N.randomWalk ^ n) a {x} =
      ENNReal.ofReal (N.vertexWeight x) * N.resistanceToInfty a *
        markovChainLaw (Measure.dirac x) N.randomWalk
          {ω | Function.hittingAfter ω {a} 0 ≠ ⊤} := by
  have hca_pos : 0 < N.vertexWeight a :=
    vertexWeight_pos_of_preconnected hlf hconn.preconnected a
  have hca_ne0 : ENNReal.ofReal (N.vertexWeight a) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hca_pos
  have hcomp := ProbabilityTheory.Kernel.tsum_pow_comp_apply_singleton
    N.randomWalk (Measure.dirac x) a
  simp_rw [Measure.dirac_bind (Kernel.measurable _)] at hcomp
  rw [tsum_pow_randomWalk_apply_singleton_self hlf hconn a] at hcomp
  have hbal : ENNReal.ofReal (N.vertexWeight a) * ∑' n, (N.randomWalk ^ n) a {x} =
      ENNReal.ofReal (N.vertexWeight x) * ∑' n, (N.randomWalk ^ n) x {a} := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun n => vertexWeight_mul_pow_randomWalk hlf n a x
  rw [hcomp] at hbal
  have hmul : ENNReal.ofReal (N.vertexWeight a) * ∑' n, (N.randomWalk ^ n) a {x} =
      ENNReal.ofReal (N.vertexWeight a) *
        (ENNReal.ofReal (N.vertexWeight x) * N.resistanceToInfty a *
          markovChainLaw (Measure.dirac x) N.randomWalk
            {ω | Function.hittingAfter ω {a} 0 ≠ ⊤}) := by
    rw [hbal]; ring
  exact (ENNReal.mul_right_inj hca_ne0 ENNReal.ofReal_ne_top).1 hmul

/-- On a locally finite connected network on an infinite countable vertex type, the random walk is
recurrent at `a` iff `N.resistanceToInfty a = ∞`. -/
theorem isRecurrent_randomWalk_iff_resistanceToInfty_eq_top [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) (a : V) :
    N.randomWalk.IsRecurrent a ↔ N.resistanceToInfty a = ∞ := by
  have hca_ne0 : ENNReal.ofReal (N.vertexWeight a) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact vertexWeight_pos_of_preconnected hlf hconn.preconnected a
  rw [ProbabilityTheory.Kernel.isRecurrent_iff_tsum_eq_top,
    tsum_pow_randomWalk_apply_singleton_self hlf hconn a, ENNReal.mul_eq_top]
  simp [hca_ne0, ENNReal.ofReal_ne_top]

/-- **Lyons–Peres Theorem 2.3**: on a locally finite connected network on an infinite countable
vertex type, the random walk is transient at `a` iff `N.resistanceToInfty a < ∞`. -/
theorem isTransient_randomWalk_iff_resistanceToInfty_lt_top [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) (a : V) :
    N.randomWalk.IsTransient a ↔ N.resistanceToInfty a < ∞ := by
  rw [ProbabilityTheory.Kernel.isTransient_iff,
    isRecurrent_randomWalk_iff_resistanceToInfty_eq_top hlf hconn a, lt_top_iff_ne_top]

/-! ### T. Lyons's criterion (§2.2) -/

/-- The restriction of `N` to the connected component of `a` in `N.graph`. -/
private def componentNetwork (N : ElectricalNetwork V) (a : V) :
    ElectricalNetwork {x : V // N.graph.Reachable a x} where
  cond x y := N.cond x.val y.val
  symm x y := N.symm x.val y.val
  nonneg x y := N.nonneg x.val y.val

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
/-- Local finiteness is inherited by `componentNetwork`. -/
private theorem componentNetwork_isLocallyFinite {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (a : V) : (componentNetwork N a).IsLocallyFinite :=
  (componentNetwork N a).isLocallyFinite_def.2 fun x =>
    (N.isLocallyFinite_def.1 hlf x.val).preimage Subtype.val_injective.injOn

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
/-- The graph of `componentNetwork N a` is connected. -/
private theorem componentNetwork_connected (N : ElectricalNetwork V) (a : V) :
    (componentNetwork N a).graph.Connected := by
  have hwalk : ∀ (y z : V) (hy : N.graph.Reachable a y) (q : N.graph.Walk y z),
      (componentNetwork N a).graph.Reachable ⟨y, hy⟩ ⟨z, hy.trans q.reachable⟩ := by
    intro y z hy q
    induction q with
    | nil => exact .refl _
    | @cons s t r hst q' ihq =>
      have ht : N.graph.Reachable a t := hy.trans hst.reachable
      have hadj : (componentNetwork N a).graph.Adj ⟨s, hy⟩ ⟨t, ht⟩ := by
        rw [graph_adj]
        have h := N.graph_adj.1 hst
        exact ⟨fun hEq => h.1 (congrArg Subtype.val hEq), h.2⟩
      exact hadj.reachable.trans (ihq ht)
  have hreach : ∀ x : {x : V // N.graph.Reachable a x},
      (componentNetwork N a).graph.Reachable ⟨a, .refl a⟩ x := fun ⟨x, hx⟩ =>
    let ⟨p⟩ := hx; hwalk a x (.refl a) p
  have _ : Nonempty {x : V // N.graph.Reachable a x} := ⟨⟨a, .refl a⟩⟩
  exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
/-- The vertex weight in `componentNetwork N a` equals the vertex weight in `N`. -/
private theorem componentNetwork_vertexWeight {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (a : V) (x : {x : V // N.graph.Reachable a x}) :
    (componentNetwork N a).vertexWeight x = N.vertexWeight x.val := by
  classical
  have hfin := N.isLocallyFinite_def.1 hlf x.val
  have hfin' :=
    (componentNetwork N a).isLocallyFinite_def.1 (componentNetwork_isLocallyFinite hlf a) x
  rw [vertexWeight_eq_sum (S := hfin'.toFinset) fun y hy => hfin'.mem_toFinset.2 hy,
    vertexWeight_eq_sum (S := hfin.toFinset) fun y hy => hfin.mem_toFinset.2 hy]
  refine Finset.sum_nbij Subtype.val (fun y hy => ?_) (fun _ _ _ _ h => Subtype.ext h)
    (fun y hy => ?_) (fun _ _ => rfl)
  · exact hfin.mem_toFinset.2 (hfin'.mem_toFinset.1 hy)
  · have hpos : 0 < N.cond x.val y := (N.nonneg x.val y).lt_of_ne' (hfin.mem_toFinset.1 hy)
    have hyr : N.graph.Reachable a y := x.property.trans (N.reachable_of_cond_pos hpos)
    exact ⟨⟨y, hyr⟩, hfin'.mem_toFinset.2 (hfin.mem_toFinset.1 hy), rfl⟩

/-- The `n`-step transition probabilities of `(componentNetwork N a).randomWalk` agree with those
of `N.randomWalk` on the component of `a`. -/
private theorem componentNetwork_randomWalk_pow {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (a : V) (n : ℕ) (x y : {x : V // N.graph.Reachable a x}) :
    ((componentNetwork N a).randomWalk ^ n) x {y} = (N.randomWalk ^ n) x.val {y.val} := by
  -- One-step transition probabilities agree on the component of `a`.
  have h1 : ∀ u v : {x : V // N.graph.Reachable a x},
      (componentNetwork N a).randomWalk u {v} = N.randomWalk u.val {v.val} := fun u v => by
    have hlf' := componentNetwork_isLocallyFinite hlf a
    have hw := componentNetwork_vertexWeight hlf a u
    rcases (N.vertexWeight_nonneg u.val).eq_or_lt with h0 | hpos
    · rw [randomWalk_apply_of_vertexWeight_eq_zero hlf' (hw.trans h0.symm),
        randomWalk_apply_of_vertexWeight_eq_zero hlf h0.symm,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      by_cases huv : u = v
      · subst huv; simp
      · have hne : u.val ≠ v.val := fun h => huv (Subtype.ext h)
        simp [huv, hne]
    · rw [randomWalk_apply_singleton hlf' (by rwa [hw]), randomWalk_apply_singleton hlf hpos, hw]
      rfl
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, pow_zero, Kernel.one_apply, Kernel.one_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
      simp [hxy, hne]
  | succ n ih =>
    -- Expand `(n + 1)`-step transitions; states outside the component cannot step into `y`.
    rw [pow_succ', pow_succ', Kernel.mul_def, Kernel.mul_def,
      Kernel.comp_apply' _ _ _ (measurableSet_singleton _),
      Kernel.comp_apply' _ _ _ (measurableSet_singleton _),
      lintegral_countable', lintegral_countable']
    simp_rw [mul_comm ((componentNetwork N a).randomWalk _ _), mul_comm (N.randomWalk _ _)]
    have hzero : ∀ z : V, ¬ N.graph.Reachable a z → N.randomWalk z {y.val} = 0 := fun z hz => by
      rcases (N.vertexWeight_nonneg z).eq_or_lt with h0 | hpos
      · rw [randomWalk_apply_of_vertexWeight_eq_zero hlf h0.symm,
          Measure.dirac_apply' _ (measurableSet_singleton _)]
        have hne : z ≠ y.val := fun h => hz (h ▸ y.property)
        simp [hne]
      · have hc0 : N.cond z y.val = 0 := by
          by_contra hne
          exact hz (y.property.trans (N.reachable_of_cond_pos ((N.nonneg y.val z).lt_of_ne'
            (by rwa [N.symm]))))
        rw [randomWalk_apply_singleton hlf hpos, hc0, zero_div, ENNReal.ofReal_zero]
    rw [← tsum_subtype_eq_of_support_subset (s := {z : V | N.graph.Reachable a z})
      (f := fun z => (N.randomWalk ^ n) x.val {z} * N.randomWalk z {y.val}) fun z hz => by
        by_contra hnr
        exact hz (by simp [hzero z hnr])]
    exact tsum_congr fun z => by rw [ih x z, h1 z y]

/-- Zero-extension of a flow on `componentNetwork N a` to all of `V`. -/
private noncomputable def extendComponentFlow (N : ElectricalNetwork V) (a : V)
    (i : {x : V // N.graph.Reachable a x} → {x : V // N.graph.Reachable a x} → ℝ) :
    V → V → ℝ := by
  classical
  exact fun x y =>
    if hx : N.graph.Reachable a x then
      if hy : N.graph.Reachable a y then i ⟨x, hx⟩ ⟨y, hy⟩ else 0
    else 0

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
/-- Zero-extension of a unit flow on `componentNetwork N a` is a unit flow on `N`. -/
private theorem isUnitFlowToInfty_extendComponentFlow {N : ElectricalNetwork V} {a : V}
    {i : {x : V // N.graph.Reachable a x} → {x : V // N.graph.Reachable a x} → ℝ}
    (hi : (componentNetwork N a).IsUnitFlowToInfty ⟨a, .refl a⟩ i) :
    N.IsUnitFlowToInfty a (extendComponentFlow N a i) := by
  classical
  -- Pointwise characterization of the zero-extended flow inside and outside the component.
  have hval : ∀ {x y : V} (hx : N.graph.Reachable a x) (hy : N.graph.Reachable a y),
      extendComponentFlow N a i x y = i ⟨x, hx⟩ ⟨y, hy⟩ := fun hx hy => by
    simp [extendComponentFlow, hx, hy]
  have hzero_left : ∀ {x y : V}, ¬ N.graph.Reachable a x → extendComponentFlow N a i x y = 0 :=
    fun hx => by simp [extendComponentFlow, hx]
  have hzero_right : ∀ {x y : V}, ¬ N.graph.Reachable a y → extendComponentFlow N a i x y = 0 := by
    intro x y hy
    by_cases hx : N.graph.Reachable a x
    · simp [extendComponentFlow, hx, hy]
    · exact hzero_left hx
  have hsum : ∀ x (hx : N.graph.Reachable a x),
      ∑ᶠ y, extendComponentFlow N a i x y = ∑ᶠ y, i ⟨x, hx⟩ y := fun x hx => by
    have heq : (fun y : {y : V // N.graph.Reachable a y} => i ⟨x, hx⟩ y) =
        fun y : {y : V // N.graph.Reachable a y} => extendComponentFlow N a i x y.val := by
      ext y; exact (hval hx y.property).symm
    rw [heq, finsum_subtype_eq_finsum_cond (p := N.graph.Reachable a)
      (f := extendComponentFlow N a i x)]
    symm
    refine finsum_congr fun y => ?_
    by_cases hy : N.graph.Reachable a y
    · simp [hy]
    · simp [hy, hzero_right hy]
  exact
    { antisymm := fun x y => by
        by_cases hx : N.graph.Reachable a x
        · by_cases hy : N.graph.Reachable a y
          · rw [hval hx hy, hval hy hx, hi.antisymm]
          · rw [hzero_right hy, hzero_left hy, neg_zero]
        · rw [hzero_left hx, hzero_right hx, neg_zero]
      support := fun x y hc => by
        by_cases hx : N.graph.Reachable a x
        · by_cases hy : N.graph.Reachable a y
          · rw [hval hx hy]; exact hi.support ⟨x, hx⟩ ⟨y, hy⟩ hc
          · exact hzero_right hy
        · exact hzero_left hx
      node := fun x hxa => by
        by_cases hx : N.graph.Reachable a x
        · rw [hsum x hx]; exact hi.node ⟨x, hx⟩ fun h => hxa (congrArg Subtype.val h)
        · simp [hzero_left hx]
      strength := by rw [hsum a (.refl a)]; exact hi.strength }

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
/-- Zero-extension of a flow on `componentNetwork N a` preserves its energy. -/
private theorem flowEnergyToInfty_extendComponentFlow {N : ElectricalNetwork V} {a : V}
    (i : {x : V // N.graph.Reachable a x} → {x : V // N.graph.Reachable a x} → ℝ) :
    N.flowEnergyToInfty (extendComponentFlow N a i) =
      (componentNetwork N a).flowEnergyToInfty i := by
  classical
  rw [flowEnergyToInfty_def, flowEnergyToInfty_def]
  congr 1
  rw [← tsum_subtype_eq_of_support_subset (s := {x : V | N.graph.Reachable a x}) fun x hx => by
    by_contra hnr
    have hnr' : ¬ N.graph.Reachable a x := hnr
    exact hx (by simp [extendComponentFlow, hnr'])]
  refine tsum_congr fun x => ?_
  rw [← tsum_subtype_eq_of_support_subset (s := {y : V | N.graph.Reachable a y}) fun y hy => by
    by_contra hnr
    have hnr' : ¬ N.graph.Reachable a y := hnr
    exact hy (by simp [extendComponentFlow, hnr'])]
  refine tsum_congr fun y => ?_
  have hx2 : N.graph.Reachable a x.val := x.property
  have hy2 : N.graph.Reachable a y.val := y.property
  simp only [extendComponentFlow, hx2, hy2, ↓reduceDIte, componentNetwork]; rfl

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
/-- A network supporting a unit flow to infinity has an infinite vertex type. -/
theorem IsUnitFlowToInfty.infinite {N : ElectricalNetwork V} {a : V}
    {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) : Infinite V := by
  classical
  by_contra hnot
  have _ : Finite V := not_infinite_iff_finite.1 hnot
  have _ : Fintype V := Fintype.ofFinite V
  have h0 : ∑ x : V, ∑ y : V, θ x y = 0 := by
    have hswap : ∑ x : V, ∑ y : V, θ x y = -∑ x : V, ∑ y : V, θ x y :=
      calc ∑ x : V, ∑ y : V, θ x y
          = ∑ y : V, ∑ x : V, θ x y := Finset.sum_comm
        _ = ∑ y : V, ∑ x : V, -θ y x :=
            Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hθ.antisymm x y
        _ = -∑ x : V, ∑ y : V, θ x y := by simp [Finset.sum_neg_distrib]
    linarith
  have h1 : ∑ x : V, ∑ y : V, θ x y = 1 := by
    have hrow : ∀ x : V, ∑ y : V, θ x y = if x = a then 1 else 0 := fun x => by
      rw [← finsum_eq_sum_of_fintype]
      by_cases hx : x = a
      · subst hx; simp only [↓reduceIte]; exact hθ.strength
      · simp only [hx, ↓reduceIte]; exact hθ.node x hx
    simp [hrow]
  linarith

/-- **T. Lyons's criterion, transience direction (§2.2; Lyons–Peres Theorem 2.11)**: on a locally
finite network on a countable vertex type (neither connected nor infinite is assumed), if the random
walk is transient at `a`, there is a unit flow from `a` to infinity of finite energy. -/
theorem exists_flowEnergyToInfty_lt_top {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    {a : V} (ha : N.randomWalk.IsTransient a) :
    ∃ θ, N.IsUnitFlowToInfty a θ ∧ N.flowEnergyToInfty θ < ∞ := by
  let C := {x : V // N.graph.Reachable a x}
  let NK := componentNetwork N a
  let aC : C := ⟨a, .refl a⟩
  have hlfC : NK.IsLocallyFinite := componentNetwork_isLocallyFinite hlf a
  have hconnC : NK.graph.Connected := componentNetwork_connected N a
  have hpow : ∀ n, (NK.randomWalk ^ n) aC {aC} = (N.randomWalk ^ n) a {a} :=
    fun n => componentNetwork_randomWalk_pow hlf a n aC aC
  have haC : NK.randomWalk.IsTransient aC := by
    rw [ProbabilityTheory.Kernel.isTransient_iff,
      ProbabilityTheory.Kernel.isRecurrent_iff_tsum_eq_top] at ha ⊢
    simp_rw [hpow]; exact ha
  have hinfC : Infinite C := by
    by_contra hnot
    have _ : Finite C := not_infinite_iff_finite.1 hnot
    have _ := isIrreducible_randomWalk hlfC hconnC.preconnected
    exact (ProbabilityTheory.Kernel.isTransient_iff.1 haC)
      (ProbabilityTheory.Kernel.isRecurrent_of_finite aC)
  have hR_lt : NK.resistanceToInfty aC < ∞ :=
    (isTransient_randomWalk_iff_resistanceToInfty_lt_top hlfC hconnC aC).1 haC
  obtain ⟨i, hi, hEi, -, -⟩ := exists_currentToInfty hlfC hconnC hR_lt.ne
  exact ⟨extendComponentFlow N a i, isUnitFlowToInfty_extendComponentFlow hi,
    (flowEnergyToInfty_extendComponentFlow i).trans_lt (hEi.trans_lt hR_lt)⟩

/-- **T. Lyons's criterion (Lyons–Peres Theorem 2.11)**: on a locally finite network on a countable
vertex type, the random walk is transient at `a` iff there exists a unit flow from `a` to infinity
of finite energy. -/
theorem isTransient_randomWalk_iff_exists_flowEnergyToInfty_lt_top {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (a : V) :
    N.randomWalk.IsTransient a ↔ ∃ θ, N.IsUnitFlowToInfty a θ ∧ N.flowEnergyToInfty θ < ∞ := by
  classical
  refine ⟨exists_flowEnergyToInfty_lt_top hlf, ?_⟩
  rintro ⟨θ, hθ, hE⟩
  let C := {x : V // N.graph.Reachable a x}
  let NK := componentNetwork N a
  let aC : C := ⟨a, .refl a⟩
  let θC : C → C → ℝ := fun x y => θ x.val y.val
  have hlfC : NK.IsLocallyFinite := componentNetwork_isLocallyFinite hlf a
  have hconnC : NK.graph.Connected := componentNetwork_connected N a
  -- Restrict `θ` to the connected component of `a`; no flow crosses out of the component.
  have hsum : ∀ x : C, ∑ᶠ y : C, θC x y = ∑ᶠ y : V, θ x.val y := fun x => by
    rw [finsum_subtype_eq_finsum_cond]
    refine finsum_congr fun y => ?_
    by_cases hy : N.graph.Reachable a y
    · simp [hy]
    · have hc0 : N.cond x.val y = 0 := by
        by_contra hne
        exact hy (x.property.trans (N.reachable_of_cond_pos ((N.nonneg x.val y).lt_of_ne' hne)))
      simp [hy, hθ.support x.val y hc0]
  have hθC : NK.IsUnitFlowToInfty aC θC :=
    { antisymm := fun x y => hθ.antisymm x.val y.val
      support := fun x y hc => hθ.support x.val y.val hc
      node := fun x hx => (hsum x).trans (hθ.node x.val fun h => hx (Subtype.ext h))
      strength := (hsum aC).trans hθ.strength }
  have _ : Infinite C := hθC.infinite
  have hEC : NK.flowEnergyToInfty θC ≤ N.flowEnergyToInfty θ := by
    rw [flowEnergyToInfty_def, flowEnergyToInfty_def]
    refine ENNReal.div_le_div_right ?_ 2
    refine (tsum_le_tsum fun x : C => tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun y : V => ENNReal.ofReal (θ x.val y ^ 2 / N.cond x.val y))).trans ?_
    exact tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun x : V => ∑' y : V, ENNReal.ofReal (θ x y ^ 2 / N.cond x y))
  have haC : NK.randomWalk.IsTransient aC :=
    (isTransient_randomWalk_iff_resistanceToInfty_lt_top hlfC hconnC aC).2
      ((resistanceToInfty_le_flowEnergyToInfty hlfC hθC).trans_lt (hEC.trans_lt hE))
  have hpow : ∀ n, (NK.randomWalk ^ n) aC {aC} = (N.randomWalk ^ n) a {a} :=
    fun n => componentNetwork_randomWalk_pow hlf a n aC aC
  rw [ProbabilityTheory.Kernel.isTransient_iff,
    ProbabilityTheory.Kernel.isRecurrent_iff_tsum_eq_top] at haC ⊢
  simp_rw [← hpow]; exact haC

end TauCeti.ElectricalNetwork
