/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Dirichlet

/-!
# Voltages and resistances of wired networks

Let `S` be a finite set of vertices of an electrical network `N`, possibly infinite. For `a ∈ S` and
connected `N.wired S`, the wired voltage `N.wiredVoltage S a` is the voltage of the unit current
from `a` to the merged vertex of `N.wired S`, as a potential on all vertices of `N`: it is `0`
outside `S`. If `a ∉ S` or `N.wired S` is disconnected, it is `0` everywhere.

## Main definitions

* `TauCeti.ElectricalNetwork.wiredVoltage`: the wired voltage, `0` when `a ∉ S`.

## Main results

* `TauCeti.ElectricalNetwork.wiredVoltage_of_notMem_right`,
  `TauCeti.ElectricalNetwork.wiredVoltage_of_notMem_left`: the wired voltage is `0` at every vertex
  `x ∉ S`, and at every vertex if `a ∉ S`.
* `TauCeti.ElectricalNetwork.wiredVoltage_self`: the wired voltage at `a` is the wired resistance.
* `TauCeti.ElectricalNetwork.wiredVoltage_nonneg`,
  `TauCeti.ElectricalNetwork.wiredVoltage_le_wiredResistance`: the wired voltage lies between `0`
  and the wired resistance.
* `TauCeti.ElectricalNetwork.ofReal_wiredVoltage_le_resistanceToInfty` and
  `TauCeti.ElectricalNetwork.wiredVoltage_le_toReal_resistanceToInfty`: the resistance to infinity
  bounds every wired voltage, in `[0, ∞]`, and as a real number if it is finite.
* `TauCeti.ElectricalNetwork.hasSum_cond_mul_wiredVoltage_sub`: if the graph of `N.wired S` is
  preconnected, then at each vertex `x ∈ S` whose conductances are summable, the currents that the
  wired voltage drives out of `x` in `N` are summable, with sum `1` if `x = a`, and `0` otherwise.
* `TauCeti.ElectricalNetwork.wiredVoltage_mono`: wired voltages increase from `S` to
  `T ⊇ S`, if the conductances at each vertex of `S` are summable and the graph of `N.wired T` is
  preconnected. At the source this is `TauCeti.ElectricalNetwork.wiredResistance_mono`, the same
  statement for the wired resistances.
* `TauCeti.ElectricalNetwork.monotone_wiredVoltage` and
  `TauCeti.ElectricalNetwork.monotone_wiredResistance`: on a preconnected network with finite
  weights and infinitely many vertices, wired voltages and wired resistance are monotone under
  inclusion of finite sets.
* `TauCeti.ElectricalNetwork.tendsto_ofReal_wiredVoltage_atTop`: on such a network the wired
  voltages increase to their supremum in `[0, ∞]`, along the directed set of all finite sets of
  vertices.
* `TauCeti.ElectricalNetwork.tendsto_ofReal_wiredResistance_atTop` and
  `TauCeti.ElectricalNetwork.tendsto_wiredResistance`: on such a network the wired resistances
  increase to the resistance to infinity, along the directed set of all finite sets of vertices and
  along every increasing exhaustion.
* `TauCeti.ElectricalNetwork.tendsto_wiredVoltage_atTop` and
  `TauCeti.ElectricalNetwork.tendsto_wiredVoltage`: on a preconnected network with finite weights,
  infinitely many vertices and finite resistance from `a` to infinity, the wired voltages converge
  along the directed set of all finite sets of vertices, and along every increasing exhaustion to
  the same limit.
* `TauCeti.ElectricalNetwork.potentialEnergy_wiredVoltage`: the energy in `N` of the wired voltage
  is the wired resistance, if the conductances are summable at each vertex where the wired voltage
  is not `0`.
* `TauCeti.ElectricalNetwork.iSup_wiredVoltage_self`: the supremum of the wired voltages at the
  source `a`, which under the hypotheses of `tendsto_wiredVoltage` is the value of their limit,
  is the real number `(N.resistanceToInfty a).toReal`. If the resistance to infinity is infinite,
  both are the junk value `0`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Section 2.5 and Exercise 2.4.
-/

public section

open Filter
open scoped ENNReal Topology

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-- The wired voltage of a finite set `S`: the voltage at `x` of the unit current from `a` to the
merged vertex `none` in `N.wired S`, where vertices outside `S` stand for `none`. So it is `0` when
`x ∉ S` and when `a ∉ S`. It is also `0` when `N.wired S` is disconnected, the junk value of
`TauCeti.ElectricalNetwork.voltage`. -/
noncomputable def wiredVoltage (S : Finset V) (a x : V) : ℝ := by
  classical
  exact (N.wired S).voltage (if h : a ∈ S then some ⟨a, h⟩ else none) none
    (if h : x ∈ S then some ⟨x, h⟩ else none)

/-- The wired voltage is a voltage in `N.wired S`. -/
theorem wiredVoltage_def [DecidableEq V] (S : Finset V) (a x : V) :
    N.wiredVoltage S a x = (N.wired S).voltage (if h : a ∈ S then some ⟨a, h⟩ else none) none
      (if h : x ∈ S then some ⟨x, h⟩ else none) := by
  rw [wiredVoltage]
  -- `wiredVoltage` uses `Classical.decEq V`; `congr!` matches the caller's instance.
  congr!

/-- For `a ∈ S` and `x ∈ S`, the wired voltage is the voltage at `x` of the unit current from `a`
to the merged vertex `none` in `N.wired S`. -/
theorem wiredVoltage_of_mem [DecidableEq V] {S : Finset V} {a x : V} (ha : a ∈ S) (hx : x ∈ S) :
    N.wiredVoltage S a x = (N.wired S).voltage (some ⟨a, ha⟩) none (some ⟨x, hx⟩) := by
  rw [wiredVoltage_def, dite_eq_left ha, dite_eq_left hx]

/-- The wired voltage of `S` is `0` at every vertex outside `S`. -/
@[simp]
theorem wiredVoltage_of_notMem_right {S : Finset V} {a x : V} (hx : x ∉ S) :
    N.wiredVoltage S a x = 0 := by
  classical
  simp [wiredVoltage_def, hx]

/-- The wired voltage of `S` is `0` at every vertex if the source `a` is outside `S`. -/
@[simp]
theorem wiredVoltage_of_notMem_left {S : Finset V} {a x : V} (ha : a ∉ S) :
    N.wiredVoltage S a x = 0 := by
  classical
  simp [wiredVoltage_def, ha]

/-- The wired voltage at the source `a` is the wired resistance. -/
theorem wiredVoltage_self (S : Finset V) (a : V) :
    N.wiredVoltage S a a = N.wiredResistance S a := by
  classical
  by_cases ha : a ∈ S
  · rw [wiredVoltage_of_mem _ ha ha, wiredResistance_of_mem _ ha, effResistance_def]
  · simp [ha]

/-- The wired voltage is nonnegative. -/
theorem wiredVoltage_nonneg (S : Finset V) (a x : V) : 0 ≤ N.wiredVoltage S a x := by
  classical
  rw [wiredVoltage_def]
  exact voltage_nonneg _ _ _ _

/-- The wired voltage is at most the wired resistance, its value at the source `a`. -/
theorem wiredVoltage_le_wiredResistance (S : Finset V) (a x : V) :
    N.wiredVoltage S a x ≤ N.wiredResistance S a := by
  classical
  by_cases ha : a ∈ S
  · rw [wiredVoltage_def, dite_eq_left ha, wiredResistance_of_mem _ ha]
    exact voltage_le_effResistance _ _ _ _
  · simp [ha]

/-- The resistance from `a` to infinity, finite or not, bounds the wired voltages of all finite sets
at all vertices, in `[0, ∞]`. -/
theorem ofReal_wiredVoltage_le_resistanceToInfty (S : Finset V) (a x : V) :
    ENNReal.ofReal (N.wiredVoltage S a x) ≤ N.resistanceToInfty a :=
  (ENNReal.ofReal_le_ofReal (N.wiredVoltage_le_wiredResistance S a x)).trans
    (N.ofReal_wiredResistance_le_resistanceToInfty S a)

/-- If the resistance from `a` to infinity is finite, then it bounds the wired voltages of all
finite sets at all vertices. -/
theorem wiredVoltage_le_toReal_resistanceToInfty {a : V} (hR : N.resistanceToInfty a ≠ ∞)
    (S : Finset V) (x : V) : N.wiredVoltage S a x ≤ (N.resistanceToInfty a).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hR).1 (N.ofReal_wiredVoltage_le_resistanceToInfty S a x)

variable {N} in
/-- **The node law of the wired voltage.** If the graph of `N.wired S` is preconnected, then at
every vertex `x ∈ S` whose conductances are summable the currents that the wired voltage drives out
of `x` in `N` are summable, with sum `1` if `x = a`, and `0` otherwise. -/
theorem hasSum_cond_mul_wiredVoltage_sub {S : Finset V} (hS : (N.wired S).graph.Preconnected)
    (a : V) {x : V} [Decidable (x = a)] (hx : x ∈ S) (hsum : Summable (N.cond x)) :
    HasSum (fun y => N.cond x y * (N.wiredVoltage S a x - N.wiredVoltage S a y))
      (if x = a then 1 else 0) := by
  classical
  have h := N.hasSum_laplacian_wired_mulVec_some (f := N.wiredVoltage S a) (g := (N.wired S).voltage
    (if h : a ∈ S then some ⟨a, h⟩ else none) none) (fun y => by simp [wiredVoltage_def])
    (fun y hy => by simp [hy]) ⟨x, hx⟩ hsum
  rw [laplacian_mulVec_voltage_apply _ hS (Option.some_ne_none _)] at h
  convert h using 1
  by_cases ha : a ∈ S
  · simp [ha]
  · simp [ha, ne_of_mem_of_not_mem hx ha]

variable {N}

/-- If the conductances are summable at every vertex where the wired voltage is not `0`, the energy
in `N` of the wired voltage is the wired resistance. -/
theorem potentialEnergy_wiredVoltage {S : Finset V} {a : V}
    (hsum : ∀ x, N.wiredVoltage S a x ≠ 0 → Summable (N.cond x)) :
    N.potentialEnergy (N.wiredVoltage S a) = ENNReal.ofReal (N.wiredResistance S a) := by
  classical
  rw [potentialEnergy_eq_wired (f := N.wiredVoltage S a)
    (g := (N.wired S).voltage (if h : a ∈ S then some ⟨a, h⟩ else none) none)
    (fun x => by simp [wiredVoltage_def])
    (fun x hx => by rw [N.wiredVoltage_of_notMem_right hx, voltage_apply_right])
    (fun x hx => hsum x (by rwa [voltage_apply_right] at hx)), dirichletEnergy_voltage]
  by_cases ha : a ∈ S
  · rw [dite_eq_left ha, wiredResistance_of_mem _ ha]
  · simp [ha]

/-- **Wired voltages increase with the finite set**: for `S ⊆ T`, the wired voltage of `S` is at
most that of `T` if the conductances at every vertex of `S` are summable and the graph of
`N.wired T` is preconnected. -/
theorem wiredVoltage_mono {S T : Finset V} (hST : S ⊆ T)
    (hsum : ∀ x : S, Summable (N.cond x))
    (hT : (N.wired T).graph.Preconnected) (a x : V) :
    N.wiredVoltage S a x ≤ N.wiredVoltage T a x := by
  classical
  by_cases hx : x ∈ S
  swap
  · rw [N.wiredVoltage_of_notMem_right hx]
    exact N.wiredVoltage_nonneg T a x
  by_cases hS : (N.wired S).graph.Connected
  swap
  · simpa [wiredVoltage_def _ S, voltage_eq_zero_of_not_connected _ hS] using
      N.wiredVoltage_nonneg T a x
  -- The difference of the voltages is a potential on `N.wired T`, harmonic at the vertices of `S`.
  let u (y : V) : ℝ := N.wiredVoltage S a y - N.wiredVoltage T a y
  let g (o : Option T) : ℝ := o.elim 0 fun y => u y
  have hharm (o : Option T) (ho : o ∉ {o : Option T | ∀ y ∈ o, (y : V) ∉ S}) :
      (N.wired T).HarmonicAt g o := by
    obtain ⟨y, rfl, hy⟩ : ∃ y, o = some y ∧ (y : V) ∈ S := by simpa using ho
    have hrow : Summable (N.cond y) := hsum ⟨y, hy⟩
    rw [harmonicAt_iff_laplacian_mulVec_apply_eq_zero]
    refine (N.hasSum_laplacian_wired_mulVec_some (f := u) (fun _ => rfl)
      (fun z hz => by simp [g, u, hz, mt (@hST z) hz]) y hrow).unique ?_
    -- At `y` both voltages have the same net outflow.
    convert (hasSum_cond_mul_wiredVoltage_sub hS.preconnected a hy hrow).sub
      (hasSum_cond_mul_wiredVoltage_sub hT a y.property hrow) using 1
    · ext z
      ring
    · rw [sub_self]
  -- By the maximum principle it is at most one of its values outside `S`, which are nonpositive.
  obtain ⟨o, ho, -, hle⟩ := (N.wired T).exists_mem_le_of_harmonicAt (some ⟨x, hST hx⟩)
    ⟨none, by simp, hT _ _⟩ fun o _ => hharm o
  refine sub_nonpos.1 (hle.trans ?_)
  rcases o with _ | y
  · exact le_rfl
  · have hy : (y : V) ∉ S := ho y rfl
    simpa [g, u, hy] using N.wiredVoltage_nonneg T a y

/-- **Wired resistances increase with the finite set**: for `S ⊆ T`, the wired resistance of `S` is
at most that of `T` if the conductances at every vertex of `S` are summable and the graph of
`N.wired T` is preconnected. The source may lie outside `S`. -/
theorem wiredResistance_mono {S T : Finset V} (hST : S ⊆ T) (hsum : ∀ x : S, Summable (N.cond x))
    (hT : (N.wired T).graph.Preconnected) (a : V) :
    N.wiredResistance S a ≤ N.wiredResistance T a := by
  simpa only [wiredVoltage_self] using wiredVoltage_mono hST hsum hT a a

/-- On a preconnected network with finite weights and infinitely many vertices, the wired voltage at
every vertex increases under inclusion of finite sets, including when the smaller set omits the
source. -/
theorem monotone_wiredVoltage [Infinite V] (hsum : ∀ x, Summable (N.cond x))
    (hc : N.graph.Preconnected) (a x : V) : Monotone fun S => N.wiredVoltage S a x :=
  fun _ T hST => wiredVoltage_mono hST (fun y => hsum y)
    (connected_wired hc (fun y => hsum y) T.exists_notMem).preconnected a x

/-- On a preconnected network with finite weights and infinitely many vertices, wired resistance
increases under inclusion of finite sets, including when the smaller set omits the source. -/
theorem monotone_wiredResistance [Infinite V] (hsum : ∀ x, Summable (N.cond x))
    (hc : N.graph.Preconnected) (a : V) : Monotone fun S => N.wiredResistance S a := by
  simpa only [wiredVoltage_self] using monotone_wiredVoltage hsum hc a a

/-- On a preconnected network with finite weights and infinitely many vertices, the wired voltages
converge at every vertex to their supremum in `[0, ∞]`, along the directed set of all finite sets of
vertices. The resistance from `a` to infinity may be infinite. -/
theorem tendsto_ofReal_wiredVoltage_atTop [Infinite V] (hsum : ∀ x, Summable (N.cond x))
    (hc : N.graph.Preconnected) (a x : V) :
    Tendsto (fun S : Finset V => ENNReal.ofReal (N.wiredVoltage S a x)) atTop
      (𝓝 (⨆ S : Finset V, ENNReal.ofReal (N.wiredVoltage S a x))) :=
  tendsto_atTop_iSup fun _ _ hST =>
    ENNReal.ofReal_le_ofReal (monotone_wiredVoltage hsum hc a x hST)

/-- On a preconnected network with finite weights and infinitely many vertices, the wired
resistances converge to the resistance to infinity along the directed set of all finite sets of
vertices. -/
theorem tendsto_ofReal_wiredResistance_atTop [Infinite V] (hsum : ∀ x, Summable (N.cond x))
    (hc : N.graph.Preconnected) (a : V) :
    Tendsto (fun S : Finset V => ENNReal.ofReal (N.wiredResistance S a)) atTop
      (𝓝 (N.resistanceToInfty a)) := by
  simpa only [wiredVoltage_self, resistanceToInfty_def] using
    tendsto_ofReal_wiredVoltage_atTop hsum hc a a

/-- On a preconnected network with finite weights and infinitely many vertices, the wired
resistances along any increasing exhaustion increase to the resistance to infinity, independently of
the exhaustion (Lyons–Peres, Exercise 2.4). -/
theorem tendsto_wiredResistance [Infinite V] (hsum : ∀ x, Summable (N.cond x))
    (hc : N.graph.Preconnected) (a : V) {ι : Type*} [Preorder ι] {S : ι → Finset V}
    (hm : Monotone S) (hcover : ∀ x, ∃ n, x ∈ S n) :
    Monotone (fun n => N.wiredResistance (S n) a) ∧
      Tendsto (fun n => ENNReal.ofReal (N.wiredResistance (S n) a)) atTop
        (𝓝 (N.resistanceToInfty a)) :=
  ⟨(monotone_wiredResistance hsum hc a).comp hm,
    (tendsto_ofReal_wiredResistance_atTop hsum hc a).comp
      (tendsto_atTop_finset_of_monotone hm hcover)⟩

/-- On a preconnected network with finite weights, infinitely many vertices and finite resistance
from `a` to infinity, the wired voltages converge at every vertex to their supremum along the
directed set of all finite sets of vertices. -/
theorem tendsto_wiredVoltage_atTop [Infinite V] (hsum : ∀ x, Summable (N.cond x))
    (hconn : N.graph.Preconnected) {a : V} (hR : N.resistanceToInfty a ≠ ∞) (x : V) :
    Tendsto (fun S : Finset V => N.wiredVoltage S a x) atTop
      (𝓝 (⨆ S : Finset V, N.wiredVoltage S a x)) :=
  tendsto_atTop_ciSup (monotone_wiredVoltage hsum hconn a x)
    ⟨_, Set.forall_mem_range.2 fun T => N.wiredVoltage_le_toReal_resistanceToInfty hR T x⟩

/-- **Convergence of the wired voltages.** On a preconnected network with finite weights, infinitely
many vertices and finite resistance from `a` to infinity, the wired voltages converge at every
vertex along every increasing exhaustion by finite sets. The limit is the supremum of the wired
voltages over all finite sets, so it does not depend on the exhaustion. -/
theorem tendsto_wiredVoltage [Infinite V] (hsum : ∀ x, Summable (N.cond x))
    (hconn : N.graph.Preconnected) {a : V} (hR : N.resistanceToInfty a ≠ ∞) {ι : Type*}
    [Preorder ι]
    {S : ι → Finset V} (hS : Monotone S) (hcover : ∀ x, ∃ i, x ∈ S i) (x : V) :
    Tendsto (fun i => N.wiredVoltage (S i) a x) atTop
      (𝓝 (⨆ T : Finset V, N.wiredVoltage T a x)) :=
  (tendsto_wiredVoltage_atTop hsum hconn hR x).comp (tendsto_atTop_finset_of_monotone hS hcover)

/-- The supremum of the wired voltages at the source `a`, which, under the hypotheses of
`tendsto_wiredVoltage`, is the value at `a` of their limit, is the resistance from `a` to infinity.
If that resistance is infinite, both sides are the junk value `0`. -/
theorem iSup_wiredVoltage_self (a : V) :
    ⨆ S : Finset V, N.wiredVoltage S a a = (N.resistanceToInfty a).toReal := by
  simp_rw [wiredVoltage_self]
  rw [resistanceToInfty_def, ENNReal.toReal_iSup fun _ => ENNReal.ofReal_ne_top]
  exact iSup_congr fun S => (ENNReal.toReal_ofReal (N.wiredResistance_nonneg S a)).symm

end TauCeti.ElectricalNetwork
