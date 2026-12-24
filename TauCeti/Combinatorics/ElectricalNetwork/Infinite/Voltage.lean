/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic

/-!
# Voltages of wired networks

For a finite set `S` of vertices of an electrical network `N`, possibly infinite, the wired voltage
`N.wiredVoltage S a` is the voltage of the unit current from `a` to the merged vertex of
`N.wired S`, as a potential on all vertices of `N`: it is `0` outside `S`.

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
* `TauCeti.ElectricalNetwork.finsum_cond_mul_wiredVoltage_sub`: if the graph of `N.wired S` is
  preconnected, then at each vertex `x ∈ S` whose conductance row has finite support, the current
  that the wired voltage drives in `N` has net outflow `1` if `x = a`, and `0` otherwise.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Section 2.5.
-/

public section

open Function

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

variable {N} in
/-- **The node law of the wired voltage.** If the graph of `N.wired S` is preconnected, then at
every vertex `x ∈ S` whose conductance row has finite support the current driven by the wired
voltage in `N` has net outflow `1` if `x = a`, and `0` otherwise. -/
theorem finsum_cond_mul_wiredVoltage_sub [DecidableEq V] {S : Finset V}
    (hS : (N.wired S).graph.Preconnected) (a : V) {x : V} (hx : x ∈ S)
    (hf : (support (N.cond x)).Finite) :
    ∑ᶠ y, N.cond x y * (N.wiredVoltage S a x - N.wiredVoltage S a y) = if x = a then 1 else 0 := by
  rw [← N.laplacian_wired_mulVec_some (f := N.wiredVoltage S a) (g := (N.wired S).voltage
    (if h : a ∈ S then some ⟨a, h⟩ else none) none) (fun y => by simp [wiredVoltage_def])
    (fun y hy => by simp [hy]) ⟨x, hx⟩ hf,
    laplacian_mulVec_voltage_apply _ hS (Option.some_ne_none _)]
  by_cases ha : a ∈ S
  · simp [ha]
  · simp [ha, ne_of_mem_of_not_mem hx ha]

end TauCeti.ElectricalNetwork
