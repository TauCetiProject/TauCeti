/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.ResistanceMetric

/-!
# Effective resistances in series

If every walk from `x` to `z` in the graph of a finite network passes through `y`, then the part of
the network beyond `y` carries none of the unit current from `x` to `y`, so its voltage is `0` at
`z`. By superposition the triangle inequality
`TauCeti.ElectricalNetwork.effResistance_triangle` is then an equality,
`R(x ↔ z) = R(x ↔ y) + R(y ↔ z)`: the two parts of the network are in series.

## Main results

* `TauCeti.ElectricalNetwork.voltage_eq_zero_of_forall_mem_support`: the voltage of the unit
  current from `x` to `y` vanishes at the vertices that `y` separates from `x`.
* `TauCeti.ElectricalNetwork.effResistance_eq_add_of_forall_mem_support`: the series law.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Section 9.4.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Section 2.3.
-/

public section

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] (N : ElectricalNetwork V) {x y z : V}

/-- If every walk from `x` to `z` passes through `y`, then the voltage of the unit current from `x`
to `y` vanishes at `z`. No connectivity is assumed: on a disconnected network every voltage is
`0`. -/
theorem voltage_eq_zero_of_forall_mem_support (h : ∀ p : N.graph.Walk x z, y ∈ p.support) :
    N.voltage x y z = 0 := by
  by_cases hN : N.graph.Connected
  swap
  · simp [N.voltage_eq_zero_of_not_connected hN]
  -- `S` is the part of the network beyond `y`: the vertices reached from `z` without meeting `y`.
  let S : Set V := {v | ∃ p : N.graph.Walk v z, y ∉ p.support}
  have hyS : y ∉ S := fun ⟨p, hp⟩ => hp p.start_mem_support
  have hxS : x ∉ S := fun ⟨p, hp⟩ => hp (h p)
  by_cases hz : z = y
  · rw [hz, voltage_apply_right]
  have hzS : z ∈ S := ⟨.nil, by simpa using Ne.symm hz⟩
  -- The voltage cut off outside `S` is still harmonic on `S`, since `S` borders only on `y`.
  have hf (v : V) (hv : v ∉ Sᶜ) : N.HarmonicAt (S.indicator (N.voltage x y)) v := by
    rw [Set.notMem_compl_iff] at hv
    have hvy : v ∉ ({x, y} : Set V) := by
      rintro (rfl | rfl)
      exacts [hxS hv, hyS hv]
    refine N.harmonicAt_def.2 (Eq.trans (Finset.sum_congr rfl fun u _ => ?_)
      (N.harmonicAt_def.1 (N.harmonicAt_voltage hvy)))
    rw [Set.indicator_of_mem hv]
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu]
    rcases eq_or_ne u y with rfl | huy
    · rw [Set.indicator_of_notMem hyS, voltage_apply_right]
    have hvu : v ≠ u := by
      rintro rfl
      exact hu hv
    rw [N.cond_eq_zero_of_not_adj hvu fun hadj => hu ?_, zero_mul, zero_mul]
    obtain ⟨p, hp⟩ := hv
    exact ⟨.cons hadj.symm p, by simp [huy.symm, hp]⟩
  have h0 := N.eq_of_eqOn_of_harmonicAt (B := Sᶜ) (g := fun _ => 0)
    (fun v hv => Set.indicator_of_notMem hv _) hf (fun v _ => N.harmonicAt_const 0 v)
    fun v => ⟨y, hyS, hN.preconnected v y⟩
  simpa [Set.indicator_of_mem hzS] using congrFun h0 z

/-- **The series law**: if every walk from `x` to `z` passes through `y`, then
`R(x ↔ z) = R(x ↔ y) + R(y ↔ z)`. No connectivity is assumed: on a disconnected network every
effective resistance is `0`. -/
theorem effResistance_eq_add_of_forall_mem_support (h : ∀ p : N.graph.Walk x z, y ∈ p.support) :
    N.effResistance x z = N.effResistance x y + N.effResistance y z := by
  have hv := N.voltage_eq_effResistance x y z
  rw [N.voltage_eq_zero_of_forall_mem_support h, N.effResistance_comm z y] at hv
  linarith

end TauCeti.ElectricalNetwork
