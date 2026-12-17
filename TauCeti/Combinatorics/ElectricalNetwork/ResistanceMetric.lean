/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Energy

/-!
# Rayleigh's monotonicity law and the resistance metric

On a preconnected network the Laplacian of the voltage `v` of a unit current from `a` to `z` is
`δ_a - δ_z` (`TauCeti.ElectricalNetwork.laplacian_mulVec_voltage`), and `v` takes its values
between `v z = 0` and `v a = R(a ↔ z)`. Voltages superpose: the voltages of unit
currents from `x` to `y` and from `y` to `z` add up, up to a constant, to the voltage of a unit
current from `x` to `z`. Evaluated at the terminals, this identity gives the symmetry and the
triangle inequality of effective resistance. Together with `R(a ↔ a) = 0` and
`TauCeti.ElectricalNetwork.effResistance_pos`, they say that effective resistance is a metric on
the vertices of a connected network. Symmetry and the triangle inequality need no connectivity,
since on a disconnected network every effective resistance is `0`.

Combined with the reciprocity of voltages (`TauCeti.ElectricalNetwork.voltage_apply_comm`),
superposition also expresses the voltage at every vertex `x` through three effective resistances,
`v x = (R(a ↔ z) + R(x ↔ z) - R(a ↔ x)) / 2`. This is the form in which voltages enter Tetali's
formula for mean hitting times.

Dirichlet's principle describes the effective conductance `1 / R(a ↔ z)` as a least energy. The
energy of a fixed potential does not decrease when the conductances increase, which gives
**Rayleigh's monotonicity law**.

## Main statements

* `TauCeti.ElectricalNetwork.voltage_add_voltage`: superposition of voltages.
* `TauCeti.ElectricalNetwork.effResistance_comm`: effective resistance is symmetric.
* `TauCeti.ElectricalNetwork.voltage_eq_effResistance`: the voltage at a third vertex through
  three effective resistances.
* `TauCeti.ElectricalNetwork.voltage_sub_voltage_comm`: the four-point reciprocity of voltages.
* `TauCeti.ElectricalNetwork.effResistance_triangle`: the triangle inequality.
* `TauCeti.ElectricalNetwork.effResistance_le_of_cond_le`: **Rayleigh's monotonicity law**.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Theorem 9.12 and Exercise 9.8.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §2.4, Rayleigh's Monotonicity Principle, and Exercises 2.62 and 2.67.
-/

public section

open Finset Matrix

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] (N : ElectricalNetwork V)

/-- **Superposition of voltages**: the voltages of unit currents from `x` to `y` and from `y` to
`z` add up to the voltage of a unit current from `x` to `z` plus the constant `v₁ z`, where `v₁`
is the voltage from `x` to `y`. No connectivity is assumed: on a disconnected network every
voltage is `0`. -/
theorem voltage_add_voltage (x y z u : V) :
    N.voltage x y u + N.voltage y z u = N.voltage x z u + N.voltage x y z := by
  by_cases hN : N.graph.Connected
  swap
  · simp [N.voltage_eq_zero_of_not_connected hN]
  set W := N.voltage x y + N.voltage y z - N.voltage x z
  -- The Laplacian of `W` is `(δ_x - δ_y) + (δ_y - δ_z) - (δ_x - δ_z) = 0`, so `W` is constant.
  have hW (v : V) : N.HarmonicAt W v := by
    rw [harmonicAt_iff_laplacian_mulVec_apply_eq_zero, mulVec_sub, mulVec_add,
      N.laplacian_mulVec_voltage hN.preconnected, N.laplacian_mulVec_voltage hN.preconnected,
      N.laplacian_mulVec_voltage hN.preconnected]
    simp
  have h := N.eq_of_eqOn_of_harmonicAt (B := {z}) (f := W) (g := fun _ => W z)
    (fun v hv => by rw [Set.mem_singleton_iff.1 hv]) (fun v _ => hW v)
    (fun v _ => N.harmonicAt_const _ v) fun v => ⟨z, rfl, hN.preconnected v z⟩
  have hu := congrFun h u
  simp only [W, Pi.sub_apply, Pi.add_apply, voltage_apply_right] at hu
  linarith

/-- Effective resistance is symmetric. No connectivity is assumed: on a disconnected network
every effective resistance is `0`. -/
theorem effResistance_comm (a z : V) : N.effResistance a z = N.effResistance z a := by
  simpa [effResistance_def] using (N.voltage_add_voltage a z a z).symm

/-- **The voltage at a third vertex through effective resistances**: the voltage at `x` of the unit
current from `a` to `z` is `(R(a ↔ z) + R(x ↔ z) - R(a ↔ x)) / 2`. No connectivity is assumed: on
a disconnected network both sides are `0`. -/
theorem voltage_eq_effResistance (a z x : V) :
    N.voltage a z x = (N.effResistance a z + N.effResistance x z - N.effResistance a x) / 2 := by
  -- Superposition at `a` of the currents `a → z → x`, and of the currents `x → z → x`.
  have h₁ := N.voltage_add_voltage a z x a
  have h₂ := N.voltage_add_voltage x z x a
  rw [voltage_self, Pi.zero_apply, N.voltage_apply_comm x z a] at h₂
  simp only [effResistance_def]
  linarith

/-- **Reciprocity of voltages**, four-point form: the voltage drop from `x` to `y` of the unit
current from `a` to `b` is the voltage drop from `a` to `b` of the unit current from `x` to `y`.
No connectivity is assumed: on a disconnected network both sides are `0`. -/
theorem voltage_sub_voltage_comm (a b x y : V) :
    N.voltage a b x - N.voltage a b y = N.voltage x y a - N.voltage x y b := by
  rw [N.voltage_eq_effResistance a b x, N.voltage_eq_effResistance a b y,
    N.voltage_eq_effResistance x y a, N.voltage_eq_effResistance x y b,
    N.effResistance_comm x a, N.effResistance_comm b y]
  ring

/-- **The triangle inequality for effective resistance.** No connectivity is assumed: on a
disconnected network every effective resistance is `0`. -/
theorem effResistance_triangle (x y z : V) :
    N.effResistance x z ≤ N.effResistance x y + N.effResistance y z := by
  have h := N.voltage_add_voltage x y z x
  rw [← effResistance_def, ← effResistance_def] at h
  linarith [N.voltage_le_effResistance y z x, N.voltage_nonneg x y z]

/-- **Rayleigh's monotonicity law**: raising conductances does not raise effective resistances.
If `N` is preconnected and every conductance of `N'` is at least that of `N`, then
`R'(a ↔ z) ≤ R(a ↔ z)`. In particular, adding an edge or raising the conductance of one edge
does not raise any effective resistance. -/
theorem effResistance_le_of_cond_le {N N' : ElectricalNetwork V} (hN : N.graph.Preconnected)
    (h : ∀ x y, N.cond x y ≤ N'.cond x y) (a z : V) :
    N'.effResistance a z ≤ N.effResistance a z := by
  rcases eq_or_ne a z with rfl | ha
  · simp
  have hN' : N'.graph.Preconnected := hN.mono (graph_le_of_cond_le h)
  -- The minimizer `f` of the energy for `N'` has energy at least `1 / R(a ↔ z)` for `N`.
  obtain ⟨⟨f, hf, hfE⟩, -⟩ := N'.isLeast_dirichletEnergy hN' ha
  have hle : N.dirichletEnergy f ≤ N'.dirichletEnergy f := by
    simp only [dirichletEnergy_def]
    gcongr with x _ y _
    exact h x y
  rw [← inv_le_inv₀ (N.effResistance_pos hN ha) (N'.effResistance_pos hN' ha), ← hfE]
  exact ((N.isLeast_dirichletEnergy hN ha).2 ⟨f, hf, rfl⟩).trans hle

end TauCeti.ElectricalNetwork
