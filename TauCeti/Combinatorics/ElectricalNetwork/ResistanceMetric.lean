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
`δ_a - δ_z`: a unit current enters at `a` and leaves at `z`. By the maximum principle `v` takes
its values between `v z = 0` and `v a = R(a ↔ z)`. Voltages superpose: the voltages of unit
currents from `x` to `y` and from `y` to `z` add up, up to a constant, to the voltage of a unit
current from `x` to `z`. Evaluated at the terminals, this identity gives the symmetry and the
triangle inequality of effective resistance. Together with `R(a ↔ a) = 0` and
`TauCeti.ElectricalNetwork.effResistance_pos`, they say that effective resistance is a metric on
the vertices of a connected network. Symmetry and the triangle inequality need no connectivity,
since on a disconnected network every effective resistance is `0`.

Dirichlet's principle describes the effective conductance `1 / R(a ↔ z)` as a least energy. The
energy of a fixed potential does not decrease when the conductances increase, which gives
**Rayleigh's monotonicity law**.

## Main statements

* `TauCeti.ElectricalNetwork.laplacian_mulVec_voltage`: the Laplacian of the voltage is
  `δ_a - δ_z`.
* `TauCeti.ElectricalNetwork.voltage_nonneg` and
  `TauCeti.ElectricalNetwork.voltage_le_effResistance`: the voltage takes its values in
  `[0, R(a ↔ z)]`.
* `TauCeti.ElectricalNetwork.voltage_add_voltage`: superposition of voltages.
* `TauCeti.ElectricalNetwork.effResistance_comm`: effective resistance is symmetric.
* `TauCeti.ElectricalNetwork.effResistance_triangle`: the triangle inequality.
* `TauCeti.ElectricalNetwork.effResistance_le_of_cond_le`: **Rayleigh's monotonicity law**.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Theorem 9.12 and Exercise 9.8.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §2.4, Rayleigh's Monotonicity Principle, and Exercise 2.67.
-/

public section

open Finset Matrix

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] (N : ElectricalNetwork V)

/-- Effective resistance is nonnegative: it is the energy of the voltage. -/
theorem effResistance_nonneg (a z : V) : 0 ≤ N.effResistance a z :=
  N.dirichletEnergy_voltage a z ▸ N.dirichletEnergy_nonneg _

/-- On a preconnected network the Laplacian of the voltage of a unit current from `a` to `z` is
`δ_a - δ_z`. For `a = z` both sides are `0`. -/
theorem laplacian_mulVec_voltage (hN : N.graph.Preconnected) (a z : V) :
    N.laplacian *ᵥ N.voltage a z = Pi.single a 1 - Pi.single z 1 := by
  set w : V → ℝ := Pi.single a 1 - Pi.single z 1
  have hoff (x : V) (hx : x ≠ z) : (N.laplacian *ᵥ N.voltage a z) x = w x := by
    rw [N.laplacian_mulVec_voltage_apply hN hx]
    simp [w, Pi.single_apply, hx]
  -- The entries of the Laplacian of a potential sum to `0`, as do those of `δ_a - δ_z`.
  have hsum : ∑ x, (N.laplacian *ᵥ N.voltage a z) x = ∑ x, w x := by
    have h := N.dotProduct_laplacian_mulVec 1 (N.voltage a z)
    simp only [one_dotProduct, Pi.one_apply, sub_self, mul_zero, zero_mul, sum_const_zero,
      zero_div] at h
    simp [h, w, sum_sub_distrib]
  funext x
  rcases eq_or_ne x z with rfl | hx
  · rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_univ x),
      sum_congr rfl fun y hy => hoff y (ne_of_mem_erase hy)] at hsum
    exact add_right_cancel hsum
  · exact hoff x hx

/-- The voltage of a unit current from `a` to `z` is nonnegative. -/
theorem voltage_nonneg (a z x : V) : 0 ≤ N.voltage a z x := by
  by_cases hN : N.graph.Connected
  swap
  · simp [N.voltage_eq_zero_of_not_connected hN]
  -- By the minimum principle the voltage is at least its value at `a` or at `z`.
  obtain ⟨b, hb, -, hxb⟩ := N.exists_mem_le_of_harmonicAt (f := -N.voltage a z) (B := {a, z}) x
    ⟨z, by simp, hN.preconnected x z⟩ fun w _ hw => N.harmonicAt_neg_iff.2 (N.harmonicAt_voltage hw)
  rcases hb with rfl | rfl
  · have := N.effResistance_nonneg b z
    rw [effResistance_def] at this
    simp only [Pi.neg_apply, neg_le_neg_iff] at hxb
    linarith
  · simpa using hxb

/-- The voltage of a unit current from `a` to `z` is at most the effective resistance
`R(a ↔ z)`, its value at `a`. -/
theorem voltage_le_effResistance (a z x : V) : N.voltage a z x ≤ N.effResistance a z := by
  by_cases hN : N.graph.Connected
  swap
  · simp [N.voltage_eq_zero_of_not_connected hN, N.effResistance_eq_zero_of_not_connected hN]
  -- By the maximum principle the voltage is at most its value at `a` or at `z`.
  obtain ⟨b, hb, -, hxb⟩ := N.exists_mem_le_of_harmonicAt (f := N.voltage a z) (B := {a, z}) x
    ⟨z, by simp, hN.preconnected x z⟩ fun w _ hw => N.harmonicAt_voltage hw
  rcases hb with rfl | rfl
  · rwa [effResistance_def]
  · exact hxb.trans ((N.voltage_apply_right _ _).trans_le (N.effResistance_nonneg _ _))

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

/-- **The triangle inequality for effective resistance.** No connectivity is assumed: on a
disconnected network every effective resistance is `0`. -/
theorem effResistance_triangle (x y z : V) :
    N.effResistance x z ≤ N.effResistance x y + N.effResistance y z := by
  have h := N.voltage_add_voltage x y z x
  rw [← effResistance_def, ← effResistance_def] at h
  linarith [N.voltage_le_effResistance y z x, N.voltage_nonneg x y z]

/-- **Rayleigh's monotonicity law**: raising conductances does not raise effective resistances.
If `N` is preconnected and every conductance of `N'` is at least that of `N`, then
`R'(a ↔ z) ≤ R(a ↔ z)`. -/
theorem effResistance_le_of_cond_le {N N' : ElectricalNetwork V} (hN : N.graph.Preconnected)
    (h : ∀ x y, N.cond x y ≤ N'.cond x y) (a z : V) :
    N'.effResistance a z ≤ N.effResistance a z := by
  rcases eq_or_ne a z with rfl | ha
  · simp
  have hN' : N'.graph.Preconnected := hN.mono fun x y hxy =>
    N'.graph_adj.2 ⟨(N.graph_adj.1 hxy).1, (N.graph_adj.1 hxy).2.trans_le (h x y)⟩
  -- The minimizer `f` of the energy for `N'` has energy at least `1 / R(a ↔ z)` for `N`.
  obtain ⟨⟨f, hf, hfE⟩, -⟩ := N'.isLeast_dirichletEnergy hN' ha
  have hle : N.dirichletEnergy f ≤ N'.dirichletEnergy f := by
    simp only [dirichletEnergy_def]
    gcongr with x _ y _
    exact h x y
  rw [← inv_le_inv₀ (N.effResistance_pos hN ha) (N'.effResistance_pos hN' ha), ← hfE]
  exact ((N.isLeast_dirichletEnergy hN ha).2 ⟨f, hf, rfl⟩).trans hle

end TauCeti.ElectricalNetwork
