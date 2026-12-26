/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.CommuteTime
public import TauCeti.Combinatorics.ElectricalNetwork.ResistanceMetric

/-!
# The hitting time identity

For vertices `a` and `z` of a preconnected finite electrical network, the mean time for the random
walk started at `a` to hit `z` is

`E_a τ_z = ∑ x, c x * v x`,

where `c x` is the weight of `x` and `v` is the voltage of the unit current from `a` to `z`,
grounded at `z`. This is Tetali's hitting time identity, in the form of Lyons and Peres for a
single target vertex. For `a = z` both sides are `0`.

It is the case `B = {z}` of a formula for a finite set `B` that every vertex can reach: for `x ∉ B`,

`E_x τ_B = ∑ y ∉ B, g_B x y * c y`,

where `g_B` is the Green function of the Dirichlet problem outside `B`
(`TauCeti.ElectricalNetwork.dirichletGreen`), the inverse of the Laplacian `L` with the rows and
columns of `B` deleted. By first-step analysis the mean hitting times `h x = E_x τ_B` vanish on `B`
and satisfy `(L h) x = c x` outside `B`
(`TauCeti.ElectricalNetwork.sum_cond_mul_toReal_meanHittingTime_sub_eq_weight`), so `g_B` recovers
them from the weights. For `B = {z}` the entry `g_{{z}} a x = g_{{z}} x a` is the voltage `v x`
(`TauCeti.ElectricalNetwork.dirichletGreen_singleton_apply`).

Expressing each voltage through effective resistances,
`v x = (R(a ↔ z) + R(x ↔ z) - R(a ↔ x)) / 2` (`TauCeti.ElectricalNetwork.voltage_eq_effResistance`),
turns the identity into **Tetali's formula**

`E_a τ_z = (∑ x, c x * (R(a ↔ z) + R(z ↔ x) - R(x ↔ a))) / 2`,

which gives mean hitting times in terms of effective resistances alone. Adding it for `(a, z)` and
for `(z, a)` recovers the commute time identity `E_a τ_z + E_z τ_a = c_G R(a ↔ z)`.

Preconnectedness cannot be dropped: on two vertices with no edge the walk never leaves `a`, so
`E_a τ_z = ⊤`, while every voltage and every effective resistance is the junk value `0`.

## Main results

* `TauCeti.ElectricalNetwork.toReal_meanHittingTime_walk_eq_sum_dirichletGreen`: the mean hitting
  times of a finite set through the Green function outside it.
* `TauCeti.ElectricalNetwork.toReal_meanHittingTime_walk_eq_sum`: the identity in `ℝ`.
* `TauCeti.ElectricalNetwork.meanHittingTime_walk_eq_sum`: the identity in `ℝ≥0∞`.
* `TauCeti.ElectricalNetwork.toReal_meanHittingTime_walk_eq_sum_effResistance`: Tetali's formula
  in `ℝ`.
* `TauCeti.ElectricalNetwork.meanHittingTime_walk_eq_sum_effResistance`: Tetali's formula in
  `ℝ≥0∞`.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Proposition 2.20 and Exercise 2.108.
* P. Tetali, Random walks and the effective resistance of networks, *Journal of Theoretical
  Probability* 4 (1991), 101–109.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V]
  (N : ElectricalNetwork V)

/-- **Mean hitting times through the Green function.** If every vertex can reach a finite set `B`,
then for `x ∉ B` the mean time for the walk started at `x` to hit `B`, read in `ℝ`, is
`∑ y ∉ B, g_B x y * c y`, where `g_B` is the Green function of the Dirichlet problem outside
`B`. -/
theorem toReal_meanHittingTime_walk_eq_sum_dirichletGreen {B : Finset V}
    (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) (x : {x // x ∉ B}) :
    (N.walk.meanHittingTime (Measure.dirac (x : V)) B).toReal =
      ∑ y, N.dirichletGreen B x y * N.weight y := by
  set h : V → ℝ := fun v => (N.walk.meanHittingTime (Measure.dirac v) B).toReal
  have hhB (b : V) (hb : b ∈ B) : h b = 0 := by
    simp [h, Kernel.meanHittingTime_dirac_of_mem B.measurableSet (mem_coe.2 hb)]
  -- Outside `B`, the Laplacian of `h` is the weight, and `g_B` recovers `h` from it.
  have hL : (N.laplacian *ᵥ h) ∘ Subtype.val = (N.weight ∘ Subtype.val : {y // y ∉ B} → ℝ) :=
    funext fun y => by
      rw [Function.comp_apply, laplacian_mulVec_apply,
        N.sum_cond_mul_toReal_meanHittingTime_sub_eq_weight (mem_coe.not.2 y.property)
          (N.meanHittingTime_walk_ne_top_of_forall_reachable hB y), Function.comp_apply]
  have hx := congrFun (dirichletGreen_mulVec_laplacian_mulVec hB hhB) x
  rw [hL] at hx
  simpa only [Matrix.mulVec, dotProduct, Function.comp_apply] using hx.symm

/-- **The hitting time identity, in `ℝ`.** On a preconnected network, the mean time for the walk
started at `a` to hit `z`, read in `ℝ`, is `∑ x, c x * v x`, where `v` is the voltage of the unit
current from `a` to `z`. -/
theorem toReal_meanHittingTime_walk_eq_sum (hN : N.graph.Preconnected) (a z : V) :
    (N.walk.meanHittingTime (Measure.dirac a) {z}).toReal =
      ∑ x, N.weight x * N.voltage a z x := by
  rcases eq_or_ne a z with rfl | ha
  · simp [Kernel.meanHittingTime_dirac_of_mem (measurableSet_singleton a) rfl]
  -- The Green function outside `z` is given by voltages, and the voltage vanishes at `z`.
  have h := N.toReal_meanHittingTime_walk_eq_sum_dirichletGreen (B := {z})
    (fun v => ⟨z, mem_singleton_self z, hN v z⟩) ⟨a, mem_singleton.not.2 ha⟩
  rw [coe_singleton] at h
  rw [h, Fintype.sum_eq_add_sum_compl z, voltage_apply_right, mul_zero, zero_add,
    sum_subtype ({z}ᶜ : Finset V) (fun _ => mem_compl) fun x => N.weight x * N.voltage a z x]
  refine sum_congr rfl fun x _ => ?_
  rw [dirichletGreen_apply_comm, dirichletGreen_singleton_apply, mul_comm]

/-- **The hitting time identity** (Tetali; Lyons–Peres, Proposition 2.20). On a preconnected
network, in particular on a connected one, the mean time for the walk started at `a` to hit `z` is
`E_a τ_z = ∑ x, c x * v x`, where `c x` is the weight of `x` and `v` is the voltage of the unit
current from `a` to `z`, grounded at `z`. For `a = z` both sides are `0`. -/
theorem meanHittingTime_walk_eq_sum (hN : N.graph.Preconnected) (a z : V) :
    N.walk.meanHittingTime (Measure.dirac a) {z} =
      ENNReal.ofReal (∑ x, N.weight x * N.voltage a z x) := by
  rw [← N.toReal_meanHittingTime_walk_eq_sum hN a z,
    ENNReal.ofReal_toReal (N.meanHittingTime_walk_ne_top hN a z)]

/-- **Tetali's formula, in `ℝ`.** On a preconnected network, the mean time for the walk started at
`a` to hit `z`, read in `ℝ`, is `(∑ x, c x * (R(a ↔ z) + R(z ↔ x) - R(x ↔ a))) / 2`, where `c x`
is the weight of `x` and `R` the effective resistance. -/
theorem toReal_meanHittingTime_walk_eq_sum_effResistance (hN : N.graph.Preconnected) (a z : V) :
    (N.walk.meanHittingTime (Measure.dirac a) {z}).toReal =
      (∑ x, N.weight x *
        (N.effResistance a z + N.effResistance z x - N.effResistance x a)) / 2 := by
  rw [N.toReal_meanHittingTime_walk_eq_sum hN, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [N.voltage_eq_effResistance, N.effResistance_comm x z, N.effResistance_comm a x]
  ring

/-- **Tetali's formula** (Tetali; Lyons–Peres, Exercise 2.108). On a preconnected network, in
particular on a connected one, the mean time for the walk started at `a` to hit `z` is
`E_a τ_z = (∑ x, c x * (R(a ↔ z) + R(z ↔ x) - R(x ↔ a))) / 2`, where `c x` is the weight of `x`
and `R` the effective resistance. -/
theorem meanHittingTime_walk_eq_sum_effResistance (hN : N.graph.Preconnected) (a z : V) :
    N.walk.meanHittingTime (Measure.dirac a) {z} =
      ENNReal.ofReal ((∑ x, N.weight x *
        (N.effResistance a z + N.effResistance z x - N.effResistance x a)) / 2) := by
  rw [← N.toReal_meanHittingTime_walk_eq_sum_effResistance hN a z,
    ENNReal.ofReal_toReal (N.meanHittingTime_walk_ne_top hN a z)]

end TauCeti.ElectricalNetwork
