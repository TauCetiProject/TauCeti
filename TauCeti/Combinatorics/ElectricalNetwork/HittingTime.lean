/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.CommuteTime

/-!
# The hitting time identity

For vertices `a` and `z` of a preconnected finite electrical network, the mean time for the random
walk started at `a` to hit `z` is

`E_a τ_z = ∑ x, c x * v x`,

where `c x` is the weight of `x` and `v` is the voltage of the unit current from `a` to `z`,
grounded at `z`. This is Tetali's hitting time identity, in the form of Lyons and Peres for a
single target vertex. For `a = z` both sides are `0`.

The proof is a symmetry argument for the Laplacian `L` of the network. By first-step analysis, the
mean hitting times `h x = E_x τ_z` satisfy `L h = c - c_G δ_z`
(`TauCeti.ElectricalNetwork.laplacian_mulVec_toReal_meanHittingTime`), while the voltage satisfies
`L v = δ_a - δ_z` (`TauCeti.ElectricalNetwork.laplacian_mulVec_voltage`). Since `L` is symmetric and
`v z = h z = 0`,

`∑ x, c x * v x = ⟪L h + c_G δ_z, v⟫ = ⟪h, L v⟫ = h a - h z = h a`.

Preconnectedness cannot be dropped: on two vertices with no edge the walk never leaves `a`, so
`E_a τ_z = ⊤`, while every voltage is the junk value `0`.

## Main results

* `TauCeti.ElectricalNetwork.toReal_meanHittingTime_walk_eq_sum`: the identity in `ℝ`.
* `TauCeti.ElectricalNetwork.meanHittingTime_walk_eq_sum`: the identity in `ℝ≥0∞`.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Proposition 2.20.
* P. Tetali, Random walks and the effective resistance of networks, *Journal of Theoretical
  Probability* 4 (1991), 101–109.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V]
  (N : ElectricalNetwork V)

/-- **The hitting time identity, in `ℝ`.** On a preconnected network, the mean time for the walk
started at `a` to hit `z`, read in `ℝ`, is `∑ x, c x * v x`, where `v` is the voltage of the unit
current from `a` to `z`. -/
theorem toReal_meanHittingTime_walk_eq_sum (hN : N.graph.Preconnected) (a z : V) :
    (N.walk.meanHittingTime (Measure.dirac a) {z}).toReal =
      ∑ x, N.weight x * N.voltage a z x := by
  set h : V → ℝ := fun x => (N.walk.meanHittingTime (Measure.dirac x) {z}).toReal
  have hz : h z = 0 := by
    simp [h, Kernel.meanHittingTime_dirac_of_mem (measurableSet_singleton z) rfl]
  -- `c = L h + c_G δ_z`, and `L` is symmetric with `L v = δ_a - δ_z`.
  have hc : N.weight = N.laplacian *ᵥ h + N.totalWeight • Pi.single z 1 := by
    rw [N.laplacian_mulVec_toReal_meanHittingTime hN z, sub_add_cancel]
  calc (N.walk.meanHittingTime (Measure.dirac a) {z}).toReal = h a - h z := by rw [hz, sub_zero]
    _ = h ⬝ᵥ (N.laplacian *ᵥ N.voltage a z) := by
        rw [N.laplacian_mulVec_voltage hN, dotProduct_sub, dotProduct_single, dotProduct_single,
          mul_one, mul_one]
    _ = (N.laplacian *ᵥ h) ⬝ᵥ N.voltage a z := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, N.isSymm_laplacian.eq]
    _ = N.weight ⬝ᵥ N.voltage a z := by
        rw [hc, add_dotProduct, smul_dotProduct, single_dotProduct, voltage_apply_right, mul_zero,
          smul_zero, add_zero]

/-- **The hitting time identity** (Tetali; Lyons–Peres, Proposition 2.20). On a preconnected
network, in particular on a connected one, the mean time for the walk started at `a` to hit `z` is
`E_a τ_z = ∑ x, c x * v x`, where `c x` is the weight of `x` and `v` is the voltage of the unit
current from `a` to `z`, grounded at `z`. For `a = z` both sides are `0`. -/
theorem meanHittingTime_walk_eq_sum (hN : N.graph.Preconnected) (a z : V) :
    N.walk.meanHittingTime (Measure.dirac a) {z} =
      ENNReal.ofReal (∑ x, N.weight x * N.voltage a z x) := by
  rw [← N.toReal_meanHittingTime_walk_eq_sum hN a z,
    ENNReal.ofReal_toReal (N.meanHittingTime_walk_ne_top hN a z)]

end TauCeti.ElectricalNetwork
