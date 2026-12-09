/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.MarkovChain.MeanHittingTime.LinearSystem

/-!
# Mean hitting times on electrical networks

Tetali's hitting-time identity expresses the mean time for the walk started at `a` to visit
`z` as the sum of the vertex weights times the voltage of a unit current from `a` to `z`.
The real first-step equations give the Laplacian of the mean hitting times away from `z`.
Pairing those equations with the grounded voltage and using symmetry of the Laplacian gives
the identity, since the Laplacian of the voltage is the difference of the two point sources.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Proposition 2.20.
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
  (N : ElectricalNetwork V)

/-- On a preconnected electrical network, the mean time to first visit `z` from `a` is the
sum of the vertex weights times the voltage of a unit current from `a` to `z`, grounded at `z`.
The weights include loop conductances, and both sides are zero when `a = z`. -/
theorem meanHittingTime_walk_eq_sum (hN : N.graph.Preconnected) (a z : V) :
    N.walk.meanHittingTime (Measure.dirac a) {z} =
      ENNReal.ofReal (∑ x, N.weight x * N.voltage a z x) := by
  have hfin (x : V) : N.walk.meanHittingTime (Measure.dirac x) {z} ≠ ⊤ :=
    N.walk.meanHittingTime_dirac_ne_top
      (fun y => (Kernel.reaches_def y z).mp (N.reaches_walk_of_reachable (hN y z))) x
  let h : V → ℝ := fun x => (N.walk.meanHittingTime (Measure.dirac x) {z}).toReal
  let v := N.voltage a z
  have hz : h z = 0 := by
    simp [h, N.walk.meanHittingTime_dirac_of_mem (measurableSet_singleton z) (Set.mem_singleton z)]
  -- Multiplying the first-step equation by the vertex weight gives the Laplacian off `z`.
  have hL (x : V) (hx : x ≠ z) : (N.laplacian *ᵥ h) x = N.weight x := by
    have : Nontrivial V := nontrivial_of_ne x z hx
    have hw := N.weight_pos_of_preconnected hN x
    have hstep : h x = 1 + ∑ y, (N.walk x).real {y} * h y :=
      N.walk.toReal_meanHittingTime_dirac_of_notMem (Set.notMem_singleton_iff.mpr hx) (hfin x)
    simp_rw [measureReal_def, N.toReal_walk_apply_singleton hw, div_mul_eq_mul_div, ← sum_div]
      at hstep
    have hweighted : (h x - 1) * N.weight x = ∑ y, N.cond x y * h y :=
      (eq_div_iff hw.ne').mp (by linarith only [hstep])
    rw [N.laplacian_mulVec_apply, sum_congr rfl (fun y _ => mul_sub _ _ _),
      sum_sub_distrib, ← sum_mul, ← N.weight_def, ← hweighted]
    ring
  have hsymm : h ⬝ᵥ N.laplacian *ᵥ v = v ⬝ᵥ N.laplacian *ᵥ h := by
    simpa only [N.isSymm_laplacian.eq] using dotProduct_transpose_mulVec N.laplacian h v
  have hleft : h ⬝ᵥ N.laplacian *ᵥ v = h a := by
    simp [v, N.laplacian_mulVec_voltage hN, dotProduct_sub, hz]
  have hright : v ⬝ᵥ N.laplacian *ᵥ h = ∑ x, N.weight x * v x := by
    apply sum_congr rfl
    intro x _
    rcases eq_or_ne x z with rfl | hx
    · simp [v]
    · rw [hL x hx, mul_comm]
  rw [← ENNReal.ofReal_toReal (hfin a)]
  exact congrArg ENNReal.ofReal (hleft.symm.trans (hsymm.trans hright))

end TauCeti.ElectricalNetwork
