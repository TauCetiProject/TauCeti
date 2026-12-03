/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.ToralEndomorphism
public import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Check: the coordinate swap of the torus is not ergodic

The toral endomorphism of `!![0, 1; 1, 0]` swaps the two coordinates of `UnitAddTorus (Fin 2)`
(`TauCeti.toralEndomorphism_swap_apply`). Its eigenvalues are `±1`, roots of unity, and it is
not ergodic for Haar measure (`TauCeti.not_ergodic_toralEndomorphism_swap`): the square
`B × B` of the closed ball `B` of radius `1/4` around `0` in `UnitAddCircle` is invariant under the
swap and has measure `1/4`, neither `0` nor `1`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The toral endomorphism of `!![0, 1; 1, 0]` swaps the coordinates. -/
theorem toralEndomorphism_swap_apply (x : UnitAddTorus (Fin 2)) :
    toralEndomorphism !![(0 : ℤ), 1; 1, 0] x = ![x 1, x 0] := by
  ext k
  fin_cases k <;> simp [Fin.sum_univ_two]

/-- **The swap of coordinates is not ergodic.** The toral endomorphism of `!![0, 1; 1, 0]`, whose
eigenvalues `±1` are roots of unity, is not ergodic for Haar measure on `UnitAddTorus (Fin 2)`. -/
theorem not_ergodic_toralEndomorphism_swap :
    ¬ Ergodic (toralEndomorphism !![(0 : ℤ), 1; 1, 0]) volume := by
  intro h
  set B : Set UnitAddCircle := Metric.closedBall 0 (1 / 4)
  set S : Set (UnitAddTorus (Fin 2)) := univ.pi fun _ ↦ B
  have hS : MeasurableSet S :=
    MeasurableSet.univ_pi fun _ ↦ Metric.isClosed_closedBall.measurableSet
  have hinv : toralEndomorphism !![(0 : ℤ), 1; 1, 0] ⁻¹' S = S := by
    ext x
    simp only [S, mem_preimage, mem_univ_pi, toralEndomorphism_swap_apply, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact and_comm
  have hB : volume B = ENNReal.ofReal (1 / 2) := by
    rw [AddCircle.volume_closedBall]
    norm_num
  have hSvol : volume S = ENNReal.ofReal (1 / 4) := by
    rw [show (volume : Measure (UnitAddTorus (Fin 2))) = Measure.pi fun _ ↦ volume from rfl,
      Measure.pi_pi, Fin.prod_univ_two, hB, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rcases h.toPreErgodic.measure_self_or_compl_eq_zero hS.nullMeasurableSet (by rw [hinv])
    with h0 | h1
  · rw [hSvol, ENNReal.ofReal_eq_zero] at h0
    norm_num at h0
  · rw [prob_compl_eq_zero_iff hS, hSvol, ENNReal.ofReal_eq_one] at h1
    norm_num at h1

end TauCeti
