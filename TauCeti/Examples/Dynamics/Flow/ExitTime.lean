/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ExitTime.Level

/-!
# Checks: the flow of `-∂ₜ` stopped at its exit from `[0, 1]`

On `ℝ`, the flow `ϕ t x = x - t` of the field `-∂ₜ` lowers `f(t) = t` at unit speed. The band
`f⁻¹[0, 1] = [0, 1]` is the interval cobordism `X = [0, 1]` from `X₀ = {0}` to `X₁ = {1}`, which
the flow enters through `1` and leaves through `0`.

* A point `x ∈ [0, 1]` leaves `[0, 1]` at time `x`, on reaching `0`: every orbit exits, since
  `f` has no critical point.
* The point `1/2` exits at time `1/2`, so its trajectory stopped at the exit is at `0` at time `1`,
  whereas its unstopped trajectory is at `-1/2`, outside `[0, 1]`.
-/

public section

open Set
open scoped ENNReal NNReal

namespace TauCeti.Examples.FlowExitTime

/-- The flow `ϕ t x = x - t` of the field `-∂ₜ` on `ℝ`. -/
def descentFlow : Flow ℝ ℝ where
  toFun t x := x - t
  cont' := continuous_snd.sub continuous_fst
  map_add' _ _ _ := by ring
  map_zero' := sub_zero

@[simp]
theorem descentFlow_apply (t x : ℝ) : descentFlow t x = x - t :=
  (rfl)

private theorem antitone_descentFlow (y : ℝ) : Antitone fun t ↦ descentFlow t y :=
  fun _ _ h ↦ by simp only [descentFlow_apply]; linarith

private theorem descentFlow_lt {c y : ℝ} (hy : y = c) (t : ℝ) (ht : 0 < t) :
    descentFlow t y < c := by
  simp only [descentFlow_apply]
  linarith

/-- **Check.** A point `x ∈ [0, 1]` leaves `[0, 1]` under the flow of `-∂ₜ` at time `x`. -/
theorem exitTime_descentFlow {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    descentFlow.exitTime (Icc 0 1) x = ENNReal.ofReal x := by
  -- The generic lemma is stated for the band `id ⁻¹' [0, 1]` of `f = id`; rewrite it to `[0, 1]`.
  have h := Flow.exitTime_preimage_Icc_eq_ofReal_iff (g := id) (a := 0) (b := 1) continuous_id
    (by simpa only [id_eq] using antitone_descentFlow)
    (by simpa only [id_eq] using fun _ ↦ descentFlow_lt) (by rwa [preimage_id]) hx.1
  rw [preimage_id, id_eq] at h
  exact h.2 (by simp)

/-- **Check.** The exit time from `[0, 1]` under the flow of `-∂ₜ` is continuous on `[0, 1]`. -/
theorem continuousOn_exitTime_descentFlow :
    ContinuousOn (descentFlow.exitTime (Icc 0 1)) (Icc (0 : ℝ) 1) := by
  -- The generic lemma is stated for the band `id ⁻¹' [0, 1]` of `f = id`; rewrite it to `[0, 1]`.
  have h := Flow.continuousOn_exitTime_preimage_Icc (g := id) (a := 0) (b := 1) continuous_id
    (by simpa only [id_eq] using antitone_descentFlow)
    (by simpa only [id_eq] using fun _ ↦ descentFlow_lt)
    (by simpa only [id_eq] using fun _ ↦ descentFlow_lt)
  rwa [preimage_id] at h

/-- **Check.** The point `1/2` leaves `[0, 1]` at time `1/2`. -/
theorem exitTime_descentFlow_half :
    descentFlow.exitTime (Icc 0 1) (1 / 2) = ENNReal.ofReal (1 / 2) :=
  exitTime_descentFlow ⟨by norm_num, by norm_num⟩

/-- **Check.** The trajectory of `1/2` stopped at its exit from `[0, 1]` is at `0` at time `1`. -/
theorem stopAtExit_descentFlow_half : descentFlow.stopAtExit (Icc 0 1) 1 (1 / 2) = 0 := by
  rw [Flow.stopAtExit_of_exitTime_le, exitTime_descentFlow_half,
    ENNReal.toReal_ofReal (by norm_num), descentFlow_apply, sub_self]
  rw [exitTime_descentFlow_half, ENNReal.coe_one]
  exact ENNReal.ofReal_le_one.2 (by norm_num)

/-- **Check.** The unstopped trajectory of `1/2` is at `-1/2` at time `1`. -/
theorem descentFlow_one_half : descentFlow 1 (1 / 2) = -1 / 2 := by
  norm_num

/-- **Check.** The unstopped trajectory of `1/2` is outside `[0, 1]` at time `1`. -/
theorem descentFlow_one_half_notMem : descentFlow 1 (1 / 2) ∉ Icc (0 : ℝ) 1 := by
  norm_num

end TauCeti.Examples.FlowExitTime
