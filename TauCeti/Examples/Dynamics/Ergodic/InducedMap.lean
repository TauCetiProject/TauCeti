/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InducedMap
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Checks for induced maps: the rotation by `1/3`

Let `T` be the rotation `x ↦ 1/3 + x` of `UnitAddCircle` and `A` the image of `[0, 1/3)`.

* Every point of `A` returns to `A` at time `3`, and the induced map `TauCeti.inducedMap T A` is
  the identity on `A`.
* `T^[3]` is the identity, so `T` is periodic and the aperiodicity hypothesis of the Rokhlin
  lemma fails: for a tower of height `4` with base `B`, the levels `B` and `T^[3] '' B = B` must
  be disjoint, which forces `B = ∅`.

For the identity map, the induced map is `TauCeti.inducedMap_id` and the return time is
`TauCeti.Examples.ReturnTime.positiveReturnTime_id`.
-/

public section

open Set

namespace TauCeti.Examples.InducedMap

/-- The rotation by `1/3` of the unit circle. -/
noncomputable def rotThird (x : UnitAddCircle) : UnitAddCircle :=
  ((1 / 3 : ℝ) : UnitAddCircle) + x

/-- The arc `[0, 1/3)` of the unit circle. -/
noncomputable def arcThird : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Ico 0 (1 / 3)

theorem rotThird_def (x : UnitAddCircle) : rotThird x = ((1 / 3 : ℝ) : UnitAddCircle) + x :=
  (rfl)

theorem arcThird_def : arcThird = ((↑) : ℝ → UnitAddCircle) '' Ico 0 (1 / 3) :=
  (rfl)

/-- Iterates of the rotation on a lift: `rotThird^[n] t = t + n / 3`. -/
theorem iterate_rotThird_coe (n : ℕ) (t : ℝ) :
    rotThird^[n] (t : UnitAddCircle) = ((t + n / 3 : ℝ) : UnitAddCircle) := by
  rw [show rotThird = (((1 / 3 : ℝ) : UnitAddCircle) + ·) from rfl, add_left_iterate_apply,
    ← AddCircle.coe_nsmul, ← AddCircle.coe_add, nsmul_eq_mul, add_comm]
  congr 2
  ring

/-- **Check.** The third iterate of the rotation by `1/3` is the identity. -/
theorem iterate_three_rotThird : rotThird^[3] = id := by
  have h := AddCircle.addOrderOf_period_div (p := (1 : ℝ)) (n := 3) three_pos
  rw [Nat.cast_ofNat] at h
  rw [show rotThird = (((1 / 3 : ℝ) : UnitAddCircle) + ·) from rfl, add_left_iterate, ← h,
    addOrderOf_nsmul_eq_zero]
  funext x
  exact zero_add x

/-- For `t ∈ [0, 1/3)`, the points `t + 1/3` and `t + 2/3` are not in the arc. -/
theorem coe_add_notMem_arcThird {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 3)) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ 2) : ((t + i / 3 : ℝ) : UnitAddCircle) ∉ arcThird := by
  rintro ⟨s, hs, hst⟩
  have hi : (1 : ℝ) ≤ i ∧ (i : ℝ) ≤ 2 := ⟨by exact_mod_cast hi1, by exact_mod_cast hi2⟩
  have hmem (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) : u ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hu
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (hmem s ⟨hs.1, by linarith [hs.2]⟩)
    (hmem (t + i / 3) ⟨by linarith [ht.1, hi.1], by linarith [ht.2, hi.2]⟩)).1 hst
  linarith [hs.2, ht.1, hi.1]

/-- **Check.** Every point of the arc `[0, 1/3)` returns to it at time `3`. -/
theorem positiveReturnTime_rotThird {x : UnitAddCircle} (hx : x ∈ arcThird) :
    positiveReturnTime rotThird arcThird x = 3 := by
  obtain ⟨t, ht, rfl⟩ := hx
  rw [← Nat.cast_ofNat, positiveReturnTime_eq_coe_iff three_pos]
  refine ⟨by rw [iterate_three_rotThird]; exact ⟨t, ht, rfl⟩, fun i hi hi3 ↦ ?_⟩
  rw [iterate_rotThird_coe]
  exact coe_add_notMem_arcThird ht hi (by omega)

/-- **Check.** The induced map of the rotation by `1/3` on the arc `[0, 1/3)` is the identity on
the arc. -/
theorem inducedMap_rotThird {x : UnitAddCircle} (hx : x ∈ arcThird) :
    inducedMap rotThird arcThird x = x := by
  rw [inducedMap_eq_iterate_of_positiveReturnTime_eq
    (by exact_mod_cast positiveReturnTime_rotThird hx), iterate_three_rotThird, id]

/-- **Check.** The rotation by `1/3` admits no nonempty Rokhlin tower of height `4`: if the levels
`B` and `rotThird^[3] '' B` are disjoint, then `B` is empty. -/
theorem eq_empty_of_disjoint_image_iterate_three {B : Set UnitAddCircle}
    (hB : Disjoint B (rotThird^[3] '' B)) : B = ∅ := by
  rw [iterate_three_rotThird, image_id] at hB
  exact disjoint_self.1 hB

end TauCeti.Examples.InducedMap
