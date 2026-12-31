/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.Shift
public import TauCeti.Dynamics.TopologicalMixing
import TauCeti.Dynamics.SymbolicDynamics.TwoSidedShift

/-!
# The two-sided full shift is topologically mixing

The shift on the space `ℤ → A` of two-sided sequences over a topological space `A`, with the product
topology, is topologically mixing
(`SymbolicDynamics.FullShift.isTopologicallyMixing_shiftHomeomorph`).
-/

public section

open Set TauCeti

namespace SymbolicDynamics.FullShift

/-- The two-sided full shift is topologically mixing: a sequence can follow one sequence near `0`
and another one near a large time. -/
theorem isTopologicallyMixing_shiftHomeomorph {A : Type*} [TopologicalSpace A] :
    IsTopologicallyMixing (shiftHomeomorph (A := A) (1 : ℤ)) := by
  refine isTopologicallyMixing_iff.2 fun U V hU ⟨x, hx⟩ hV ⟨y, hy⟩ ↦ ?_
  obtain ⟨m, hm⟩ := exists_forall_natAbs_le_mem_of_isOpen hU hx
  obtain ⟨k, hk⟩ := exists_forall_natAbs_le_mem_of_isOpen hV hy
  filter_upwards [Filter.eventually_gt_atTop (m + k)] with n hn
  refine ⟨_, mem_image_of_mem _ (hm (fun i ↦ if i ≤ m then x i else y (i - n)) fun i hi ↦
    ite_eq_left (by omega)), hk _ fun i hi ↦ ?_⟩
  rw [coe_shiftHomeomorph, shift_iterate, shift_apply, nsmul_eq_mul, mul_one,
    ite_eq_right (by omega), add_sub_cancel_left]

end SymbolicDynamics.FullShift
