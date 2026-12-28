/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Unitary operators on a Hilbert space

## Main results

* `ContinuousLinearMap.mem_unitarySubgroup_iff_forall_norm_apply_eq`: an invertible operator is
  unitary exactly when it preserves the norm.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- An invertible operator on a Hilbert space is unitary exactly when it preserves the norm. -/
theorem mem_unitarySubgroup_iff_forall_norm_apply_eq [CompleteSpace E] {u : (E →L[𝕜] E)ˣ} :
    u ∈ unitarySubgroup (E →L[𝕜] E)ˣ ↔ ∀ v, ‖(u : E →L[𝕜] E) v‖ = ‖v‖ := by
  rw [mem_unitarySubgroup_iff, TauCeti.mem_unitary_units_iff]
  refine ⟨norm_map_of_mem_unitary, fun h ↦ ?_⟩
  have h1 : star (u : E →L[𝕜] E) * u = 1 := (norm_map_iff_adjoint_comp_self _).1 h
  have h2 : star (u : E →L[𝕜] E) = ↑u⁻¹ := Units.eq_inv_of_mul_eq_one_right h1
  exact Unitary.mem_iff.2 ⟨h1, by rw [h2, Units.mul_inv]⟩

end ContinuousLinearMap
