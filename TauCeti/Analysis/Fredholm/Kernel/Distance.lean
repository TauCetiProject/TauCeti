/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.Maps.Strict.Module
import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Topology.Maps.Strict.Module

/-!
# The distance to the kernel of a strict operator

A continuous linear map `T` between normed spaces that is strict (`Topology.IsStrictMap`), for
instance a Fredholm operator, controls the distance to its kernel: every `x` lies within `K * ‖T x‖`
of `ker T`, for a constant `K` independent of `x`
(`ContinuousLinearMap.exists_mem_ker_norm_sub_le_of_isStrictMap`).

Strictness says that `E ⧸ ker T → range T` is an isomorphism of topological vector spaces
(`ContinuousLinearEquiv.quotKerEquivRange`), and `K` comes from the norm of its inverse. For a
closed-range operator between Banach spaces with complemented kernel this is
`ContinuousLinearMap.exists_projection_norm_le`, a consequence of the open mapping theorem; the
estimate here needs no completeness of `E`, `F` or the scalar field. A converse for operators on a
Hilbert space is `ContinuousLinearMap.isClosed_range_of_forall_exists_mem_ker_norm_sub_le`.
-/

public section

open Topology

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Every vector `x` lies within a constant times `‖T x‖` of the kernel of a strict continuous
linear map `T`. Unlike `ContinuousLinearMap.exists_projection_norm_le`, this does not need `E` or
`F` to be complete. -/
theorem exists_mem_ker_norm_sub_le_of_isStrictMap {T : E →L[𝕜] F} (hT : IsStrictMap T) :
    ∃ K ≥ 0, ∀ x, ∃ k ∈ T.ker, ‖x - k‖ ≤ K * ‖T x‖ := by
  set e := ContinuousLinearEquiv.quotKerEquivRange (fₗ := (T : E →ₗ[𝕜] F)) hT
  set L : (T : E →ₗ[𝕜] F).range →L[𝕜] E ⧸ (T : E →ₗ[𝕜] F).ker := e.symm.toContinuousLinearMap
  refine ⟨‖L‖ + 1, by positivity, fun x ↦ ?_⟩
  by_cases hx : T x = 0
  · exact ⟨x, hx, by simp [hx]⟩
  -- The class of `x` in `E ⧸ ker T` is `L (T x)`, and has a representative of norm close to it.
  obtain ⟨m, hm, hlt⟩ := Submodule.Quotient.norm_mk_lt
    (Submodule.Quotient.mk x : E ⧸ (T : E →ₗ[𝕜] F).ker) (norm_pos_iff.2 hx)
  have hL : ‖(Submodule.Quotient.mk x : E ⧸ (T : E →ₗ[𝕜] F).ker)‖ ≤ ‖L‖ * ‖T x‖ := by
    have hmk : Submodule.Quotient.mk x = L ⟨T x, x, rfl⟩ :=
      (ContinuousLinearEquiv.quotKerEquivRange_symm_apply_image hT x ⟨x, rfl⟩).symm
    exact hmk ▸ L.le_opNorm ⟨T x, x, rfl⟩
  refine ⟨x - m, (Submodule.Quotient.eq _).1 hm.symm, ?_⟩
  rw [sub_sub_cancel]
  nlinarith [norm_nonneg (T x)]

end ContinuousLinearMap
