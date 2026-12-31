/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.GNS.Conjugation.Basic
public import TauCeti.Analysis.CStarAlgebra.GNS.RightRepresentation
public import TauCeti.Analysis.CStarAlgebra.Trace.GNS.Basic

/-!
# The GNS space of a bounded trace

A positive tracial functional `ω` on a C⋆-algebra `B` has two GNS spaces: Mathlib's
`PositiveLinearMap.GNS` of the functional `ω`, and `TauCeti.IsTrace.GNS` of the trace
`TauCeti.PositiveTracialFunctional.toTrace` on `B₊`. They agree: sending the class of `b` to the
class of `b` extends to a unitary (`TauCeti.PositiveTracialFunctional.gnsTraceEquiv`), which
intertwines the left representations, the right representations and the conjugations.

## Main results

* `TauCeti.PositiveTracialFunctional.gnsTraceEquiv`: the unitary between the two GNS spaces.
* `TauCeti.PositiveTracialFunctional.gnsTraceEquiv_gnsNonUnitalStarAlgHom`,
  `TauCeti.PositiveTracialFunctional.gnsTraceEquiv_gnsRightNonUnitalStarAlgHom`: it intertwines
  the left and the right representations.
* `TauCeti.PositiveTracialFunctional.gnsTraceEquiv_gnsConj`: it intertwines the conjugations.
-/

public section

open scoped CStarAlgebra

namespace TauCeti.PositiveTracialFunctional

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (ω : PositiveTracialFunctional B)

/-- Every element is square-integrable for the trace of a positive tracial functional. -/
theorem mem_sqIntegrableSubmodule_toTrace (b : B) :
    b ∈ ω.isTrace_toTrace.sqIntegrableSubmodule :=
  ω.isTrace_toTrace.mem_sqIntegrableSubmodule.2 (mem_sqIntegrable.2 (ω.toTrace_lt_top _))

/-- The class map of the trace of `ω`, on all of `B`. -/
private noncomputable def toTraceGNS : B →ₗ[ℂ] ω.isTrace_toTrace.GNS :=
  ω.isTrace_toTrace.toGNS ∘ₗ
    LinearMap.id.codRestrict _ ω.mem_sqIntegrableSubmodule_toTrace

private theorem toTraceGNS_apply (b : B) :
    ω.toTraceGNS b =
      ω.isTrace_toTrace.toGNS ⟨b, ω.mem_sqIntegrableSubmodule_toTrace b⟩ :=
  rfl

private theorem denseRange_toTraceGNS : DenseRange ω.toTraceGNS :=
  ω.isTrace_toTrace.denseRange_toGNS.mono <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, ω.toTraceGNS_apply x⟩

private theorem norm_toTraceGNS (b : B) :
    ‖ω.toTraceGNS b‖ = ‖ω.toPositiveLinearMap.toGNS b‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), toTraceGNS_apply, IsTrace.norm_toGNS_sq,
    ← Complex.ofReal_inj, ← ω.apply_eq_toReal_toTrace (star_mul_self_nonneg b), Complex.ofReal_pow,
    PositiveLinearMap.norm_toGNS_sq, toPositiveLinearMap_apply]

/-- **The two GNS spaces of a positive tracial functional agree**: the unitary from the GNS space
of the functional `ω` to the GNS space of its trace that sends the class of `b` to the class of
`b`. -/
noncomputable def gnsTraceEquiv : ω.toPositiveLinearMap.GNS ≃ₗᵢ[ℂ] ω.isTrace_toTrace.GNS :=
  (LinearEquiv.refl ℂ B).extendOfIsometry ω.toPositiveLinearMap.toGNS.toLinearMap ω.toTraceGNS
    ω.toPositiveLinearMap.denseRange_toGNS ω.denseRange_toTraceGNS
    fun b ↦ by simp only [LinearEquiv.refl_apply, norm_toTraceGNS, ContinuousLinearMap.coe_coe]

/-- `gnsTraceEquiv ω` sends the class of `b` to the class of `b`. -/
theorem gnsTraceEquiv_toGNS (b : B) :
    ω.gnsTraceEquiv (ω.toPositiveLinearMap.toGNS b) =
      ω.isTrace_toTrace.toGNS ⟨b, ω.mem_sqIntegrableSubmodule_toTrace b⟩ :=
  -- The class map of the trace is by definition that of `toTraceGNS`.
  LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ B)
    (e₁ := ω.toPositiveLinearMap.toGNS.toLinearMap) (e₂ := ω.toTraceGNS) _ _ _ b

/-- `gnsTraceEquiv ω` intertwines the left representations. -/
theorem gnsTraceEquiv_gnsNonUnitalStarAlgHom (a : B) (ξ : ω.toPositiveLinearMap.GNS) :
    ω.gnsTraceEquiv (ω.toPositiveLinearMap.gnsNonUnitalStarAlgHom a ξ) =
      ω.isTrace_toTrace.gnsNonUnitalStarAlgHom a (ω.gnsTraceEquiv ξ) := by
  induction ξ using ω.toPositiveLinearMap.denseRange_toGNS.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih b =>
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_toGNS, gnsTraceEquiv_toGNS,
      gnsTraceEquiv_toGNS, IsTrace.gnsNonUnitalStarAlgHom_apply_toGNS]

/-- `gnsTraceEquiv ω` intertwines the right representations. -/
theorem gnsTraceEquiv_gnsRightNonUnitalStarAlgHom (b : Bᵐᵒᵖ) (ξ : ω.toPositiveLinearMap.GNS) :
    ω.gnsTraceEquiv
        (ω.toPositiveLinearMap.gnsRightNonUnitalStarAlgHom ω.map_mul_comm' b ξ) =
      ω.isTrace_toTrace.gnsRightNonUnitalStarAlgHom b (ω.gnsTraceEquiv ξ) := by
  induction ξ using ω.toPositiveLinearMap.denseRange_toGNS.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih c =>
    rw [← MulOpposite.op_unop b, PositiveLinearMap.gnsRightNonUnitalStarAlgHom_apply_toGNS,
      gnsTraceEquiv_toGNS, gnsTraceEquiv_toGNS, IsTrace.gnsRightNonUnitalStarAlgHom_apply_toGNS,
      MulOpposite.unop_op]

/-- `gnsTraceEquiv ω` intertwines the conjugations. -/
theorem gnsTraceEquiv_gnsConj (ξ : ω.toPositiveLinearMap.GNS) :
    ω.gnsTraceEquiv (ω.toPositiveLinearMap.gnsConj ω.map_mul_comm' ξ) =
      ω.isTrace_toTrace.gnsConj (ω.gnsTraceEquiv ξ) := by
  induction ξ using ω.toPositiveLinearMap.denseRange_toGNS.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih b =>
    rw [PositiveLinearMap.gnsConj_apply_toGNS, gnsTraceEquiv_toGNS, gnsTraceEquiv_toGNS,
      IsTrace.gnsConj_apply_toGNS]

end TauCeti.PositiveTracialFunctional
