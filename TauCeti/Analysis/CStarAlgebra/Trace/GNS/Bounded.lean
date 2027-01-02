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

Let `ω` be a positive tracial functional on a C⋆-algebra `B`, and let `τ` be a trace on `B` which
agrees with `ω` on `B₊`, for instance `TauCeti.PositiveTracialFunctional.toTrace`. There are two GNS
spaces: Mathlib's `PositiveLinearMap.GNS` of the functional `ω`, and `TauCeti.IsTrace.GNS` of the
trace `τ`. They agree: sending the class of `b` to the class of `b` extends to a unitary
(`TauCeti.PositiveTracialFunctional.gnsTraceEquiv`), which intertwines the left representations, the
right representations and the conjugations. It is the only unitary with these values on classes.

## Main results

* `TauCeti.PositiveTracialFunctional.gnsTraceEquiv`: the unitary between the two GNS spaces, unique
  by `TauCeti.PositiveTracialFunctional.gnsTraceEquiv_unique`.
* `TauCeti.PositiveTracialFunctional.gnsTraceEquiv_gnsNonUnitalStarAlgHom`,
  `TauCeti.PositiveTracialFunctional.gnsTraceEquiv_gnsRightNonUnitalStarAlgHom`: it intertwines
  the left and the right representations.
* `TauCeti.PositiveTracialFunctional.gnsTraceEquiv_gnsConj`: it intertwines the conjugations.
* `TauCeti.PositiveTracialFunctional.gnsTraceEquiv_symm_toGNS` and the three lemmas
  `TauCeti.PositiveTracialFunctional.gnsTraceEquiv_symm_gnsNonUnitalStarAlgHom`,
  `TauCeti.PositiveTracialFunctional.gnsTraceEquiv_symm_gnsRightNonUnitalStarAlgHom`,
  `TauCeti.PositiveTracialFunctional.gnsTraceEquiv_symm_gnsConj`: the same for its inverse.
-/

public section

open scoped CStarAlgebra ENNReal

namespace TauCeti.PositiveTracialFunctional

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (ω : PositiveTracialFunctional B) {τ : B → ℝ≥0∞} (hτ : IsTrace τ)
  (hω : ∀ x : B, 0 ≤ x → ω.toTrace x = τ x)

/-- The class map of the trace `τ`, on all of `B`. -/
private noncomputable def toTraceGNS : B →ₗ[ℂ] hτ.GNS :=
  hτ.toGNS ∘ₗ LinearMap.id.codRestrict _ (ω.mem_sqIntegrableSubmodule_of_toTrace_eq hτ hω)

private theorem toTraceGNS_apply (b : B) :
    ω.toTraceGNS hτ hω b = hτ.toGNS ⟨b, ω.mem_sqIntegrableSubmodule_of_toTrace_eq hτ hω b⟩ :=
  rfl

private theorem denseRange_toTraceGNS : DenseRange (ω.toTraceGNS hτ hω) :=
  hτ.denseRange_toGNS.mono <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, ω.toTraceGNS_apply hτ hω x⟩

private theorem norm_toTraceGNS (b : B) :
    ‖ω.toTraceGNS hτ hω b‖ = ‖ω.toPositiveLinearMap.toGNS b‖ := by
  have hb := star_mul_self_nonneg b
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), toTraceGNS_apply, IsTrace.norm_toGNS_sq,
    ← hω _ hb, ← Complex.ofReal_inj, ← ω.apply_eq_toReal_toTrace hb, Complex.ofReal_pow,
    PositiveLinearMap.norm_toGNS_sq, toPositiveLinearMap_apply]

/-- **The two GNS spaces of a positive tracial functional agree**: for a trace `τ` which agrees with
`ω` on `B₊`, the unitary from the GNS space of the functional `ω` to the GNS space of `τ` that sends
the class of `b` to the class of `b`. For the trace `ω.toTrace` of `ω` it is
`ω.gnsTraceEquiv ω.isTrace_toTrace fun _ _ ↦ rfl`. -/
noncomputable def gnsTraceEquiv : ω.toPositiveLinearMap.GNS ≃ₗᵢ[ℂ] hτ.GNS :=
  (LinearEquiv.refl ℂ B).extendOfIsometry ω.toPositiveLinearMap.toGNS.toLinearMap
    (ω.toTraceGNS hτ hω) ω.toPositiveLinearMap.denseRange_toGNS (ω.denseRange_toTraceGNS hτ hω)
    fun b ↦ by simp only [LinearEquiv.refl_apply, norm_toTraceGNS, ContinuousLinearMap.coe_coe]

/-- `ω.gnsTraceEquiv hτ hω` sends the class of `b` to the class of `b`. -/
theorem gnsTraceEquiv_toGNS (b : B) :
    ω.gnsTraceEquiv hτ hω (ω.toPositiveLinearMap.toGNS b) =
      hτ.toGNS ⟨b, ω.mem_sqIntegrableSubmodule_of_toTrace_eq hτ hω b⟩ :=
  -- The class map of the trace is by definition that of `toTraceGNS`.
  LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ B)
    (e₁ := ω.toPositiveLinearMap.toGNS.toLinearMap) (e₂ := ω.toTraceGNS hτ hω) _ _ _ b

/-- `ω.gnsTraceEquiv hτ hω` sends the class of `b` to the class of `b`, with the class in the GNS
space of `ω` written as the image of an element of the pre-Hilbert space. -/
@[simp]
theorem gnsTraceEquiv_coe_toPreGNS (b : B) :
    ω.gnsTraceEquiv hτ hω (ω.toPositiveLinearMap.toPreGNS b : ω.toPositiveLinearMap.GNS) =
      hτ.toGNS ⟨b, ω.mem_sqIntegrableSubmodule_of_toTrace_eq hτ hω b⟩ := by
  rw [← PositiveLinearMap.toGNS_apply, gnsTraceEquiv_toGNS]

/-- The inverse of `ω.gnsTraceEquiv hτ hω` sends the class of `x` to the class of `x`. -/
@[simp]
theorem gnsTraceEquiv_symm_toGNS (x : hτ.sqIntegrableSubmodule) :
    (ω.gnsTraceEquiv hτ hω).symm (hτ.toGNS x) =
      (ω.toPositiveLinearMap.toPreGNS (x : B) : ω.toPositiveLinearMap.GNS) :=
  (LinearIsometryEquiv.symm_apply_eq _).2 (ω.gnsTraceEquiv_coe_toPreGNS hτ hω x).symm

/-- `ω.gnsTraceEquiv hτ hω` is the only unitary that sends the class of `b` to the class of `b`. -/
theorem gnsTraceEquiv_unique {U : ω.toPositiveLinearMap.GNS ≃ₗᵢ[ℂ] hτ.GNS}
    (hU : ∀ b, U (ω.toPositiveLinearMap.toGNS b) =
      hτ.toGNS ⟨b, ω.mem_sqIntegrableSubmodule_of_toTrace_eq hτ hω b⟩) :
    U = ω.gnsTraceEquiv hτ hω :=
  DFunLike.coe_injective <| ω.toPositiveLinearMap.denseRange_toGNS.equalizer U.continuous
    (ω.gnsTraceEquiv hτ hω).continuous <| funext fun b ↦
      (hU b).trans (ω.gnsTraceEquiv_toGNS hτ hω b).symm

/-- `ω.gnsTraceEquiv hτ hω` intertwines the left representations. -/
@[simp]
theorem gnsTraceEquiv_gnsNonUnitalStarAlgHom (a : B) (ξ : ω.toPositiveLinearMap.GNS) :
    ω.gnsTraceEquiv hτ hω (ω.toPositiveLinearMap.gnsNonUnitalStarAlgHom a ξ) =
      hτ.gnsNonUnitalStarAlgHom a (ω.gnsTraceEquiv hτ hω ξ) := by
  induction ξ using ω.toPositiveLinearMap.denseRange_toGNS.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih b =>
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_toGNS, gnsTraceEquiv_toGNS,
      gnsTraceEquiv_toGNS, IsTrace.gnsNonUnitalStarAlgHom_apply_toGNS]

/-- The inverse of `ω.gnsTraceEquiv hτ hω` intertwines the left representations. -/
@[simp]
theorem gnsTraceEquiv_symm_gnsNonUnitalStarAlgHom (a : B) (ξ : hτ.GNS) :
    (ω.gnsTraceEquiv hτ hω).symm (hτ.gnsNonUnitalStarAlgHom a ξ) =
      ω.toPositiveLinearMap.gnsNonUnitalStarAlgHom a ((ω.gnsTraceEquiv hτ hω).symm ξ) := by
  rw [LinearIsometryEquiv.symm_apply_eq, gnsTraceEquiv_gnsNonUnitalStarAlgHom,
    LinearIsometryEquiv.apply_symm_apply]

/-- `ω.gnsTraceEquiv hτ hω` intertwines the right representations. -/
@[simp]
theorem gnsTraceEquiv_gnsRightNonUnitalStarAlgHom (b : Bᵐᵒᵖ) (ξ : ω.toPositiveLinearMap.GNS) :
    ω.gnsTraceEquiv hτ hω
        (ω.toPositiveLinearMap.gnsRightNonUnitalStarAlgHom ω.map_mul_comm' b ξ) =
      hτ.gnsRightNonUnitalStarAlgHom b (ω.gnsTraceEquiv hτ hω ξ) := by
  induction ξ using ω.toPositiveLinearMap.denseRange_toGNS.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih c =>
    rw [← MulOpposite.op_unop b, PositiveLinearMap.gnsRightNonUnitalStarAlgHom_apply_toGNS,
      gnsTraceEquiv_toGNS, gnsTraceEquiv_toGNS, IsTrace.gnsRightNonUnitalStarAlgHom_apply_toGNS,
      MulOpposite.unop_op]

/-- The inverse of `ω.gnsTraceEquiv hτ hω` intertwines the right representations. -/
@[simp]
theorem gnsTraceEquiv_symm_gnsRightNonUnitalStarAlgHom (b : Bᵐᵒᵖ) (ξ : hτ.GNS) :
    (ω.gnsTraceEquiv hτ hω).symm (hτ.gnsRightNonUnitalStarAlgHom b ξ) =
      ω.toPositiveLinearMap.gnsRightNonUnitalStarAlgHom ω.map_mul_comm' b
        ((ω.gnsTraceEquiv hτ hω).symm ξ) := by
  rw [LinearIsometryEquiv.symm_apply_eq, gnsTraceEquiv_gnsRightNonUnitalStarAlgHom,
    LinearIsometryEquiv.apply_symm_apply]

/-- `ω.gnsTraceEquiv hτ hω` intertwines the conjugations. -/
@[simp]
theorem gnsTraceEquiv_gnsConj (ξ : ω.toPositiveLinearMap.GNS) :
    ω.gnsTraceEquiv hτ hω (ω.toPositiveLinearMap.gnsConj ω.map_mul_comm' ξ) =
      hτ.gnsConj (ω.gnsTraceEquiv hτ hω ξ) := by
  induction ξ using ω.toPositiveLinearMap.denseRange_toGNS.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih b =>
    rw [PositiveLinearMap.gnsConj_apply_toGNS, gnsTraceEquiv_toGNS, gnsTraceEquiv_toGNS,
      IsTrace.gnsConj_apply_toGNS]

/-- The inverse of `ω.gnsTraceEquiv hτ hω` intertwines the conjugations. -/
@[simp]
theorem gnsTraceEquiv_symm_gnsConj (ξ : hτ.GNS) :
    (ω.gnsTraceEquiv hτ hω).symm (hτ.gnsConj ξ) =
      ω.toPositiveLinearMap.gnsConj ω.map_mul_comm' ((ω.gnsTraceEquiv hτ hω).symm ξ) := by
  rw [LinearIsometryEquiv.symm_apply_eq, gnsTraceEquiv_gnsConj,
    LinearIsometryEquiv.apply_symm_apply]

end TauCeti.PositiveTracialFunctional
