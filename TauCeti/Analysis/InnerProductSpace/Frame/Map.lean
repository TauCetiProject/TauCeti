/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Frame.Basic

/-!
# Frame operators on integral submodules

If the vectors of a finite family are integral, a single multiplier clearing the denominators of
their pairings with integral vectors makes the scaled frame operator preserve the integral
submodule. Transporting a tight frame along a bounded map `G`
(`ContinuousLinearMap.frameOperator_comp`) then proves integrality of a multiple of `G G†`
without requiring `G†` itself to preserve integral vectors.

## Provenance

* The integrality argument of `New.Data.comparisonOp_mem_integralForms` in
  `grh/src/New/OneLift/LiftVolumeHeight.lean` of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at
  `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #48990](https://github.com/TauCetiProject/TauCeti/pull/48990).
-/

public section

open scoped InnerProductSpace

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace Submodule

open TauCeti

/-- A scaled frame operator preserves a submodule over a subring of the scalar field if the
frame vectors belong to the submodule and the scaled pairings belong to the subring. The scale
itself need not belong to the subring. -/
theorem mapsTo_smul_frameOperator {R : Subring 𝕜} (M : Submodule R F) {a : 𝕜} {v : ι → F}
    (hv : ∀ i, v i ∈ M) (hpair : ∀ i x, x ∈ M → a * ⟪v i, x⟫_𝕜 ∈ R) :
    Set.MapsTo (a • frameOperator 𝕜 v) M M := by
  intro x hx
  rw [LinearMap.smul_apply, frameOperator_apply, Finset.smul_sum]
  simpa only [SetLike.mem_coe, Subring.smul_def, smul_smul] using M.sum_smul_mem (t := Finset.univ)
    (fun i ↦ (⟨a * ⟪v i, x⟫_𝕜, hpair i x hx⟩ : R)) (fun i _ ↦ hv i)

/-- If a family resolves `b` times the identity, the scaled operator `(a * b) • G G†` of a
bounded map `G` preserves the integral submodule whenever the images of the frame vectors are
integral and `a` clears the denominators in their pairings with integral vectors. No inverse of
`b` is needed. -/
theorem mapsTo_smul_self_comp_adjoint_of_frameOperator_eq_smul_id [CompleteSpace E]
    [CompleteSpace F] {R : Subring 𝕜} (M : Submodule R F) (G : E →L[𝕜] F) {a b : 𝕜} {v : ι → E}
    (hframe : frameOperator 𝕜 v = b • LinearMap.id)
    (hv : ∀ i, G (v i) ∈ M) (hpair : ∀ i x, x ∈ M → a * ⟪G (v i), x⟫_𝕜 ∈ R) :
    Set.MapsTo ((a * b) • (G.toLinearMap ∘ₗ (ContinuousLinearMap.adjoint G).toLinearMap)) M M := by
  have hmap : frameOperator 𝕜 (G ∘ v) =
      b • (G.toLinearMap ∘ₗ (ContinuousLinearMap.adjoint G).toLinearMap) := by
    rw [G.frameOperator_comp, hframe, LinearMap.smul_comp, LinearMap.id_comp,
      LinearMap.comp_smul]
  rw [← smul_smul, ← hmap]
  exact M.mapsTo_smul_frameOperator hv hpair

/-- The finite-dimensional form of
`Submodule.mapsTo_smul_self_comp_adjoint_of_frameOperator_eq_smul_id`, for a linear map `G`. -/
theorem mapsTo_smul_self_comp_adjoint_of_frameOperator_eq_smul_id_of_finiteDimensional
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] {R : Subring 𝕜} (M : Submodule R F)
    (G : E →ₗ[𝕜] F) {a b : 𝕜} {v : ι → E} (hframe : frameOperator 𝕜 v = b • LinearMap.id)
    (hv : ∀ i, G (v i) ∈ M) (hpair : ∀ i x, x ∈ M → a * ⟪G (v i), x⟫_𝕜 ∈ R) :
    Set.MapsTo ((a * b) • (G ∘ₗ G.adjoint)) M M := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 F
  rw [LinearMap.adjoint_eq_toCLM_adjoint]
  simpa using M.mapsTo_smul_self_comp_adjoint_of_frameOperator_eq_smul_id G.toContinuousLinearMap
    hframe (by simpa using hv) (by simpa using hpair)

end Submodule
