/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Frame.Basic

/-!
# Frame operators on integral submodules

The frame operator of the images of a finite family under `G` is `G S G†`, where `S` is
its original frame operator. If the image vectors are integral, a single multiplier
clearing the denominators of their pairings with integral vectors suffices to make the
scaled frame operator preserve the integral submodule. In particular, a tight frame
lets one prove integrality of a multiple of `G G†` without requiring `G†` itself to
preserve integral vectors.

This is the frame expansion and integrality argument of `New.Data.comparisonOp_eq_sum`
and `New.Data.comparisonOp_mem_integralForms` in `grh/src/New/OneLift/LiftVolumeHeight.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open scoped InnerProductSpace

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace TauCeti

/-- Applying `G` to the vectors of a family transports its frame operator by `G` and its adjoint.
The family need not be tight or span the source. -/
theorem frameOperator_comp [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (G : E →ₗ[𝕜] F) (v : ι → E) :
    frameOperator 𝕜 (G ∘ v) = G ∘ₗ frameOperator 𝕜 v ∘ₗ G.adjoint := by
  ext x
  simp [frameOperator_apply, LinearMap.adjoint_inner_right]

end TauCeti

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
  refine M.sum_mem fun i _ ↦ ?_
  rw [smul_smul]
  exact M.smul_mem (⟨a * ⟪v i, x⟫_𝕜, hpair i x hx⟩ : R) (hv i)

/-- If a family resolves `b` times the identity, the scaled operator `(a * b) • G G†`
preserves the integral submodule whenever the images of the frame vectors are integral and `a`
clears the denominators in their pairings with integral vectors. No inverse of `b` is needed. -/
theorem mapsTo_smul_comp_adjoint_of_tightFrame [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    {R : Subring 𝕜} (M : Submodule R F) (G : E →ₗ[𝕜] F) {a b : 𝕜} {v : ι → E}
    (hframe : frameOperator 𝕜 v = b • LinearMap.id)
    (hv : ∀ i, G (v i) ∈ M) (hpair : ∀ i x, x ∈ M → a * ⟪G (v i), x⟫_𝕜 ∈ R) :
    Set.MapsTo ((a * b) • (G ∘ₗ G.adjoint)) M M := by
  have hmap : frameOperator 𝕜 (G ∘ v) = b • (G ∘ₗ G.adjoint) := by
    rw [frameOperator_comp, hframe, LinearMap.smul_comp, LinearMap.id_comp,
      LinearMap.comp_smul]
  rw [← smul_smul, ← hmap]
  exact M.mapsTo_smul_frameOperator hv hpair

end Submodule
