/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basic
public import TauCeti.LinearAlgebra.BilinearForm.PruferDomain
import TauCeti.LinearAlgebra.BilinearForm.Isotropic

/-!
# Bilinear Lagrangians over Prüfer domains

Self-orthogonal submodules with finite quotient split. For alternating forms, every
isotropic submodule with finite quotient extends to a Lagrangian.
-/

public section

namespace LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {B : LinearMap.BilinForm R M}

variable [IsDomain R] [TauCeti.IsPruferDomain R]

/-- With finite quotient over a Prüfer domain, equality with the right perpendicular
characterizes Lagrangians. -/
theorem isLagrangian_iff_orthogonal_eq {L : Submodule R M} [Module.Finite R (M ⧸ L)] :
    B.IsLagrangian L ↔ B.orthogonal L = L := by
  refine ⟨IsLagrangian.orthogonal_eq, fun h ↦ ⟨?_, h⟩⟩
  have : Module.Finite R (M ⧸ B.orthogonal L) := by rw [h]; infer_instance
  exact h ▸ B.isComplemented_orthogonal L

/-- For an alternating form over a Prüfer domain, every isotropic submodule with
finitely generated quotient lies in a Lagrangian. -/
theorem IsAlt.exists_le_isLagrangian (hB : B.IsAlt) {U : Submodule R M}
    [Module.Finite R (M ⧸ U)] (hU : U ≤ B.orthogonal U) : ∃ L, U ≤ L ∧ B.IsLagrangian L := by
  obtain ⟨L, hUL, hL⟩ := hB.exists_le_eq_orthogonal hU
  have : Module.Finite R (M ⧸ L) := Module.Finite.of_surjective _ (Submodule.factor_surjective hUL)
  exact ⟨L, hUL, isLagrangian_iff_orthogonal_eq.mpr hL.symm⟩

end LinearMap.BilinForm
