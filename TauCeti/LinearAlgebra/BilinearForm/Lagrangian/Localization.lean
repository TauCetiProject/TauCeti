/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Localization
public import TauCeti.LinearAlgebra.BilinearForm.PruferDomain
import TauCeti.LinearAlgebra.BilinearForm.Isotropic
import TauCeti.Algebra.DirectSum.BaseChange

/-!
# Descent of Lagrangians over Prüfer domains

For a finite module over a Prüfer domain, a Lagrangian over an injective localization
contracts to a Lagrangian, and extending scalars recovers the original submodule.
For the fraction field of a Dedekind domain, this is the descent step in the proof of
symmetric Witt injectivity in Calmès et al.,
*Hermitian K-theory for stable ∞-categories III*, Proposition 2.3.1.

Contraction means preimage along `x ↦ 1 ⊗ₜ x`, so it works even for modules with torsion.
Testing orthogonality on generators avoids any symmetry or perfection assumption.
-/

public section

open TensorProduct

namespace LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {B : LinearMap.BilinForm R M}
variable [IsDomain R] [TauCeti.IsPruferDomain R] [Module.Finite R M]

/-- On finite modules over Prüfer domains the perpendicular equality alone
characterizes Lagrangians. -/
theorem isLagrangian_iff_orthogonal_eq {L : Submodule R M} :
    B.IsLagrangian L ↔ B.orthogonal L = L :=
  ⟨IsLagrangian.orthogonal_eq, fun h ↦ ⟨h ▸ B.isComplemented_orthogonal L, h⟩⟩

/-- Every isotropic submodule for an alternating form on a finite module over
a Prüfer domain lies in a Lagrangian. -/
theorem IsAlt.exists_le_isLagrangian (hB : B.IsAlt) {U : Submodule R M}
    (hU : U ≤ B.orthogonal U) : ∃ L, U ≤ L ∧ B.IsLagrangian L := by
  obtain ⟨L, hUL, hL⟩ := hB.exists_le_eq_orthogonal hU
  exact ⟨L, hUL, isLagrangian_iff_orthogonal_eq.mpr hL.symm⟩

variable {K : Type*} [CommRing K] [Algebra R K] [FaithfulSMul R K]
  (p : Submonoid R) [IsLocalization p K]

include p in
/-- A Lagrangian over an injective localization contracts to
a direct summand equal to its right orthogonal. -/
theorem IsLagrangian.comap_mk {V : Submodule K (K ⊗[R] M)}
    (h : (B.baseChange K).IsLagrangian V) :
    B.IsLagrangian ((V.restrictScalars R).comap (TensorProduct.mk R K M 1)) := by
  apply isLagrangian_iff_orthogonal_eq.mpr
  rw [orthogonal_comap_mk K p, h.orthogonal_eq]

/-- A form on a finite module over a Prüfer domain admits a Lagrangian exactly
when its extension to an injective localization does, including in characteristic two. -/
theorem exists_isLagrangian_baseChange_iff (K : Type*) [CommRing K] [Algebra R K]
    [FaithfulSMul R K] (p : Submonoid R) [IsLocalization p K] (B : LinearMap.BilinForm R M) :
    (∃ V, (B.baseChange K).IsLagrangian V) ↔ ∃ L, B.IsLagrangian L := by
  constructor
  · rintro ⟨V, hV⟩
    exact ⟨_, hV.comap_mk p⟩
  · rintro ⟨L, hL⟩
    obtain ⟨P, hP⟩ := hL.isComplemented
    exact ⟨L.baseChange K, ⟨P.baseChange K, hP.baseChange K⟩, by
      rw [orthogonal_baseChange_of_isLocalization K p, hL.orthogonal_eq]⟩

end LinearMap.BilinForm
