/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Lagrangian
public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Localization
public import TauCeti.LinearAlgebra.QuadraticForm.MaxIsotropic.Localization
import TauCeti.Algebra.DirectSum.BaseChange
import TauCeti.LinearAlgebra.QuadraticForm.CharTwo

/-!
# Quadratic Lagrangians under localization

A quadratic Lagrangian over an injective localization descends by contraction for finite
modules over Prüfer domains. This uses vanishing of the quadratic form itself:
in characteristic two the full polar always has a Lagrangian, even if the
quadratic form does not.
-/

public section

open TensorProduct

namespace QuadraticMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M} {L : Submodule R M}

variable [IsDomain R] [TauCeti.IsPruferDomain R] [Module.Finite R M]

/-- A maximal isotropic submodule is automatically split over a Prüfer domain
when the ambient module is finite. -/
theorem isLagrangian_iff_isMaxIsotropic : Q.IsLagrangian L ↔ Q.IsMaxIsotropic L := by
  refine ⟨IsLagrangian.isMaxIsotropic, fun h ↦ ⟨?_, h⟩⟩
  rw [← h.orthogonal_polarBilin_eq]
  exact LinearMap.BilinForm.isComplemented_orthogonal _ _

variable {K : Type*} [CommRing K] [Algebra R K] [FaithfulSMul R K]
  (p : Submonoid R) [IsLocalization p K]

include p in
/-- A quadratic Lagrangian over an injective localization descends by contraction. -/
theorem IsLagrangian.comap_mk
    {V : Submodule K (K ⊗[R] M)} (h : (Q.scalarExtension K).IsLagrangian V) :
    Q.IsLagrangian ((V.restrictScalars R).comap (TensorProduct.mk R K M 1)) :=
  isLagrangian_iff_isMaxIsotropic.mpr (h.isMaxIsotropic.comap_mk p)

/-- A quadratic form has a Lagrangian if and only if it has one over an injective localization. -/
theorem exists_isLagrangian_scalarExtension_iff (K : Type*) [CommRing K] [Algebra R K]
    [FaithfulSMul R K] (p : Submonoid R) [IsLocalization p K] (Q : QuadraticForm R M) :
    (∃ V, (Q.scalarExtension K).IsLagrangian V) ↔ ∃ L, Q.IsLagrangian L := by
  constructor
  · rintro ⟨V, hV⟩
    exact ⟨_, hV.comap_mk p⟩
  · rintro ⟨L, hL⟩
    obtain ⟨P, hP⟩ := hL.isComplemented
    exact ⟨_, ⟨P.baseChange K, hP.baseChange K⟩,
      hL.isMaxIsotropic.scalarExtension_of_isLocalization K p⟩

/-- In characteristic two, the symmetric form obtained by polarization is metabolic
over a Prüfer domain. No perfection of the fraction field is needed. -/
theorem exists_isLagrangian_polarBilin [CharP R 2] (Q : QuadraticForm R M) :
    ∃ L, LinearMap.BilinForm.IsLagrangian Q.polarBilin L := by
  obtain ⟨L, -, hL⟩ := LinearMap.BilinForm.IsAlt.exists_le_isLagrangian Q.isAlt_polarBilin
    (bot_le : (⊥ : Submodule R M) ≤ _)
  exact ⟨L, hL⟩

end QuadraticMap
