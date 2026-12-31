/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.PruferDomain
public import TauCeti.LinearAlgebra.QuadraticForm.Lagrangian.Basic
import TauCeti.LinearAlgebra.QuadraticForm.CharTwo

/-!
# Quadratic Lagrangians over Prüfer domains

Maximal isotropic submodules with finite quotient split. In characteristic two the full
polar of a quadratic form on a finite module always admits a bilinear Lagrangian.
-/

public section

namespace QuadraticMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M} {L : Submodule R M}

variable [IsDomain R] [TauCeti.IsPruferDomain R]

/-- A maximal isotropic submodule over a Prüfer domain splits when its quotient is finite. -/
theorem isLagrangian_iff_isMaxIsotropic [Module.Finite R (M ⧸ L)] :
    Q.IsLagrangian L ↔ Q.IsMaxIsotropic L := by
  refine ⟨IsLagrangian.isMaxIsotropic, fun h ↦ ⟨?_, h⟩⟩
  exact (LinearMap.BilinForm.isLagrangian_iff_orthogonal_eq.mpr
    h.orthogonal_polarBilin_eq).isComplemented

variable [Module.Finite R M]

/-- In characteristic two, the symmetric form obtained by polarization is metabolic
over a Prüfer domain. No perfection of the fraction field is needed. -/
theorem exists_isLagrangian_polarBilin [CharP R 2] (Q : QuadraticForm R M) :
    ∃ L, LinearMap.BilinForm.IsLagrangian Q.polarBilin L := by
  obtain ⟨L, -, hL⟩ := LinearMap.BilinForm.IsAlt.exists_le_isLagrangian Q.isAlt_polarBilin
    (bot_le : (⊥ : Submodule R M) ≤ _)
  exact ⟨L, hL⟩

end QuadraticMap
