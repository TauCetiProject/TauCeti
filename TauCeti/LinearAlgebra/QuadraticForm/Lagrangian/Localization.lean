/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Localization
public import TauCeti.LinearAlgebra.QuadraticForm.MaxIsotropic.Localization
public import TauCeti.LinearAlgebra.QuadraticForm.Lagrangian.PruferDomain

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

/-- Injective localization carries a quadratic Lagrangian to a Lagrangian. -/
theorem IsLagrangian.scalarExtension_of_isLocalization (K : Type*) [CommRing K] [Algebra R K]
    [FaithfulSMul R K] (p : Submonoid R) [IsLocalization p K] (h : Q.IsLagrangian L) :
    (Q.scalarExtension K).IsLagrangian (L.baseChange K) :=
  ⟨(h.polarBilin.baseChange_of_isLocalization K p).isComplemented,
    h.isMaxIsotropic.scalarExtension_of_isLocalization K p⟩

variable [IsDomain R] [TauCeti.IsPruferDomain R]

variable {K : Type*} [CommRing K] [Algebra R K] [FaithfulSMul R K]
  (p : Submonoid R) [IsLocalization p K]

include p in
/-- Over a Prüfer domain, a quadratic Lagrangian over an injective localization descends
by contraction when the quotient by the contraction is finitely generated. -/
theorem IsLagrangian.comap_mk
    {V : Submodule K (K ⊗[R] M)}
    [Module.Finite R (M ⧸ (V.restrictScalars R).comap (TensorProduct.mk R K M 1))]
    (h : (Q.scalarExtension K).IsLagrangian V) :
    Q.IsLagrangian ((V.restrictScalars R).comap (TensorProduct.mk R K M 1)) :=
  isLagrangian_iff_isMaxIsotropic.mpr (h.isMaxIsotropic.comap_mk p)

variable [Module.Finite R M]

/-- A quadratic form on a finite module over a Prüfer domain has a Lagrangian if and only if
its extension to an injective localization does. -/
theorem exists_isLagrangian_scalarExtension_iff (K : Type*) [CommRing K] [Algebra R K]
    [FaithfulSMul R K] (p : Submonoid R) [IsLocalization p K] (Q : QuadraticForm R M) :
    (∃ V, (Q.scalarExtension K).IsLagrangian V) ↔ ∃ L, Q.IsLagrangian L := by
  constructor
  · rintro ⟨V, hV⟩
    exact ⟨_, hV.comap_mk p⟩
  · rintro ⟨L, hL⟩
    exact ⟨_, hL.scalarExtension_of_isLocalization K p⟩

end QuadraticMap
