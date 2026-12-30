/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Lagrangian
public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.FractionRing
import TauCeti.LinearAlgebra.QuadraticForm.CharTwo

/-!
# Quadratic Lagrangians and the fraction field

A quadratic Lagrangian over the fraction field descends by contraction for finite
modules over Dedekind domains. This uses vanishing of the quadratic form itself:
in characteristic two the full polar always has a Lagrangian, even if the
quadratic form does not.
-/

public section

open TensorProduct
open scoped nonZeroDivisors

namespace QuadraticMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M} {L : Submodule R M}

/-- Extension to the total quotient ring preserves maximal isotropy without a
nonsingularity hypothesis. -/
theorem IsMaxIsotropic.scalarExtension_of_isFractionRing (K : Type*) [CommRing K]
    [Algebra R K] [IsFractionRing R K] (h : Q.IsMaxIsotropic L) :
    (Q.scalarExtension K).IsMaxIsotropic (L.baseChange K) := by
  refine isMaxIsotropic_iff.mpr ⟨h.isTotallyIsotropic.scalarExtension K, ?_⟩
  rw [QuadraticForm.polarBilin_scalarExtension,
    LinearMap.BilinForm.orthogonal_baseChange_of_isLocalization K R⁰,
    h.orthogonal_polarBilin_eq]

/-- Contracting a maximal isotropic submodule recovers a maximal isotropic
submodule, including when doubling is zero. -/
theorem IsMaxIsotropic.comap_mk {K : Type*} [CommRing K] [Algebra R K] [IsFractionRing R K]
    {V : Submodule K (K ⊗[R] M)} (h : (Q.scalarExtension K).IsMaxIsotropic V) :
    Q.IsMaxIsotropic ((V.restrictScalars R).comap (TensorProduct.mk R K M 1)) := by
  refine isMaxIsotropic_iff.mpr ⟨isTotallyIsotropic_iff.mpr fun x hx ↦ ?_, ?_⟩
  · have hx' := isTotallyIsotropic_iff.mp h.isTotallyIsotropic (1 ⊗ₜ[R] x) hx
    rwa [QuadraticForm.scalarExtension_one_tmul, map_eq_zero_iff _ (IsFractionRing.injective R K)]
      at hx'
  · rw [LinearMap.BilinForm.orthogonal_comap_mk K R⁰,
      ← QuadraticForm.polarBilin_scalarExtension,
      h.orthogonal_polarBilin_eq]

variable [IsDedekindDomain R] [Module.Finite R M]

/-- A maximal isotropic submodule is automatically split over a Dedekind domain
when the ambient module is finite. -/
theorem isLagrangian_iff_isMaxIsotropic : Q.IsLagrangian L ↔ Q.IsMaxIsotropic L := by
  refine ⟨IsLagrangian.isMaxIsotropic, fun h ↦ ⟨?_, h⟩⟩
  rw [← h.orthogonal_polarBilin_eq]
  exact LinearMap.BilinForm.isComplemented_orthogonal _ _

/-- A quadratic Lagrangian over the fraction field descends by contraction. -/
theorem IsLagrangian.comap_mk {K : Type*} [CommRing K] [Algebra R K] [IsFractionRing R K]
    {V : Submodule K (K ⊗[R] M)} (h : (Q.scalarExtension K).IsLagrangian V) :
    Q.IsLagrangian ((V.restrictScalars R).comap (TensorProduct.mk R K M 1)) :=
  isLagrangian_iff_isMaxIsotropic.mpr h.isMaxIsotropic.comap_mk

/-- A quadratic form has a Lagrangian if and only if it has one over the fraction field. -/
theorem exists_isLagrangian_scalarExtension_iff (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (Q : QuadraticForm R M) :
    (∃ V, (Q.scalarExtension K).IsLagrangian V) ↔ ∃ L, Q.IsLagrangian L := by
  constructor
  · rintro ⟨V, hV⟩
    exact ⟨_, hV.comap_mk⟩
  · rintro ⟨L, hL⟩
    exact ⟨_, Submodule.exists_isCompl _, hL.isMaxIsotropic.scalarExtension_of_isFractionRing K⟩

/-- In characteristic two, the symmetric form obtained by polarization is metabolic
over a Dedekind domain. No perfection of the fraction field is needed. -/
theorem exists_isLagrangian_polarBilin [CharP R 2] (Q : QuadraticForm R M) :
    ∃ L, LinearMap.BilinForm.IsLagrangian Q.polarBilin L := by
  obtain ⟨L, -, hL⟩ := LinearMap.BilinForm.IsAlt.exists_le_isLagrangian Q.isAlt_polarBilin
    (bot_le : (⊥ : Submodule R M) ≤ _)
  exact ⟨L, hL⟩

end QuadraticMap
