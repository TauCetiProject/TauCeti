/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.PruferDomain
public import TauCeti.LinearAlgebra.BilinearForm.Localization

/-!
# Descent of Lagrangians over Prüfer domains

For a finite module over a Prüfer domain, a Lagrangian over an injective localization
contracts to a Lagrangian, and extending scalars recovers the original submodule.
For the fraction field of a Dedekind domain, the symmetric case follows the descent
argument in the proof of Knebusch and Scharlau (1971), Lemma 1.4, as cited by Calmès et al.,
*Hermitian K-theory for stable ∞-categories III*, proof of Corollary 2.3.16 (p. 48).

Contraction means preimage along `x ↦ 1 ⊗ₜ x`, so it works even for modules with torsion.
Testing orthogonality on generators avoids any symmetry or perfection assumption.
-/

public section

open TensorProduct

namespace LinearMap.BilinForm

/-- Injective localization carries a bilinear Lagrangian to a Lagrangian. -/
theorem IsLagrangian.baseChange_of_isLocalization {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {B : LinearMap.BilinForm R M}
    (K : Type*) [CommSemiring K] [Algebra R K]
    [FaithfulSMul R K] (p : Submonoid R) [IsLocalization p K] {L : Submodule R M}
    (h : B.IsLagrangian L) : (B.baseChange K).IsLagrangian (L.baseChange K) := by
  obtain ⟨P, hP⟩ := h.isComplemented
  refine ⟨⟨P.baseChange K, ?_⟩, ?_⟩
  · rw [Submodule.baseChange_eq_localized' K p, Submodule.baseChange_eq_localized' K p]
    exact hP.map (Submodule.localized'FrameHom K p (TensorProduct.mk R K M 1))
  · rw [orthogonal_baseChange_of_isLocalization K p, h.orthogonal_eq]

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {B : LinearMap.BilinForm R M}

variable [IsDomain R] [TauCeti.IsPruferDomain R]

variable {K : Type*} [CommSemiring K] [Algebra R K] [FaithfulSMul R K]
  (p : Submonoid R) [IsLocalization p K]

include p in
/-- Over a Prüfer domain, a bilinear Lagrangian over an injective localization descends
by contraction when the quotient by the contraction is finitely generated. -/
theorem IsLagrangian.comap_mk {V : Submodule K (K ⊗[R] M)}
    [Module.Finite R (M ⧸ (V.restrictScalars R).comap (TensorProduct.mk R K M 1))]
    (h : (B.baseChange K).IsLagrangian V) :
    B.IsLagrangian ((V.restrictScalars R).comap (TensorProduct.mk R K M 1)) := by
  apply isLagrangian_iff_orthogonal_eq.mpr
  rw [orthogonal_comap_mk K p, h.orthogonal_eq]

variable [Module.Finite R M]

/-- A form on a finite module over a Prüfer domain admits a Lagrangian exactly
when its extension to an injective localization does, including in characteristic two. -/
theorem exists_isLagrangian_baseChange_iff (K : Type*) [CommSemiring K] [Algebra R K]
    [FaithfulSMul R K] (p : Submonoid R) [IsLocalization p K] (B : LinearMap.BilinForm R M) :
    (∃ V, (B.baseChange K).IsLagrangian V) ↔ ∃ L, B.IsLagrangian L := by
  constructor
  · rintro ⟨V, hV⟩
    exact ⟨_, hV.comap_mk p⟩
  · rintro ⟨L, hL⟩
    exact ⟨_, hL.baseChange_of_isLocalization K p⟩

end LinearMap.BilinForm
