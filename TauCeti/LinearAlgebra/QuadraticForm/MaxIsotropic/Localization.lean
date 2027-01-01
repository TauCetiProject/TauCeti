/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.MaxIsotropic.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.ScalarExtension
public import TauCeti.LinearAlgebra.BilinearForm.Localization

/-!
# Maximal isotropy under injective localization

Extension and contraction preserve vanishing and equality with the polar perpendicular.
-/

public section

open TensorProduct

namespace QuadraticMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M} {L : Submodule R M}

/-- Injective localization preserves maximal isotropy without a
nonsingularity hypothesis. -/
theorem IsMaxIsotropic.scalarExtension_of_isLocalization
    (K : Type*) [CommRing K] [Algebra R K]
    [FaithfulSMul R K] (p : Submonoid R) [IsLocalization p K] (h : Q.IsMaxIsotropic L) :
    (Q.scalarExtension K).IsMaxIsotropic (L.baseChange K) := by
  refine isMaxIsotropic_iff.mpr ⟨h.isTotallyIsotropic.scalarExtension K, ?_⟩
  rw [QuadraticForm.polarBilin_scalarExtension,
    LinearMap.BilinForm.orthogonal_baseChange_of_isLocalization K p,
    h.orthogonal_polarBilin_eq]

variable {K : Type*} [CommRing K] [Algebra R K] [FaithfulSMul R K]
  (p : Submonoid R) [IsLocalization p K]

include p in
/-- Contracting a maximal isotropic submodule recovers a maximal isotropic
submodule, including when doubling is zero. -/
theorem IsMaxIsotropic.comap_mk
    {V : Submodule K (K ⊗[R] M)} (h : (Q.scalarExtension K).IsMaxIsotropic V) :
    Q.IsMaxIsotropic ((V.restrictScalars R).comap (TensorProduct.mk R K M 1)) := by
  refine isMaxIsotropic_iff.mpr ⟨isTotallyIsotropic_iff.mpr fun x hx ↦ ?_, ?_⟩
  · rw [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply] at hx
    have hx' := isTotallyIsotropic_iff.mp h.isTotallyIsotropic (1 ⊗ₜ[R] x) hx
    rwa [QuadraticForm.scalarExtension_one_tmul,
      map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R K)] at hx'
  · rw [LinearMap.BilinForm.orthogonal_comap_mk K p,
      ← QuadraticForm.polarBilin_scalarExtension,
      h.orthogonal_polarBilin_eq]

end QuadraticMap
