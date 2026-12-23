/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.RepresentationTheory.Compact.Unitarizable
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
public import TauCeti.RepresentationTheory.OfGL

/-!
# Invariant hermitian forms for matrix representations of compact groups

A continuous homomorphism `M : G →* GL_ι(ℂ)` from a compact group preserves a positive definite
hermitian form on `ι → ℂ`: transport `M` to a continuous representation on `EuclideanSpace ℂ ι`
and apply `ContRepresentation.isUnitarizable`.

## Main results

* `Representation.exists_isInvariantSesqForm_ofGL`: an invariant positive definite hermitian form
  for `Representation.ofGL M`.

## Provenance

Adapted from `New.Space.exists_isUnitary_formTranslation` in
`src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace Representation

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Fintype ι] [DecidableEq ι]

/-- **Matrix representations of compact groups are unitarizable.** A continuous homomorphism
`M : G →* GL_ι(ℂ)` from a compact group preserves a positive definite hermitian form on
`ι → ℂ`. -/
theorem exists_isInvariantSesqForm_ofGL (M : G →* GL ι ℂ) (hM : Continuous fun g ↦ (M g).val) :
    ∃ B : (ι → ℂ) →ₗ⋆[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ,
      IsInvariantSesqForm (ofGL M) B ∧ ∀ v, v ≠ 0 → 0 < (B v v).re := by
  borelize G
  let π : ContRepresentation ℂ G (EuclideanSpace ℂ ι) := .ofMonoidHom <|
    ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) : Matrix ι ι ℂ →* _).comp
      (Units.coeHom (Matrix ι ι ℂ))).comp M
  have hπ : Continuous π := by
    have : Continuous (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) :=
      LinearMap.continuous_of_finiteDimensional
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toLinearEquiv.toLinearMap
    exact this.comp hM
  obtain ⟨S, -, hpos, hinv⟩ := π.isUnitarizable hπ
  let e : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ ι := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap
  have he (v : ι → ℂ) : e v = WithLp.toLp 2 v := by simp [e]
  have hπg (g : G) (x : ι → ℂ) : π g (WithLp.toLp 2 x) = WithLp.toLp 2 ((M g).val *ᵥ x) := by
    -- `π g` is `toEuclideanCLM (M g)` by the definition of `ContRepresentation.ofMonoidHom`.
    exact Matrix.toEuclideanCLM_toLp (M g).val x
  refine ⟨((innerₛₗ ℂ).comp (S.toLinearMap ∘ₗ e)).compl₂ e,
    isInvariantSesqForm_iff.2 fun g x y ↦ ?_, fun v hv ↦ ?_⟩
  · have h := congrArg (fun T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι ↦ ⟪T (e x), e y⟫_ℂ)
      (hinv g)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left] at h
    simpa [he, hπg, ofGL_apply, toLin'_apply'] using h
  · simpa [he] using hpos (e v) (by simpa [he] using hv)

end Representation
