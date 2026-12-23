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
  for `Representation.ofGL M`, as an invariant form that is `LinearMap.IsPosSemidef` (which includes
  the hermitian symmetry) and nonzero on the diagonal away from the origin.

## Provenance

Adapted from `New.Space.exists_isUnitary_formTranslation` in
`src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace

namespace Representation

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Fintype ι] [DecidableEq ι]

/-- **Matrix representations of compact groups are unitarizable.** A continuous homomorphism
`M : G →* GL_ι(ℂ)` from a compact group preserves a positive definite hermitian form on
`ι → ℂ`: a form that is positive semidefinite, in particular hermitian, and nonzero at `(v, v)` for
every `v ≠ 0`. This is the compact-group counterpart, for matrix representations, of
`Representation.exists_isInvariantSesqForm_isPosSemidef_apply_self_ne_zero`. -/
theorem exists_isInvariantSesqForm_ofGL (M : G →* GL ι ℂ) (hM : Continuous fun g ↦ (M g).val) :
    ∃ B : (ι → ℂ) →ₗ⋆[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ,
      IsInvariantSesqForm (ofGL M) B ∧ B.IsPosSemidef ∧ ∀ v, v ≠ 0 → B v v ≠ 0 := by
  borelize G
  let π : ContRepresentation ℂ G (EuclideanSpace ℂ ι) := .ofMonoidHom <|
    ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) : Matrix ι ι ℂ →* _).comp
      (Units.coeHom (Matrix ι ι ℂ))).comp M
  have hπ : Continuous π := by
    have : Continuous (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) :=
      LinearMap.continuous_of_finiteDimensional
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toLinearEquiv.toLinearMap
    exact this.comp hM
  obtain ⟨S, hS, hpos, hinv⟩ := π.isUnitarizable hπ
  let e : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ ι := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap
  have he (v : ι → ℂ) : e v = WithLp.toLp 2 v := by simp [e]
  have hπg (g : G) (x : ι → ℂ) : π g (WithLp.toLp 2 x) = WithLp.toLp 2 ((M g).val *ᵥ x) := by
    -- `π g` is `toEuclideanCLM (M g)` by the definition of `ContRepresentation.ofMonoidHom`.
    exact Matrix.toEuclideanCLM_toLp (M g).val x
  let B : (ι → ℂ) →ₗ⋆[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ := ((innerₛₗ ℂ).comp (S.toLinearMap ∘ₗ e)).compl₂ e
  have hB (x y : ι → ℂ) : B x y = ⟪S (e x), e y⟫_ℂ := by simp [B]
  have hsymm (x y : ι → ℂ) : starRingEnd ℂ (B x y) = B y x := by
    rw [hB, hB, inner_conj_symm]
    exact (hS.isSymmetric (e y) (e x)).symm
  have hBpos (v : ι → ℂ) (hv : v ≠ 0) : 0 < B v v := by
    refine Complex.pos_iff.2 ⟨?_, (Complex.conj_eq_iff_im.1 (hsymm v v)).symm⟩
    simpa [hB, he] using hpos (e v) (by simpa [he] using hv)
  refine ⟨B, isInvariantSesqForm_iff.2 fun g x y ↦ ?_, ⟨⟨hsymm⟩, ⟨fun v ↦ ?_⟩⟩,
    fun v hv ↦ (hBpos v hv).ne'⟩
  · have h := congrArg (fun T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι ↦ ⟪T (e x), e y⟫_ℂ)
      (hinv g)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left] at h
    simpa [hB, he, hπg, ofGL_apply, toLin'_apply'] using h
  · obtain rfl | hv := eq_or_ne v 0
    · simp
    · exact (hBpos v hv).le

end Representation
