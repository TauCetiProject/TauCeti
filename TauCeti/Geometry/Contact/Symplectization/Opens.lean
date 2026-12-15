/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.Annihilator
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Annihilator.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Opens

/-!
# Restricting the symplectization of a contact structure to an open subset

Let `ξ` be a contact structure on a finite-dimensional manifold `M`, with annihilator line
`ξ⁰ ⊂ T*M`, tautological one-form `θ_z(v) = z(dπ v)`
(`TauCeti.IsContactDistribution.annihilatorLiouvilleForm`) and symplectization `ξ⁰ ∖ 0`
(`TauCeti.IsContactDistribution.annihilatorPunctured`), on which `dθ` is symplectic. For an open
subset `U` of `M`, the restriction `ξ|_U : x ↦ (dι_x)⁻¹ (ξ x)` of `ξ` along the inclusion
`ι : U → M` is a contact structure on `U`
(`TauCeti.IsContactDistribution.comap_mfderiv_subtypeVal`), with its own annihilator line, form
`θ_U` and symplectization.

The annihilator line of `ξ|_U` is identified with the part of `ξ⁰` over `U` by the diffeomorphism
`TauCeti.IsContMDiffDistribution.annihilatorOpensDiffeomorph`. This file shows that this
identification is compatible with the symplectization:

* it pulls `θ` back to `θ_U`
  (`TauCeti.IsContactDistribution.mpullback_annihilatorOpensDiffeomorph_annihilatorLiouvilleForm`),
  hence `dθ` back to `dθ_U` (`TauCeti.IsContactDistribution` lemma
  `mpullback_annihilatorOpensDiffeomorph_mextDerivₗ_annihilatorLiouvilleForm`);
* it maps the symplectization of `ξ|_U` onto the part of the symplectization of `ξ` over `U`
  (`TauCeti.IsContactDistribution.annihilatorOpensDiffeomorph_mem_annihilatorPunctured_iff`).

So the symplectization of the restriction of a contact structure to an open subset is the
restriction of its symplectization, as an exact symplectic manifold. The proof is the
corresponding statement for cotangent bundles: the inclusion `T*U → T*M` pulls the Liouville form
of `T*M` back to that of `T*U` (`TauCeti.CotangentBundle.mpullback_openInclusion_liouvilleForm`),
and the identification of annihilator lines is that inclusion read in the cotangent bundles
(`TauCeti.IsContMDiffDistribution.annihilatorInclusion_annihilatorOpensDiffeomorph`).

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Section 1.1 and Appendix B (symplectization of a contact structure).
-/

public section

noncomputable section

open Bundle Function Manifold Module TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

open CotangentBundle

namespace IsContactDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [Nonempty M] {ξ : Π x : M, Submodule ℝ (TangentSpace I x)}
  (hξ : IsContactDistribution I ∞ ξ) (U : Opens M)

/-- `C^(∞ + 1)` charts, needed by the annihilator bundle construction of
`TauCeti.IsContMDiffDistribution.annihilatorContMDiffVectorBundle` at smoothness `∞`. -/
local instance instIsManifoldSymplectizationOpens : IsManifold I ((∞ : WithTop ℕ∞) + 1) M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- **The symplectization of a restriction is the restriction of the symplectization.** The
identification of the annihilator line of the restriction `ξ|_U` of `ξ` to an open subset `U` with
the part of `ξ⁰` over `U` pulls the tautological one-form `θ` of `ξ⁰` back to that of `(ξ|_U)⁰`. -/
theorem mpullback_annihilatorOpensDiffeomorph_annihilatorLiouvilleForm [Nonempty U] :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    letI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorFiberBundle
      hξ.finrank_sub_one_add_one
    haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorVectorBundle
      hξ.finrank_sub_one_add_one
    haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal
      U).annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
    SmoothForm.mpullback
        (Subtype.val ∘
          hξ.isContMDiffDistribution.annihilatorOpensDiffeomorph hξ.finrank_sub_one_add_one U)
        (contMDiff_subtypeVal.comp (hξ.isContMDiffDistribution.annihilatorOpensDiffeomorph
          hξ.finrank_sub_one_add_one U).contMDiff)
        hξ.annihilatorLiouvilleForm =
      (hξ.comap_mfderiv_subtypeVal (by simp) U).annihilatorLiouvilleForm :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  letI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorFiberBundle
    hξ.finrank_sub_one_add_one
  haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorVectorBundle
    hξ.finrank_sub_one_add_one
  haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal
    U).annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  by
  -- Read in the cotangent bundles, the identification is the inclusion `T*U → T*M`, which pulls
  -- the Liouville form of `T*M` back to that of `T*U`.
  rw [annihilatorLiouvilleForm_def, annihilatorLiouvilleForm_def,
    SmoothForm.mpullback_mpullback_of_comp_eq
      (contMDiff_subtypeVal.comp (hξ.isContMDiffDistribution.annihilatorOpensDiffeomorph
        hξ.finrank_sub_one_add_one U).contMDiff) _
      ((hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).contMDiff_annihilatorInclusion
        hξ.finrank_sub_one_add_one)
      (contMDiff_openInclusion U)
      (funext IsContMDiffDistribution.annihilatorInclusion_annihilatorOpensDiffeomorph),
    mpullback_openInclusion_liouvilleForm]

/-- **The symplectic form of the symplectization of a restriction is the restriction.** The
identification of the annihilator line of the restriction `ξ|_U` of `ξ` to an open subset `U` with
the part of `ξ⁰` over `U` pulls the exterior derivative `dθ` of the tautological one-form of `ξ⁰`,
the symplectic form of the symplectization of `ξ`, back to `dθ_U`. -/
theorem mpullback_annihilatorOpensDiffeomorph_mextDerivₗ_annihilatorLiouvilleForm [Nonempty U] :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    letI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorFiberBundle
      hξ.finrank_sub_one_add_one
    haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorVectorBundle
      hξ.finrank_sub_one_add_one
    haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal
      U).annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
    SmoothForm.mpullback
        (Subtype.val ∘
          hξ.isContMDiffDistribution.annihilatorOpensDiffeomorph hξ.finrank_sub_one_add_one U)
        (contMDiff_subtypeVal.comp (hξ.isContMDiffDistribution.annihilatorOpensDiffeomorph
          hξ.finrank_sub_one_add_one U).contMDiff)
        (mextDerivₗ (I.prod 𝓘(ℝ, Fin 1 → ℝ)) 1 hξ.annihilatorLiouvilleForm) =
      mextDerivₗ (I.prod 𝓘(ℝ, Fin 1 → ℝ)) 1
        (hξ.comap_mfderiv_subtypeVal (by simp) U).annihilatorLiouvilleForm :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  letI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorFiberBundle
    hξ.finrank_sub_one_add_one
  haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorVectorBundle
    hξ.finrank_sub_one_add_one
  haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal
    U).annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  by
  rw [← SmoothForm.mextDerivₗ_mpullback,
    hξ.mpullback_annihilatorOpensDiffeomorph_annihilatorLiouvilleForm U]

/-- **The symplectization of a restriction is the part of the symplectization over the open
subset.** A covector annihilating the restriction `ξ|_U` of `ξ` to an open subset `U` is nonzero
exactly when the corresponding covector of `ξ⁰` is. -/
theorem annihilatorOpensDiffeomorph_mem_annihilatorPunctured_iff [Nonempty U]
    {z : TotalSpace (Fin 1 → ℝ) fun x : U ↦ annihilatorSpace I
      (fun y : U ↦ (ξ y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap) x} :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    letI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorFiberBundle
      hξ.finrank_sub_one_add_one
    (hξ.isContMDiffDistribution.annihilatorOpensDiffeomorph hξ.finrank_sub_one_add_one U z :
        TotalSpace (Fin 1 → ℝ) fun x : M ↦ annihilatorSpace I ξ x) ∈ hξ.annihilatorPunctured ↔
      z ∈ (hξ.comap_mfderiv_subtypeVal (by simp) U).annihilatorPunctured := by
  simp

end IsContactDistribution

end TauCeti
