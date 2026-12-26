/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth
import TauCeti.AlgebraicGeometry.IdealSheaf.FiniteLength

/-!
# The singular locus of a proper nodal curve

For a proper nodal curve over a field, the relative singular subscheme is finite étale over the
field. Finiteness follows from properness and the fact that a nodal singular locus is
unramified; flatness over a field then gives étaleness. This is the scheme that records the
nodes before passing to a separable extension that labels them.
For a quasi-compact nodal curve over an Artinian ring, the singular subscheme is Artinian
(`AlgebraicGeometry.Scheme.isArtinianScheme_singularLocus_subscheme`), so there are finitely
many nodes (`AlgebraicGeometry.Scheme.finite_compl_smoothLocus`).

## References

* [Stacks Project, Tag 0C58](https://stacks.math.columbia.edu/tag/0C58)
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R]

/-- The singular subscheme of a proper nodal relative curve over an affine base is finite.
The nodal hypothesis is expressed by the scheme-theoretic criterion for an affine base. -/
theorem _root_.AlgebraicGeometry.Scheme.isFinite_singularLocus_subschemeι_comp
    (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [IsProper (X ↘ Spec (.of R))]
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of R))) :
    letI : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of R)) := hnodal.syntomic
    IsFinite ((X.singularLocus R).subschemeι ≫ (X ↘ Spec (.of R))) := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of R)) := hnodal.syntomic
  have := X.unramified_singularLocus_subschemeι_comp hnodal
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

/-- The singular subscheme of a nodal relative curve over a field is étale over that field.
The nodal hypothesis is expressed by the scheme-theoretic criterion for an affine base. -/
theorem _root_.AlgebraicGeometry.Scheme.etale_singularLocus_subschemeι_comp
    {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    letI : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
    Etale ((X.singularLocus K).subschemeι ≫ (X ↘ Spec (.of K))) := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  have := X.unramified_singularLocus_subschemeι_comp hnodal
  have : Flat ((X.singularLocus K).subschemeι ≫ (X ↘ Spec (.of K))) := inferInstance
  exact Etale.of_formallyUnramified_of_flat _

variable {K : Type u} [CommRing K] [IsArtinianRing K]

/-- The singular subscheme of a nodal curve over an Artinian ring is locally Artinian. -/
theorem _root_.AlgebraicGeometry.Scheme.isLocallyArtinian_singularLocus_subscheme
    (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    letI := hnodal.syntomic
    IsLocallyArtinian (X.singularLocus K).subscheme := by
  have := hnodal.syntomic
  have := X.unramified_singularLocus_subschemeι_comp hnodal
  exact .of_locallyQuasiFinite ((X.singularLocus K).subschemeι ≫ X ↘ Spec (.of K))

/-- The singular subscheme of a quasi-compact nodal curve over an Artinian ring is Artinian. -/
theorem _root_.AlgebraicGeometry.Scheme.isArtinianScheme_singularLocus_subscheme
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [CompactSpace X]
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    letI := hnodal.syntomic
    IsArtinianScheme (X.singularLocus K).subscheme := by
  have := hnodal.syntomic
  exact
    { toIsLocallyArtinian := X.isLocallyArtinian_singularLocus_subscheme hnodal
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (X.singularLocus K).subschemeι }

/-- **A quasi-compact nodal curve over an Artinian ring has finitely many nodes**: the complement
of its smooth locus is the image of its singular subscheme, which is Artinian. -/
theorem _root_.AlgebraicGeometry.Scheme.finite_compl_smoothLocus
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [CompactSpace X]
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    letI := hnodal.syntomic
    (((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ).Finite := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  have := X.isArtinianScheme_singularLocus_subscheme hnodal
  rw [← X.support_singularLocus_eq_compl_smoothLocus]
  exact (X.singularLocus K).finite_support_of_isLocallyArtinian
    (X.singularLocus K).support.isClosed.isCompact

/-- A nonsmooth point of a nodal curve over an Artinian ring is closed. -/
theorem _root_.AlgebraicGeometry.Scheme.isClosed_singleton_of_mem_compl_smoothLocus
    (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) {x : X} :
    letI := hnodal.syntomic
    x ∈ ((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ → IsClosed ({x} : Set X) := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  intro hx
  have := X.isLocallyArtinian_singularLocus_subscheme hnodal
  exact (X.singularLocus K).isClosed_singleton_of_isLocallyArtinian
    ((X.mem_support_singularLocus_iff_notMem_smoothLocus x).mpr hx)
end TauCeti.AlgebraicGeometry
