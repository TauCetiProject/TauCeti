/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Embedding
public import TauCeti.AlgebraicGeometry.LineBundle.Transition
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.ProjectiveNorm
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Descent.Proper
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Coordinate.Ratio
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet

/-!
# Projectivity descent along finite locally free covers

In a Cartesian square over affine bases with a finite faithfully flat, finitely presented
base change, an affine morphism upstairs to a projective spectrum gives a finite affine
cover downstairs. The norms of pulled-back coordinate ratios cut out the overlaps and
satisfy the cocycle identities. They give a line bundle with global sections realizing the
affine cover. Together with fpqc descent of properness this proves descent of projectivity.

## References

* The Stacks Project, Tags 0BD2 and 0BD0, construct the finite locally free norm and use it to
  descend ampleness. Tag 0BD4 gives the finite locally free case of descent of ampleness.
-/

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

section AffineCover

variable {S S' X Y : Scheme.{u}} {p : S' ⟶ S} {π : Y ⟶ X}
  {f : X ⟶ S} {g : Y ⟶ S'}

private theorem affine_data_of_fiberSubsetOpen_cover {I : Type*} [IsAffine S] [IsSeparated p]
    [Surjective p] [Flat p] [QuasiCompact p] [IsFinite π]
    [LocallyOfFinitePresentation π] (h : IsPullback π g f p)
    (U : I → Y.Opens) (s : ∀ i : I, I → Γ(Y, U i))
    (hU : ∀ i, IsAffineOpen (U i))
    (hs : ∀ i j, Y.basicOpen (s i j) = U i ⊓ U j)
    (hcover : ⨆ i, π.fiberSubsetOpen (U i) = ⊤) (i : I) :
    let W := π.fiberSubsetOpen (U i)
    π ⁻¹ᵁ W ≤ U i ∧ IsAffineOpen W := by
  have : Flat π := MorphismProperty.of_isPullback (P := @Flat) h.flip inferInstance
  let W := π.fiberSubsetOpen (U i)
  have hAffineHom : IsAffineHom W.ι :=
    π.isAffineHom_ι_of_fiberSubsetOpen_cover π.projective_app U s hs hcover i
  have hle : π ⁻¹ᵁ W ≤ U i := (π.le_fiberSubsetOpen_iff (U i) W).mp le_rfl
  have : IsAffine (π ⁻¹ᵁ W).toScheme := π.isAffineOpen_preimage_of_le (hU i) hle
  have : IsAffineHom (((π ⁻¹ᵁ W).ι ≫ g) ≫ p) := inferInstance
  -- Cancel the separated base morphism from the affine composite before fpqc descent.
  have hAffinePreimage : IsAffineHom ((π ⁻¹ᵁ W).ι ≫ g) := IsAffineHom.of_comp _ p
  exact ⟨hle, isAffineOpen_of_isPullback_of_isAffineHom_preimage_ι_comp h hAffinePreimage⟩

/-- The affine fibre-containment loci admit sections whose basic opens are the
pairwise overlaps and whose coefficients satisfy the cocycle law. -/
theorem exists_affine_coordinateCover_of_fiberSubsetOpen_cover {I : Type*}
    [IsAffine S] [IsSeparated p]
    [Surjective p] [Flat p] [QuasiCompact p] [IsFinite π]
    [LocallyOfFinitePresentation π] (h : IsPullback π g f p)
    (U : I → Y.Opens) (s : ∀ i : I, I → Γ(Y, U i))
    (hU : ∀ i, IsAffineOpen (U i))
    (hs : ∀ i j, Y.basicOpen (s i j) = U i ⊓ U j)
    (hmul : IsCoordinateCocycle U s)
    (hcover : ⨆ i, π.fiberSubsetOpen (U i) = ⊤) :
    let W (i : I) := π.fiberSubsetOpen (U i)
    ∃ r : ∀ i : I, I → Γ(X, W i), (∀ i, IsAffineOpen (W i)) ∧
      (∀ i j, X.basicOpen (r i j) = W i ⊓ W j) ∧
      IsCoordinateCocycle W r := by
  have : Flat π := MorphismProperty.of_isPullback (P := @Flat) h.flip inferInstance
  let W (i : I) := π.fiberSubsetOpen (U i)
  have hData (i : I) := affine_data_of_fiberSubsetOpen_cover h U s hU hs hcover i
  let A (i : I) : X.affineOpens := ⟨W i, (hData i).2⟩
  have hle (i : I) : π ⁻¹ᵁ (A i).val ≤ U i := (hData i).1
  -- The norm of the restricted upstairs coefficient defines each downstairs coefficient.
  let r (i j : I) := π.projectiveNormRestrict (A i) (hle i) (s i j)
  have hBasic (i j : I) : X.basicOpen (r i j) = W i ⊓ W j :=
    π.basicOpen_projectiveNormRestrict_of_eq_inf (A i) (hle i) (s i j) (hs i j)
  refine ⟨r, fun i ↦ (A i).property, hBasic, ⟨?_⟩⟩
  intro i j k
  have hAff : IsAffineOpen (W i ⊓ W j) := hBasic i j ▸ (A i).property.basicOpen (r i j)
  let T : X.affineOpens := ⟨W i ⊓ W j, hAff⟩
  apply π.projectiveNormRestrict_mul_on_overlap (A i) (A j) T inf_le_left inf_le_right
    (hle i) (hle j)
  have hT : π ⁻¹ᵁ T.val ≤ U i ⊓ U j :=
    le_inf ((π.preimage_mono inf_le_left).trans (hle i))
      ((π.preimage_mono inf_le_right).trans (hle j))
  exact hmul.restrictOpen_mul_eq i j k hT

/-- An affine morphism from the finite faithfully flat base change to a projective spectrum
gives a finite affine cover downstairs with sections cutting out the overlaps as basic opens
and satisfying the cocycle law. -/
theorem exists_affine_coordinateCover_of_isAffineHom_proj
    {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] [CompactSpace X] [IsAffine S] [IsSeparated p]
    [Surjective p] [Flat p] [QuasiCompact p] [IsFinite π]
    [LocallyOfFinitePresentation π] (h : IsPullback π g f p)
    (e : Y ⟶ Proj 𝒜) [IsAffineHom e] :
    ∃ (I : Type u) (_ : Finite I) (W : I → X.Opens) (r : ∀ i : I, I → Γ(X, W i)),
      (⨆ i, W i = ⊤) ∧ (∀ i, IsAffineOpen (W i)) ∧
      (∀ i j, X.basicOpen (r i j) = W i ⊓ W j) ∧
      IsCoordinateCocycle W r := by
  obtain ⟨I, hI, d, _, a, ha, hAff, hCover⟩ :=
    π.exists_finite_homogeneous_cover_of_finite_fibers π.finite_preimage_singleton e
  let D (i : I) := Proj.basicOpen 𝒜 (a i)
  let U (i : I) := e ⁻¹ᵁ D i
  let s (i j : I) : Γ(Y, U i) := e.app (D i) (Proj.coordinateRatio (ha i) (ha j))
  have hBasic (i j : I) : Y.basicOpen (s i j) = U i ⊓ U j := by
    dsimp only [s, U, D]
    rw [← Scheme.preimage_basicOpen, Proj.basicOpen_coordinateRatio, Scheme.Hom.preimage_inf]
  have hMul : IsCoordinateCocycle U s :=
    ⟨fun i j k ↦ Proj.app_coordinateRatio_mul e (ha i) (ha j) (ha k)⟩
  obtain ⟨r, hAff', hBasic', hMul'⟩ :=
    exists_affine_coordinateCover_of_fiberSubsetOpen_cover h U s hAff hBasic hMul hCover
  exact ⟨I, hI, fun i ↦ π.fiberSubsetOpen (U i), r, hCover, hAff', hBasic', hMul'⟩

end AffineCover

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry

/-- Projectivity over a ring descends along a finite, faithfully flat, finitely presented
algebra extension. -/
theorem isProjectiveOver_of_isPullback_of_finite_faithfullyFlat
    {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] [Module.Finite R R']
    [Module.FaithfullyFlat R R'] [Algebra.FinitePresentation R R']
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R'))]
    [Y.IsProjectiveOver R'] {π : Y ⟶ X}
    (h : IsPullback π (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    X.IsProjectiveOver R := by
  let φ := CommRingCat.ofHom (algebraMap R R')
  let p := Spec.map φ
  obtain ⟨hFlat, hSurj⟩ : Flat p ∧ Surjective p :=
    (flat_and_surjective_SpecMap_iff φ).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have hFinite : IsFinite p := by
    dsimp only [p, φ]
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have hFP : LocallyOfFinitePresentation p :=
    (LocallyOfFinitePresentation.SpecMap_iff φ).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  have : IsFinite π := MorphismProperty.of_isPullback (P := @IsFinite) h.flip hFinite
  have : LocallyOfFinitePresentation π :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) h.flip hFP
  have hp : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) p :=
    ⟨⟨hSurj, hFlat⟩, inferInstance⟩
  have : IsProper (X ↘ Spec (.of R)) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @IsProper) h.flip hp inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  obtain ⟨M, hM, hModule, _, e, he, _⟩ :=
    IsProjectiveOver.exists_isClosedImmersion (X := Y) (R := R')
  obtain ⟨I, _, W, r, hCover, hAffine, hBasic, hMul⟩ :=
    exists_affine_coordinateCover_of_isAffineHom_proj h e
  obtain ⟨L, s, hs⟩ := exists_invertibleSheaf_of_coordinateCover W r hCover hBasic hMul
  exact L.isProjectiveOver_of_isAffineOpen s (fun i ↦ hs i ▸ hAffine i)
    (by simpa only [hs] using hCover)

end AlgebraicGeometry.Scheme
