/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Embedding
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.ProjectiveNorm
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Descent.Proper
import TauCeti.AlgebraicGeometry.LineBundle.Transition
import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateRatio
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

open CategoryTheory Limits
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

section AffineCover

variable {S S' X Y : Scheme.{u}} {p : S' ⟶ S} {π : Y ⟶ X}
  {f : X ⟶ S} {g : Y ⟶ S'}

/-- In a Cartesian square over affine bases, a finite, flat, finitely presented projection
descends an affine cover whose overlaps are principal and whose fibre-containment loci
cover the base scheme. -/
theorem isAffineOpen_of_kernImage_cover {I : Type*} [IsAffine S] [IsAffine S']
    [Surjective p] [Flat p] [QuasiCompact p] [IsFinite π] [Flat π]
    [LocallyOfFinitePresentation π] (h : IsPullback π g f p)
    (U : I → Y.Opens) (W : I → X.Opens) (s : ∀ i : I, I → Γ(Y, U i))
    (hU : ∀ i, IsAffineOpen (U i)) (hW : ∀ i, (W i : Set X) = Set.kernImage π (U i))
    (hs : ∀ i j, Y.basicOpen (s i j) = U i ⊓ U j)
    (hcover : ⨆ i, W i = ⊤) (i : I) : IsAffineOpen (W i) := by
  have : IsAffineHom (W i).ι :=
    π.isAffineHom_ι_of_kernImage_cover π.projective_app U W s hW hs hcover i
  have hle : π ⁻¹ᵁ W i ≤ U i := Set.subset_kernImage_iff.mp (le_of_eq (hW i))
  exact isAffineOpen_of_fpqc_preimage h (π.isAffineOpen_preimage_of_le (hU i) hle)

/-- In a Cartesian square over affine bases, norms descend compatible coordinate ratios
from an affine cover upstairs to the affine cover by fibre-containment loci downstairs. -/
theorem exists_coordinateRatios_of_kernImage_cover {I : Type*} [IsAffine S] [IsAffine S']
    [Surjective p] [Flat p] [QuasiCompact p] [IsFinite π] [Flat π]
    [LocallyOfFinitePresentation π] (h : IsPullback π g f p)
    (U : I → Y.Opens) (W : I → X.Opens) (s : ∀ i : I, I → Γ(Y, U i))
    (hU : ∀ i, IsAffineOpen (U i)) (hW : ∀ i, (W i : Set X) = Set.kernImage π (U i))
    (hs : ∀ i j, Y.basicOpen (s i j) = U i ⊓ U j) (hself : ∀ i, s i i = 1)
    (hmul : ∀ i j k,
      Y.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i j) *
        Y.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j k) =
      Y.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i k))
    (hcover : ⨆ i, W i = ⊤) :
    ∃ r : ∀ i : I, I → Γ(X, W i), (∀ i, IsAffineOpen (W i)) ∧
      (∀ i j, X.basicOpen (r i j) = W i ⊓ W j) ∧ (∀ i, r i i = 1) ∧
      ∀ i j k,
        X.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (r i j) *
          X.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (r j k) =
        X.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (r i k) := by
  let A (i : I) : X.affineOpens :=
    ⟨W i, isAffineOpen_of_kernImage_cover h U W s hU hW hs hcover i⟩
  have hle (i : I) : π ⁻¹ᵁ (A i).val ≤ U i :=
    Set.subset_kernImage_iff.mp (le_of_eq (hW i))
  let r (i j : I) := Hom.projectiveNormRatio (A i) (hle i) (s i j)
  refine ⟨r, fun i ↦ (A i).property, fun i j ↦
    Hom.basicOpen_projectiveNormRatio (A i) (hle i) (hW j) (s i j) (hs i j), ?_, ?_⟩
  · intro i
    simp only [r, hself, Hom.projectiveNormRatio_one]
  · intro i j k
    have : IsAffineHom (W i).ι :=
      π.isAffineHom_ι_of_kernImage_cover π.projective_app U W s hW hs hcover i
    have hAff := ((W i).ι.isAffineOpen_iff_of_isOpenImmersion).mpr
      ((A j).property.preimage (W i).ι)
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at hAff
    let T : X.affineOpens := ⟨W i ⊓ W j, hAff⟩
    apply Hom.projectiveNormRatio_mul_on_overlap (A i) (A j) T inf_le_left inf_le_right
      (hle i) (hle j)
    have hT : π ⁻¹ᵁ T.val ≤ U i ⊓ U j :=
      le_inf ((π.preimage_mono inf_le_left).trans (hle i))
        ((π.preimage_mono inf_le_right).trans (hle j))
    simpa only [map_mul, ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp] using congrArg (Y.presheaf.map (homOfLE hT).op) (hmul i j k)

/-- An affine morphism from a finite faithfully flat base change to a projective spectrum
supplies a finite affine cover downstairs. Norms of pulled-back coordinate ratios define
sections whose basic opens are the overlaps and satisfy the identity and cocycle laws. -/
theorem exists_affine_coordinateCover_of_isAffineHom_proj
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] [CompactSpace X] [IsAffine S] [IsAffine S']
    [Surjective p] [Flat p] [QuasiCompact p] [IsFinite π] [Flat π]
    [LocallyOfFinitePresentation π] (h : IsPullback π g f p)
    (e : Y ⟶ Proj 𝒜) [IsAffineHom e] :
    ∃ (I : Type u) (_ : Finite I) (W : I → X.Opens) (r : ∀ i : I, I → Γ(X, W i)),
      (⨆ i, W i = ⊤) ∧ (∀ i, IsAffineOpen (W i)) ∧
      (∀ i j, X.basicOpen (r i j) = W i ⊓ W j) ∧ (∀ i, r i i = 1) ∧
      ∀ i j k,
        X.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (r i j) *
          X.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (r j k) =
        X.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (r i k) := by
  obtain ⟨I, hI, d, _, a, W, ha, hAff, hW, hCover⟩ :=
    π.exists_finite_homogeneous_cover_of_finite_fibers π.isClosedMap
      π.finite_preimage_singleton e
  let D (i : I) := Proj.basicOpen 𝒜 (a i)
  let U (i : I) := e ⁻¹ᵁ D i
  let s (i j : I) : Γ(Y, U i) := e.app (D i) (Proj.coordinateRatio (ha i) (ha j))
  have hBasic (i j : I) : Y.basicOpen (s i j) = U i ⊓ U j := by
    dsimp only [s, U, D]
    rw [← Scheme.preimage_basicOpen, Proj.basicOpen_coordinateRatio, Scheme.Hom.preimage_inf]
  have hSelf (i : I) : s i i = 1 := by
    dsimp only [s]
    rw [Proj.coordinateRatio_self, map_one]
  have hMul (i j k : I) :
      Y.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i j) *
        Y.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j k) =
      Y.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i k) :=
    Proj.app_coordinateRatio_mul e (ha i) (ha j) (ha k)
  obtain ⟨r, hAff', hBasic', hSelf', hMul'⟩ :=
    exists_coordinateRatios_of_kernImage_cover h U W s hAff hW hBasic hSelf hMul hCover
  exact ⟨I, hI, W, r, hCover, hAff', hBasic', hSelf', hMul'⟩

end AffineCover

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
  have : Flat π := MorphismProperty.of_isPullback (P := @Flat) h.flip hFlat
  have : LocallyOfFinitePresentation π :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) h.flip hFP
  have hp : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) p :=
    ⟨⟨hSurj, hFlat⟩, inferInstance⟩
  have : IsProper (X ↘ Spec (.of R)) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @IsProper) h.flip hp inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  obtain ⟨M, hM, hModule, _, e, he, _⟩ :=
    IsProjectiveOver.exists_isClosedImmersion (X := Y) (R := R')
  obtain ⟨I, _, W, r, hCover, hAffine, hBasic, hSelf, hMul⟩ :=
    exists_affine_coordinateCover_of_isAffineHom_proj h e
  obtain ⟨L, s, hs⟩ := exists_invertibleSheaf_of_coordinateCover W r hCover hBasic hSelf hMul
  exact L.isProjectiveOver_of_isAffineOpen s (fun i ↦ hs i ▸ hAffine i)
    (by simpa only [hs] using hCover)

end AlgebraicGeometry.Scheme
