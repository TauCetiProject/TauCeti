/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Representability
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Smooth.Nonspecial
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import TauCeti.AlgebraicGeometry.Curves.Nonspecial.Twist
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Geometry
import TauCeti.AlgebraicGeometry.Hilbert.Curve.Geometry
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.LinearEquivalence
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Surjective

/-!
# The Abel map is birational in degree the genus

Let `C` be a smooth proper geometrically connected curve of genus `g` over a field, and let `D` and
`P` represent the functors `Divᵍ` and `Picᵍ`. The effective divisors `E` of degree `g` with
`h⁰(𝒪(E)) = 1` and `h¹(𝒪(E)) = 0` form a nonempty open subscheme `U` of the irreducible scheme
`D`. On `U` the Abel map is smooth, since `h¹` vanishes, and a monomorphism, since `E` is the only
effective divisor in its class. So `U ⟶ P` is an open immersion. Its image is dense because the
Abel map is surjective in degree `g`, and `U` is the full preimage of its image.

## Main results

* `TauCeti.AlgebraicGeometry.nonempty_nonspecialDivisorScheme`: the open `U` is nonempty.
* `isOpenImmersion_nonspecialDivisorSchemeι_comp_abelMorphismOfDegree`: the Abel map restricts to an
  open immersion on `U`.
* `TauCeti.AlgebraicGeometry.exists_isIso_morphismRestrict_abelMorphismOfDegree_genus`: the Abel map
  is an isomorphism over a dense open with dense preimage.
* `TauCeti.AlgebraicGeometry.birationalOver_hom_of_representableBy_of_genus_eq`: `Divᵍ` and `Picᵍ`
  are birational over the ground field.
* `TauCeti.AlgebraicGeometry.isModification_abelMorphismOfDegree_genus`: the Abel map is a
  modification if `Picᵍ` is separated.

## References

* [Stacks Project, Lemma 44.6.7](https://stacks.math.columbia.edu/tag/0BA0).
* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman,
  eds.), Springer, 1986, Section 5.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

universe u

namespace TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))]

local notation "π" => (C ↘ Spec (CommRingCat.of k))

variable {d : ℕ} {D P : Over (Spec (.of k))}
  (rD : (relativeEffectiveCartierDegreeSubfunctor (C ↘ Spec (.of k)) d).toFunctor.RepresentableBy
    D)
  (rP : (relativePicardDegreeFppfSubfunctor (C ↘ Spec (.of k)) d).toFunctor.RepresentableBy P)
  (hd : C.genus k = d)

include hd in
/-- On a smooth proper geometrically connected curve of genus `g` over a field, the open scheme of
effective divisors `E` of degree `g` with `h⁰(𝒪(E)) = 1` and `h¹(𝒪(E)) = 0` is nonempty. No rational
point is assumed. -/
theorem nonempty_nonspecialDivisorScheme : Nonempty (nonspecialDivisorScheme rD).left := by
  -- Over a separable closure `K`, some line bundle has `h⁰ = 1` and `h¹ = 0`.
  let K := SeparableClosure k
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.algebraMap k K
  let _ : (pullback g π).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
  have : IsProper (pullback g π ↘ Spec (.of K)) := inferInstanceAs (IsProper (pullback.fst g π))
  have : SmoothOfRelativeDimension 1 (pullback g π ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst g π))
  have : GeometricallyConnected (pullback g π ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyConnected (pullback.fst g π))
  have := QuasiCompact.compactSpace_of_compactSpace (pullback g π ↘ Spec (.of K))
  have := quasiSeparatedSpace_of_quasiSeparated (pullback g π ↘ Spec (.of K))
  obtain ⟨L, h₀, h₁⟩ := InvertibleSheaf.exists_nonspecial_finrank_cohomology_zero_eq_one
    (k := K) (X := pullback g π)
  have hL : relativePicardRankOneNonspecialLocus π (T := Over.mk g)
      (QuotientGroup.mk (LineBundleClass.mk L)) = Set.univ :=
    (relativePicardRankOneNonspecialLocus_mk π (T := Over.mk g) L).trans
      (L.rankOneNonspecialLocus_eq_univ_of_field h₀ h₁)
  obtain ⟨e, -⟩ := exists_map_nonspecialDivisorClass_eq rD hd hL
  obtain ⟨y⟩ : Nonempty (Spec (.of K)) := inferInstance
  exact ⟨e.left y⟩

private theorem isAbelNonspecial_nonspecialDivisorSchemeι :
    IsAbelNonspecial π rD (nonspecialDivisorSchemeι rD) := by
  rw [isAbelNonspecial_iff]
  intro T a L h t
  have hloc : relativePicardRankOneNonspecialLocus π
      ((relativePicardPresheaf π).map a.op (nonspecialDivisorClass rD)) = Set.univ := by
    simp
  rw [map_nonspecialDivisorClass_eq_abelMap, h, relativePicardRankOneNonspecialLocus_mk] at hloc
  exact ((L.mem_rankOneNonspecialLocus_iff _ t).mp (hloc.ge (Set.mem_univ t))).2

private theorem bijective_appTop (T : Over (Spec (.of k))) :
    Function.Bijective (pullback.fst T.hom π).appTop := by
  have := SmoothOfRelativeDimension.smooth 1 π
  exact (π).appTop_pullback_fst_bijective_of_geometricallyReduced_of_geometricallyConnected T.hom

include hd in
/-- In degree the genus, the restriction of the Abel map to the open scheme of effective divisors
`E` with `h⁰(𝒪(E)) = 1` and `h¹(𝒪(E)) = 0` is an open immersion. -/
theorem isOpenImmersion_nonspecialDivisorSchemeι_comp_abelMorphismOfDegree :
    IsOpenImmersion (nonspecialDivisorSchemeι rD ≫ abelMorphismOfDegree π rD rP).left := by
  have := smoothOfRelativeDimension_nonspecialDivisorScheme rD
  have : Smooth (nonspecialDivisorScheme rD).hom := SmoothOfRelativeDimension.smooth d _
  have := (isAbelNonspecial_nonspecialDivisorSchemeι rD).smooth_comp_abelMorphismOfDegree_left rP
    bijective_appTop
  -- A nonspecial divisor of degree the genus is the only effective divisor in its class.
  have : Mono (nonspecialDivisorSchemeι rD ≫ abelMorphismOfDegree π rD rP) := by
    refine ⟨fun {T} a b h ↦ map_nonspecialDivisorClass_injective rD hd T ?_⟩
    rw [← Category.assoc, ← Category.assoc] at h
    simpa only [map_nonspecialDivisorClass_eq_abelMap] using
      abelMap_app_eq_of_comp_abelMorphismOfDegree_eq π rD rP bijective_appTop h
  exact .of_flat_of_mono _

/-- The nonspecial divisors are the full preimage of their image under the Abel map. -/
private theorem mem_range_nonspecialDivisorSchemeι {y : D.left}
    (hy : (abelMorphismOfDegree π rD rP).left y ∈
      Set.range (nonspecialDivisorSchemeι rD ≫ abelMorphismOfDegree π rD rP).left) :
    y ∈ Set.range (nonspecialDivisorSchemeι rD).left := by
  obtain ⟨w, hw⟩ := hy
  let A := abelMorphismOfDegree π rD rP
  let q := nonspecialDivisorSchemeι rD ≫ A
  let a := pullback.fst A q
  let b := pullback.snd A q
  obtain ⟨z, rfl, -⟩ := Scheme.exists_preimage_of_isPullback
    ((IsPullback.of_hasPullback A q).map (Over.forget _)) y w hw.symm
  have hab : a ≫ A = (b ≫ nonspecialDivisorSchemeι rD) ≫ A := by
    rw [Category.assoc]
    exact pullback.condition
  have h := congrArg (relativePicardRankOneNonspecialLocus π)
    (abelMap_app_eq_of_comp_abelMorphismOfDegree_eq π rD rP bijective_appTop hab)
  rw [relativePicardRankOneNonspecialLocus_abelMap_app_homEquiv,
    relativePicardRankOneNonspecialLocus_abelMap_app_homEquiv] at h
  exact h.ge ⟨b.left z, rfl⟩

include hd in
/-- **The Abel map of a curve is birational in degree the genus.** Let `C` be a smooth proper
geometrically connected curve of genus `g` over a field. The Abel map `Divᵍ ⟶ Picᵍ` is an
isomorphism over a dense open of `Picᵍ` with dense preimage. No rational point of `C` is
assumed. -/
theorem exists_isIso_morphismRestrict_abelMorphismOfDegree_genus :
    ∃ V : P.left.Opens, Dense (V : Set P.left) ∧
      Dense ((abelMorphismOfDegree π rD rP).left ⁻¹ᵁ V : Set D.left) ∧
      IsIso ((abelMorphismOfDegree π rD rP).left ∣_ V) := by
  let A := (abelMorphismOfDegree π rD rP).left
  let j := (nonspecialDivisorSchemeι rD).left
  let q := (nonspecialDivisorSchemeι rD ≫ abelMorphismOfDegree π rD rP).left
  have : IsOpenImmersion q :=
    isOpenImmersion_nonspecialDivisorSchemeι_comp_abelMorphismOfDegree rD rP hd
  have hpre : A ⁻¹ᵁ q.opensRange = j.opensRange := by
    refine le_antisymm (fun y hy ↦ mem_range_nonspecialDivisorSchemeι rD rP hy) ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  have := geometricallyIntegral_of_representableBy_relativeEffectiveCartierDegreeSubfunctor d
    (fun _ _ ↦ inferInstance) rD
  have : IsIntegral D.left := GeometricallyIntegral.isIntegral_of_subsingleton D.hom
  have := nonempty_nonspecialDivisorScheme rD hd
  have hdense : Dense (j.opensRange : Set D.left) :=
    j.opensRange.isOpen.dense (Set.range_nonempty j)
  have hsurj : Surjective A :=
    abelMorphismOfDegree_surjective_of_field k rD rP ((Scheme.genus_def k C).ge.trans hd.le)
  refine ⟨q.opensRange, ?_, by rwa [hpre], ?_⟩
  · refine (hsurj.surj.denseRange.dense_image A.continuous hdense).mono ?_
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, rfl⟩
  · exact A.isIso_morphismRestrict_of_isIso_comp j hpre.le
      (q.isIso_morphismRestrict_of_le_opensRange le_rfl)

include rD rP hd in
/-- The scheme of effective divisors of degree the genus `g` and the degree-`g` component of the
Picard scheme of a smooth proper geometrically connected curve are birational over the ground
field, through the Abel map. -/
theorem birationalOver_hom_of_representableBy_of_genus_eq : Scheme.BirationalOver D.hom P.hom := by
  obtain ⟨V, hV, hV', _⟩ := exists_isIso_morphismRestrict_abelMorphismOfDegree_genus rD rP hd
  have h := (abelMorphismOfDegree π rD rP).left.birationalOver_of_isIso_morphismRestrict P.hom
    V hV hV'
  rwa [Over.w] at h

include hd in
/-- If the degree-`g` component of the Picard scheme is separated, then the Abel map in degree the
genus is a modification: proper, and an isomorphism over a dense open with dense preimage. For the
chosen component `picardComponent` the separatedness follows from
`isProper_picardComponent_of_field` if moreover `Pic⁰` is representable, that is, if the curve has
`HasPicardComponent` in degree `0`. -/
theorem isModification_abelMorphismOfDegree_genus [IsSeparated P.hom] :
    IsModification (abelMorphismOfDegree π rD rP).left where
  toIsProper := by
    have := isProper_of_representableBy_relativeEffectiveCartierDegreeSubfunctor
      (f := π) _ (fun _ _ ↦ inferInstance) rD
    have : IsProper ((abelMorphismOfDegree π rD rP).left ≫ P.hom) := by
      rw [Over.w]
      infer_instance
    exact .of_comp _ P.hom
  exists_isIso_morphismRestrict := exists_isIso_morphismRestrict_abelMorphismOfDegree_genus rD rP hd

end TauCeti.AlgebraicGeometry
