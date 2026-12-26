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
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Geometry
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.LinearEquivalence
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Surjective
import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Representability
import TauCeti.AlgebraicGeometry.PicardFunctor.FinitePresentation

/-!
# The Abel map is birational in degree the genus

Let `C` be a smooth proper geometrically connected curve of genus `g` over a field, and let `D` and
`P` represent the functors `Divᵍ` and `Picᵍ`. The effective divisors `E` of degree `g` with
`h⁰(𝒪(E)) = 1` and `h¹(𝒪(E)) = 0` form a nonempty open subscheme `U` of the irreducible scheme `D`
(`nonempty_rankOneNonspecialDivisorScheme`). On `U` the Abel map is smooth, since `h¹` vanishes, and
a monomorphism, since `E` is the only effective divisor in its class. So `U ⟶ P` is an open
immersion. Its image is dense because the Abel map is surjective in degree `g`, and `U` is the full
preimage of its image.

## Main results

* `isOpenImmersion_rankOneNonspecialDivisorSchemeι_comp_abelMorphismOfDegree`: the Abel map
  restricts to an open immersion on `U`.
* `TauCeti.AlgebraicGeometry.exists_isIso_morphismRestrict_abelMorphismOfDegree_of_genus_eq`: the
  Abel map is an isomorphism over a dense open with dense preimage.
* `TauCeti.AlgebraicGeometry.birationalOver_of_representableBy_of_genus_eq`: any schemes
  representing `Divᵍ` and `Picᵍ` are birational over the ground field.
* `TauCeti.AlgebraicGeometry.isModification_abelMorphismOfDegree_of_genus_eq`: the Abel map is a
  modification.
* `TauCeti.AlgebraicGeometry.isModification_abelJacobiMorphismOfDegree_of_genus_eq`: for a pointed
  curve, the normalized map `E ↦ 𝒪(E - g • x₀)` to the Jacobian is a modification.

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

private theorem isAbelNonspecial_rankOneNonspecialDivisorSchemeι :
    IsAbelNonspecial π rD (rankOneNonspecialDivisorSchemeι rD) := by
  rw [isAbelNonspecial_iff]
  intro T a L h t
  have hloc : relativePicardRankOneNonspecialLocus π
      ((relativePicardPresheaf π).map a.op (rankOneNonspecialDivisorClass rD)) = Set.univ := by
    simp
  rw [map_rankOneNonspecialDivisorClass_eq_abelMap, h,
    relativePicardRankOneNonspecialLocus_mk] at hloc
  exact ((L.mem_rankOneNonspecialLocus_iff _ t).mp (hloc.ge (Set.mem_univ t))).2

private theorem bijective_appTop (T : Over (Spec (.of k))) :
    Function.Bijective (pullback.fst T.hom π).appTop := by
  have := SmoothOfRelativeDimension.smooth 1 π
  exact (π).appTop_pullback_fst_bijective_of_geometricallyReduced_of_geometricallyConnected T.hom

include hd in
/-- For a smooth proper geometrically connected curve over a field, in degree the genus, the
restriction of the Abel map to the open scheme of effective divisors `E` with `h⁰(𝒪(E)) = 1` and
`h¹(𝒪(E)) = 0` is an open immersion. -/
theorem isOpenImmersion_rankOneNonspecialDivisorSchemeι_comp_abelMorphismOfDegree :
    IsOpenImmersion (rankOneNonspecialDivisorSchemeι rD ≫ abelMorphismOfDegree π rD rP).left := by
  have := smoothOfRelativeDimension_rankOneNonspecialDivisorScheme rD
  have : Smooth (rankOneNonspecialDivisorScheme rD).hom := SmoothOfRelativeDimension.smooth d _
  have := (isAbelNonspecial_rankOneNonspecialDivisorSchemeι
    rD).smooth_comp_abelMorphismOfDegree_left rP bijective_appTop
  -- A rank-one nonspecial divisor of degree the genus is the only effective divisor in its class.
  have : Mono (rankOneNonspecialDivisorSchemeι rD ≫ abelMorphismOfDegree π rD rP) := by
    refine ⟨fun {T} a b h ↦ map_rankOneNonspecialDivisorClass_injective rD hd T ?_⟩
    rw [← Category.assoc, ← Category.assoc] at h
    simpa only [map_rankOneNonspecialDivisorClass_eq_abelMap] using
      abelMap_app_eq_of_comp_abelMorphismOfDegree_eq π rD rP bijective_appTop h
  exact .of_flat_of_mono _

/-- The rank-one nonspecial divisors are the full preimage of their image under the Abel map. -/
private theorem mem_range_rankOneNonspecialDivisorSchemeι {y : D.left}
    (hy : (abelMorphismOfDegree π rD rP).left y ∈
      Set.range (rankOneNonspecialDivisorSchemeι rD ≫ abelMorphismOfDegree π rD rP).left) :
    y ∈ Set.range (rankOneNonspecialDivisorSchemeι rD).left := by
  obtain ⟨w, hw⟩ := hy
  let A := abelMorphismOfDegree π rD rP
  let q := rankOneNonspecialDivisorSchemeι rD ≫ A
  let a := pullback.fst A q
  let b := pullback.snd A q
  obtain ⟨z, rfl, -⟩ := Scheme.exists_preimage_of_isPullback
    ((IsPullback.of_hasPullback A q).map (Over.forget _)) y w hw.symm
  have hab : a ≫ A = (b ≫ rankOneNonspecialDivisorSchemeι rD) ≫ A := by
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
theorem exists_isIso_morphismRestrict_abelMorphismOfDegree_of_genus_eq :
    ∃ V : P.left.Opens, Dense (V : Set P.left) ∧
      Dense ((abelMorphismOfDegree π rD rP).left ⁻¹ᵁ V : Set D.left) ∧
      IsIso ((abelMorphismOfDegree π rD rP).left ∣_ V) := by
  let A := (abelMorphismOfDegree π rD rP).left
  let j := (rankOneNonspecialDivisorSchemeι rD).left
  let q := (rankOneNonspecialDivisorSchemeι rD ≫ abelMorphismOfDegree π rD rP).left
  have : IsOpenImmersion q :=
    isOpenImmersion_rankOneNonspecialDivisorSchemeι_comp_abelMorphismOfDegree rD rP hd
  have hpre : A ⁻¹ᵁ q.opensRange = j.opensRange := by
    refine le_antisymm (fun y hy ↦ mem_range_rankOneNonspecialDivisorSchemeι rD rP hy) ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  have := geometricallyIntegral_of_representableBy_relativeEffectiveCartierDegreeSubfunctor d
    (fun _ _ ↦ inferInstance) rD
  have : IsIntegral D.left := GeometricallyIntegral.isIntegral_of_subsingleton D.hom
  have := nonempty_rankOneNonspecialDivisorScheme rD hd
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
/-- Let `C` be a smooth proper geometrically connected curve of genus `g` over a field. Any scheme
representing the effective divisors of degree `g` on `C` and any scheme representing the degree-`g`
part of the Picard functor of `C` are birational over the ground field. The Abel map itself is an
isomorphism over a dense open by `exists_isIso_morphismRestrict_abelMorphismOfDegree_of_genus_eq`.
-/
theorem birationalOver_of_representableBy_of_genus_eq : Scheme.BirationalOver D.hom P.hom := by
  obtain ⟨V, hV, hV', _⟩ := exists_isIso_morphismRestrict_abelMorphismOfDegree_of_genus_eq rD rP hd
  have h := (abelMorphismOfDegree π rD rP).left.birationalOver_of_isIso_morphismRestrict P.hom
    V hV hV'
  rwa [Over.w] at h

include hd in
/-- **The Abel map of a curve is a modification in degree the genus.** Let `C` be a smooth proper
geometrically connected curve of genus `g` over a field. The Abel map `Divᵍ ⟶ Picᵍ` is proper, and
an isomorphism over a dense open of `Picᵍ` with dense preimage. No rational point of `C` is
assumed. -/
theorem isModification_abelMorphismOfDegree_of_genus_eq :
    IsModification (abelMorphismOfDegree π rD rP).left where
  toIsProper := by
    -- `Divᵍ` is proper over the field, and `Picᵍ` is separated, being isomorphic to the projective
    -- scheme `picardComponent`.
    have : IsProper (picardComponent π d).hom := isProper_picardComponent_of_field π d
    have : IsSeparated P.hom := by
      rw [← Over.w (rP.uniqueUpToIso (picardComponentRepresentableBy π d)).hom]
      infer_instance
    have := isProper_of_representableBy_relativeEffectiveCartierDegreeSubfunctor
      (f := π) _ (fun _ _ ↦ inferInstance) rD
    have : IsProper ((abelMorphismOfDegree π rD rP).left ≫ P.hom) := by
      rw [Over.w]
      infer_instance
    exact .of_comp _ P.hom
  exists_isIso_morphismRestrict :=
    exists_isIso_morphismRestrict_abelMorphismOfDegree_of_genus_eq rD rP hd

/-- For a pointed smooth proper geometrically connected curve of genus `g` over a field, with
Jacobian `J`, the normalized Abel–Jacobi map `E ↦ 𝒪(E - g • x₀)` from effective divisors of
degree `g` to `J` is a modification: proper, and an isomorphism over a dense open of `J` with
dense preimage. -/
theorem isModification_abelJacobiMorphismOfDegree_of_genus_eq {x₀ : Spec (.of k) ⟶ C}
    (hx₀ : x₀ ≫ π = 𝟙 _) {J : Over (Spec (.of k))}
    (hPic : ((relativePicardDegreeZeroFppfSheaf π).obj ⋙ forget AddCommGrpCat).RepresentableBy J)
    (hd : C.genus k = d) :
    IsModification (abelJacobiMorphismOfDegree π hx₀ hPic rD).left := by
  rw [← abelMorphismOfDegree_relativePicardDegreeRepresentableByOfBasePoint]
  exact isModification_abelMorphismOfDegree_of_genus_eq rD _ hd

end TauCeti.AlgebraicGeometry
