/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Smooth.Nonspecial
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Curves.Nonspecial.Twist
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Geometry
import TauCeti.AlgebraicGeometry.Hilbert.Curve.Geometry
import TauCeti.AlgebraicGeometry.Hilbert.Curve.RelativeDivisor
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Divisor
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Locus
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

* `TauCeti.AlgebraicGeometry.exists_isIso_morphismRestrict_abelMorphismOfDegree_genus`: the Abel map
  is an isomorphism over a dense open with dense preimage.
* `TauCeti.AlgebraicGeometry.birationalOver_abelMorphismOfDegree_genus`: `Divᵍ` and `Picᵍ` are
  birational over the ground field.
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

/-- The open subset of the scheme of effective divisors of degree `d` over which the
universal divisor is nonspecial. -/
private noncomputable def nonspecialOpen : D.left.Opens :=
  ⟨relativePicardRankOneNonspecialLocus π
    ((abelMap π).app (op D) (ULift.up (rD.homEquiv (𝟙 D)).val)),
    isOpen_relativePicardRankOneNonspecialLocus _⟩

private theorem relativePicardRankOneNonspecialLocus_abelMap_app_homEquiv
    {T : Over (Spec (.of k))} (a : T ⟶ D) :
    relativePicardRankOneNonspecialLocus π
        ((abelMap π).app (op T) (ULift.up (rD.homEquiv a).val)) =
      a.left ⁻¹' (nonspecialOpen rD : Set D.left) := by
  rw [rD.homEquiv_eq a]
  exact (congrArg _ (relativePicardPresheaf_map_abelMap_app π a (rD.homEquiv (𝟙 D)).val).symm).trans
    (relativePicardRankOneNonspecialLocus_map π a _)

include hd in
private theorem nonspecialOpen_nonempty : (nonspecialOpen rD : Set D.left).Nonempty := by
  subst hd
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
  obtain ⟨E, hE, -⟩ :=
    existsUnique_abelMap_app_eq_of_relativePicardRankOneNonspecialLocus_eq_univ hL
  let e : Over.mk g ⟶ D := rD.homEquiv.symm E
  have he := relativePicardRankOneNonspecialLocus_abelMap_app_homEquiv rD e
  rw [Equiv.apply_symm_apply, hE, hL] at he
  obtain ⟨y⟩ : Nonempty (Spec (.of K)) := inferInstance
  exact ⟨e.left y, he.le (Set.mem_univ y)⟩

/-- The inclusion of the nonspecial open subscheme. -/
private noncomputable abbrev nonspecialι : Over.mk ((nonspecialOpen rD).ι ≫ D.hom) ⟶ D :=
  Over.homMk (nonspecialOpen rD).ι

private theorem isAbelNonspecial_nonspecialι : IsAbelNonspecial π rD (nonspecialι rD) := by
  rw [isAbelNonspecial_iff]
  intro T a L h t
  have hloc := relativePicardRankOneNonspecialLocus_abelMap_app_homEquiv rD (a ≫ nonspecialι rD)
  rw [h, relativePicardRankOneNonspecialLocus_mk] at hloc
  exact ((L.mem_rankOneNonspecialLocus_iff _ t).mp (hloc.ge (a.left t).property)).2

private theorem bijective_appTop (T : Over (Spec (.of k))) :
    Function.Bijective (pullback.fst T.hom π).appTop := by
  have := SmoothOfRelativeDimension.smooth 1 π
  have : IsIso (pullback.fst T.hom π).appTop :=
    (π).isIso_app_pullback_fst_of_geometricallyReduced_of_geometricallyConnected T.hom ⊤
  exact ConcreteCategory.bijective_of_isIso _

include hd in
private theorem mono_nonspecialι_comp : Mono (nonspecialι rD ≫ abelMorphismOfDegree π rD rP) := by
  subst hd
  refine ⟨fun {T} a b h ↦ ?_⟩
  rw [← Category.assoc, ← Category.assoc] at h
  have hab := abelMap_app_eq_of_comp_abelMorphismOfDegree_eq π rD rP bijective_appTop h
  have hb : relativePicardRankOneNonspecialLocus π ((abelMap π).app (op T)
      (ULift.up (rD.homEquiv (b ≫ nonspecialι rD)).val)) = Set.univ := by
    rw [relativePicardRankOneNonspecialLocus_abelMap_app_homEquiv]
    exact Set.eq_univ_of_forall fun t ↦ (b.left t).property
  have hD := rD.homEquiv.injective
    ((existsUnique_abelMap_app_eq_of_relativePicardRankOneNonspecialLocus_eq_univ hb).unique
      hab rfl)
  ext1
  exact (cancel_mono (nonspecialOpen rD).ι).mp (congrArg (·.left) hD)

include hd in
private theorem isOpenImmersion_nonspecialι_comp :
    IsOpenImmersion (nonspecialι rD ≫ abelMorphismOfDegree π rD rP).left := by
  have := SmoothOfRelativeDimension.smooth 1 π
  have := isProper_of_representableBy_relativeEffectiveCartierDegreeSubfunctor
    (f := π) _ (fun _ _ ↦ inferInstance) rD
  have : LocallyOfFiniteType (Over.mk ((nonspecialOpen rD).ι ≫ D.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType ((nonspecialOpen rD).ι ≫ D.hom))
  have : IsOpenImmersion (nonspecialι rD).left := inferInstanceAs
    (IsOpenImmersion (nonspecialOpen rD).ι)
  have := (isAbelNonspecial_nonspecialι rD).smooth_comp_abelMorphismOfDegree_left rP
    bijective_appTop
  have := mono_nonspecialι_comp rD rP hd
  exact .of_flat_of_mono _

/-- The nonspecial divisors are the full preimage of their image under the Abel map. -/
private theorem abelMorphismOfDegree_preimage_range {y : D.left}
    (hy : (abelMorphismOfDegree π rD rP).left y ∈
      Set.range (nonspecialι rD ≫ abelMorphismOfDegree π rD rP).left) : y ∈ nonspecialOpen rD := by
  obtain ⟨w, hw⟩ := hy
  let A := abelMorphismOfDegree π rD rP
  let q := nonspecialι rD ≫ A
  obtain ⟨z, hzy, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := A.left) (g := q.left) y w
    hw.symm
  let T : Over (Spec (.of k)) := Over.mk (pullback.fst A.left q.left ≫ D.hom)
  let a : T ⟶ D := Over.homMk (pullback.fst A.left q.left)
  let b : T ⟶ Over.mk ((nonspecialOpen rD).ι ≫ D.hom) := Over.homMk (pullback.snd A.left q.left) (by
    rw [← Over.w q, ← pullback.condition_assoc, Over.w A]
    rfl)
  have hab : a ≫ A = (b ≫ nonspecialι rD) ≫ A := by
    rw [Category.assoc]
    ext1
    exact pullback.condition
  have h := congrArg (relativePicardRankOneNonspecialLocus π)
    (abelMap_app_eq_of_comp_abelMorphismOfDegree_eq π rD rP bijective_appTop hab)
  rw [relativePicardRankOneNonspecialLocus_abelMap_app_homEquiv,
    relativePicardRankOneNonspecialLocus_abelMap_app_homEquiv] at h
  have hz : a.left z = y := hzy
  exact hz ▸ h.ge (b.left z).property

include rD in
private theorem irreducibleSpace_left : IrreducibleSpace D.left := by
  let := Hilbert.isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper π d
  have := Hilbert.geometricallyIntegral_reprX_hilbertFunctor_of_isProper π d
  have : IsIntegral (hilbertFunctor π d).reprX.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (hilbertFunctor π d).reprX.hom
  let e := (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert π d).uniqueUpToIso rD
  have : IsIntegral D.left := .of_isIso e.hom.left
  infer_instance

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
  let q := (nonspecialι rD ≫ abelMorphismOfDegree π rD rP).left
  have : IsOpenImmersion q := isOpenImmersion_nonspecialι_comp rD rP hd
  have hq : (nonspecialOpen rD).ι ≫ A = q := rfl
  have hpre : A ⁻¹ᵁ q.opensRange = nonspecialOpen rD := by
    refine le_antisymm (fun y hy ↦ abelMorphismOfDegree_preimage_range rD rP hy) fun y hy ↦ ?_
    exact ⟨⟨y, hy⟩, rfl⟩
  have := irreducibleSpace_left rD
  have hdense : Dense (nonspecialOpen rD : Set D.left) :=
    (nonspecialOpen rD).isOpen.dense (nonspecialOpen_nonempty rD hd)
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  have hsurj : Surjective A := abelMorphismOfDegree_surjective π rD rP fun K _ _ g ↦
    (finrank_cohomology_trivial_pullback k K g 1).le.trans ((Scheme.genus_def k C).ge.trans hd.le)
  refine ⟨q.opensRange, ?_, by rwa [hpre], ?_⟩
  · refine (hsurj.surj.denseRange.dense_image A.continuous hdense).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  · have hι : IsOpenImmersion ((A ⁻¹ᵁ q.opensRange).ι ≫ A) := by
      rw [hpre, hq]
      infer_instance
    rw [← morphismRestrict_ι] at hι
    have : IsOpenImmersion (A ∣_ q.opensRange) := .of_comp _ q.opensRange.ι
    exact (isIso_iff_isOpenImmersion_and_surjective _).mpr
      ⟨inferInstance, IsZariskiLocalAtTarget.restrict hsurj _⟩

include rD rP hd in
/-- The scheme of effective divisors of degree the genus `g` and the degree-`g` component of the
Picard scheme of a smooth proper geometrically connected curve are birational over the ground
field, through the Abel map. -/
theorem birationalOver_abelMorphismOfDegree_genus : Scheme.BirationalOver D.hom P.hom := by
  obtain ⟨V, hV, hV', _⟩ := exists_isIso_morphismRestrict_abelMorphismOfDegree_genus rD rP hd
  have h := (abelMorphismOfDegree π rD rP).left.birationalOver_of_isIso_morphismRestrict P.hom
    V hV hV'
  rwa [Over.w] at h

include hd in
/-- If the degree-`g` component of the Picard scheme is separated, then the Abel map in degree the
genus is a modification: proper, and an isomorphism over a dense open with dense preimage. For the
chosen component `picardComponent` the separatedness follows from
`isProper_picardComponent_of_field`. -/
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
