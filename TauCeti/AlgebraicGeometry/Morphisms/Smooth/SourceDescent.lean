/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent
import TauCeti.RingTheory.Finiteness.FiniteProjectiveDescent
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Smoothness along flat surjections on the source

Smoothness can be checked after a flat surjective presentation of the source. This supports
smooth quotient constructions and complements descent after base change on the target.

The resulting morphism must be locally of finite presentation; over a field, local finite
type suffices. These finiteness hypotheses do not descend along arbitrary flat surjections
without additional covering hypotheses. The covering morphism itself need not be locally
finitely presented or quasi-compact.

## Main results

* `AlgebraicGeometry.Smooth.of_comp_surjective`: smoothness descends along a flat surjection
  on the source when the resulting morphism is locally of finite presentation.
* `Algebra.Smooth.of_smooth_of_faithfullyFlat`: a finitely presented algebra is smooth if a
  faithfully flat algebra over it is smooth over the base.
* `Algebra.Smooth.of_finite_of_faithfullyFlat`: an algebra of finite type is smooth if a finite
  faithfully flat algebra over it is smooth over the base.
* `AlgHom.smooth_range_of_faithfullyFlat`: over a Noetherian ring, the range of an algebra map from
  an algebra of finite type into a smooth algebra is smooth if the target is faithfully flat over
  it.
* `AlgebraicGeometry.SmoothOfRelativeDimension.of_comp_locallyQuasiFinite_flat_surjective`:
  smoothness of prescribed relative dimension descends along a locally quasi-finite flat
  surjection when the resulting morphism is locally of finite presentation.
* `AlgebraicGeometry.Scheme.Hom.preimage_smoothLocus_eq_smoothLocus_comp`: the smooth locus of
  `p ≫ f` is the preimage of the smooth locus of `f`, for `p` smooth and `f` locally of finite
  presentation.
* `AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_iff_of_smooth`: smooth points of two morphisms
  locally of finite presentation correspond along a scheme smooth over both sources, compatibly
  with an étale morphism between the targets.

## References

* The Stacks Project, Tags 05AX and 05B5.
-/

public section

open CategoryTheory Limits

universe u v w

namespace AlgebraicGeometry

private theorem smooth_pullback_snd_comp {X' X S T : Scheme.{u}}
    (u : X' ⟶ X) (f : X ⟶ S) (g : T ⟶ S) [Smooth (u ≫ f)] :
    Smooth (pullback.snd u (pullback.fst f g) ≫ pullback.snd f g) := by
  rw [← pullbackRightPullbackFstIso_hom_snd]
  infer_instance

/-- Smoothness over a field descends through any flat surjection on the source, provided
that the target morphism is locally of finite type. -/
private theorem Smooth.of_comp_surjective_of_field {K : Type u} [Field K] {X' X : Scheme.{u}}
    (u : X' ⟶ X) (f : X ⟶ Spec (.of K)) [Flat u] [Surjective u]
    [LocallyOfFiniteType f] [Smooth (u ≫ f)] : Smooth f := by
  -- Keep the induction hypothesis from becoming a local Smooth instance.
  change id (Smooth f)
  wlog hK : IsAlgClosed K generalizing K X X' with H
  · let g : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    have := smooth_pullback_snd_comp u f g
    have hsnd := H (pullback.snd u (pullback.fst f g)) (pullback.snd f g)
      (AlgebraicClosure.isAlgClosed K)
    exact MorphismProperty.of_pullback_snd_of_descendsAlong
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hsnd
  -- Over an algebraically closed field, regular stalks characterize smoothness.
  have : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) := fun x ↦ by
    obtain ⟨x', rfl⟩ := u.surjective x
    have : IsRegularLocalRing (X'.presheaf.stalk x') :=
      TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (u ≫ f) x'
    exact u.isRegularLocalRing_stalk_of_flat x'
  exact f.smooth_of_isRegularLocalRing_stalk

/-- Smoothness of a locally finitely presented morphism descends through any flat surjection
on its source. The covering morphism need not be quasi-compact or locally finitely presented. -/
theorem Smooth.of_comp_surjective {X' X S : Scheme.{u}} (u : X' ⟶ X) (f : X ⟶ S)
    [Flat u] [Surjective u] [LocallyOfFinitePresentation f] [Smooth (u ≫ f)] : Smooth f := by
  have : Flat f := Flat.of_comp_surjective u f
  refine Smooth.of_smooth_fiberToSpecResidueField f fun s ↦ ?_
  -- Unfold the named fibre so pullback instances can see its projection maps.
  dsimp only [Scheme.Hom.fiber, Scheme.Hom.fiberToSpecResidueField]
  let g := S.fromSpecResidueField s
  have := smooth_pullback_snd_comp u f g
  exact Smooth.of_comp_surjective_of_field (K := S.residueField s)
    (pullback.snd u (pullback.fst f g)) (pullback.snd f g)

/-- Smoothness descends along a faithfully flat ring homomorphism, for rings in one universe. This
is `AlgebraicGeometry.Smooth.of_comp_surjective` for affine schemes. -/
private theorem smooth_of_smooth_comp_of_faithfullyFlat {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] {f : R →+* A} {g : A →+* B} (hf : f.FinitePresentation) (hg : g.FaithfullyFlat)
    (hgf : (g.comp f).Smooth) : f.Smooth := by
  have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom f)) :=
    HasRingHomProperty.Spec_iff.mpr hf
  have hg' := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom g)).mpr hg
  have : Flat (Spec.map (CommRingCat.ofHom g)) := hg'.1
  have : Surjective (Spec.map (CommRingCat.ofHom g)) := hg'.2
  have : Smooth (Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact HasRingHomProperty.Spec_iff.mpr hgf
  exact HasRingHomProperty.Spec_iff.mp <|
    Smooth.of_comp_surjective (Spec.map (CommRingCat.ofHom g)) (Spec.map (CommRingCat.ofHom f))

/-- **Smoothness descends along a faithfully flat extension of the algebra.** Let `A` be a finitely
presented `R`-algebra and `B` a faithfully flat `A`-algebra. If `B` is smooth over `R`, then so is
`A`. Neither smoothness nor finite presentation of `B` over `A` is needed. -/
theorem _root_.Algebra.Smooth.of_smooth_of_faithfullyFlat (R : Type u) (A : Type v) (B : Type w)
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] [Algebra.FinitePresentation R A] [Algebra.Smooth R B]
    [Module.FaithfullyFlat A B] : Algebra.Smooth R A := by
  -- Schemes need rings in one universe, so the maps are lifted to a common one.
  let f : ULift.{max v w} R →+* ULift.{max u w} A := (algebraMap R A).ulift
  let g : ULift.{max u w} A →+* ULift.{max u v} B := (algebraMap A B).ulift
  have hf : f.FinitePresentation := .comp (.of_bijective ULift.ringEquiv.symm.bijective) <|
    .comp (RingHom.finitePresentation_algebraMap.mpr inferInstance)
      (.of_bijective ULift.ringEquiv.bijective)
  have hg : g.FaithfullyFlat := .comp (.comp (.of_bijective ULift.ringEquiv.bijective)
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance))
      (.of_bijective ULift.ringEquiv.symm.bijective)
  have hgf : g.comp f = (algebraMap R B).ulift := by
    ext x
    simp [f, g, ← IsScalarTower.algebraMap_apply]
  have h : (g.comp f).Smooth := hgf ▸ ((RingHom.Smooth.of_bijective
    ULift.ringEquiv.bijective).comp (RingHom.smooth_algebraMap.mpr inferInstance)).comp
      (.of_bijective ULift.ringEquiv.symm.bijective)
  rw [← RingHom.smooth_algebraMap, ← RingHom.comp_ulift_eq (algebraMap R A)]
  exact ((RingHom.Smooth.of_bijective ULift.ringEquiv.symm.bijective).comp
    (smooth_of_smooth_comp_of_faithfullyFlat hf hg h)).comp
      (.of_bijective ULift.ringEquiv.bijective)

/-- **Smoothness descends along finite faithfully flat extensions of the algebra.** Let `A` be an
`R`-algebra of finite type and `B` a finite faithfully flat `A`-algebra. If `B` is smooth over `R`,
then so is `A`. Here the finite presentation of `A` follows from that of `B`. -/
theorem _root_.Algebra.Smooth.of_finite_of_faithfullyFlat (R : Type u) (A : Type v) (B : Type w)
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] [Algebra.FiniteType R A] [Algebra.Smooth R B] [Module.Finite A B]
    [Module.FaithfullyFlat A B] : Algebra.Smooth R A := by
  have : Algebra.FinitePresentation A B := .of_restrict_scalars_finitePresentation R A B
  have : Module.FinitePresentation A B := .of_finite_of_finitePresentation A B
  have : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  have : Algebra.FinitePresentation R A := .of_finite_projective_of_faithfullyFlat (B := B)
  exact .of_smooth_of_faithfullyFlat R A B

/-- **The range of an algebra map into a smooth algebra is smooth if the target is faithfully flat
over it.** Here the source is of finite type over a Noetherian ring. -/
theorem _root_.AlgHom.smooth_range_of_faithfullyFlat {k : Type u} {A : Type v} {B : Type w}
    [CommRing k] [IsNoetherianRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra.FiniteType k A] [Algebra.Smooth k B] (f : A →ₐ[k] B)
    [Module.FaithfullyFlat f.range B] : Algebra.Smooth k f.range := by
  have : Algebra.FiniteType k f.range := .of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : Algebra.FinitePresentation k f.range :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact .of_smooth_of_faithfullyFlat k f.range B

/-- A locally finitely presented morphism is smooth of relative dimension `d` if its composite
with a flat surjective locally quasi-finite morphism is smooth of relative dimension `d`. -/
theorem SmoothOfRelativeDimension.of_comp_locallyQuasiFinite_flat_surjective {d : ℕ}
    {Y X S : Scheme.{u}} (p : Y ⟶ X) (f : X ⟶ S)
    [LocallyQuasiFinite p] [Flat p] [Surjective p] [LocallyOfFinitePresentation f]
    [SmoothOfRelativeDimension d (p ≫ f)] : SmoothOfRelativeDimension d f := by
  have : Smooth (p ≫ f) := SmoothOfRelativeDimension.smooth d (p ≫ f)
  have : Smooth f := Smooth.of_comp_surjective p f
  refine IsZariskiLocalAtSource.of_forall_exists_ι_comp fun x ↦ ?_
  obtain ⟨V, n, hx, hn⟩ := f.exists_smoothOfRelativeDimension_ι_comp_of_smooth x
  have : Surjective (p ∣_ V) := IsZariskiLocalAtTarget.restrict ‹Surjective p› V
  have : SmoothOfRelativeDimension d ((p ∣_ V) ≫ V.ι ≫ f) := by
    rw [morphismRestrict_ι_assoc]
    exact IsZariskiLocalAtSource.comp ‹SmoothOfRelativeDimension d (p ≫ f)› (p ⁻¹ᵁ V).ι
  have hdn : d = n :=
    (p ∣_ V).relativeDimension_eq_of_comp_locallyQuasiFinite_flat_surjective (V.ι ≫ f) ⟨x, hx⟩
  exact ⟨V, hx, hdn.symm ▸ hn⟩

namespace Scheme.Hom

variable {Y X S : Scheme.{u}} (p : Y ⟶ X) (f : X ⟶ S)

/-- For `p` flat and `f` and `p ≫ f` locally of finite presentation, the image under `p` of a smooth
point of `p ≫ f` is a smooth point of `f`. -/
theorem smoothLocus_comp_le_preimage_smoothLocus [Flat p] [LocallyOfFinitePresentation (p ≫ f)]
    [LocallyOfFinitePresentation f] : (p ≫ f).smoothLocus ≤ p ⁻¹ᵁ f.smoothLocus := by
  have := locallyOfFinitePresentation_of_comp p f
  let W := (p ≫ f).smoothLocus
  -- the image `V` of the smooth locus `W` is open, and `W ⟶ V` is flat and surjective
  let V : X.Opens := ⟨p '' W, p.isOpenMap _ W.isOpen⟩
  have hWV : W ≤ p ⁻¹ᵁ V := Set.subset_preimage_image p W
  have : Surjective (p.resLE V W hWV) := ⟨by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, Subtype.ext (p.coe_resLE_apply hWV ⟨x, hx⟩)⟩⟩
  have : Smooth (p.resLE V W hWV ≫ V.ι ≫ f) := by
    rw [resLE_comp_ι_assoc]
    infer_instance
  have hV := (smooth_ι_comp_iff_le_smoothLocus f V).mp
    (Smooth.of_comp_surjective (p.resLE V W hWV) _)
  exact fun x hx ↦ hV (hWV hx)

/-- The smooth locus of `p ≫ f` is the preimage under `p` of the smooth locus of `f`, for `p` smooth
and `f` locally of finite presentation. For an open immersion `p` this is
`AlgebraicGeometry.Scheme.Hom.preimage_smoothLocus_eq`. -/
theorem preimage_smoothLocus_eq_smoothLocus_comp [Smooth p] [LocallyOfFinitePresentation f] :
    p ⁻¹ᵁ f.smoothLocus = (p ≫ f).smoothLocus := by
  refine le_antisymm ?_ (p.smoothLocus_comp_le_preimage_smoothLocus f)
  simpa only [p.smoothLocus_eq_top, top_inf_eq] using
    p.smoothLocus_inf_preimage_smoothLocus_le_smoothLocus_comp f

/-- Let `f : X ⟶ S` and `g : Y ⟶ T` be locally of finite presentation, let `b : T ⟶ S` be étale, and
let `e : U ⟶ X` and `c : U ⟶ Y` be smooth and compatible with the morphisms to `S`. For a point `u`
of `U`, the image `e u` is a smooth point of `f` exactly when `c u` is a smooth point of `g`. -/
theorem mem_smoothLocus_iff_of_smooth {U T : Scheme.{u}} [LocallyOfFinitePresentation f]
    (g : Y ⟶ T) [LocallyOfFinitePresentation g] (b : T ⟶ S) [Etale b] (e : U ⟶ X) [Smooth e]
    (c : U ⟶ Y) [Smooth c] (h : c ≫ g ≫ b = e ≫ f) (u : U) :
    e u ∈ f.smoothLocus ↔ c u ∈ g.smoothLocus := by
  rw [← g.smoothLocus_comp_of_etale b, ← mem_preimage, ← mem_preimage,
    preimage_smoothLocus_eq_smoothLocus_comp, preimage_smoothLocus_eq_smoothLocus_comp]
  simp only [h]

end Scheme.Hom

end AlgebraicGeometry
