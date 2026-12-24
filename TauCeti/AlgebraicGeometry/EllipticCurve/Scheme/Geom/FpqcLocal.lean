/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GroupLaw
import TauCeti.CategoryTheory.Monoidal.Grp.Translation.BaseChange

/-!
# Pointed schemes which are elliptic curves on a cover

Let `π : X ⟶ S` be a morphism of schemes with a section `s`. If the base change of `X` along an fpqc
cover of `S` is an elliptic curve, then `X` is an elliptic curve with origin `s`: it has a pointed
Weierstrass atlas for the Zariski topology of `S`. No descent datum has to be given, since `X`
provides the canonical one. The origin of the elliptic curve on the cover need not lie over `s`,
because a translation moves it there. The same holds for a base change along the members of an open
cover or of an fppf cover.

This is the way to recognise an elliptic curve whose total space is already constructed, such as the
quotient of an elliptic curve by a finite subgroup, from a rigidification which exists only on a
flat cover.

## Main results

* `TauCeti.AlgebraicGeometry.nonempty_pointedWeierstrassAtlas_of_openCover`: the case of an open
  cover.
* `TauCeti.AlgebraicGeometry.nonempty_pointedWeierstrassAtlas_of_isFpqcCover`: the case of a single
  fpqc cover.
* `TauCeti.AlgebraicGeometry.nonempty_pointedWeierstrassAtlas_of_fppfCover`: the case of a family of
  morphisms covering `S` for the fppf topology.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2 and 4.7.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry

variable {S X : Scheme.{u}} {π : X ⟶ S} {s : S ⟶ X}

variable {S' : Scheme.{u}} {p : S' ⟶ S}

/-- If an elliptic curve `E` is a base change of a scheme `X` with a section `s`, then the
projection to `X` can be changed by a translation of `E` so that the origin of `E` lies over
`s`. -/
theorem EllipticCurveGeom.exists_isPullback_and_zero_comp_eq (E : EllipticCurveGeom S')
    {g : E.carrier ⟶ X} (H : IsPullback g E.structureMap π p) (hs : s ≫ π = 𝟙 S) :
    ∃ g' : E.carrier ⟶ X, IsPullback g' E.structureMap π p ∧ E.zero ≫ g' = p ≫ s := by
  let P : 𝟙_ (Over S') ⟶ Over.mk E.structureMap :=
    Over.homMk (H.lift (p ≫ s) (𝟙 S') (by simp [hs])) (H.lift_snd _ _ _)
  let t := leftTranslation P
  have ht : t.hom.left ≫ E.structureMap = E.structureMap := Over.w t.hom
  refine ⟨t.hom.left ≫ g, ?_, ?_⟩
  · have ht' : IsPullback t.hom.left E.structureMap E.structureMap (𝟙 S') :=
      .of_horiz_isIso ⟨ht.trans (Category.comp_id _).symm⟩
    simpa only [Category.id_comp] using ht'.paste_horiz H
  · have hP := congrArg Over.Hom.left (one_comp_leftTranslation_hom P)
    rw [Over.comp_left, EllipticCurveGeom.hom_one_left] at hP
    rw [← Category.assoc]
    refine Eq.trans (congrArg (· ≫ g) ((congrArg (· ≫ t.hom.left)
      (Category.id_comp E.zero).symm).trans hP)) (H.lift_fst _ _ _)

/-- A pointed scheme over `S` whose restriction to each member of an open cover of `S` is an
elliptic curve has a pointed Weierstrass atlas. -/
theorem nonempty_pointedWeierstrassAtlas_of_openCover (hs : s ≫ π = 𝟙 S) (𝒰 : S.OpenCover)
    (h : ∀ i, ∃ (E : EllipticCurveGeom (𝒰.X i)) (g : E.carrier ⟶ X),
      IsPullback g E.structureMap π (𝒰.f i)) :
    Nonempty (PointedWeierstrassAtlas π s) := by
  replace h (i) := let ⟨E, _, H⟩ := h i; Exists.intro E (E.exists_isPullback_and_zero_comp_eq H hs)
  choose E g H h₀ using fun x : S ↦ h (𝒰.idx x)
  let A (x : S) := (E x).localModel.some
  choose y hy using fun x : S ↦ 𝒰.covers x
  choose i z hz using fun x : S ↦ (A x).covers (y x)
  let c (x : S) := (A x).chart (i x)
  exact ⟨{
    index := S
    chart x :=
      { c x with
        baseMap := (c x).baseMap ≫ 𝒰.f (𝒰.idx x)
        baseMap_open := inferInstance
        toTotal := (c x).toTotal ≫ g x
        isPullback := (c x).isPullback.paste_horiz (H x)
        pulledZero_toTotal := by
          rw [(c x).pulledZero_toTotal_assoc, h₀, Category.assoc] }
    covers x := ⟨x, z x, by
      change (𝒰.f (𝒰.idx x)) ((c x).baseMap (z x)) = x
      rw [hz, hy]⟩ }⟩

open DescentDatum in
/-- **Elliptic curves are recognised on fpqc covers.** If the base change of a scheme `X` over `S`
with a section `s` along an fpqc cover `p : S' ⟶ S` is an elliptic curve `E`, then `(X, s)` has a
pointed Weierstrass atlas over `S`. The origin of `E` need not lie over `s`. -/
theorem nonempty_pointedWeierstrassAtlas_of_isFpqcCover [IsFpqcCover p] (hs : s ≫ π = 𝟙 S)
    (E : EllipticCurveGeom S') {g : E.carrier ⟶ X} (H : IsPullback g E.structureMap π p) :
    Nonempty (PointedWeierstrassAtlas π s) := by
  obtain ⟨g, H, h₀⟩ := E.exists_isPullback_and_zero_comp_eq H hs
  -- `E` carries the canonical descent datum of the base change of `X`
  let e : Over.mk E.structureMap ≅ (Over.pullback p).obj (Over.mk π) :=
    Over.isoMk H.isoPullback H.isoPullback_hom_snd
  let D := transport e (baseChange p (Over.mk π))
  let t : Hom D (baseChange p (Over.mk π)) := transportHom e _
  have ht : t.hom = e.hom := transportHom_hom _ _
  have : IsIso t.hom := ht ▸ inferInstance
  have ht₁ : t.hom.left ≫ pullback.fst π p = g := by rw [ht]; exact H.isoPullback_hom_fst
  have ht₂ : t.hom.left ≫ pullback.snd π p = E.structureMap := by
    rw [ht]; exact H.isoPullback_hom_snd
  obtain ⟨E₀, f, hf, -⟩ := E.exists_baseChange_hom_isIso D (by
    rw [← cancel_mono t.hom.left, t.smul_comp]
    refine pullback.hom_ext ?_ ?_
    · refine (baseChange_smul_fst ..).trans ?_
      simp only [Category.assoc, Over.mk_hom, ht₁, h₀, pullback.condition_assoc]
    · refine (baseChange_smul_snd ..).trans ?_
      simp only [Category.assoc, Over.mk_hom, ht₂, E.zero_comp, Category.comp_id])
  let i : Over.mk E₀.structureMap ≅ Over.mk π := f.descendIso t.inv
  have hi : IsPullback i.hom.left E₀.structureMap π (𝟙 S) :=
    .of_horiz_isIso ⟨(Over.w i.hom).trans (Category.comp_id _).symm⟩
  exact nonempty_pointedWeierstrassAtlas_of_openCover hs (Scheme.coverOfIsIso.{0, u} (𝟙 S))
    fun _ ↦ ⟨E₀, i.hom.left, hi⟩

/-- A pointed scheme over `S` whose base change to each member of an fppf cover of `S` is an
elliptic curve has a pointed Weierstrass atlas over `S`. -/
theorem nonempty_pointedWeierstrassAtlas_of_fppfCover (hs : s ≫ π = 𝟙 S)
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S)
    (h : ∀ i, ∃ (E : EllipticCurveGeom (𝒰.X i)) (g : E.carrier ⟶ X),
      IsPullback g E.structureMap π (𝒰.f i)) :
    Nonempty (PointedWeierstrassAtlas π s) := by
  have hflat (i) : Flat (𝒰.f i) := (𝒰.map_prop i).1
  have hfp (i) : LocallyOfFinitePresentation (𝒰.f i) := (𝒰.map_prop i).2
  let p : ∐ 𝒰.X ⟶ S := Sigma.desc 𝒰.f
  have hp (i) : Sigma.ι 𝒰.X i ≫ p = 𝒰.f i := Sigma.ι_comp_desc _ _
  have : Scheme.JointlySurjective Scheme.fppfPrecoverage.{u} := by
    rw [Scheme.fppfPrecoverage]; infer_instance
  have : Surjective p := ⟨fun x ↦ by
    obtain ⟨y, hy⟩ := 𝒰.covers x
    exact ⟨Sigma.ι 𝒰.X _ y, by rw [← Scheme.Hom.comp_apply, hp, hy]⟩⟩
  have : LocallyOfFinitePresentation p := by
    have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFinitePresentation)
      (Q := @RingHom.FinitePresentation)
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFinitePresentation)
      (sigmaOpenCover 𝒰.X)]
    exact fun i ↦ (hp i).symm ▸ hfp i
  -- the base change of `X` to the coproduct of the cover is an elliptic curve
  let z : ∐ 𝒰.X ⟶ pullback π p := pullback.lift (p ≫ s) (𝟙 _) (by simp [hs])
  have key (i : 𝒰.I₀) : ∃ (E : EllipticCurveGeom (𝒰.X i)) (g : E.carrier ⟶ pullback π p),
      IsPullback g E.structureMap (pullback.snd π p) (Sigma.ι 𝒰.X i) := by
    obtain ⟨E, g, H⟩ := h i
    have hw : g ≫ π = (E.structureMap ≫ Sigma.ι 𝒰.X i) ≫ p := by rw [H.w, Category.assoc, hp]
    refine ⟨E, pullback.lift g (E.structureMap ≫ Sigma.ι 𝒰.X i) hw,
      .of_right ?_ (pullback.lift_snd _ _ _) (.of_hasPullback π p)⟩
    rwa [pullback.lift_fst, hp]
  have A := nonempty_pointedWeierstrassAtlas_of_openCover (s := z) (pullback.lift_snd _ _ _)
    (sigmaOpenCover 𝒰.X) key
  exact nonempty_pointedWeierstrassAtlas_of_isFpqcCover hs ⟨_, _, z, A⟩
    (.of_hasPullback π p)

end TauCeti.AlgebraicGeometry
