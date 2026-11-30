/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.StageCovers
public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.Presentation
public import TauCeti.AlgebraicGeometry.Sites.Etale.LimitCover
public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.FiniteHypercovers

import Mathlib.CategoryTheory.Sites.Equivalence
import TauCeti.CategoryTheory.Sites.Hypercover.Zero

/-!
# Refinements of limit covers by affine étale stage covers

Finite covering families at the limit admit simultaneous stage presentations.
Once the arrows are presented, cover descent over their common target makes
them a covering family at a later stage.

* [Stacks Project, Lemma 59.51.2](https://stacks.math.columbia.edu/tag/0EYL)
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory Opposite

universe u

private theorem ofArrows_cover_of_iso_family {C : Type*} [Category* C]
    (J : GrothendieckTopology C) {X Y : C} {ι : Type*} {U V : ι → C}
    (f : ∀ l, U l ⟶ X) (g : ∀ l, V l ⟶ Y) (e : Y ≅ X) (eV : ∀ l, V l ≅ U l)
    (h : ∀ l, g l ≫ e.hom = (eV l).hom ≫ f l)
    (cover : Sieve.ofArrows _ f ∈ J X) :
    Sieve.ofArrows _ g ∈ J Y := by
  rw [Sieve.ofArrows_eq_pullback_of_isPullback f
    (p₂ := fun l ↦ (eV l).hom) (fun l ↦ IsPullback.of_vert_isIso ⟨h l⟩)]
  exact J.pullback_stable e.hom cover

namespace AlgebraicGeometry.Scheme

/-- A covering sieve on an affine-source étale object contains a finite covering family. -/
theorem exists_finite_cover_affineEtaleSourceTopology (X : Scheme.{u})
    {U : X.AffineEtaleSource} (R : Sieve U) (hR : R ∈ X.affineEtaleSourceTopology U) :
    ∃ (E : PreZeroHypercover.{u} U), Finite E.I₀ ∧
      E.sieve₀ ∈ X.affineEtaleSourceTopology U ∧ E.sieve₀ ≤ R := by
  let L := X.affineEtaleSourceSpec
  let e := L.asEquivalence
  let V := e.inverse.obj U
  let p : L.obj V ≅ U := e.counitIso.app U
  let R' := (R.pullback p.hom).functorPullback L
  have : e.symm.inverse.IsDenseSubsite (AffineEtale.topology X) X.affineEtaleSourceTopology :=
    inferInstanceAs (X.affineEtaleSourceSpec.IsDenseSubsite _ _)
  have : e.inverse.IsDenseSubsite X.affineEtaleSourceTopology (AffineEtale.topology X) :=
    inferInstanceAs (e.symm.functor.IsDenseSubsite _ _)
  have hR' : R' ∈ AffineEtale.topology X V := by
    have h := (Functor.IsDenseSubsite.coverPreserving X.affineEtaleSourceTopology
      (AffineEtale.topology X) e.inverse).cover_preserve hR
    rwa [Sieve.functorPushforward_inverse R e] at h
  obtain ⟨H, hH, hle⟩ := GrothendieckTopology.OneHypercoverFamily.IsGenerating.le
    (H := AffineEtale.finiteOneHypercoverFamily X) R' hR'
  let H₀ := H.toPreOneHypercover.toPreZeroHypercover
  let E : PreZeroHypercover.{u} U := (H₀.map L).pushforward p.hom
  refine ⟨E, ((AffineEtale.finiteOneHypercoverFamily_iff H).mp hH).1, ?_, ?_⟩
  · unfold E
    rw [PreZeroHypercover.sieve₀_pushforward_hom, PreZeroHypercover.sieve₀_map]
    exact X.affineEtaleSourceTopology.pullback_stable p.inv
      ((L.functorPushforward_mem_iff (AffineEtale.topology X)
        X.affineEtaleSourceTopology).mpr H.mem₀)
  · rw [PreZeroHypercover.sieve₀, Sieve.ofArrows, Sieve.generate_le_iff,
      Presieve.ofArrows_le_iff]
    intro l
    exact hle _ (Sieve.ofArrows_mk _ _ l)

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry.Scheme

private theorem ofArrows_affineEtale_map_mem_iff {X Y : AffineScheme.{u}} (f : X ⟶ Y)
    {V : Y.obj.AffineEtaleSource} {ι : Type*} {W : ι → Y.obj.AffineEtaleSource}
    (g : ∀ l, W l ⟶ V) :
    Sieve.ofArrows _ (fun l ↦ (affineEtalePseudofunctor.map f.op.toLoc).toFunctor.map (g l)) ∈
      X.obj.affineEtaleSourceTopology
        ((affineEtalePseudofunctor.map f.op.toLoc).toFunctor.obj V) ↔
    Sieve.ofArrows _ (fun l ↦ (AffineScheme.forgetToScheme.map f).smallEtaleBaseChange.map
        (Y.obj.affineEtaleSource.ι.map (g l))) ∈
      X.obj.smallEtaleTopology
        ((AffineScheme.forgetToScheme.map f).smallEtaleBaseChange.obj
          (Y.obj.affineEtaleSource.ι.obj V)) := by
  let Q := (affineEtalePseudofunctor.map f.op.toLoc).toFunctor
  let ιX := X.obj.affineEtaleSource.ι
  have hpush := (ιX.functorPushforward_mem_iff X.obj.affineEtaleSourceTopology
    X.obj.smallEtaleTopology (S := Sieve.ofArrows _ (fun l ↦ Q.map (g l)))).symm
  erw [Sieve.functorPushforward_ofArrows] at hpush
  refine hpush.trans ?_
  let e := Cat.Hom.toNatIso (affineEtalePseudofunctorInclusion.naturality f.op.toLoc)
  constructor
  · exact ofArrows_cover_of_iso_family _ _ _ (e.symm.app V) (fun l ↦ e.symm.app (W l))
      (fun l ↦ (e.inv.naturality (g l)))
  · exact ofArrows_cover_of_iso_family _ _ _ (e.app V) (fun l ↦ e.app (W l))
      (fun l ↦ (e.hom.naturality (g l)))

/-- Every affine-source covering sieve at the limit is refined by the base change of a
finite covering family at a stage over any prescribed original stage. -/
theorem exists_affineEtaleStageCover {I : Type u} [SmallCategory I] [IsCofiltered I]
    (D : I ⥤ AffineScheme.{u}) {c : Cone D} (hc : IsLimit c) (i : I)
    {X : c.pt.obj.AffineEtaleSource} (R : Sieve X)
    (hR : R ∈ c.pt.obj.affineEtaleSourceTopology X) :
    ∃ (a : Over i) (V : (D.obj a.left).obj.AffineEtaleSource)
      (e : (affineEtaleConeStage D c a.left).obj V ≅ X) (E : PreZeroHypercover.{u} V),
      Finite E.I₀ ∧ E.sieve₀ ∈ (D.obj a.left).obj.affineEtaleSourceTopology V ∧
        (E.map (affineEtaleConeStage D c a.left)).sieve₀ ≤ R.pullback e.hom := by
  obtain ⟨E, hfinite, hCover, hsub⟩ :=
    AlgebraicGeometry.Scheme.exists_finite_cover_affineEtaleSourceTopology c.pt.obj R hR
  obtain ⟨a, V, W, g, e, eW, he⟩ := exists_affineEtaleStageFamily D hc i E.f
  let L := affineEtaleConeStage D c a.left
  have hL : Sieve.ofArrows _ (fun l ↦ L.map (g l)) ∈ c.pt.obj.affineEtaleSourceTopology (L.obj V) :=
    ofArrows_cover_of_iso_family _ E.f _ e eW he hCover
  let D₀ := D ⋙ AffineScheme.forgetToScheme
  let c₀ := AffineScheme.forgetToScheme.mapCone c
  let S := (D.obj a.left).obj
  let p : c.pt ⟶ D.obj a.left := c.π.app a.left
  have hc₀ := isLimitOfPreserves AffineScheme.forgetToScheme hc
  have (j : I) : IsAffine (D₀.obj j) := inferInstanceAs (IsAffine (D.obj j).obj)
  have {j k : I} (q : j ⟶ k) : IsAffineHom (D₀.map q) := isAffineHom_of_isAffine _
  let V₀ := S.affineEtaleSource.ι.obj V
  have : IsAffine V₀.left := V.property
  have hFull := (ofArrows_affineEtale_map_mem_iff p g).mp hL
  obtain ⟨j, q, hq⟩ := @AlgebraicGeometry.Scheme.exists_ofArrows_smallEtaleBaseChange_mem_of_isLimit
    I _ _ D₀ _ c₀ hc₀ a.left V₀ (inferInstance : CompactSpace V₀.left) _ _
    (fun l ↦ S.affineEtaleSource.ι.map (g l)) hFull
  let Q := (affineEtalePseudofunctor.map (D.map q).op.toLoc).toFunctor
  let eo := affineEtaleConeStageCompIso D q (c := c)
  let e' := eo.app V ≪≫ e
  let E₀ : PreZeroHypercover.{u} V := { I₀ := E.I₀, X := W, f := g }
  let E' := E₀.map Q
  refine ⟨Over.mk (q ≫ a.hom), Q.obj V, e', E', hfinite,
    (ofArrows_affineEtale_map_mem_iff (D.map q) g).mpr hq, ?_⟩
  rw [PreZeroHypercover.sieve₀, Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro l
  have hl := hsub _ (Sieve.ofArrows_mk E.X E.f l)
  have hEq : (affineEtaleConeStage D c j).map (Q.map (g l)) ≫ e'.hom =
      (eo.app (W l) ≪≫ eW l).hom ≫ E.f l := by
    dsimp only [e', Iso.trans_hom, Iso.app_hom]
    exact (eo.hom.naturality_assoc (g l) e.hom).trans <|
      (congrArg ((eo.hom.app (W l)) ≫ ·) (he l)).trans (Category.assoc _ _ _).symm
  have hmem : R ((affineEtaleConeStage D c j).map (Q.map (g l)) ≫ e'.hom) :=
    (congrArg (fun k ↦ R.arrows k) hEq).mpr (R.downward_closed hl (eo.app (W l) ≪≫ eW l).hom)
  exact hmem

end TauCeti.AlgebraicGeometry.Scheme
