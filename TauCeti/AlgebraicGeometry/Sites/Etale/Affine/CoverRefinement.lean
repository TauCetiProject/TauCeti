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
  apply J.superset_covering _ (J.pullback_stable e.hom cover)
  intro T k hk
  obtain ⟨l, q, he⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hk
  refine (Sieve.mem_ofArrows_iff _ _ _).mpr ⟨l, q ≫ (eV l).inv, ?_⟩
  apply (cancel_mono e.hom).mp
  rw [he, Category.assoc, h, Category.assoc, Iso.inv_hom_id_assoc]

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
  let E : PreZeroHypercover.{u} U :=
    { I₀ := H.I₀
      X := fun i ↦ L.obj (H.X i)
      f := fun i ↦ L.map (H.f i) ≫ p.hom }
  have hE : Sieve.ofArrows _ (fun i ↦ L.map (H.f i)) ∈ X.affineEtaleSourceTopology (L.obj V) := by
    rw [← Sieve.functorPushforward_ofArrows]
    exact (L.functorPushforward_mem_iff (AffineEtale.topology X)
      X.affineEtaleSourceTopology).mpr H.mem₀
  refine ⟨E, ((AffineEtale.finiteOneHypercoverFamily_iff H).mp hH).1, ?_, ?_⟩
  · have h := X.affineEtaleSourceTopology.pullback_stable p.inv hE
    have hEq := Sieve.pullback_ofArrows_of_iso _ (fun i ↦ L.map (H.f i)) p.symm
    erw [hEq] at h
    exact h
  · intro T a ha
    obtain ⟨i, b, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp ha
    exact R.downward_closed (hle _ (Sieve.ofArrows_mk _ _ i)) b

/-- The affine-source inclusion detects coverings defined by families of morphisms. -/
theorem ofArrows_mem_affineEtaleSourceTopology_iff (X : Scheme.{u})
    {V : X.AffineEtaleSource} {ι : Type*} {W : ι → X.AffineEtaleSource}
    (g : ∀ l, W l ⟶ V) :
    Sieve.ofArrows _ g ∈ X.affineEtaleSourceTopology V ↔
      Sieve.ofArrows _ (fun l ↦ X.affineEtaleSource.ι.map (g l)) ∈
        X.smallEtaleTopology (X.affineEtaleSource.ι.obj V) := by
  rw [← Sieve.functorPushforward_ofArrows]
  exact (X.affineEtaleSource.ι.functorPushforward_mem_iff _ _).symm

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry.Scheme

private noncomputable def affineEtaleMapCompιIso {X Y : AffineScheme.{u}} (f : X ⟶ Y) :
    (affineEtalePseudofunctor.map f.op.toLoc).toFunctor ⋙ X.obj.affineEtaleSource.ι ≅
      Y.obj.affineEtaleSource.ι ⋙ (AffineScheme.forgetToScheme.map f).smallEtaleBaseChange := by
  have : IsAffine (AffineScheme.forgetToScheme.obj X) := inferInstanceAs (IsAffine X.obj)
  have : IsAffine (AffineScheme.forgetToScheme.obj Y) := inferInstanceAs (IsAffine Y.obj)
  have : IsAffineHom (AffineScheme.forgetToScheme.map f) := isAffineHom_of_isAffine _
  rw [affineEtalePseudofunctor_map_toFunctor]
  exact (AffineScheme.forgetToScheme.map f).affineEtaleSourceBaseChangeCompιIso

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
  erw [AlgebraicGeometry.Scheme.ofArrows_mem_affineEtaleSourceTopology_iff]
  let e := affineEtaleMapCompιIso f
  constructor
  · exact ofArrows_cover_of_iso_family _ _ _ (e.symm.app V) (fun l ↦ e.symm.app (W l))
      (fun l ↦ (e.inv.naturality (g l)))
  · exact ofArrows_cover_of_iso_family _ _ _ (e.app V) (fun l ↦ e.app (W l))
      (fun l ↦ (e.hom.naturality (g l)))

private theorem comp_map_hom_of_compIso {A B C : Type*} [Category* A] [Category* B]
    [Category* C] {Q : A ⥤ B} {L : B ⥤ C} {F : A ⥤ C} (e : Q ⋙ L ≅ F)
    {V W : A} (g : W ⟶ V) {X Y : C} (f : Y ⟶ X) (eV : F.obj V ≅ X) (eW : F.obj W ≅ Y)
    (h : F.map g ≫ eV.hom = eW.hom ≫ f) :
    L.map (Q.map g) ≫ (e.app V ≪≫ eV).hom = (e.app W ≪≫ eW).hom ≫ f := by
  -- Evaluating the comparison of composite functors leaves the two chosen object isomorphisms.
  change (Q ⋙ L).map g ≫ (e.hom.app V ≫ eV.hom) = (e.hom.app W ≫ eW.hom) ≫ f
  rw [← Category.assoc, e.hom.naturality, Category.assoc, h, Category.assoc]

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
  let E' : PreZeroHypercover.{u} (Q.obj V) :=
    { I₀ := E.I₀, X := fun l ↦ Q.obj (W l), f := fun l ↦ Q.map (g l) }
  refine ⟨Over.mk (q ≫ a.hom), Q.obj V, e', E', hfinite,
    (ofArrows_affineEtale_map_mem_iff (D.map q) g).mpr hq, ?_⟩
  intro T k hk
  obtain ⟨l, t, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hk
  have hl := hsub _ (Sieve.ofArrows_mk E.X E.f l)
  have hEq := comp_map_hom_of_compIso eo (g l) (E.f l) e (eW l) (he l)
  have hm : (t ≫ (affineEtaleConeStage D c j).map (Q.map (g l))) ≫ e'.hom =
      (t ≫ (eo.app (W l) ≪≫ eW l).hom) ≫ E.f l := by
    calc
      _ = t ≫ ((affineEtaleConeStage D c j).map (Q.map (g l)) ≫ e'.hom) := Category.assoc _ _ _
      _ = _ := (congrArg (t ≫ ·) hEq).trans (Category.assoc _ _ _).symm
  -- Membership in the pulled-back sieve is membership after postcomposition by the comparison.
  change R ((t ≫ (affineEtaleConeStage D c j).map (Q.map (g l))) ≫ e'.hom)
  rw [hm]
  exact R.downward_closed hl _

end TauCeti.AlgebraicGeometry.Scheme
