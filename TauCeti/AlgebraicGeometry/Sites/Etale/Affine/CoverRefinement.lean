/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.StageCovers
public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.Presentation
public import TauCeti.AlgebraicGeometry.Sites.Etale.LimitCover

import TauCeti.CategoryTheory.Sites.Grothendieck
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

namespace TauCeti.AlgebraicGeometry.Scheme

/-- Every affine-source covering sieve at the limit is refined by the base change of a
finite covering family at a stage over any prescribed original stage. -/
theorem exists_affineEtaleStageCover_le_of_mem_affineEtaleSourceTopology
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    (D : I ⥤ AffineScheme.{u}) {c : Cone D} (hc : IsLimit c) (i : I)
    {X : c.pt.obj.AffineEtaleSource} (R : Sieve X)
    (hR : R ∈ c.pt.obj.affineEtaleSourceTopology X) :
    ∃ (a : Over i) (V : (D.obj a.left).obj.AffineEtaleSource)
      (e : (affineEtaleConeStage D c a.left).obj V ≅ X) (E : PreZeroHypercover.{u} V),
      Finite E.I₀ ∧ E.sieve₀ ∈ (D.obj a.left).obj.affineEtaleSourceTopology V ∧
        (E.map (affineEtaleConeStage D c a.left)).sieve₀ ≤ R.pullback e.hom := by
  obtain ⟨E, hfinite, hCover, hsub⟩ :=
    c.pt.obj.exists_finite_preZeroHypercover_le_of_mem_affineEtaleSourceTopology R hR
  obtain ⟨a, V, W, g, e, eW, he⟩ := exists_affineEtaleStageFamily D hc i E.f
  let L := affineEtaleConeStage D c a.left
  have hL : Sieve.ofArrows _ (fun l ↦ L.map (g l)) ∈ c.pt.obj.affineEtaleSourceTopology (L.obj V) :=
    (GrothendieckTopology.ofArrows_mem_iff_of_iso _ E.f _ e eW he).mpr hCover
  let D₀ := D ⋙ AffineScheme.forgetToScheme
  let c₀ := AffineScheme.forgetToScheme.mapCone c
  let S := (D.obj a.left).obj
  let p : c.pt ⟶ D.obj a.left := c.π.app a.left
  have hc₀ := isLimitOfPreserves AffineScheme.forgetToScheme hc
  have (j : I) : IsAffine (D₀.obj j) := inferInstanceAs (IsAffine (D.obj j).obj)
  have {j k : I} (q : j ⟶ k) : IsAffineHom (D₀.map q) := isAffineHom_of_isAffine _
  let V₀ := S.affineEtaleSource.ι.obj V
  have : IsAffine V₀.left := V.property
  have hFull := (ofArrows_affineEtalePseudofunctor_map_mem_iff p g).mp hL
  -- Forgetting the affine structure sends the cone projections to their scheme morphisms.
  have hFull' : Sieve.ofArrows _ (fun l ↦ (c₀.π.app a.left).smallEtaleBaseChange.map
      (S.affineEtaleSource.ι.map (g l))) ∈ c₀.pt.smallEtaleTopology
      ((c₀.π.app a.left).smallEtaleBaseChange.obj V₀) := hFull
  obtain ⟨j, q, hq⟩ := AlgebraicGeometry.Scheme.exists_ofArrows_smallEtaleBaseChange_mem_of_isLimit
    (hc := hc₀) (V := V₀) (f := fun l ↦ S.affineEtaleSource.ι.map (g l)) hFull'
  let Q := (affineEtalePseudofunctor.map (D.map q).op.toLoc).toFunctor
  let eo := affineEtaleConeStageCompIso D q (c := c)
  let e' := eo.app V ≪≫ e
  let E₀ : PreZeroHypercover.{u} V := { I₀ := E.I₀, X := W, f := g }
  let E' := E₀.map Q
  refine ⟨Over.mk (q ≫ a.hom), Q.obj V, e', E', hfinite,
    (ofArrows_affineEtalePseudofunctor_map_mem_iff (D.map q) g).mpr hq, ?_⟩
  rw [PreZeroHypercover.sieve₀_le_iff]
  intro l
  have hl := hsub _ (Sieve.ofArrows_mk E.X E.f l)
  have hnat : (affineEtaleConeStage D c j).map (Q.map (g l)) ≫ (eo.app V).hom ≫ e.hom =
      (eo.app (W l)).hom ≫ L.map (g l) ≫ e.hom :=
    eo.hom.naturality_assoc (g l) e.hom
  have hEq : (affineEtaleConeStage D c j).map (Q.map (g l)) ≫ e'.hom =
      (eo.app (W l) ≪≫ eW l).hom ≫ E.f l := by
    have htransport : L.map (g l) ≫ e.hom = (eW l).hom ≫ E.f l := he l
    simp only [e', Iso.trans_hom, Category.assoc]
    rw [hnat, htransport]
  rw [Sieve.pullback_apply]
  -- The goal type-checks only after unfolding `AffineScheme` to the essential image of `Spec`,
  -- so `rw` and `simp` cannot use `PreZeroHypercover.map_f`; `change` unfolds the mapped arrow.
  change R ((affineEtaleConeStage D c j).map (Q.map (g l)) ≫ e'.hom)
  rw [hEq]
  exact R.downward_closed hl _

end TauCeti.AlgebraicGeometry.Scheme
