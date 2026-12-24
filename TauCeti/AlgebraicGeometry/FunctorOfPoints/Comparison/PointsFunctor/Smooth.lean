/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.OpenSubfunctor
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.BaseChange
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Separated
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.EtaleChart.Charting

/-!
# Étale charts and atlases of the points of a smooth scheme

Let `Y` be a scheme over `Spec R`, smooth of relative dimension `d`. Every point of `Y` lies in an
open `U` whose points form the locus of an étale chart (`TauCeti.FunctorOfPoints.EtaleChart`) of
the points functor of `Y`. If moreover `Y` is separated and quasi-compact over `Spec R`, finitely
many such charts cover all points with values in fields, so the points functor of `Y` has an atlas
(`TauCeti.FunctorOfPoints.HasAtlas`). The same holds for the points of `Y` on `k`-algebras, for an
`R`-algebra `k`, when the base change of `Y` to `k` has these properties; then `Y` is charted
over `k` (`TauCeti.FunctorOfPoints.IsCharted`).

## Main results

* `TauCeti.CommAlgCat.exists_etaleChart_locus_eq_openPoints`: every point of a scheme smooth of
  relative dimension `d` over `Spec R` has an open neighbourhood whose points are the locus of an
  étale chart of dimension `d`.
* `TauCeti.CommAlgCat.hasAtlas_pointsFunctor_obj`: the points functor of a scheme smooth of
  relative dimension `d`, separated and quasi-compact over `Spec R`, has an atlas of dimension `d`.
* `TauCeti.CommAlgCat.hasAtlas_algPointsFunctor_obj`: if the base change of `Y` to `k` is
  separated, quasi-compact and smooth of relative dimension `d`, the points of `Y` on `k`-algebras
  have an atlas of dimension `d`.
* `TauCeti.FunctorOfPoints.isCharted_of_smooth`: under the same hypotheses `Y` is charted over
  `k`, with no hypothesis on `k`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean (revision `72fead1`), file
  `src/Lib/General/Geometry/PointsOfProperSchemes.lean` (declarations
  `New.Variety.exists_etaleChart_of_smooth` and `New.Variety.hasAtlas_algPointsOf`); Apache 2.0,
  Copyright 2026 Anthropic, PBC. There the scheme is assumed proper; separated and quasi-compact
  (for `hasAtlas_algPointsFunctor_obj`, after base change to `k`) suffice. The step
  `isOpenSubfunctor_of_landsIn` is replaced here by `TauCeti.CommAlgCat.range_pointsFunctor_map`.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.FunctorOfPoints TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {Y : Over (Spec (CommRingCat.of R))}

/-- **Étale charts of a smooth scheme.** If `Y` is smooth of relative dimension `d` over `Spec R`,
every point `y` of `Y` lies in an open `U` whose points form the locus of an étale chart of the
points functor of `Y`. -/
theorem exists_etaleChart_locus_eq_openPoints (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (y : Y.left) : ∃ (U : Y.left.Opens) (c : EtaleChart ((pointsFunctor R).obj Y) d),
      y ∈ U ∧ c.locus = openPoints Y U := by
  obtain ⟨A, _, _, j, hjo, x, hy, hj, hx⟩ :=
    SmoothOfRelativeDimension.exists_isOpenImmersion_etale_aeval Y.hom d y
  let B := _root_.CommAlgCat.of R A
  -- The open immersion `Spec A ⟶ Y`, as a morphism over `Spec R`. Naming `R` explicitly avoids an
  -- expensive unification of `CommRingCat` with the type `R` of `B`.
  let j' : (algSpec (CommRingCat.of R)).obj (op B) ⟶ Y :=
    (algSpecObjIsoOverMk (R := CommRingCat.of R) B).hom ≫ Over.homMk (V := Y) j hj
  have hj' : j'.left = j := by
    rw [Over.comp_left, algSpecObjIsoOverMk_hom_left]
    exact Category.id_comp j
  have : IsOpenImmersion j'.left := hj' ▸ hjo
  let c₀ := (EtaleChart.ofEtale B x hx).map ((pointsFunctorAlgSpecIso R).inv.app (op B))
    (.of_isIso _)
  refine ⟨j'.left.opensRange, c₀.map _ (isOpenImmersion_pointsFunctor_map j'), ?_, ?_⟩
  · rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange, hj']
    exact hy
  · rw [EtaleChart.locus_map, EtaleChart.locus_map_eq_top _ _ _ (EtaleChart.locus_ofEtale B x hx),
      Subfunctor.image_top, range_pointsFunctor_map]

/-- **Smooth schemes have an atlas.** If `Y` is smooth of relative dimension `d`, separated and
quasi-compact over `Spec R`, its points functor has an atlas of dimension `d`: it is separated, and
finitely many étale charts contain all its points with values in fields. -/
theorem hasAtlas_pointsFunctor_obj (d : ℕ) [SmoothOfRelativeDimension d Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] : HasAtlas ((pointsFunctor R).obj Y) d where
  isSeparated := isSeparated_opOp_comp_pointsFunctor_obj Y
  exists_finite_charts := by
    have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
    choose U c hU hc using exists_etaleChart_locus_eq_openPoints (Y := Y) d
    obtain ⟨T, hT⟩ := finite_cover_nhds fun y ↦ (U y).isOpen.mem_nhds (hU y)
    refine ⟨c '' T, T.finite_toSet.image _, fun K hK x ↦ ?_⟩
    -- A point with values in a field lies in an open as soon as its closed point does.
    let := hK.toField
    obtain ⟨y, hyT, hy⟩ :=
      Set.mem_iUnion₂.1 (hT ▸ Set.mem_univ (pointHom x (IsLocalRing.closedPoint K)))
    refine ⟨c y, ⟨y, hyT, rfl⟩, ?_⟩
    rw [hc, mem_openPoints_iff_forall]
    intro p
    rwa [Subsingleton.elim p (IsLocalRing.closedPoint K)]

section BaseChange

variable {R k : Type u} [CommRing R] [CommRing k] [Algebra R k]

/-- **Points on `k`-algebras of a smooth scheme have an atlas.** If the base change of `Y` to `k`
is separated, quasi-compact and smooth of relative dimension `d` over `Spec k` (for instance, if
`Y` is separated and quasi-compact over `Spec R` and smooth after base change), the points of `Y`
with values in `k`-algebras have an atlas of dimension `d`. -/
theorem hasAtlas_algPointsFunctor_obj {Y : Over (Spec (CommRingCat.of R))} (d : ℕ)
    [IsSeparated (Limits.pullback.snd Y.hom (Spec.map (CommRingCat.ofHom (algebraMap R k))))]
    [QuasiCompact (Limits.pullback.snd Y.hom (Spec.map (CommRingCat.ofHom (algebraMap R k))))]
    [SmoothOfRelativeDimension d
      (Limits.pullback.snd Y.hom (Spec.map (CommRingCat.ofHom (algebraMap R k))))] :
    FunctorOfPoints.HasAtlas ((algPointsFunctor R k).obj Y) d :=
  have : SmoothOfRelativeDimension d
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R k)))).obj Y).hom :=
    ‹SmoothOfRelativeDimension d (Limits.pullback.snd _ _)›
  have : IsSeparated ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R k)))).obj Y).hom :=
    ‹IsSeparated (Limits.pullback.snd _ _)›
  have : QuasiCompact ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R k)))).obj Y).hom :=
    ‹QuasiCompact (Limits.pullback.snd _ _)›
  (hasAtlas_pointsFunctor_obj d).of_iso ((algPointsFunctorIso R k).app Y).symm

end BaseChange

end TauCeti.CommAlgCat

namespace TauCeti.FunctorOfPoints

variable {R k : Type u} [CommRing R] [CommRing k] [Algebra R k]

/-- **Smooth schemes are charted.** If the base change of `Y` to `k` is separated, quasi-compact
and smooth of relative dimension `d` over `Spec k`, then `Y` is charted over `k`: its points on
`k`-algebras have an atlas, hence a charting subfunctor. No hypothesis on `k` is needed. -/
theorem isCharted_of_smooth {Y : Over (Spec (CommRingCat.of R))} (d : ℕ)
    [IsSeparated (Limits.pullback.snd Y.hom (Spec.map (CommRingCat.ofHom (algebraMap R k))))]
    [QuasiCompact (Limits.pullback.snd Y.hom (Spec.map (CommRingCat.ofHom (algebraMap R k))))]
    [SmoothOfRelativeDimension d
      (Limits.pullback.snd Y.hom (Spec.map (CommRingCat.ofHom (algebraMap R k))))] :
    IsCharted Y k :=
  ⟨(CommAlgCat.hasAtlas_algPointsFunctor_obj d).exists_isChartingSubfunctor⟩

end TauCeti.FunctorOfPoints
