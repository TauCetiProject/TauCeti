/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.OpenSubfunctor
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates

/-!
# Étale charts of the points of a smooth scheme

Let `Y` be a scheme over `Spec R`, smooth of relative dimension `d`. Every point of `Y` lies in an
open `U` whose points form the locus of an étale chart (`TauCeti.FunctorOfPoints.EtaleChart`) of
the points functor of `Y`.

## Main results

* `TauCeti.CommAlgCat.isOpenImmersion_pointsFunctor_map`: an open immersion of schemes over
  `Spec R` gives an open immersion of points functors.
* `TauCeti.CommAlgCat.range_pointsFunctor_map`: its range is the subfunctor of points landing in
  the image.
* `TauCeti.CommAlgCat.exists_etaleChart_locus_eq_openPoints`: the étale charts of a smooth scheme.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean (revision `72fead1`), file
  `src/Lib/General/Geometry/PointsOfProperSchemes.lean` (declaration
  `New.Variety.exists_etaleChart_of_smooth`); Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.FunctorOfPoints TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {X Y : Over (Spec (CommRingCat.of R))}

/-- An open immersion of schemes over `Spec R` gives an open immersion of points functors. -/
theorem isOpenImmersion_pointsFunctor_map (f : Y ⟶ X) [IsOpenImmersion f.left] :
    FunctorOfPoints.IsOpenImmersion ((pointsFunctor R).map f) := by
  obtain ⟨G, hG, e, he⟩ := (isOpenImmersion_iff_pointsFunctor f).1 inferInstance
  rw [he]
  exact (FunctorOfPoints.IsOpenImmersion.of_isIso e.hom).comp hG.isOpenImmersion_ι

/-- The points of `X` coming from an open immersion `f : Y ⟶ X` over `Spec R` are those landing in
the image of `f`. -/
theorem range_pointsFunctor_map (f : Y ⟶ X) [IsOpenImmersion f.left] :
    Subfunctor.range ((pointsFunctor R).map f) = openPoints X f.left.opensRange := by
  ext ⟨⟨A⟩⟩ x
  rw [mem_openPoints_iff, Scheme.Hom.coe_opensRange]
  -- A point `x` over `Spec R` lifts along `f` iff its image lies in the image of `f`.
  refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ Scheme.Hom.range_comp_subset_range y.left f.left, fun hx ↦
    ⟨(overHomEquivOfIsOpenImmersion f).symm ⟨x, hx⟩, overHomEquivOfIsOpenImmersion_symm_comp f _⟩⟩

/-- **Étale charts of a smooth scheme.** If `Y` is smooth of relative dimension `d` over `Spec R`,
every point `y` of `Y` lies in an open `U` whose points form the locus of an étale chart of the
points functor of `Y`. -/
theorem exists_etaleChart_locus_eq_openPoints (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (y : Y.left) : ∃ (U : Y.left.Opens) (c : EtaleChart ((pointsFunctor R).obj Y) d),
      y ∈ U ∧ c.locus = openPoints Y U := by
  obtain ⟨A, _, _, j, hjo, x, hy, hj, hx⟩ := Y.hom.exists_isOpenImmersion_etale_aeval d y
  let B := _root_.CommAlgCat.of R A
  -- The open immersion `Spec A ⟶ Y`, as a morphism over `Spec R`.
  let j' : (algSpec (CommRingCat.of R)).obj (op B) ⟶ Y :=
    (algSpecObjIsoOverMk (R := CommRingCat.of R) B).hom ≫ Over.homMk (V := Y) j hj
  have hj' : j'.left = j := by
    rw [Over.comp_left, algSpecObjIsoOverMk_hom_left]
    exact Category.id_comp j
  have : IsOpenImmersion j'.left := hj' ▸ hjo
  let c₀ := (EtaleChart.ofEtale B x hx).map ((pointsFunctorAlgSpecIso R).inv.app (op B))
    (.of_isIso _)
  refine ⟨j'.left.opensRange, c₀.map _ (isOpenImmersion_pointsFunctor_map j'), ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := hy
    exact ⟨a, by rw [hj']; rfl⟩
  · rw [EtaleChart.locus_map, EtaleChart.locus_map_eq_top _ _ _ (EtaleChart.locus_ofEtale B x hx),
      Subfunctor.image_top, range_pointsFunctor_map]

end TauCeti.CommAlgCat
