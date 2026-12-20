/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Smooth

/-!
# Points on `k`-algebras are points of the base change to `k`

Let `k` be an algebra over a commutative ring `R` and `Y` a scheme over `Spec R`. A point of `Y`
with values in a `k`-algebra `A`, a morphism `Spec A ⟶ Y` over `Spec R`, is the same as a point of
the base change `Y_k = Y ×_{Spec R} Spec k` with values in `A`, a morphism `Spec A ⟶ Y_k` over
`Spec k`. So the points of `Y` on `k`-algebras (`TauCeti.CommAlgCat.algPointsFunctor R k`) are the
points functor of `Y_k` over `k`.

## Main definitions

* `TauCeti.CommAlgCat.algSpecMapIso`: `Spec A` over `Spec k`, viewed over `Spec R`, is `Spec A`
  of `A` regarded as an `R`-algebra.
* `TauCeti.CommAlgCat.algPointsFunctorObjIso`: the points of `Y` on `k`-algebras are the points of
  the base change of `Y` to `k`.

## Main results

* `TauCeti.CommAlgCat.hasAtlas_algPointsFunctor_obj`: if the base change of `Y` to `k` is
  separated, quasi-compact and smooth of relative dimension `d`, the points of `Y` on `k`-algebras
  have an atlas of dimension `d`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean (revision `72fead1`), file
  `src/Lib/General/Geometry/PointsOfProperSchemes.lean` (declaration
  `New.Variety.hasAtlas_algPointsOf`); Apache 2.0, Copyright 2026 Anthropic, PBC. There the scheme
  is assumed proper; separatedness and quasi-compactness of the base change suffice.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti.CommAlgCat

variable (R k : Type u) [CommRing R] [CommRing k] [Algebra R k]

/-- The structure maps of `Spec A` over `Spec R` in `algSpecMapIso` agree: they are `Spec` of
`R → k → A` and of `R → A` for `A` as an `R`-algebra. Each step is typed at `Spec A ⟶ Spec R`: the
kernel times out if it has to compare the underlying schemes of the two objects over `Spec R`
directly, so this is a separate lemma with that type rather than a proof inside `Over.isoMk`. -/
private theorem algSpecMapIso_hom_w (A : (CommAlgCat.{u} k)ᵒᵖ) :
    (Iso.refl (Spec (CommRingCat.of A.unop))).hom ≫
        (((_root_.CommAlgCat.restrictScalars (algebraMap R k)).op ⋙
          algSpec (CommRingCat.of R)).obj A).hom =
      ((algSpec (CommRingCat.of k) ⋙
        Over.map (Spec.map (CommRingCat.ofHom (algebraMap R k)))).obj A).hom := by
  have hk : @Eq (Spec (CommRingCat.of A.unop) ⟶ Spec (CommRingCat.of R))
      ((algSpec (CommRingCat.of k) ⋙
        Over.map (Spec.map (CommRingCat.ofHom (algebraMap R k)))).obj A).hom
      (Spec.map (CommRingCat.ofHom (algebraMap k A.unop)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R k))) := rfl
  have hR : @Eq (Spec (CommRingCat.of A.unop) ⟶ Spec (CommRingCat.of R))
      (((_root_.CommAlgCat.restrictScalars (algebraMap R k)).op ⋙
        algSpec (CommRingCat.of R)).obj A).hom
      (Spec.map (CommRingCat.ofHom (algebraMap R
        (_root_.CommAlgCat.restrictScalarsObj (algebraMap R k) A.unop)))) := rfl
  have h : @Eq (Spec (CommRingCat.of A.unop) ⟶ Spec (CommRingCat.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap k A.unop)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R k)))
      (Spec.map (CommRingCat.ofHom (algebraMap R
        (_root_.CommAlgCat.restrictScalarsObj (algebraMap R k) A.unop)))) := by
    rw [← Spec.map_comp]; rfl
  exact (Category.id_comp _).trans (hR.trans (h.symm.trans hk.symm))

/-- `Spec A` of a `k`-algebra `A`, viewed over `Spec R` through `Spec k ⟶ Spec R`, is `Spec A` of
`A` regarded as an `R`-algebra, naturally in `A`. -/
noncomputable def algSpecMapIso :
    algSpec (CommRingCat.of k) ⋙ Over.map (Spec.map (CommRingCat.ofHom (algebraMap R k))) ≅
      (_root_.CommAlgCat.restrictScalars (algebraMap R k)).op ⋙ algSpec (CommRingCat.of R) :=
  NatIso.ofComponents
    (fun A ↦ Over.isoMk (Iso.refl (Spec (CommRingCat.of A.unop))) (algSpecMapIso_hom_w R k A))
    (fun φ ↦ by
      ext1
      simp only [Functor.comp_map, Over.comp_left, Over.map_map_left, algSpec_map_left]
      rfl)

/-- The underlying scheme morphism of a component of `algSpecMapIso` is the identity. -/
@[simp]
theorem algSpecMapIso_hom_app_left (A : (CommAlgCat.{u} k)ᵒᵖ) :
    @Eq (Spec (CommRingCat.of A.unop) ⟶ Spec (CommRingCat.of A.unop))
      ((algSpecMapIso R k).hom.app A).left (𝟙 (Spec (CommRingCat.of A.unop))) :=
  (rfl)

/-- The underlying scheme morphism of a component of the inverse of `algSpecMapIso` is the
identity. -/
@[simp]
theorem algSpecMapIso_inv_app_left (A : (CommAlgCat.{u} k)ᵒᵖ) :
    @Eq (Spec (CommRingCat.of A.unop) ⟶ Spec (CommRingCat.of A.unop))
      ((algSpecMapIso R k).inv.app A).left (𝟙 (Spec (CommRingCat.of A.unop))) :=
  (rfl)

variable {R k} in
/-- **Points on `k`-algebras are points of the base change.** For a scheme `Y` over `Spec R`, its
points with values in `k`-algebras are the points of the base change `Y ×_{Spec R} Spec k` over
`Spec k`: morphisms `Spec A ⟶ Y` over `Spec R` correspond to morphisms to the pullback over
`Spec k` (`Over.mapPullbackAdj`), naturally in `A`. -/
noncomputable def algPointsFunctorObjIso (Y : Over (Spec (CommRingCat.of R))) :
    (algPointsFunctor R k).obj Y ≅
      (pointsFunctor k).obj
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R k)))).obj Y) :=
  (Functor.isoWhiskerRight (NatIso.op (algSpecMapIso R k)) (yoneda.obj Y) ≪≫
    (Functor.isoWhiskerLeft (algSpec (CommRingCat.of k)).op
      ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap R k)))).compYonedaIso.app
        Y)).symm)

variable {R k} in
/-- `algPointsFunctorObjIso` sends a point to its transpose under `Over.mapPullbackAdj`. -/
@[simp]
theorem algPointsFunctorObjIso_hom_app_apply (Y : Over (Spec (CommRingCat.of R)))
    (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ) (x : ((algPointsFunctor R k).obj Y).obj A) :
    (algPointsFunctorObjIso Y).hom.app A x =
      (Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap R k)))).homEquiv _ Y
        ((algSpecMapIso R k).hom.app A.unop ≫ x) :=
  (rfl)

variable {R k} in
/-- The inverse of `algPointsFunctorObjIso` sends a point of the base change to its transpose
under `Over.mapPullbackAdj`. -/
@[simp]
theorem algPointsFunctorObjIso_inv_app_apply (Y : Over (Spec (CommRingCat.of R)))
    (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (y : ((pointsFunctor k).obj
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R k)))).obj Y)).obj A) :
    (algPointsFunctorObjIso Y).inv.app A y =
      (algSpecMapIso R k).inv.app A.unop ≫
        ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap R k)))).homEquiv _ Y).symm
          y :=
  (rfl)

variable {R k} in
/-- **Points on `k`-algebras of a smooth scheme have an atlas.** If the base change of `Y` to `k`
is separated, quasi-compact and smooth of relative dimension `d` over `Spec k` (for instance, if
`Y` is separated and quasi-compact over `Spec R` and smooth after base change), the points of `Y`
with values in `k`-algebras have an atlas of dimension `d`. -/
theorem hasAtlas_algPointsFunctor_obj (Y : Over (Spec (CommRingCat.of R))) (d : ℕ)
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
  (hasAtlas_pointsFunctor_obj d).of_iso (algPointsFunctorObjIso Y).symm

end TauCeti.CommAlgCat
