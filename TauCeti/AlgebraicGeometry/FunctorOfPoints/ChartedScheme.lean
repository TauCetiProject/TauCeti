/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart

/-!
# Charted schemes

Let `R` be a commutative ring and `k` a commutative `R`-algebra. A scheme `Y` over `Spec R` has
points with values in every commutative `k`-algebra `A`: the morphisms `Spec A ⟶ Y` over
`Spec R`, where `A` is regarded as an `R`-algebra through `k`. These points form a presheaf on the
affine site of `k`, the functor of points of `Y` on `k`-algebras
(`(TauCeti.CommAlgCat.algPointsFunctor R k).obj Y`). It is the points functor
`TauCeti.CommAlgCat.pointsFunctor R` precomposed with restriction of scalars from `k`-algebras to
`R`-algebras; for `k = R` the two agree (`TauCeti.CommAlgCat.algPointsFunctorSelfIso`).

The scheme `Y` is *charted over `k`* (`TauCeti.FunctorOfPoints.IsCharted Y k`) if this presheaf has
a charting subfunctor (`TauCeti.FunctorOfPoints.IsChartingSubfunctor`): a subfunctor that is
Zariski-locally everything and whose free abelian functor lies in every closed class that contains
the free functors on the charts étale over a torus. Charted schemes stand in for smooth schemes;
no further property of smoothness is used. For a Noetherian ring `k`, a quasi-compact separated
`k`-scheme that is smooth of some relative dimension over `k` is charted over `k`; that comparison
is not treated here.

## Main definitions

* `TauCeti.CommAlgCat.algPointsFunctor R k`: the functor of points on commutative `k`-algebras of
  schemes over `Spec R`.
* `TauCeti.FunctorOfPoints.IsCharted Y k`: the scheme `Y` over `Spec R` is charted over the
  `R`-algebra `k`.

## Main results

* `TauCeti.CommAlgCat.algPointsFunctorSelfIso`: for `k = R` the functor of points on
  `R`-algebras is `TauCeti.CommAlgCat.pointsFunctor R`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean (revision `72fead1`), files
  `src/Lib/Cohomology/Etale/Basic.lean` (declaration `New.Variety.algPointsOf`) and
  `src/Lib/General/Geometry/EtaleCharts.lean` (declaration `New.Variety.IsCharted`); Apache 2.0,
  Copyright 2026 Anthropic, PBC. There the points take values in a fixed universe; here they are
  those of `TauCeti.CommAlgCat.pointsFunctor`.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti

namespace CommAlgCat

variable (R k : Type u) [CommRing R] [CommRing k] [Algebra R k]

/-- **Points of a scheme over `R` with values in `k`-algebras.** A scheme `Y` over `Spec R` is sent
to the presheaf on the affine site of `k` whose value at a commutative `k`-algebra `A` is the type
of morphisms `Spec A ⟶ Y` over `Spec R`, for `A` regarded as an `R`-algebra through `k`.

The body is exposed so that the points of `Y` can be computed as morphisms into `Y`. -/
@[expose] noncomputable def algPointsFunctor :
    Over (Spec (CommRingCat.of R)) ⥤ ((_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u) :=
  pointsFunctor R ⋙ (Functor.whiskeringLeft _ _ _).obj
    (_root_.CommAlgCat.restrictScalars (algebraMap R k)).op.op

variable {R k}

/-- The `A`-valued points of `Y` are the morphisms `Spec A ⟶ Y` over `Spec R`, for `A` regarded
as an `R`-algebra through `k`. -/
@[simp]
theorem algPointsFunctor_obj_obj (Y : Over (Spec (CommRingCat.of R)))
    (A : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ) :
    ((algPointsFunctor R k).obj Y).obj A =
      ((algSpec (CommRingCat.of R)).obj
        (op (_root_.CommAlgCat.restrictScalarsObj (algebraMap R k) A.unop.unop)) ⟶ Y) :=
  (rfl)

/-- Changing the value algebra along `φ` restricts a point along the corresponding morphism of
affine schemes, with `φ` regarded as a morphism of `R`-algebras. -/
@[simp]
theorem algPointsFunctor_obj_map_apply (Y : Over (Spec (CommRingCat.of R)))
    {A B : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ} (φ : A ⟶ B)
    (x : (algSpec (CommRingCat.of R)).obj
      (op (_root_.CommAlgCat.restrictScalarsObj (algebraMap R k) A.unop.unop)) ⟶ Y) :
    ((algPointsFunctor R k).obj Y).map φ x =
      (algSpec (CommRingCat.of R)).map
        ((_root_.CommAlgCat.restrictScalars (algebraMap R k)).map φ.unop.unop).op ≫ x :=
  (rfl)

/-- A morphism of schemes over `R` acts on points with values in `k`-algebras by composition. -/
@[simp]
theorem algPointsFunctor_map_app_apply {Y Z : Over (Spec (CommRingCat.of R))} (f : Y ⟶ Z)
    (A : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (x : (algSpec (CommRingCat.of R)).obj
      (op (_root_.CommAlgCat.restrictScalarsObj (algebraMap R k) A.unop.unop)) ⟶ Y) :
    ((algPointsFunctor R k).map f).app A x = x ≫ f :=
  (rfl)

variable (R) in
/-- For `k = R` the points on `R`-algebras are those of `TauCeti.CommAlgCat.pointsFunctor R`:
restricting scalars along `algebraMap R R = id` changes no algebra up to isomorphism. -/
noncomputable def algPointsFunctorSelfIso : algPointsFunctor R R ≅ pointsFunctor R :=
  NatIso.ofComponents (fun Y ↦ Functor.isoWhiskerRight
      (NatIso.op (NatIso.op ((algebraMap R R).commAlgCatRestrictScalarsId
        (Algebra.algebraMap_self (R := R))))).symm ((pointsFunctor R).obj Y) ≪≫
      Functor.leftUnitor _) fun _ ↦ by ext; rfl

/-- The comparison `TauCeti.CommAlgCat.algPointsFunctorSelfIso` restricts a point along the
identification of an `R`-algebra with its restriction of scalars along `algebraMap R R`. -/
@[simp]
theorem algPointsFunctorSelfIso_hom_app_app_apply (Y : Over (Spec (CommRingCat.of R)))
    (A : (_root_.CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (x : (algSpec (CommRingCat.of R)).obj
      (op (_root_.CommAlgCat.restrictScalarsObj (algebraMap R R) A.unop.unop)) ⟶ Y) :
    (((algPointsFunctorSelfIso R).hom.app Y).app A x) =
      (algSpec (CommRingCat.of R)).map (((algebraMap R R).commAlgCatRestrictScalarsId
        (Algebra.algebraMap_self (R := R))).inv.app A.unop.unop).op ≫ x :=
  (rfl)

end CommAlgCat

namespace FunctorOfPoints

/-- The scheme `Y` over `Spec R` is *charted* over the `R`-algebra `k` if its functor of points
on commutative `k`-algebras has a charting subfunctor. -/
@[mk_iff]
class IsCharted {R : Type u} [CommRing R] (Y : Over (Spec (CommRingCat.of R))) (k : Type u)
    [CommRing k] [Algebra R k] : Prop where
  /-- The functor of points of `Y` on `k`-algebras has a charting subfunctor. -/
  exists_isChartingSubfunctor :
    ∃ V : Subfunctor ((CommAlgCat.algPointsFunctor R k).obj Y), IsChartingSubfunctor V

end FunctorOfPoints

end TauCeti
