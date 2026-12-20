/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Charted

/-!
# Points on `k`-algebras are points of the base change to `k`

Let `k` be an algebra over a commutative ring `R` and `Y` a scheme over `Spec R`. A point of `Y`
with values in a `k`-algebra `A`, a morphism `Spec A ⟶ Y` over `Spec R`, is the same as a point of
the base change `Y_k = Y ×_{Spec R} Spec k` with values in `A`, a morphism `Spec A ⟶ Y_k` over
`Spec k`. So the points of `Y` on `k`-algebras (`TauCeti.CommAlgCat.algPointsFunctor R k`) are the
points functor of `Y_k` over `k`.

## Main definitions

* `TauCeti.CommAlgCat.algPointsFunctorObjIso`: the points of `Y` on `k`-algebras are the points of
  the base change of `Y` to `k`.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.CommAlgCat

variable (R k : Type u) [CommRing R] [CommRing k] [Algebra R k]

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

end TauCeti.CommAlgCat
