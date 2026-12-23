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

* `TauCeti.CommAlgCat.algPointsFunctorIso`: the points on `k`-algebras of a scheme over `Spec R`
  are the points of its base change to `k`, naturally in the scheme.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.CommAlgCat

variable (R k : Type u) [CommRing R] [CommRing k] [Algebra R k]

/-- **Points on `k`-algebras are points of the base change.** For a scheme `Y` over `Spec R`, its
points with values in `k`-algebras are the points of the base change `Y ×_{Spec R} Spec k` over
`Spec k`: morphisms `Spec A ⟶ Y` over `Spec R` correspond to morphisms to the pullback over
`Spec k` (`Over.mapPullbackAdj`), naturally in `A` and in `Y`. -/
noncomputable def algPointsFunctorIso :
    algPointsFunctor R k ≅
      Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R k))) ⋙ pointsFunctor k :=
  Functor.isoWhiskerLeft yoneda
      ((Functor.whiskeringLeft _ _ (Type u)).mapIso (NatIso.op (algSpecCompOverMapIso R k))) ≪≫
    Functor.isoWhiskerRight
      (Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap R k)))).compYonedaIso.symm
      ((Functor.whiskeringLeft _ _ (Type u)).obj (algSpec (CommRingCat.of k)).op)

variable {R k}

-- Not `@[simp]`: the type of the left-hand side contains `Functor.comp_obj`, which `simp`
-- rewrites first, so the lemma would not be in simp-normal form.
/-- `algPointsFunctorIso` sends a point to its transpose under `Over.mapPullbackAdj`. -/
theorem algPointsFunctorIso_hom_app_app_apply {Y : Over (Spec (CommRingCat.of R))}
    {A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ}
    (x : (algSpec (CommRingCat.of R)).obj
      (op (_root_.CommAlgCat.restrictScalarsObj (algebraMap R k) A.unop.unop)) ⟶ Y) :
    ((algPointsFunctorIso R k).hom.app Y).app A x =
      (Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap R k)))).homEquiv _ Y
        ((algSpecCompOverMapIso R k).hom.app A.unop ≫ x) :=
  (rfl)

/-- The inverse of `algPointsFunctorIso` sends a point of the base change to its transpose under
`Over.mapPullbackAdj`. -/
theorem algPointsFunctorIso_inv_app_app_apply {Y : Over (Spec (CommRingCat.of R))}
    {A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ}
    (y : (algSpec (CommRingCat.of k)).obj A.unop ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R k)))).obj Y) :
    ((algPointsFunctorIso R k).inv.app Y).app A y =
      (algSpecCompOverMapIso R k).inv.app A.unop ≫
        ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap R k)))).homEquiv _ Y).symm
          y :=
  (rfl)

end TauCeti.CommAlgCat
