/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.Category.Grp.Functor

/-!
# Isomorphisms of commutative Hopf algebras with the same points

Two commutative Hopf algebras `H` and `K` over `R` whose groups of `A`-valued points are both
identified with a group `P A`, compatibly with change of the value algebra `A`, are isomorphic. The
isomorphism is the one given by the Yoneda lemma: precomposition with it matches the points of `H`
and `K` that have the same image in `P A`.

The identifications are only needed for value algebras in the universe of `R`. If they are natural
for value algebras in a further universe, the isomorphism matches the points there too
(`TauCeti.CommHopfAlgCat.apply_comp_isoOfPoints_hom`), because every point is the image of the
generic point `H →ₐ[R] H`.

## Main declarations

* `TauCeti.CommHopfAlgCat.isoOfPoints`: the isomorphism.
* `TauCeti.CommHopfAlgCat.apply_comp_isoOfPoints_hom` and
  `TauCeti.CommHopfAlgCat.apply_comp_isoOfPoints_hom_self`: precomposition with it matches the
  points that have the same image in `P A`.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.CommHopfAlgCat

universe u w

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{u} R}
  (P : CommAlgCat.{u} R → Type*) [∀ A, Mul (P A)]
  (e : ∀ A, HopfAlgebra.points (R := R) (H := H) A ≃* P A)
  (d : ∀ A, HopfAlgebra.points (R := R) (H := K) A ≃* P A)
  (h : ∀ {A B : CommAlgCat.{u} R} (f : A ⟶ B) (x : HopfAlgebra.points (R := R) (H := H) A)
    (y : HopfAlgebra.points (R := R) (H := K) A), e A x = d A y →
      e B (AlgHom.mapValue (H := H) f.hom x) = d B (AlgHom.mapValue (H := K) f.hom y))

/-- **Commutative Hopf algebras with the same points are isomorphic.** If the groups of points of
`H` and of `K` are identified with the same groups `P A`, naturally in `A`, then `K ≅ H`, and
precomposition with this isomorphism matches the points with the same image in `P A`
(`TauCeti.CommHopfAlgCat.apply_comp_isoOfPoints_hom_self`). -/
noncomputable def isoOfPoints : K ≅ H where
  hom := homOfPointsMap (GrpCat.isoOfPoints P e d h).hom
  inv := homOfPointsMap (GrpCat.isoOfPoints P e d h).inv
  hom_inv_id := by rw [← homOfPointsMap_comp, Iso.inv_hom_id, homOfPointsMap_id]
  inv_hom_id := by rw [← homOfPointsMap_comp, Iso.hom_inv_id, homOfPointsMap_id]

/-- **Precomposition with `isoOfPoints`, for value algebras in any universe.** Let `E` and `D` be
functions on the points of `H` and of `K` over `A`. If two points of `H` and `K` over `H` that are
matched by the given identifications have the same value under `E` and `D` after transport along
the point `x : H →ₐ[R] A`, then `D` sends the point of `K` induced by `x` to `E x`. In the universe
of `R` this applies to `E = e A` and `D = d A`, by naturality. -/
theorem apply_comp_isoOfPoints_hom (A : CommAlgCat.{w} R)
    (x : HopfAlgebra.points (R := R) (H := H) A) {G : Type*}
    (E : HopfAlgebra.points (R := R) (H := H) A → G)
    (D : HopfAlgebra.points (R := R) (H := K) A → G)
    (hED : ∀ y : HopfAlgebra.points (R := R) (H := K) (CommAlgCat.of R H),
      e (CommAlgCat.of R H) (toConv (AlgHom.id R H)) = d (CommAlgCat.of R H) y →
        E (AlgHom.mapValue (H := H) x.ofConv (toConv (AlgHom.id R H))) =
          D (AlgHom.mapValue (H := K) x.ofConv y)) :
    D (toConv (x.ofConv.comp ((isoOfPoints P e d h).hom.hom : K →ₐ[R] H))) = E x := by
  have hy := (GrpCat.isoOfPoints_hom_app (F := HopfAlgebra.pointsFunctor (R := R) (H := H))
    (G := HopfAlgebra.pointsFunctor (R := R) (H := K)) P e d h (CommAlgCat.of R H)
    (toConv (AlgHom.id R H))).symm
  have hx : AlgHom.mapValue (H := H) x.ofConv (toConv (AlgHom.id R H)) = x := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]
  rw [← CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, isoOfPoints,
    mapPointsFunctor_homOfPointsMap_app]
  exact (hED _ hy).symm.trans (congrArg E hx)

/-- The points of `H` and `K` that have the same image in `P A` are matched by precomposition with
`isoOfPoints`. -/
theorem apply_comp_isoOfPoints_hom_self (A : CommAlgCat.{u} R)
    (x : HopfAlgebra.points (R := R) (H := H) A) :
    d A (toConv (x.ofConv.comp ((isoOfPoints P e d h).hom.hom : K →ₐ[R] H))) = e A x :=
  apply_comp_isoOfPoints_hom P e d h A x _ _ fun y hy ↦ h (CommAlgCat.ofHom x.ofConv) _ y hy

end TauCeti.CommHopfAlgCat
