/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda

/-!
# Coordinate morphisms from homomorphisms on points

Let `H` and `K` be commutative Hopf algebras over `R`. A family of group homomorphisms
`f A : H(A) → K(A)` on the points with values in commutative `R`-algebras `A`, natural in `A`, comes
from a unique morphism `K ⟶ H` of Hopf algebras. `TauCeti.CommHopfAlgCat.homOfPointsMap` states this
for natural transformations of functors of points. This file restates it for the family of
homomorphisms itself, so that a morphism of group schemes given by a formula on points needs only
that formula and its naturality.

## Main declarations

* `TauCeti.CommHopfAlgCat.homOfPointsHom`: the coordinate morphism of a natural family of group
  homomorphisms on points.
* `TauCeti.CommHopfAlgCat.toConv_comp_homOfPointsHom`: on a point `p` with values in an algebra in
  any universe, it is the image under `p` of the value of `f` at the generic point.
* `TauCeti.CommHopfAlgCat.toConv_comp_homOfPointsHom_eq`: on such a point it is given by any map
  compatible with `f`, so by the formula defining `f` when that makes sense in every universe.
* `TauCeti.CommHopfAlgCat.toConv_comp_hom_comp`: composites of coordinate morphisms on points.
* `TauCeti.CommHopfAlgCat.isIso_of_bijective_points`: a coordinate morphism which is bijective on
  points is an isomorphism.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.CommHopfAlgCat

universe u w

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{u} R}

variable (f : ∀ (A : Type u) [CommRing A] [Algebra R A],
    HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R A) →*
      HopfAlgebra.points (R := R) (H := K) (CommAlgCat.of R A))
  (hf : ∀ {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R A)),
    AlgHom.mapValue (H := K) φ (f A p) = f B (AlgHom.mapValue (H := H) φ p))

/-- The natural transformation of a natural family of group homomorphisms on points. -/
private noncomputable def pointsHomMap :
    HopfAlgebra.pointsFunctor.{u, u, u} (R := R) (H := H) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := K) where
  app A := GrpCat.ofHom (f A)
  naturality {A B} φ := by
    ext p
    -- Evaluate categorical composition before rewriting the functor's action on points.
    change f B ((HopfAlgebra.pointsFunctor.map φ) p) =
      (HopfAlgebra.pointsFunctor.map φ) (f A p)
    exact (congrArg (f B) (HopfAlgebra.pointsFunctor_map_eq_mapValue φ p)).trans
      ((hf φ.hom p).symm.trans (HopfAlgebra.pointsFunctor_map_eq_mapValue φ (f A p)).symm)

private theorem pointsHomMap_app_apply (A : Type u) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R A)) :
    (pointsHomMap f hf).app (CommAlgCat.of R A) p = f A p :=
  -- The component is `GrpCat.ofHom (f A)`, but its source is spelled `pointsFunctor.obj A` rather
  -- than `points A`, so `GrpCat.hom_ofHom` does not rewrite here.
  rfl

/-- **The coordinate morphism of a natural family of group homomorphisms on points**: the morphism
`K ⟶ H` of commutative Hopf algebras whose precomposition is `f A : H(A) → K(A)` on `A`-valued
points. -/
noncomputable def homOfPointsHom : K ⟶ H :=
  homOfPointsMap (pointsHomMap f hf)

/-- **The coordinate morphism on points**, over value algebras of any universe: a point `p` goes to
the image under `p` of the value of `f` at the generic point. -/
theorem toConv_comp_homOfPointsHom {A : Type w} [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R A)) :
    toConv (p.ofConv.comp ((homOfPointsHom f hf).hom : K →ₐ[R] H)) =
      AlgHom.mapValue (H := K) p.ofConv (f H (toConv (AlgHom.id R H))) := by
  rw [homOfPointsHom, ← CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
    mapPointsFunctor_homOfPointsMap_app, pointsHomMap_app_apply]

/-- **Precomposition with the coordinate morphism is given by the formula defining `f`**, over value
algebras of any universe: if `g : H(A) → K(A)` is compatible with `f` along `p : H → A`, the
coordinate morphism sends `p` to `g p`. For `A` in the universe of `R` one can take `g = f A`, and
the hypothesis is `hf`. -/
theorem toConv_comp_homOfPointsHom_eq {A : Type w} [CommRing A] [Algebra R A]
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R A) →
      HopfAlgebra.points (R := R) (H := K) (CommAlgCat.of R A))
    (p : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R A))
    (hg : AlgHom.mapValue (H := K) p.ofConv (f H (toConv (AlgHom.id R H))) =
      g (AlgHom.mapValue (H := H) p.ofConv (toConv (AlgHom.id R H)))) :
    toConv (p.ofConv.comp ((homOfPointsHom f hf).hom : K →ₐ[R] H)) = g p := by
  rw [toConv_comp_homOfPointsHom, hg, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id,
    toConv_ofConv]

/-- Precomposition of a point with a composite of coordinate morphisms is the composite of the
precompositions. -/
theorem toConv_comp_hom_comp {L : _root_.CommHopfAlgCat.{u} R} (φ : L ⟶ K) (ψ : K ⟶ H)
    {A : Type w} [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R A)) :
    toConv (p.ofConv.comp ((φ ≫ ψ).hom : L →ₐ[R] H)) =
      toConv ((toConv (p.ofConv.comp (ψ.hom : K →ₐ[R] H))).ofConv.comp (φ.hom : L →ₐ[R] K)) :=
  rfl

/-- **A coordinate morphism which is bijective on points is an isomorphism.** It is enough to
consider points with values in algebras in the universe of `R`. The converse is
`TauCeti.CommHopfAlgCat.mapPointsFunctor_app_bijective_of_isIso`. -/
theorem isIso_of_bijective_points (φ : K ⟶ H)
    (hφ : ∀ (A : Type u) [CommRing A] [Algebra R A], Function.Bijective
      fun p : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R A) ↦
        toConv (p.ofConv.comp (φ.hom : K →ₐ[R] H))) : IsIso φ := by
  have (A : CommAlgCat.{u} R) :
      IsIso ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u} φ).app A) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr <|
      (funext fun p ↦ (_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply φ A p).symm) ▸ hφ A
  have := NatIso.isIso_of_isIso_app (_root_.CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u} φ)
  exact isIso_of_isIso_mapPointsFunctor φ

end TauCeti.CommHopfAlgCat
