/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.Category.Grp.Functor

/-!
# Morphisms of commutative Hopf algebras from their points

If the groups of `A`-valued points of a commutative Hopf algebra `K` over `R` are identified with
groups `P A`, then homomorphisms from the points of `H` to the groups `P A` that are compatible with
change of the value algebra `A` come from a morphism `K ⟶ H`
(`TauCeti.CommHopfAlgCat.homOfPoints`).

Two commutative Hopf algebras `H` and `K` over `R` whose groups of `A`-valued points are both
identified with a group `P A`, compatibly with change of the value algebra `A`, are isomorphic. The
isomorphism is the one given by the Yoneda lemma: precomposition with it matches the points of `H`
and `K` that have the same image in `P A`.

The identifications are only needed for value algebras in the universe of `R`. If they are natural
for value algebras in a further universe, the morphisms have the expected effect on the points there
too (`TauCeti.CommHopfAlgCat.apply_comp_homOfPoints`), because every point is the image of the
generic point `H →ₐ[R] H`.

## Main declarations

* `TauCeti.CommHopfAlgCat.homOfPoints`: the morphism with a given effect on points, and
  `TauCeti.CommHopfAlgCat.apply_comp_homOfPoints_self`: its effect on points;
  `TauCeti.CommHopfAlgCat.apply_comp_homOfPoints` is the version for value algebras in any universe.
* `CategoryTheory.Iso.isoOfPointsFunctorIso`: the isomorphism given by an isomorphism of
  functors of points.
* `TauCeti.CommHopfAlgCat.isoOfPoints`: the isomorphism given by identifications with `P A`.
* `TauCeti.CommHopfAlgCat.apply_comp_isoOfPoints_hom` and
  `TauCeti.CommHopfAlgCat.apply_comp_isoOfPoints_hom_self`: precomposition with it matches the
  points that have the same image in `P A`; `TauCeti.CommHopfAlgCat.apply_comp_isoOfPoints_inv` and
  `TauCeti.CommHopfAlgCat.apply_comp_isoOfPoints_inv_self` are the versions for its inverse.
* `TauCeti.CommHopfAlgCat.mapDomain_comp_hom`: the map on points induced by a composite.
* `TauCeti.CommHopfAlgCat.mapDomain_inv_mapDomain_hom` and
  `TauCeti.CommHopfAlgCat.mapDomain_hom_mapDomain_inv`: on points, an isomorphism cancels with its
  inverse.
* `TauCeti.CommHopfAlgCat.hom_ext_of_apply_points`: a morphism is determined by its effect on
  points; `TauCeti.CommHopfAlgCat.algHom_ext_of_apply_points` is the version for homomorphisms of
  algebras, and `TauCeti.CommHopfAlgCat.aut_ext_of_mapDomain` the one for automorphisms.
* `TauCeti.CommHopfAlgCat.isIso_of_bijective_points`: a coordinate morphism which is bijective on
  points is an isomorphism.
* `CategoryTheory.Iso.hom_app_mapDomain_homOfPointsMap_comp_inv`,
  `CategoryTheory.Iso.bialgHom_ext_of_pointsIso` and
  `CategoryTheory.Iso.isCentralPoint_homOfPointsMap_comp_inv`: homomorphisms to an affine group
  whose functor of points is identified with a group functor `F`. They are given by natural
  transformations to `F` and determined by them, and they are central if the values are.
* `TauCeti.CommHopfAlgCat.isoOfPointsTower`,
  `TauCeti.CommHopfAlgCat.apply_comp_isoOfPointsTower_hom` and
  `TauCeti.CommHopfAlgCat.apply_comp_isoOfPointsTower_inv`: the versions for points described with
  an intermediate base ring, as for a base change.
-/

public section

open CategoryTheory WithConv TauCeti TauCeti.CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{u} R}

/-- Restricting a point along the identity gives the point back. This is the form of
`BialgHom.mapDomain_id` for points written as algebra homomorphisms. -/
theorem toConv_comp_id_hom {G : _root_.CommHopfAlgCat.{u} R} {A : Type*} [CommSemiring A]
    [Algebra R A] (x : WithConv (G →ₐ[R] A)) :
    toConv (x.ofConv.comp ((𝟙 G : G ⟶ G).hom : G →ₐ[R] G)) = x := by
  rw [hom_id_eq_bialgHom_id, BialgHom.id_toAlgHom, AlgHom.comp_id, toConv_ofConv]

/-- Restricting a point along a composite `f ≫ g` is restricting it along `g` and then along `f`.
This is the form of `BialgHom.mapDomain_comp` for points written as algebra homomorphisms. -/
theorem toConv_comp_comp_hom {G H K : _root_.CommHopfAlgCat.{u} R} (f : G ⟶ H) (g : H ⟶ K)
    {A : Type*} [CommSemiring A] [Algebra R A] (x : WithConv (K →ₐ[R] A)) :
    toConv (x.ofConv.comp ((f ≫ g).hom : G →ₐ[R] K)) =
      toConv ((toConv (x.ofConv.comp (g.hom : H →ₐ[R] K))).ofConv.comp (f.hom : G →ₐ[R] H)) := by
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom, ofConv_toConv, AlgHom.comp_assoc]

/-- **Composition on points.** The map on points induced by a composite `f ≫ g` is the composite of
the maps induced by `g` and by `f`. This is `BialgHom.mapDomain_comp` for morphisms of the
category. -/
theorem mapDomain_comp_hom {G H K : _root_.CommHopfAlgCat.{v} R} (f : G ⟶ H) (g : H ⟶ K)
    {A : Type*} [CommSemiring A] [Algebra R A] (x : WithConv (K →ₐ[R] A)) :
    BialgHom.mapDomain (f ≫ g).hom x = BialgHom.mapDomain f.hom (BialgHom.mapDomain g.hom x) := by
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- On points, the inverse of an isomorphism of affine groups cancels with the isomorphism. -/
-- `simp↓`, because otherwise `BialgHom.mapDomain_apply` rewrites the inner restriction first.
@[simp↓]
theorem mapDomain_hom_mapDomain_inv {G H : _root_.CommHopfAlgCat.{v} R} (i : G ≅ H) {A : Type*}
    [CommSemiring A] [Algebra R A] (x : WithConv (G →ₐ[R] A)) :
    BialgHom.mapDomain i.hom.hom (BialgHom.mapDomain i.inv.hom x) = x := by
  ext
  simp

/-- On points, an isomorphism of affine groups cancels with its inverse. -/
@[simp↓]
theorem mapDomain_inv_mapDomain_hom {G H : _root_.CommHopfAlgCat.{v} R} (i : G ≅ H) {A : Type*}
    [CommSemiring A] [Algebra R A] (x : WithConv (H →ₐ[R] A)) :
    BialgHom.mapDomain i.inv.hom (BialgHom.mapDomain i.hom.hom x) = x :=
  mapDomain_hom_mapDomain_inv i.symm x

/-- Restricting a point of `K` along the inverse of an isomorphism `K ≅ H` and then along the
isomorphism gives the point back. This is the form of
`TauCeti.CommHopfAlgCat.mapDomain_hom_mapDomain_inv` for points written as algebra homomorphisms. -/
theorem toConv_comp_inv_comp_hom (i : K ≅ H) {A : CommAlgCat.{w} R}
    (y : HopfAlgebra.points (R := R) (H := K) A) :
    toConv ((y.ofConv.comp (i.inv.hom : H →ₐ[R] K)).comp (i.hom.hom : K →ₐ[R] H)) = y := by
  simpa only [BialgHom.mapDomain_apply, ofConv_toConv] using mapDomain_hom_mapDomain_inv i y

/-- **Algebra homomorphisms to a commutative algebra are determined by their effect on points.** It
is enough to compare the induced points of the source after an injective map `F A`. -/
theorem algHom_ext_of_apply_points {K : Type*} [Semiring K] [Algebra R K] {B : Type w} [CommRing B]
    [Algebra R B] {f g : K →ₐ[R] B} {P : CommAlgCat.{w} R → Type*}
    (F : ∀ A : CommAlgCat.{w} R, WithConv (K →ₐ[R] A) → P A) (hF : ∀ A, Function.Injective (F A))
    (hfg : ∀ (A : CommAlgCat.{w} R) (x : WithConv (B →ₐ[R] A)),
      F A (toConv (x.ofConv.comp f)) = F A (toConv (x.ofConv.comp g))) : f = g :=
  toConv_injective (hF _ (hfg (CommAlgCat.of R B) (toConv (AlgHom.id R B))))

/-- **Morphisms of commutative Hopf algebras are determined by their effect on points.** It is
enough to compare the induced points of the source after an injective map `F A`. -/
theorem hom_ext_of_apply_points {H K : _root_.CommHopfAlgCat.{w} R} {f g : K ⟶ H}
    {P : CommAlgCat.{w} R → Type*} (F : ∀ A, HopfAlgebra.points (R := R) (H := K) A → P A)
    (hF : ∀ A, Function.Injective (F A))
    (hfg : ∀ (A : CommAlgCat.{w} R) (x : HopfAlgebra.points (R := R) (H := H) A),
      F A (toConv (x.ofConv.comp (f.hom : K →ₐ[R] H))) =
        F A (toConv (x.ofConv.comp (g.hom : K →ₐ[R] H)))) : f = g :=
  _root_.CommHopfAlgCat.hom_ext <| BialgHom.coe_toAlgHom_injective <|
    algHom_ext_of_apply_points F hF hfg

/-- **Automorphisms of a commutative Hopf algebra are determined by their effect on points.** -/
theorem aut_ext_of_mapDomain {H : _root_.CommHopfAlgCat.{w} R} {σ τ : Aut H}
    (h : ∀ (A : Type w) [CommRing A] [Algebra R A] (x : WithConv (H →ₐ[R] A)),
      BialgHom.mapDomain σ.asIso.hom.hom x = BialgHom.mapDomain τ.asIso.hom.hom x) : σ = τ :=
  Aut.ext <| Iso.ext <| hom_ext_of_apply_points (P := fun A ↦ WithConv (H →ₐ[R] A))
    (fun _ x ↦ x) (fun _ ↦ Function.injective_id) fun A x ↦ by
      simpa only [BialgHom.mapDomain_apply] using h A x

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

namespace CategoryTheory.Iso

variable {R : Type u} [CommRing R] {H J K : _root_.CommHopfAlgCat.{u} R}

/-! ### Isomorphic functors of points -/

/-- **Commutative Hopf algebras with isomorphic functors of points are isomorphic**, by the Yoneda
lemma. On points the isomorphism is `e` (`TauCeti.CommHopfAlgCat.mapPointsFunctor_homOfPointsMap`).
Like `TauCeti.CommHopfAlgCat.homOfPointsMap` it is contravariant. -/
noncomputable def isoOfPointsFunctorIso
    (e : HopfAlgebra.pointsFunctor (R := R) (H := H) ≅
      HopfAlgebra.pointsFunctor (R := R) (H := K)) : K ≅ H :=
  ((pointsFunctor (R := R)).preimageIso (X := Opposite.op H) (Y := Opposite.op K) e).unop

/-- The morphism of `isoOfPointsFunctorIso e` is the one that induces `e.hom` on points. -/
@[simp]
theorem isoOfPointsFunctorIso_hom
    (e : HopfAlgebra.pointsFunctor (R := R) (H := H) ≅
      HopfAlgebra.pointsFunctor (R := R) (H := K)) :
    (isoOfPointsFunctorIso e).hom = homOfPointsMap e.hom := by
  -- `CommHopfAlgCat.Hom.mapPointsFunctor φ` is by definition `pointsFunctor.map φ.op`. The `have`
  -- states the property of `Functor.preimageIso` in the first of these two forms.
  have h : CommHopfAlgCat.Hom.mapPointsFunctor (isoOfPointsFunctorIso e).hom = e.hom :=
    (pointsFunctor (R := R)).map_preimage (X := Opposite.op H) (Y := Opposite.op K) e.hom
  rw [← h, homOfPointsMap_mapPointsFunctor]

/-- The inverse of `isoOfPointsFunctorIso e` is the morphism that induces `e.inv` on points. -/
@[simp]
theorem isoOfPointsFunctorIso_inv
    (e : HopfAlgebra.pointsFunctor (R := R) (H := H) ≅
      HopfAlgebra.pointsFunctor (R := R) (H := K)) :
    (isoOfPointsFunctorIso e).inv = homOfPointsMap e.inv := by
  -- As for `isoOfPointsFunctorIso_hom`, the `have` restates the property of `Functor.preimageIso`.
  have h : CommHopfAlgCat.Hom.mapPointsFunctor (isoOfPointsFunctorIso e).inv = e.inv :=
    (pointsFunctor (R := R)).map_preimage (X := Opposite.op K) (Y := Opposite.op H) e.inv
  rw [← h, homOfPointsMap_mapPointsFunctor]

/-! ### Homomorphisms to an affine group that represents a functor -/

section Represents

variable {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} (α : HopfAlgebra.pointsFunctor (R := R) (H := J) ≅ F)
  (β : HopfAlgebra.pointsFunctor (R := R) (H := K) ⟶ F)

/-- Let the affine group `Spec J` represent the group functor `F` through `α`. The homomorphism
`Spec K → Spec J` that a natural transformation `β` from the points of `Spec K` to `F` defines is
`β` on points. -/
theorem hom_app_mapDomain_homOfPointsMap_comp_inv (A : CommAlgCat.{u} R)
    (x : WithConv (K →ₐ[R] A)) :
    α.hom.app A (BialgHom.mapDomain (homOfPointsMap (β ≫ α.inv)).hom x) = β.app A x := by
  rw [BialgHom.mapDomain_apply, ← CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
    mapPointsFunctor_homOfPointsMap, NatTrans.comp_app]
  -- `GrpCat.comp_apply` does not rewrite here, because the values of the functor of points are the
  -- groups of points only after unfolding the functor. `exact` unfolds it.
  exact α.inv_hom_id_app_apply A (β.app A x)

/-- Let the affine group `Spec J` represent the group functor `F` through `α`. Two homomorphisms
from an affine monoid `Spec K` to `Spec J` are equal if they induce the same maps from the points of
`Spec K` to `F`. -/
theorem bialgHom_ext_of_pointsIso {F : CommAlgCat.{w} R ⥤ GrpCat.{max u w}}
    (α : HopfAlgebra.pointsFunctor (R := R) (H := J) ≅ F) {K : Type w} [CommRing K] [Bialgebra R K]
    {f g : J →ₐc[R] K} (hfg : ∀ (A : CommAlgCat.{w} R) (x : WithConv (K →ₐ[R] A)),
      α.hom.app A (BialgHom.mapDomain f x) = α.hom.app A (BialgHom.mapDomain g x)) : f = g :=
  BialgHom.coe_toAlgHom_injective <| algHom_ext_of_apply_points (fun A ↦ α.hom.app A)
    (fun A ↦ (ConcreteCategory.bijective_of_isIso (α.hom.app A)).1) fun A x ↦ by
      simpa only [BialgHom.mapDomain_apply] using hfg A x

/-- Let the affine group `Spec J` represent the group functor `F` through `α`. If the values of a
natural transformation `β` from the points of `Spec K` to `F` are central in the groups `F(A)`, then
the homomorphism `Spec K → Spec J` that `β` defines is central. -/
theorem isCentralPoint_homOfPointsMap_comp_inv
    (hβ : ∀ (A : CommAlgCat.{u} R) (x : WithConv (K →ₐ[R] A)),
      β.app A x ∈ Subgroup.center (F.obj A)) :
    HopfAlgebra.IsCentralPoint (toConv (homOfPointsMap (β ≫ α.inv)).hom.toAlgHom) := by
  refine (HopfAlgebra.isCentralPoint_def _).2 fun B _ _ φ g ↦ ?_
  let A := CommAlgCat.of R B
  have h := α.hom_app_mapDomain_homOfPointsMap_comp_inv β A (toConv φ)
  have hc := Subgroup.mem_center_iff.1 (hβ A (toConv φ)) (α.hom.app A g)
  rw [← h] at hc
  rw [← BialgHom.mapDomain_toConv]
  -- The value of the functor of points at `A` is the group of points `J →ₐ[R] B` after unfolding
  -- the functor. `exact` unfolds it.
  exact Commute.of_map (f := (α.hom.app A).hom)
    (ConcreteCategory.bijective_of_isIso (α.hom.app A)).1 hc.symm

end Represents

end CategoryTheory.Iso

namespace TauCeti.CommHopfAlgCat

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{u} R}

section Hom

variable (P : CommAlgCat.{u} R → Type*) [∀ A, Mul (P A)]
  (e : ∀ A, HopfAlgebra.points (R := R) (H := H) A →ₙ* P A)
  (d : ∀ A, HopfAlgebra.points (R := R) (H := K) A ≃* P A)
  (h : ∀ {A B : CommAlgCat.{u} R} (f : A ⟶ B) (x : HopfAlgebra.points (R := R) (H := H) A)
    (y : HopfAlgebra.points (R := R) (H := K) A), e A x = d A y →
      e B (AlgHom.mapValue (H := H) f.hom x) = d B (AlgHom.mapValue (H := K) f.hom y))

/-- **The morphism of commutative Hopf algebras with a given effect on points.** If the groups of
points of `K` are identified with groups `P A`, then homomorphisms from the points of `H` to `P A`,
natural in `A`, come from a morphism `K ⟶ H`. -/
noncomputable def homOfPoints : K ⟶ H :=
  homOfPointsMap (GrpCat.homOfPoints P e d h)

/-- **Precomposition with `homOfPoints`, for value algebras in any universe.** Let `E` and `D` be
functions on the points of `H` and of `K` over `A`, and suppose that points of `H` and `K` over an
algebra `B` in the universe of `R` that have the same image in `P B` have the same value under `E`
and `D` after transport along any `φ : B →ₐ[R] A`. Then `D` sends the point of `K` induced by a
point `x` of `H` to `E x`. -/
theorem apply_comp_homOfPoints {A : CommAlgCat.{w} R} {G : Type*}
    (E : HopfAlgebra.points (R := R) (H := H) A → G)
    (D : HopfAlgebra.points (R := R) (H := K) A → G)
    (hED : ∀ (B : CommAlgCat.{u} R) (φ : B →ₐ[R] A) (x : HopfAlgebra.points (R := R) (H := H) B)
      (y : HopfAlgebra.points (R := R) (H := K) B), e B x = d B y →
        E (AlgHom.mapValue (H := H) φ x) = D (AlgHom.mapValue (H := K) φ y))
    (x : HopfAlgebra.points (R := R) (H := H) A) :
    D (toConv (x.ofConv.comp ((homOfPoints P e d h).hom : K →ₐ[R] H))) = E x := by
  have hy := (GrpCat.homOfPoints_app (F := HopfAlgebra.pointsFunctor (R := R) (H := H))
    (G := HopfAlgebra.pointsFunctor (R := R) (H := K)) P e d h (CommAlgCat.of R H)
    (toConv (AlgHom.id R H))).symm
  have hx : AlgHom.mapValue (H := H) x.ofConv (toConv (AlgHom.id R H)) = x := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]
  rw [← CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, homOfPoints,
    mapPointsFunctor_homOfPointsMap_app]
  -- The value of `HopfAlgebra.pointsFunctor` is the group of points only by definition, so the
  -- equality of points is given with `exact`.
  exact (hED (CommAlgCat.of R H) x.ofConv _ _ hy).symm.trans (congrArg E hx)

/-- **`homOfPoints` has the given effect on points**: precomposition with it sends a point `x` of
`H` to the point of `K` whose image in `P A` is `e A x`. -/
theorem apply_comp_homOfPoints_self (A : CommAlgCat.{u} R)
    (x : HopfAlgebra.points (R := R) (H := H) A) :
    d A (toConv (x.ofConv.comp ((homOfPoints P e d h).hom : K →ₐ[R] H))) = e A x :=
  apply_comp_homOfPoints P e d h (e A) (d A) (fun _ φ x y hy ↦ h (CommAlgCat.ofHom φ) x y hy) x

end Hom

section Points

variable (P : CommAlgCat.{u} R → Type*) [∀ A, Mul (P A)]
  (e : ∀ A, HopfAlgebra.points (R := R) (H := H) A ≃* P A)
  (d : ∀ A, HopfAlgebra.points (R := R) (H := K) A ≃* P A)
  (h : ∀ {A B : CommAlgCat.{u} R} (f : A ⟶ B) (x : HopfAlgebra.points (R := R) (H := H) A)
    (y : HopfAlgebra.points (R := R) (H := K) A), e A x = d A y →
      e B (AlgHom.mapValue (H := H) f.hom x) = d B (AlgHom.mapValue (H := K) f.hom y))

/-- **Commutative Hopf algebras with the same points are isomorphic.** If the groups of points of
`H` and of `K` are identified with the same groups `P A`, naturally in `A`, then `K ≅ H`, and
precomposition with this isomorphism matches the points with the same image in `P A`
(`TauCeti.CommHopfAlgCat.apply_comp_isoOfPoints_hom_self`). -/
noncomputable def isoOfPoints : K ≅ H :=
  Iso.isoOfPointsFunctorIso (GrpCat.isoOfPoints P e d h)

/-- The forward direction of `isoOfPoints` is `homOfPoints`. -/
theorem isoOfPoints_hom :
    (isoOfPoints P e d h).hom = homOfPoints P (fun A ↦ (e A).toMulHom) d h :=
  (Iso.isoOfPointsFunctorIso_hom _).trans <| congrArg homOfPointsMap <| GrpCat.isoOfPoints_hom
    (F := HopfAlgebra.pointsFunctor (R := R) (H := H))
    (G := HopfAlgebra.pointsFunctor (R := R) (H := K)) P e d h

/-- **Precomposition with `isoOfPoints`, for value algebras in any universe.** Let `E` and `D` be
functions on the points of `H` and of `K` over `A`, and suppose that points of `H` and `K` over an
algebra `B` in the universe of `R` that are matched by the given identifications have the same value
under `E` and `D` after transport along any `φ : B →ₐ[R] A`. Then `D` sends the point of `K` induced
by a point `x` of `H` to `E x`. This applies when the identifications are natural for value algebras
in both universes. -/
theorem apply_comp_isoOfPoints_hom {A : CommAlgCat.{w} R} {G : Type*}
    (E : HopfAlgebra.points (R := R) (H := H) A → G)
    (D : HopfAlgebra.points (R := R) (H := K) A → G)
    (hED : ∀ (B : CommAlgCat.{u} R) (φ : B →ₐ[R] A) (x : HopfAlgebra.points (R := R) (H := H) B)
      (y : HopfAlgebra.points (R := R) (H := K) B), e B x = d B y →
        E (AlgHom.mapValue (H := H) φ x) = D (AlgHom.mapValue (H := K) φ y))
    (x : HopfAlgebra.points (R := R) (H := H) A) :
    D (toConv (x.ofConv.comp ((isoOfPoints P e d h).hom.hom : K →ₐ[R] H))) = E x := by
  rw [isoOfPoints_hom]
  exact apply_comp_homOfPoints P (fun A ↦ (e A).toMulHom) d h E D hED x

/-- The points of `H` and `K` that have the same image in `P A` are matched by precomposition with
`isoOfPoints`. -/
theorem apply_comp_isoOfPoints_hom_self (A : CommAlgCat.{u} R)
    (x : HopfAlgebra.points (R := R) (H := H) A) :
    d A (toConv (x.ofConv.comp ((isoOfPoints P e d h).hom.hom : K →ₐ[R] H))) = e A x :=
  apply_comp_isoOfPoints_hom P e d h (e A) (d A) (fun _ φ x y hy ↦ h (CommAlgCat.ofHom φ) x y hy) x

/-- **Precomposition with the inverse of `isoOfPoints`, for value algebras in any universe**: under
the hypotheses of `TauCeti.CommHopfAlgCat.apply_comp_isoOfPoints_hom`, `E` sends the point of `H`
induced by a point `y` of `K` to `D y`. -/
theorem apply_comp_isoOfPoints_inv {A : CommAlgCat.{w} R} {G : Type*}
    (E : HopfAlgebra.points (R := R) (H := H) A → G)
    (D : HopfAlgebra.points (R := R) (H := K) A → G)
    (hED : ∀ (B : CommAlgCat.{u} R) (φ : B →ₐ[R] A) (x : HopfAlgebra.points (R := R) (H := H) B)
      (y : HopfAlgebra.points (R := R) (H := K) B), e B x = d B y →
        E (AlgHom.mapValue (H := H) φ x) = D (AlgHom.mapValue (H := K) φ y))
    (y : HopfAlgebra.points (R := R) (H := K) A) :
    E (toConv (y.ofConv.comp ((isoOfPoints P e d h).inv.hom : H →ₐ[R] K))) = D y :=
  (apply_comp_isoOfPoints_hom P e d h E D hED _).symm.trans
    (congrArg D (toConv_comp_inv_comp_hom _ y))

/-- The points of `H` and `K` that have the same image in `P A` are matched by precomposition with
the inverse of `isoOfPoints`. -/
theorem apply_comp_isoOfPoints_inv_self (A : CommAlgCat.{u} R)
    (y : HopfAlgebra.points (R := R) (H := K) A) :
    e A (toConv (y.ofConv.comp ((isoOfPoints P e d h).inv.hom : H →ₐ[R] K))) = d A y :=
  apply_comp_isoOfPoints_inv P e d h (e A) (d A) (fun _ φ x y hy ↦ h (CommAlgCat.ofHom φ) x y hy) y

end Points

section Tower

/-! ### Points described with an intermediate base ring

For a base change along `S → R`, the points over an `R`-algebra `A` are described through the
`S`-algebra structure of `A`. The declarations below take identifications of points for `R`-algebras
that carry a compatible `S`-algebra structure. -/

variable {S : Type*} [CommRing S] [Algebra S R]
  (P : ∀ (A : Type u) [CommRing A] [Algebra R A], Type*)
  [∀ (A : Type u) [CommRing A] [Algebra R A], Mul (P A)]
  (e : ∀ (A : Type u) [CommRing A] [Algebra R A],
    HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R A) ≃* P A)
  (d : ∀ (A : Type u) [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower S R A],
    HopfAlgebra.points (R := R) (H := K) (CommAlgCat.of R A) ≃* P A)
  (h : ∀ {A B : Type u} [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower S R A]
    [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower S R B] (φ : A →ₐ[R] B)
    (x : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R A))
    (y : HopfAlgebra.points (R := R) (H := K) (CommAlgCat.of R A)), e A x = d A y →
      e B (AlgHom.mapValue (H := H) φ x) = d B (AlgHom.mapValue (H := K) φ y))

include h in
/-- The naturality hypothesis, for the restriction of scalars to `S`. -/
private theorem tower_naturality {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (x : HopfAlgebra.points (R := R) (H := H) A) (y : HopfAlgebra.points (R := R) (H := K) A)
    (hxy : e A x =
      letI : Algebra S A := Algebra.compHom A (algebraMap S R)
      haveI : IsScalarTower S R A := .of_algebraMap_eq' rfl
      d A y) :
    e B (AlgHom.mapValue (H := H) φ.hom x) =
      letI : Algebra S B := Algebra.compHom B (algebraMap S R)
      haveI : IsScalarTower S R B := .of_algebraMap_eq' rfl
      d B (AlgHom.mapValue (H := K) φ.hom y) :=
  letI : Algebra S A := Algebra.compHom A (algebraMap S R)
  haveI : IsScalarTower S R A := .of_algebraMap_eq' rfl
  letI : Algebra S B := Algebra.compHom B (algebraMap S R)
  haveI : IsScalarTower S R B := .of_algebraMap_eq' rfl
  h φ.hom x y hxy

/-- **Commutative Hopf algebras with the same points are isomorphic**, when the points of `K` over
an `R`-algebra are described through its structure of algebra over a ring `S` with a map `S → R`.
The scalars of an `R`-algebra are restricted to `S`. -/
noncomputable def isoOfPointsTower : K ≅ H :=
  isoOfPoints (fun A ↦ P A) (fun A ↦ e A)
    (fun A ↦
      letI : Algebra S A := Algebra.compHom A (algebraMap S R)
      haveI : IsScalarTower S R A := .of_algebraMap_eq' rfl
      d A)
    fun φ ↦ tower_naturality P e d h φ

/-- **Precomposition with `isoOfPointsTower`, for value algebras in any universe**: the analogue of
`TauCeti.CommHopfAlgCat.apply_comp_isoOfPoints_hom`. -/
theorem apply_comp_isoOfPointsTower_hom {A : CommAlgCat.{w} R} {G : Type*}
    (E : HopfAlgebra.points (R := R) (H := H) A → G)
    (D : HopfAlgebra.points (R := R) (H := K) A → G)
    (hED : ∀ (B : Type u) [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower S R B]
      (φ : B →ₐ[R] A) (x : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R B))
      (y : HopfAlgebra.points (R := R) (H := K) (CommAlgCat.of R B)), e B x = d B y →
        E (AlgHom.mapValue (H := H) φ x) = D (AlgHom.mapValue (H := K) φ y))
    (x : HopfAlgebra.points (R := R) (H := H) A) :
    D (toConv (x.ofConv.comp ((isoOfPointsTower P e d h).hom.hom : K →ₐ[R] H))) = E x := by
  unfold isoOfPointsTower
  exact apply_comp_isoOfPoints_hom _ _ _ (fun φ ↦ tower_naturality P e d h φ) E D (fun B φ x y hxy ↦
    letI : Algebra S B := Algebra.compHom B (algebraMap S R)
    haveI : IsScalarTower S R B := .of_algebraMap_eq' rfl
    hED B φ x y hxy) x

/-- **Precomposition with the inverse of `isoOfPointsTower`, for value algebras in any universe**:
the analogue of `TauCeti.CommHopfAlgCat.apply_comp_isoOfPoints_inv`. -/
theorem apply_comp_isoOfPointsTower_inv {A : CommAlgCat.{w} R} {G : Type*}
    (E : HopfAlgebra.points (R := R) (H := H) A → G)
    (D : HopfAlgebra.points (R := R) (H := K) A → G)
    (hED : ∀ (B : Type u) [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower S R B]
      (φ : B →ₐ[R] A) (x : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R B))
      (y : HopfAlgebra.points (R := R) (H := K) (CommAlgCat.of R B)), e B x = d B y →
        E (AlgHom.mapValue (H := H) φ x) = D (AlgHom.mapValue (H := K) φ y))
    (y : HopfAlgebra.points (R := R) (H := K) A) :
    E (toConv (y.ofConv.comp ((isoOfPointsTower P e d h).inv.hom : H →ₐ[R] K))) = D y :=
  (apply_comp_isoOfPointsTower_hom P e d h E D hED _).symm.trans
    (congrArg D (toConv_comp_inv_comp_hom _ y))

end Tower

end TauCeti.CommHopfAlgCat
