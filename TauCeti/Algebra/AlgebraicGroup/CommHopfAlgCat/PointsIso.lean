/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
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
* `TauCeti.CommHopfAlgCat.isoOfPoints`: the isomorphism.
* `TauCeti.CommHopfAlgCat.apply_comp_isoOfPoints_hom` and
  `TauCeti.CommHopfAlgCat.apply_comp_isoOfPoints_hom_self`: precomposition with it matches the
  points that have the same image in `P A`; `TauCeti.CommHopfAlgCat.apply_comp_isoOfPoints_inv` and
  `TauCeti.CommHopfAlgCat.apply_comp_isoOfPoints_inv_self` are the versions for its inverse.
* `TauCeti.CommHopfAlgCat.hom_ext_of_apply_points`: a morphism is determined by its effect on
  points.
* `TauCeti.CommHopfAlgCat.isoOfPointsTower`,
  `TauCeti.CommHopfAlgCat.apply_comp_isoOfPointsTower_hom` and
  `TauCeti.CommHopfAlgCat.apply_comp_isoOfPointsTower_inv`: the versions for points described with
  an intermediate base ring, as for a base change.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.CommHopfAlgCat

universe u w

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{u} R}

/-- Restricting a point of `K` along the inverse of an isomorphism `K ≅ H` and then along the
isomorphism gives the point back. -/
theorem toConv_comp_inv_comp_hom (i : K ≅ H) {A : CommAlgCat.{w} R}
    (y : HopfAlgebra.points (R := R) (H := K) A) :
    toConv ((y.ofConv.comp (i.inv.hom : H →ₐ[R] K)).comp (i.hom.hom : K →ₐ[R] H)) = y :=
  WithConv.ofConv_injective <| AlgHom.ext fun x ↦
    congrArg y.ofConv (ConcreteCategory.congr_hom i.hom_inv_id x)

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
noncomputable def isoOfPoints : K ≅ H where
  hom := homOfPointsMap (GrpCat.isoOfPoints P e d h).hom
  inv := homOfPointsMap (GrpCat.isoOfPoints P e d h).inv
  hom_inv_id := by rw [← homOfPointsMap_comp, Iso.inv_hom_id, homOfPointsMap_id]
  inv_hom_id := by rw [← homOfPointsMap_comp, Iso.hom_inv_id, homOfPointsMap_id]

/-- The forward direction of `isoOfPoints` is `homOfPoints`. -/
theorem isoOfPoints_hom :
    (isoOfPoints P e d h).hom = homOfPoints P (fun A ↦ (e A).toMulHom) d h :=
  congrArg homOfPointsMap (GrpCat.isoOfPoints_hom
    (F := HopfAlgebra.pointsFunctor (R := R) (H := H))
    (G := HopfAlgebra.pointsFunctor (R := R) (H := K)) P e d h)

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

/-- **Morphisms of commutative Hopf algebras are determined by their effect on points.** It is
enough to compare the induced points of the source after an injective map `F A`. -/
theorem hom_ext_of_apply_points {f g : K ⟶ H} {P : CommAlgCat.{u} R → Type*}
    (F : ∀ A, HopfAlgebra.points (R := R) (H := K) A → P A) (hF : ∀ A, Function.Injective (F A))
    (hfg : ∀ (A : CommAlgCat.{u} R) (x : HopfAlgebra.points (R := R) (H := H) A),
      F A (toConv (x.ofConv.comp (f.hom : K →ₐ[R] H))) =
        F A (toConv (x.ofConv.comp (g.hom : K →ₐ[R] H)))) : f = g :=
  ConcreteCategory.hom_ext _ _ fun x ↦ DFunLike.congr_fun (congrArg ofConv
    (hF _ (hfg (CommAlgCat.of R H) (toConv (AlgHom.id R H))))) x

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
