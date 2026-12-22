/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Basic

/-!
# Finite-type commutative Hopf algebras

This file packages finite-type commutative Hopf algebras over a commutative ring `R`. These are the
coordinate Hopf algebras of affine group schemes of finite type: the Hopf algebra structure carries
the group law, while `Algebra.FiniteType R H` records the finite-type coordinate-ring hypothesis
separately.

## Main declarations

* `TauCeti.finiteTypeCommHopfAlgProperty`: the object property on `CommHopfAlgCat R`
  selecting objects whose underlying `R`-algebra is of finite type.
* `TauCeti.FiniteTypeCommHopfAlgCat`: the full subcategory of finite-type commutative
  Hopf algebras.
* `TauCeti.FiniteTypeCommHopfAlgCat.of`: construct a bundled finite-type commutative
  Hopf algebra from unbundled typeclasses.
* `TauCeti.FiniteTypeCommHopfAlgCat.isNoetherianRing`: the coordinate ring underlying a
  finite-type commutative Hopf algebra over a Noetherian ring is Noetherian.
* `forget₂ (FiniteTypeCommHopfAlgCat R) (FGAlgCat R)`: the forgetful functor to Mathlib's
  finitely generated commutative `R`-algebras.
* `TauCeti.FiniteTypeCommHopfAlgCat.pointsFunctor`: the inherited contravariant functor
  of points.
* `TauCeti.FiniteTypeCommHopfAlgCat.autToAlgEquiv`: the group homomorphism
  `Aut H →* (H.obj ≃ₐ[R] H.obj)`.

## References

An affine group scheme of finite type over `k` is modeled by a commutative Hopf `k`-algebra finitely
generated as a `k`-algebra. The finite-type algebra infrastructure is Mathlib's `FGAlgCat` and
`Algebra.FiniteType`; the Hopf algebra category is Mathlib's bundled `CommHopfAlgCat`, on top of
which Tau Ceti adds the points functor.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v w

/-- The object property on commutative Hopf algebras selecting finite-type coordinate
algebras. -/
@[expose] def finiteTypeCommHopfAlgProperty (R : Type u) [CommRing R] :
    ObjectProperty (_root_.CommHopfAlgCat.{v} R) :=
  fun H => Algebra.FiniteType R H

/-- Membership in the finite-type commutative Hopf algebra object property. -/
@[simp]
lemma finiteTypeCommHopfAlgProperty_iff {R : Type u} [CommRing R]
    (H : _root_.CommHopfAlgCat.{v} R) :
    finiteTypeCommHopfAlgProperty R H ↔ Algebra.FiniteType R H :=
  Iff.rfl

/-- The category of finite-type commutative Hopf algebras over a commutative ring `R`.

This is the full subcategory of `CommHopfAlgCat R` on objects whose underlying commutative
`R`-algebra is finitely generated. The finite-type hypothesis is deliberately a separate
object property, not part of the Hopf algebra typeclass. -/
abbrev FiniteTypeCommHopfAlgCat (R : Type u) [CommRing R] : Type _ :=
  (finiteTypeCommHopfAlgProperty (R := R)).FullSubcategory

namespace FiniteTypeCommHopfAlgCat

variable {R : Type u} [CommRing R]

instance : CoeSort (FiniteTypeCommHopfAlgCat.{u, v} R) (Type v) :=
  ⟨fun H => H.obj⟩

instance commRing (H : FiniteTypeCommHopfAlgCat.{u, v} R) : CommRing H :=
  inferInstanceAs (CommRing H.obj)

instance hopfAlgebra (H : FiniteTypeCommHopfAlgCat.{u, v} R) :
    _root_.HopfAlgebra R H :=
  inferInstanceAs (_root_.HopfAlgebra R H.obj)

instance finiteType (H : FiniteTypeCommHopfAlgCat.{u, v} R) : Algebra.FiniteType R H :=
  H.property

/-- A finite-type commutative Hopf algebra over a Noetherian ring has a Noetherian
underlying coordinate ring. -/
instance isNoetherianRing (H : FiniteTypeCommHopfAlgCat.{u, v} R) [IsNoetherianRing R] :
    IsNoetherianRing H :=
  Algebra.FiniteType.isNoetherianRing R H

variable (R) in
/-- Construct a bundled finite-type commutative Hopf algebra from the usual unbundled
typeclasses. -/
abbrev of (H : Type v) [CommRing H] [_root_.HopfAlgebra R H]
    [Algebra.FiniteType R H] : FiniteTypeCommHopfAlgCat.{u, v} R :=
  ⟨_root_.CommHopfAlgCat.of R H,
    inferInstanceAs (Algebra.FiniteType R (_root_.CommHopfAlgCat.of R H))⟩

/-- Turn a morphism in `FiniteTypeCommHopfAlgCat` back into a bialgebra morphism. -/
abbrev toBialgHom {H K : FiniteTypeCommHopfAlgCat.{u, v} R} (φ : H ⟶ K) :
    H →ₐc[R] K :=
  φ.hom.hom

/-- Typecheck a bialgebra morphism between finite-type commutative Hopf algebras as a
morphism in `FiniteTypeCommHopfAlgCat`. -/
abbrev ofHom {H K : Type v} [CommRing H] [CommRing K]
    [_root_.HopfAlgebra R H] [_root_.HopfAlgebra R K]
    [Algebra.FiniteType R H] [Algebra.FiniteType R K] (φ : H →ₐc[R] K) :
    of R H ⟶ of R K :=
  ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom φ)

/-- Two morphisms of finite-type commutative Hopf algebras are equal when their underlying
bialgebra morphisms are equal. -/
@[ext]
lemma hom_ext {H K : FiniteTypeCommHopfAlgCat.{u, v} R} {φ ψ : H ⟶ K}
    (h : toBialgHom φ = toBialgHom ψ) : φ = ψ :=
  ObjectProperty.hom_ext (P := finiteTypeCommHopfAlgProperty R)
    (_root_.CommHopfAlgCat.hom_ext h)

@[simp]
lemma toBialgHom_id {H : FiniteTypeCommHopfAlgCat.{u, v} R} :
    toBialgHom (𝟙 H : H ⟶ H) = BialgHom.id R H :=
  rfl

@[simp]
lemma toBialgHom_comp {H K L : FiniteTypeCommHopfAlgCat.{u, v} R}
    (φ : H ⟶ K) (ψ : K ⟶ L) :
    toBialgHom (φ ≫ ψ) = (toBialgHom ψ).comp (toBialgHom φ) :=
  rfl

/-- The inverse of an isomorphism of finite-type commutative Hopf algebras undoes it on
elements. This is Mathlib's `Iso.hom_inv_id_apply`, restated with `toBialgHom` so that it
rewrites terms written with `toBialgHom`, which the `ConcreteCategory.hom` form does not match
syntactically. -/
@[simp]
lemma toBialgHom_inv_hom_apply {H K : FiniteTypeCommHopfAlgCat.{u, v} R} (e : H ≅ K)
    (x : H.obj) : toBialgHom e.inv (toBialgHom e.hom x) = x :=
  e.hom_inv_id_apply x

/-- An isomorphism of finite-type commutative Hopf algebras undoes its inverse on elements. -/
@[simp]
lemma toBialgHom_hom_inv_apply {H K : FiniteTypeCommHopfAlgCat.{u, v} R} (e : H ≅ K)
    (x : K.obj) : toBialgHom e.hom (toBialgHom e.inv x) = x :=
  e.inv_hom_id_apply x

@[simp]
lemma ofHom_toBialgHom {H K : FiniteTypeCommHopfAlgCat.{u, v} R} (φ : H ⟶ K) :
    ofHom (toBialgHom φ) = φ :=
  rfl

@[simp]
lemma toBialgHom_ofHom {H K : Type v} [CommRing H] [CommRing K]
    [_root_.HopfAlgebra R H] [_root_.HopfAlgebra R K]
    [Algebra.FiniteType R H] [Algebra.FiniteType R K] (φ : H →ₐc[R] K) :
    toBialgHom (ofHom (R := R) φ) = φ :=
  rfl

/-- The bialgebra equivalence `CommHopfAlgCat.ofIso` of an isomorphism `e` of finite-type
commutative Hopf algebras has underlying bialgebra morphism `toBialgHom e.hom`. -/
lemma toBialgHom_ofIso_ι_mapIso {H K : FiniteTypeCommHopfAlgCat.{u, v} R} (e : H ≅ K) :
    (_root_.CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso e)).toBialgHom =
      toBialgHom e.hom :=
  rfl

@[simp]
lemma forget₂_commHopfAlgCat_obj (H : FiniteTypeCommHopfAlgCat.{u, v} R) :
    (forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R) (_root_.CommHopfAlgCat.{v} R)).obj H =
      H.obj :=
  rfl

@[simp]
lemma forget₂_commHopfAlgCat_map {H K : FiniteTypeCommHopfAlgCat.{u, v} R}
    (φ : H ⟶ K) :
    (forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R) (_root_.CommHopfAlgCat.{v} R)).map φ =
      φ.hom :=
  rfl

/-- The forgetful functor from finite-type commutative Hopf algebras to finitely generated
commutative algebras. -/
instance hasForgetToFGAlgCat :
    HasForget₂ (FiniteTypeCommHopfAlgCat.{u, v} R) (FGAlgCat.{v, u} R) where
  forget₂ :=
    { obj H := ⟨CommAlgCat.of R H, inferInstanceAs (Algebra.FiniteType R H)⟩
      map φ := ObjectProperty.homMk (CommAlgCat.ofHom (toBialgHom φ).toAlgHom) }

@[simp]
lemma forget₂_fgAlgCat_obj (H : FiniteTypeCommHopfAlgCat.{u, v} R) :
    (forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R) (FGAlgCat.{v, u} R)).obj H =
      ⟨CommAlgCat.of R H, inferInstanceAs (Algebra.FiniteType R H)⟩ :=
  rfl

@[simp]
lemma forget₂_fgAlgCat_map {H K : FiniteTypeCommHopfAlgCat.{u, v} R} (φ : H ⟶ K) :
    (forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R) (FGAlgCat.{v, u} R)).map φ =
      ObjectProperty.homMk (CommAlgCat.ofHom (toBialgHom φ).toAlgHom) :=
  rfl

/-- The contravariant group-valued functor of points of a finite-type commutative Hopf
algebra. -/
@[expose] noncomputable def pointsFunctor :
    (FiniteTypeCommHopfAlgCat.{u, v} R)ᵒᵖ ⥤ CommAlgCat.{w} R ⥤ GrpCat.{max v w} :=
  CategoryTheory.Functor.op
      (forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R) (_root_.CommHopfAlgCat.{v} R)) ⋙
    CommHopfAlgCat.pointsFunctor (R := R)

/-- The object part of `pointsFunctor` is the points functor of the underlying commutative
Hopf algebra. -/
lemma pointsFunctor_obj (H : (FiniteTypeCommHopfAlgCat.{u, v} R)ᵒᵖ) :
    (pointsFunctor (R := R)).obj H =
      HopfAlgebra.pointsFunctor (R := R) (H := H.unop) :=
  rfl

/-- The morphism part of `pointsFunctor` is pre-composition in the coordinate commutative
Hopf algebra. -/
lemma pointsFunctor_map {H K : (FiniteTypeCommHopfAlgCat.{u, v} R)ᵒᵖ} (φ : H ⟶ K) :
    (pointsFunctor (R := R)).map φ = CommHopfAlgCat.Hom.mapPointsFunctor φ.unop.hom :=
  rfl

/-- Pointwise form of the morphism part of `pointsFunctor`: the image of a point `f` under `φ`
sends `h` to the value of `f` at the image of `h` under `φ`. -/
-- The point is ascribed to its algebra-map type by `show … from`, so that the application to `h`
-- elaborates through the `WithConv` synonym that `HopfAlgebra.points` carries.
@[simp]
lemma pointsFunctor_map_app_apply_apply {H K : (FiniteTypeCommHopfAlgCat.{u, v} R)ᵒᵖ}
    (φ : H ⟶ K) (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := H.unop) A) (h : K.unop) :
    (show K.unop.obj →ₐ[R] A from
      (((pointsFunctor (R := R)).map φ).app A f).ofConv) h =
      f.ofConv (toBialgHom φ.unop (h : K.unop.obj)) := by
  rw [pointsFunctor_map]
  exact CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply (R := R) φ.unop.hom A f h

/-- Precomposition with the underlying bialgebra map gives the action of the finite-type
points functor on a morphism. -/
theorem mapDomain_eq_pointsFunctor_map {H K : FiniteTypeCommHopfAlgCat.{u, v} R} (f : H ⟶ K)
    (A : CommAlgCat.{w} R) (p : HopfAlgebra.points (R := R) (H := K) A) :
    BialgHom.mapDomain (toBialgHom f) p = ((pointsFunctor.map f.op).app A) p := by
  rw [pointsFunctor_map, Quiver.Hom.unop_op]
  exact (BialgHom.mapDomain_apply (A := A) (toBialgHom f) p).trans
    (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply f.hom A p).symm

/-- Viewing an automorphism `e : Aut H` in `FiniteTypeCommHopfAlgCat R` as an `R`-algebra
equivalence `H.obj ≃ₐ[R] H.obj` is a group homomorphism. -/
noncomputable def autToAlgEquiv (H : FiniteTypeCommHopfAlgCat.{u, v} R) :
    Aut H →* (H.obj ≃ₐ[R] H.obj) :=
  (_root_.CommHopfAlgCat.autToAlgEquiv H.obj).comp
    ((forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R) (_root_.CommHopfAlgCat.{v} R)).mapAut H)

/-- `autToAlgEquiv H e` acts on elements by `toBialgHom e.asIso.hom`. -/
@[simp]
theorem autToAlgEquiv_apply (H : FiniteTypeCommHopfAlgCat.{u, v} R) (e : Aut H) (x : H.obj) :
    autToAlgEquiv H e x = toBialgHom e.asIso.hom x := by
  rw [autToAlgEquiv, MonoidHom.comp_apply, _root_.CommHopfAlgCat.autToAlgEquiv_apply,
    Functor.mapAut_apply_asIso, Functor.mapIso_hom, forget₂_commHopfAlgCat_map, toBialgHom]

end FiniteTypeCommHopfAlgCat

end TauCeti
