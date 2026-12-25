/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints

/-!
# The functor of points of a Hopf algebra

This file packages the convolution group of algebra homomorphisms out of a Hopf algebra as a
functor from commutative algebras to groups. For a Hopf algebra `H` over `R`, an object
`A : CommAlgCat R` is sent to the convolution group on `H →ₐ[R] A`; a morphism
`φ : A ⟶ B` acts by post-composition with `φ`.

When `H` is commutative, this is the functor of points of the affine group scheme that `H`
represents: its values are `A ↦ (H →ₐ[R] A)`, with the convolution group law.

## Main definitions

* `TauCeti.HopfAlgebra.points`: the bundled group of `A`-points.
* `TauCeti.HopfAlgebra.extendPoint`: extension of ground-ring-valued points to a value algebra.
* `TauCeti.HopfAlgebra.mapPoints`: the group homomorphism induced by post-composition in the value
  algebra.
* `TauCeti.HopfAlgebra.pointsFunctor`: the functor `CommAlgCat R ⥤ GrpCat`.
* `TauCeti.HopfAlgebra.universalPoint`: the universal point over `A ⊗[R] H`, for commutative `H`.
* `TauCeti.HopfAlgebra.subgroupFunctor`: the functor of a family of point subgroups stable under
  change of value algebra, with its natural inclusion `TauCeti.HopfAlgebra.subgroupFunctorIncl`.

## References

The construction builds on Mathlib's convolution monoid for algebra homomorphisms and on the
convolution-group inverse of `TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints`.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti

namespace HopfAlgebra

universe u v w x

variable {R : Type u} [CommRing R] {H : Type v} [Semiring H] [_root_.HopfAlgebra R H]

/-- The group of `A`-points of a Hopf algebra `H`; when `H` is commutative, these are the
`A`-points of the affine group scheme it represents.

The underlying type is `WithConv (H →ₐ[R] A)`: algebra homomorphisms from `H` to `A`, with
the convolution group structure supplied by the antipode of `H`. -/
noncomputable abbrev points (A : CommAlgCat.{w} R) : GrpCat.{max v w} :=
  GrpCat.of (WithConv (H →ₐ[R] A))

/-- Extension of ground-ring-valued points to `A`-valued points along the structure map of `A`. -/
noncomputable def extendPoint (H : Type v) [Semiring H] [_root_.HopfAlgebra R H]
    (A : CommAlgCat.{w} R) :
    points (H := H) (CommAlgCat.of R R) →* points (H := H) A :=
  AlgHom.mapValue (Algebra.ofId R A)

/-- Extension of a point is post-composition with the value algebra's structure map. -/
theorem extendPoint_apply (H : Type v) [Semiring H] [_root_.HopfAlgebra R H]
    (A : CommAlgCat.{w} R) (g : points (H := H) (CommAlgCat.of R R)) :
    extendPoint H A g = toConv ((Algebra.ofId R A).comp g.ofConv) := by
  rw [extendPoint, AlgHom.mapValue_apply]

/-- Evaluation of an extended point is obtained by applying the value algebra's structure map. -/
-- Not `@[simp]`: `simp` never matches its left-hand side (the carrier `points A` is reduced first);
-- use it by name.
theorem extendPoint_ofConv_apply (H : Type v) [Semiring H] [_root_.HopfAlgebra R H]
    (A : CommAlgCat.{w} R) (g : points (H := H) (CommAlgCat.of R R)) (h : H) :
    (extendPoint H A g).ofConv h = algebraMap R A (g.ofConv h) := by
  simp only [extendPoint, AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply,
    Algebra.ofId_apply]

/-- Extending a ground-ring-valued point back to the ground ring leaves it unchanged. -/
-- Not `@[simp]`: `simp` never matches its left-hand side (the carrier `points A` is reduced first);
-- use it by name.
theorem extendPoint_self (H : Type v) [Semiring H] [_root_.HopfAlgebra R H]
    (g : points (H := H) (CommAlgCat.of R R)) :
    extendPoint H (CommAlgCat.of R R) g = g := by
  simp only [extendPoint, Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply]

/-- Post-composition of an extended point is extension to the target algebra. -/
theorem mapValue_extendPoint (H : Type v) [Semiring H] [_root_.HopfAlgebra R H]
    {A : CommAlgCat.{w} R} {B : CommAlgCat.{x} R} (f : A →ₐ[R] B)
    (g : points (H := H) (CommAlgCat.of R R)) :
    AlgHom.mapValue (H := H) f (extendPoint H A g) = extendPoint H B g :=
  AlgHom.mapValue_mapValue_ofId f g

/-- The group homomorphism on points induced by a morphism of value algebras.

It sends an `A`-point `f : H →ₐ[R] A` to the `B`-point `φ ∘ f`. The generic lemmas
`map_one`, `map_mul`, and `map_inv` express preservation of the group operations. -/
@[expose] noncomputable def mapPoints {A B : CommAlgCat.{w} R} (φ : A ⟶ B) :
    points (H := H) A ⟶ points (H := H) B :=
  GrpCat.ofHom (AlgHom.mapValue (H := H) φ.hom)

/-- On points, `mapPoints` is post-composition with the algebra homomorphism `φ`. -/
-- Not `@[simp]`: `simp` never matches its left-hand side (the carrier `points A` is reduced first);
-- use it by name.
lemma mapPoints_apply {A B : CommAlgCat.{w} R} (φ : A ⟶ B)
    (f : points (H := H) A) :
    mapPoints (H := H) φ f = toConv (φ.hom.comp f.ofConv) :=
  AlgHom.mapValue_apply φ.hom f

/-- On the point given by an algebra homomorphism `f`, `mapPoints` is post-composition with the
algebra homomorphism `φ`. -/
-- Not `@[simp]`, for the same reason as `mapPoints_apply`; use it by name.
lemma mapPoints_toConv {A B : CommAlgCat.{w} R} (φ : A ⟶ B) (f : H →ₐ[R] A) :
    mapPoints (H := H) φ (toConv f) = toConv (φ.hom.comp f) := by
  rw [mapPoints_apply, ofConv_toConv]

/-- `mapPoints` preserves identity morphisms of value algebras. -/
@[simp]
lemma mapPoints_id (A : CommAlgCat.{w} R) :
    mapPoints (H := H) (𝟙 A) = 𝟙 (points (H := H) A) := by
  simp only [mapPoints, CommAlgCat.hom_id, AlgHom.mapValue_id, GrpCat.ofHom_id]

/-- `mapPoints` preserves composition of morphisms of value algebras. -/
@[simp]
lemma mapPoints_comp {A B C : CommAlgCat.{w} R} (φ : A ⟶ B) (ψ : B ⟶ C) :
    mapPoints (H := H) (φ ≫ ψ) = mapPoints (H := H) φ ≫ mapPoints (H := H) ψ := by
  simp only [mapPoints, CommAlgCat.hom_comp, AlgHom.mapValue_comp, GrpCat.ofHom_comp]

/-- The categorical point map sends an extended point to its extension in the target algebra. -/
-- Not `@[simp]`: `simp` never matches its left-hand side (the carrier `points A` is reduced first);
-- use it by name.
theorem mapPoints_extendPoint {A B : CommAlgCat.{w} R} (f : A ⟶ B)
    (g : points (H := H) (CommAlgCat.of R R)) :
    mapPoints (H := H) f (extendPoint H A g) = extendPoint H B g :=
  mapValue_extendPoint H f.hom g

/-- The functor of points of a Hopf algebra; when `H` is commutative, it is the functor of points
of the affine group scheme `H` represents.

It maps a commutative `R`-algebra `A` to the convolution group on algebra homomorphisms
`H →ₐ[R] A`, and maps `φ : A ⟶ B` to post-composition with `φ`. -/
@[expose] noncomputable def pointsFunctor : CommAlgCat.{w} R ⥤ GrpCat.{max v w} where
  obj A := points (H := H) A
  map φ := mapPoints (H := H) φ
  map_id A := mapPoints_id (H := H) A
  map_comp φ ψ := mapPoints_comp (H := H) φ ψ

/-- Natural transformations between points functors agree if they agree on every point. -/
@[ext]
theorem pointsFunctor_hom_ext {K : Type v} [Semiring K] [_root_.HopfAlgebra R K]
    {α β : pointsFunctor (H := H) ⟶ pointsFunctor (H := K)}
    (h : ∀ (A : CommAlgCat.{w} R) (x : points (H := H) A), α.app A x = β.app A x) :
    α = β := by
  apply NatTrans.ext
  funext A
  exact GrpCat.ext (h A)

/-- The object part of `pointsFunctor` is the convolution group of algebra homomorphisms. -/
lemma pointsFunctor_obj (A : CommAlgCat.{w} R) :
    (pointsFunctor (H := H)).obj A = GrpCat.of (WithConv (H →ₐ[R] A)) :=
  rfl

/-- The morphism part of `pointsFunctor` is post-composition in the value algebra. -/
lemma pointsFunctor_map {A B : CommAlgCat.{w} R} (φ : A ⟶ B) :
    (pointsFunctor (H := H)).map φ = mapPoints (H := H) φ :=
  rfl

/-- The map of `pointsFunctor`, transported along its concrete object presentations, is the
corresponding map on points. -/
lemma pointsFunctor_map_eqToHom {A B : CommAlgCat.{w} R} (φ : A ⟶ B) :
    eqToHom (pointsFunctor_obj (H := H) A).symm ≫
        (pointsFunctor (H := H)).map φ =
      mapPoints (H := H) φ ≫ eqToHom (pointsFunctor_obj (H := H) B).symm :=
  rfl

/-- The pointwise value of the image of an `A`-point under `pointsFunctor.map φ`. -/
@[simp]
lemma pointsFunctor_map_apply_apply {A B : CommAlgCat.{w} R} (φ : A ⟶ B)
    (f : WithConv (H →ₐ[R] A)) (h : H) :
    (((pointsFunctor (H := H)).map φ f : WithConv (H →ₐ[R] B)).ofConv) h =
      φ.hom (f.ofConv h) := by
  erw [pointsFunctor_map, mapPoints_apply]
  rw [WithConv.ofConv_toConv, AlgHom.comp_apply]

/-- The unit of the group of `A`-points is the counit, followed by the structure map of `A`. -/
lemma pointsFunctor_one_apply (A : CommAlgCat.{w} R) (h : H) :
    ((1 : (pointsFunctor (R := R) (H := H)).obj A) : WithConv (H →ₐ[R] A)).ofConv h =
      algebraMap R A (Coalgebra.counit h) :=
  -- The group of `A`-points of the functor is by definition the convolution group
  -- `WithConv (H →ₐ[R] A)`.
  AlgHom.convOne_apply h

/-- The image of an `A`-point under `pointsFunctor.map φ` is its image under change of the value
algebra along `φ`. -/
lemma pointsFunctor_map_eq_mapValue {A B : CommAlgCat.{w} R} (φ : A ⟶ B)
    (f : points (H := H) A) :
    (pointsFunctor (H := H)).map φ f = AlgHom.mapValue φ.hom f := by
  apply WithConv.ofConv_injective
  ext x
  rw [pointsFunctor_map_apply_apply, AlgHom.mapValue_apply, WithConv.ofConv_toConv,
    AlgHom.comp_apply]

/-- A natural transformation `α` of functors to commutative algebras, whiskered by
`pointsFunctor`, acts at `X` by post-composition with the component `α.app X`. -/
lemma whiskerRight_pointsFunctor_app_hom {C : Type*} [Category C] {F G : C ⥤ CommAlgCat.{w} R}
    (α : F ⟶ G) (X : C) :
    ((Functor.whiskerRight α (pointsFunctor (H := H))).app X).hom =
      AlgHom.mapValue (H := H) (α.app X).hom :=
  -- The component of the whiskered transformation is `mapPoints (α.app X)` by definition.
  rfl

/-- Whiskering by `pointsFunctor` preserves injectivity of components: points are determined by
their images under an injective algebra homomorphism. -/
lemma whiskerRight_pointsFunctor_app_injective {C : Type*} [Category C]
    {F G : C ⥤ CommAlgCat.{w} R} {α : F ⟶ G} {X : C} (hα : Function.Injective (α.app X).hom) :
    Function.Injective ((Functor.whiskerRight α (pointsFunctor (H := H))).app X) := by
  -- The coercion of a `GrpCat` morphism is the coercion of its underlying monoid homomorphism.
  exact (whiskerRight_pointsFunctor_app_hom (H := H) α X ▸ AlgHom.mapValue_injective hα :)

/-- The group-valued functor of a family of point subgroups stable under change of value
algebra: every value-algebra morphism `φ : A ⟶ B` maps `S A` into `S B`, and the functor acts on
`S A` by the restriction of the point map. -/
@[expose] noncomputable def subgroupFunctor
    (S : (A : CommAlgCat.{w} R) → Subgroup (points (H := H) A))
    (hS : ∀ {A B : CommAlgCat.{w} R} (φ : A ⟶ B),
      S A ≤ (S B).comap (AlgHom.mapValue (H := H) φ.hom)) :
    CommAlgCat.{w} R ⥤ GrpCat.{max v w} where
  obj A := GrpCat.of (S A)
  map {A B} φ := GrpCat.ofHom
    (((AlgHom.mapValue (H := H) φ.hom).domRestrict (S A)).codRestrict (S B) fun g ↦ hS φ g.property)
  map_id A := GrpCat.ext fun g ↦ Subtype.ext <| by simp
  map_comp φ ψ := GrpCat.ext fun g ↦ Subtype.ext <| by
    simp only [CommAlgCat.hom_comp, AlgHom.mapValue_comp]
    rfl

/-- The object part of a point-subgroup functor is the specified subgroup. -/
@[simp]
lemma subgroupFunctor_obj
    (S : (A : CommAlgCat.{w} R) → Subgroup (points (H := H) A))
    (hS : ∀ {A B : CommAlgCat.{w} R} (φ : A ⟶ B),
      S A ≤ (S B).comap (AlgHom.mapValue (H := H) φ.hom))
    (A : CommAlgCat.{w} R) :
    (subgroupFunctor (H := H) S hS).obj A = GrpCat.of (S A) :=
  rfl

/-- The map part of a point-subgroup functor is the restriction of the point map. -/
@[simp]
lemma subgroupFunctor_map
    (S : (A : CommAlgCat.{w} R) → Subgroup (points (H := H) A))
    (hS : ∀ {A B : CommAlgCat.{w} R} (φ : A ⟶ B),
      S A ≤ (S B).comap (AlgHom.mapValue (H := H) φ.hom))
    {A B : CommAlgCat.{w} R} (φ : A ⟶ B) :
    (subgroupFunctor (H := H) S hS).map φ = GrpCat.ofHom
      (((AlgHom.mapValue (H := H) φ.hom).domRestrict (S A)).codRestrict (S B)
        fun g ↦ hS φ g.property) :=
  rfl

/-- The inclusion of a stable family of point subgroups into the functor of points is natural. -/
noncomputable def subgroupFunctorIncl
    (S : (A : CommAlgCat.{w} R) → Subgroup (points (H := H) A))
    (hS : ∀ {A B : CommAlgCat.{w} R} (φ : A ⟶ B),
      S A ≤ (S B).comap (AlgHom.mapValue (H := H) φ.hom)) :
    subgroupFunctor (H := H) S hS ⟶ pointsFunctor (H := H) where
  app A := GrpCat.ofHom (S A).subtype
  naturality _ _ _ := rfl

/-- The component of the inclusion of a point-subgroup functor is the subgroup inclusion. -/
@[simp]
lemma subgroupFunctorIncl_app
    (S : (A : CommAlgCat.{w} R) → Subgroup (points (H := H) A))
    (hS : ∀ {A B : CommAlgCat.{w} R} (φ : A ⟶ B),
      S A ≤ (S B).comap (AlgHom.mapValue (H := H) φ.hom))
    (A : CommAlgCat.{w} R) :
    (subgroupFunctorIncl (H := H) S hS).app A = GrpCat.ofHom (S A).subtype :=
  (rfl)

section UniversalPoint

variable (H : Type v) [CommRing H] [_root_.HopfAlgebra R H] (A : CommAlgCat.{w} R)

/-- The universal point of the affine group with coordinate ring `H`, over the algebra `A ⊗[R] H`.
As a homomorphism, it is the inclusion `h ↦ 1 ⊗ₜ h`. -/
noncomputable def universalPoint :
    (pointsFunctor (R := R) (H := H)).obj (.of R (A ⊗[R] H)) :=
  toConv Algebra.TensorProduct.includeRight

/-- The universal point is the inclusion of `H` into `A ⊗[R] H`. -/
theorem universalPoint_eq_toConv_includeRight :
    universalPoint H A = toConv (Algebra.TensorProduct.includeRight : H →ₐ[R] A ⊗[R] H) :=
  (rfl)

/-- The value of the universal point at a function `h`. -/
-- Not `@[simp]`: `simp` never matches its left-hand side (the carrier of the points is reduced
-- first); use it by name.
theorem ofConv_universalPoint_apply (h : H) : (universalPoint H A).ofConv h = 1 ⊗ₜ[R] h := by
  rw [universalPoint_eq_toConv_includeRight, ofConv_toConv,
    Algebra.TensorProduct.includeRight_apply]

variable {H A}

/-- **The universal property of the universal point.** The homomorphism `A ⊗[R] H → B` given by a
homomorphism `f : A → B` and a `B`-point `g` sends the universal point to `g`. -/
@[simp]
theorem pointsFunctor_map_lift_universalPoint {B : CommAlgCat.{max v w} R} (f : A →ₐ[R] B)
    (g : WithConv (H →ₐ[R] B)) :
    (pointsFunctor (R := R) (H := H)).map (CommAlgCat.ofHom
        (Algebra.TensorProduct.lift f g.ofConv fun _ _ ↦ .all _ _)) (universalPoint H A) = g := by
  refine ofConv_injective (AlgHom.ext fun h ↦ ?_)
  refine (pointsFunctor_map_apply_apply _ _ h).trans ?_
  rw [ofConv_universalPoint_apply]
  simp only [CommAlgCat.hom_ofHom, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

/-- A homomorphism out of `A ⊗[R] H` is determined by its restriction to `A` and its value on
the universal point. -/
theorem hom_ext_universalPoint {B : CommAlgCat.{max v w} R}
    {F G : CommAlgCat.of R (A ⊗[R] H) ⟶ B}
    (h₁ : F.hom.comp (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) =
      G.hom.comp Algebra.TensorProduct.includeLeft)
    (h₂ : (pointsFunctor (R := R) (H := H)).map F (universalPoint H A) =
      (pointsFunctor (R := R) (H := H)).map G (universalPoint H A)) : F = G := by
  refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext ?_ (AlgHom.ext fun h ↦ ?_))
  · exact h₁
  · have := (pointsFunctor_map_apply_apply F _ h).symm.trans
      ((congrArg (fun p ↦ p.ofConv h) h₂).trans (pointsFunctor_map_apply_apply G _ h))
    rw [ofConv_universalPoint_apply] at this
    simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply] using this

/-- The universal point is natural in the coefficient algebra. -/
@[simp]
theorem pointsFunctor_map_universalPoint {B : CommAlgCat.{w} R} (f : A ⟶ B) :
    (pointsFunctor (R := R) (H := H)).map
        (CommAlgCat.ofHom (Algebra.TensorProduct.map f.hom (AlgHom.id R H))) (universalPoint H A) =
      universalPoint H B := by
  refine ofConv_injective (AlgHom.ext fun h ↦ ?_)
  refine (pointsFunctor_map_apply_apply _ _ h).trans ?_
  rw [ofConv_universalPoint_apply, ofConv_universalPoint_apply]
  simp only [CommAlgCat.hom_ofHom, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

end UniversalPoint

end HopfAlgebra

end TauCeti
