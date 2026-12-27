/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor

/-!
# Commutative Hopf algebras and their functor of points

This file packages the group object represented by a commutative coordinate Hopf algebra and the
contravariant functor that sends it to its group-valued functor of points `A ↦ Hom_R(H, A)`.

The category of commutative Hopf algebras is Mathlib's bundled `CommHopfAlgCat`; this file
adds the functor-of-points stack on top of it.

For a commutative Hopf algebra representing an affine group scheme, the functor of points
is group-valued by convolution, and a morphism of coordinate Hopf algebras acts on points
by pre-composition.

## Main declarations

* `CommHopfAlgCat.Hom.mapPointsFunctor`: a coordinate morphism `H ⟶ K` induces a natural
  transformation from the points functor of `K` to the points functor of `H`.
* `CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply`: pointwise contravariance under composition
  of coordinate morphisms.
* `BialgHom.mapDomain_extendPoint`: a morphism of groups commutes with extending ground-ring-valued
  points.
* `TauCeti.CommHopfAlgCat.pointsFunctor`: the contravariant functor
  `(CommHopfAlgCat R)ᵒᵖ ⥤ CommAlgCat R ⥤ GrpCat`.
* `CommHopfAlgCat.grpObj`: the underlying object of the represented group object.
* `CommHopfAlgCat.Hom.grpObjMap`: the contravariant morphism of represented group objects
  induced by a coordinate Hopf-algebra morphism.
* `CommHopfAlgCat.Hom.whiskerLeft_grpObjMap_unop_hom`: the coordinate description of left whiskering
  a represented group-object map.
* `CommHopfAlgCat.Hom.grpObjMap_injective`: represented group-object maps determine their coordinate
  Hopf-algebra morphisms.
* `CommHopfAlgCat.coe_ofIso`: the bialgebra equivalence of an isomorphism has the forward
  morphism as its underlying bialgebra morphism.
* `TauCeti.CommHopfAlgCat.hom_id_eq_bialgHom_id`: the underlying bialgebra morphism of the identity
  in `CommHopfAlgCat` is `BialgHom.id`.
* `TauCeti.CommHopfAlgCat.injective_hom_of_comp_eq`: in a commutative square `g ≫ j = i ≫ f`
  with `f` and `i` injective, `g` is injective.
* `CommHopfAlgCat.Hom.isScalarTower_toAlgebra_comp`: the algebra structures defined by `f`, `g`
  and `f ≫ g` form a scalar tower.
* `TauCeti.CommHopfAlgCat.toAlgHom_comp_eq_id_of_comp_eq_id`: a retraction `f ≫ g = 𝟙 H` gives a
  retraction of the underlying algebra morphisms.
* `CommHopfAlgCat.autToAlgEquiv`: the group homomorphism `Aut H →* (H ≃ₐ[R] H)`.

## See also

* `Mathlib.Algebra.Category.CommHopfAlgCat`: the bundled category `CommHopfAlgCat`, its forgetful
  functor to `CommBialgCat`, and the equivalence `commHopfAlgCatEquivCogrpCommAlgCat`.
* `Mathlib.RingTheory.Bialgebra.Convolution`: convolution monoid and bialgebra morphism API,
  in particular `AlgHom.convMul_comp_bialgHom_distrib`.
* `TauCeti.Algebra.AlgebraicGroup.Hopf.Map`: the `BialgHom.mapDomain` wrapper.
-/

public section

open CategoryTheory Opposite WithConv

namespace TauCeti

universe u v w

namespace CommHopfAlgCat

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

variable {R : Type u} [CommRing R]

/-- The underlying object `op (CommAlgCat.of R H)` of the group object represented by the
commutative Hopf algebra `H`, carrying the induced `GrpObj` structure. -/
noncomputable abbrev _root_.CommHopfAlgCat.grpObj (H : _root_.CommHopfAlgCat.{u} R) :
    (CommAlgCat.{u} R)ᵒᵖ :=
  op (CommAlgCat.of R H)

/-- The morphism of underlying group objects represented contravariantly by a morphism of
commutative Hopf algebras. -/
noncomputable def _root_.CommHopfAlgCat.Hom.grpObjMap
    {H K : _root_.CommHopfAlgCat.{u} R} (f : H ⟶ K) :
    grpObj K ⟶ grpObj H :=
  (CommAlgCat.ofHom f.hom).op

/-- Unopping `grpObjMap f` gives the underlying commutative-algebra morphism of `f`. -/
@[simp]
theorem _root_.CommHopfAlgCat.Hom.grpObjMap_unop {H K : _root_.CommHopfAlgCat.{u} R} (f : H ⟶ K) :
    (grpObjMap f).unop = CommAlgCat.ofHom f.hom := (rfl)

/-- The underlying algebra homomorphism obtained by unopping `grpObjMap f` is the underlying
algebra homomorphism of `f`. -/
theorem _root_.CommHopfAlgCat.Hom.grpObjMap_unop_hom
    {H K : _root_.CommHopfAlgCat.{u} R} (f : H ⟶ K) :
    (grpObjMap f).unop.hom = f.hom.toAlgHom :=
  congrArg CommAlgCat.Hom.hom (grpObjMap_unop f)

/-- Unopping the left whiskering of a represented group-object map gives the tensor product of
the identity with its underlying coordinate algebra map. -/
theorem _root_.CommHopfAlgCat.Hom.whiskerLeft_grpObjMap_unop_hom
    {H K : _root_.CommHopfAlgCat.{u} R} (f : H ⟶ K) :
    (MonoidalCategoryStruct.whiskerLeft (grpObj H) (grpObjMap f)).unop.hom =
      Algebra.TensorProduct.map (AlgHom.id R H) f.hom.toAlgHom := by
  simp only [unop_whiskerLeft, CommAlgCat.whiskerLeft_hom, grpObjMap_unop_hom]

/-- Represented group-object maps determine their coordinate Hopf-algebra morphisms. -/
theorem _root_.CommHopfAlgCat.Hom.grpObjMap_injective {H K : _root_.CommHopfAlgCat.{u} R} :
    Function.Injective (grpObjMap : (H ⟶ K) → (grpObj K ⟶ grpObj H)) := by
  intro f g h
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.ext
  intro x
  simpa only [grpObjMap_unop_hom, BialgHom.coe_toAlgHom] using
    congrArg (fun q ↦ q.unop.hom x) h

/-- The identity coordinate morphism represents the identity group-object morphism. -/
@[simp]
theorem _root_.CommHopfAlgCat.Hom.grpObjMap_id (H : _root_.CommHopfAlgCat.{u} R) :
    grpObjMap (𝟙 H) = 𝟙 (grpObj H) := by
  rfl

/-- Composition of coordinate morphisms is represented contravariantly. -/
@[simp]
theorem _root_.CommHopfAlgCat.Hom.grpObjMap_comp
    {H K L : _root_.CommHopfAlgCat.{u} R} (f : H ⟶ K) (g : K ⟶ L) :
    grpObjMap (f ≫ g) = grpObjMap g ≫ grpObjMap f := by
  rfl

/-- The bialgebra equivalence underlying an isomorphism of commutative Hopf algebras has the
forward morphism of the isomorphism as its underlying bialgebra morphism. -/
theorem coe_ofIso {H K : _root_.CommHopfAlgCat.{u} R} (e : H ≅ K) :
    (_root_.CommHopfAlgCat.ofIso e : H ≃ₐc[R] K).toBialgHom = e.hom.hom :=
  (rfl)

/-- The underlying bialgebra morphism of the identity in `CommHopfAlgCat R` is `BialgHom.id`.
This complements Mathlib's `CommHopfAlgCat.hom_id`, which states the `AlgHom` equality. -/
@[simp]
theorem hom_id_eq_bialgHom_id {H : _root_.CommHopfAlgCat.{v} R} :
    (𝟙 H : H ⟶ H).hom = BialgHom.id R H :=
  rfl

/-- A morphism `q` with a section `p`, that is `p ≫ q = 𝟙`, is surjective. -/
lemma _root_.CommHopfAlgCat.Hom.surjective_of_comp_eq_id
    {H K : _root_.CommHopfAlgCat.{v} R} {p : K ⟶ H} {q : H ⟶ K} (hq : p ≫ q = 𝟙 K) :
    Function.Surjective q.hom :=
  fun x ↦ ⟨p.hom x, by simpa using congr($(hq).hom x)⟩

/-- In a commutative square `g ≫ j = i ≫ f` of commutative Hopf algebras with `f` and `i`
injective, the morphism `g` is injective. -/
theorem injective_hom_of_comp_eq {H K P Q : _root_.CommHopfAlgCat.{v} R} {f : H ⟶ K}
    {i : P ⟶ H} {j : Q ⟶ K} {g : P ⟶ Q} (hg : g ≫ j = i ≫ f)
    (hf : Function.Injective f.hom) (hi : Function.Injective i.hom) :
    Function.Injective g.hom := by
  have hcomp : Function.Injective (j.hom.comp g.hom) := by
    rw [← _root_.CommHopfAlgCat.hom_comp, hg, _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
    exact hf.comp hi
  rw [BialgHom.coe_comp] at hcomp
  exact hcomp.of_comp

/-- For morphisms `f : H ⟶ K` and `g : K ⟶ L` of commutative Hopf algebras, the algebra structures
defined by `f`, `g` and `f ≫ g` form a scalar tower `H → K → L`. -/
theorem _root_.CommHopfAlgCat.Hom.isScalarTower_toAlgebra_comp
    {H K L : _root_.CommHopfAlgCat.{v} R} (f : H ⟶ K) (g : K ⟶ L) :
    letI := f.hom.toAlgHom.toAlgebra
    letI := g.hom.toAlgHom.toAlgebra
    letI := (f ≫ g).hom.toAlgHom.toAlgebra
    IsScalarTower H K L :=
  letI := f.hom.toAlgHom.toAlgebra
  letI := g.hom.toAlgHom.toAlgebra
  letI := (f ≫ g).hom.toAlgHom.toAlgebra
  .of_algebraMap_eq fun x ↦ by simp [RingHom.algebraMap_toAlgebra]

/-- If `f ≫ g = 𝟙 H` in `CommHopfAlgCat R`, then the underlying algebra morphism of `g` is a
retraction of that of `f`. -/
theorem toAlgHom_comp_eq_id_of_comp_eq_id {H K : _root_.CommHopfAlgCat.{v} R} {f : H ⟶ K}
    {g : K ⟶ H} (h : f ≫ g = 𝟙 H) : g.hom.toAlgHom.comp f.hom.toAlgHom = AlgHom.id R H :=
  AlgHom.ext fun x ↦ congrArg (fun φ : H ⟶ H ↦ φ.hom x) h

/-- Viewing a Hopf-algebra automorphism `e : Aut H` as an `R`-algebra equivalence `H ≃ₐ[R] H` is a
group homomorphism. -/
noncomputable def _root_.CommHopfAlgCat.autToAlgEquiv (H : _root_.CommHopfAlgCat.{v} R) :
    Aut H →* (H ≃ₐ[R] H) where
  toFun e := (_root_.CommHopfAlgCat.ofIso e.asIso).toAlgEquiv
  map_one' := by ext x; simp [_root_.CommHopfAlgCat.ofIso_apply]
  map_mul' _ _ := by ext x; simp [_root_.CommHopfAlgCat.ofIso_apply]

/-- `autToAlgEquiv H e` acts on elements by `e.asIso.hom.hom`. -/
@[simp]
theorem _root_.CommHopfAlgCat.autToAlgEquiv_apply (H : _root_.CommHopfAlgCat.{v} R) (e : Aut H)
    (x : H) : _root_.CommHopfAlgCat.autToAlgEquiv H e x = e.asIso.hom.hom x := by
  simp [_root_.CommHopfAlgCat.autToAlgEquiv, _root_.CommHopfAlgCat.ofIso_apply]

/-- A morphism represented by a commutative Hopf-algebra morphism preserves the group-object
multiplication. -/
noncomputable instance _root_.CommHopfAlgCat.Hom.grpObjMap_isMonHom
    {H K : _root_.CommHopfAlgCat.{u} R} (f : H ⟶ K) :
    IsMonHom (grpObjMap f) := by
  -- `grpObjMap` uses the concrete opposite-algebra spelling, whereas Mathlib registers the
  -- `IsMonHom` instance on the definitionally equal morphism transported by the equivalence.
  change IsMonHom (((commHopfAlgCatEquivCogrpCommAlgCat R).functor.map f).unop.hom.hom)
  infer_instance

/-- A morphism of coordinate commutative Hopf algebras induces a natural transformation
between their group-valued points functors, contravariantly in the coordinate algebra.

At a commutative `R`-algebra `A`, this sends an `A`-valued point `f : K →ₐ[R] A` to
`f ∘ φ : H →ₐ[R] A`. -/
@[expose] noncomputable def _root_.CommHopfAlgCat.Hom.mapPointsFunctor
    {H K : CommHopfAlgCat.{v} R} (φ : H ⟶ K) :
    HopfAlgebra.pointsFunctor (R := R) (H := K) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := H) where
  app A := GrpCat.ofHom
    (BialgHom.mapDomain (H₁ := H) (H₂ := K) (A := A) φ.hom)
  naturality {A B} ψ := by
    simp only [HopfAlgebra.pointsFunctor_map, HopfAlgebra.mapPoints]
    exact GrpCat.hom_ext (BialgHom.mapValue_mapDomain φ.hom ψ.hom)

/-- On points, `mapPointsFunctor φ` is pre-composition with `φ`. -/
@[simp]
lemma _root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply {H K : CommHopfAlgCat.{v} R} (φ : H ⟶ K)
    (A : CommAlgCat.{w} R) (f : HopfAlgebra.points (R := R) (H := K) A) :
    (mapPointsFunctor φ).app A f =
      toConv (f.ofConv.comp (φ.hom : H →ₐ[R] K)) := by
  exact BialgHom.mapDomain_apply (A := A) φ.hom f

/-- Pointwise form of `mapPointsFunctor_app_apply`. -/
lemma _root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply
    {H K : CommHopfAlgCat.{v} R} (φ : H ⟶ K)
    (A : CommAlgCat.{w} R) (f : HopfAlgebra.points (R := R) (H := K) A) (h : H) :
    (((mapPointsFunctor φ).app A f).ofConv) h = f.ofConv (φ.hom h) := by
  exact BialgHom.mapDomain_apply_apply (A := A) φ.hom f h

/-- Naturality of the point map induced by a coordinate morphism, applied to a point. -/
lemma _root_.CommHopfAlgCat.Hom.mapPointsFunctor_naturality_apply
    {H K : CommHopfAlgCat.{v} R} (φ : H ⟶ K)
    {A B : CommAlgCat.{w} R} (χ : A ⟶ B)
    (f : HopfAlgebra.points (R := R) (H := K) A) :
    HopfAlgebra.mapPoints (H := H) χ ((mapPointsFunctor φ).app A f) =
      (mapPointsFunctor φ).app B (HopfAlgebra.mapPoints (H := K) χ f) := by
  exact DFunLike.congr_fun (BialgHom.mapValue_mapDomain φ.hom χ.hom).symm f

/-- A morphism `φ : G ⟶ G'` of affine groups with coordinate map `φ` commutes with extending
ground-ring-valued points: `φ(g_A) = φ(g)_A` for an `R`-point `g` of `G`. -/
-- Not `@[simp]`: `simp` never matches its left-hand side (the carrier `points A` is reduced first);
-- use it by name.
theorem _root_.BialgHom.mapDomain_extendPoint {H H' : Type*} [Semiring H]
    [Semiring H'] [_root_.HopfAlgebra R H] [_root_.HopfAlgebra R H'] (φ : H' →ₐc[R] H)
    (A : CommAlgCat R) (g : TauCeti.HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    φ.mapDomain (TauCeti.HopfAlgebra.extendPoint H A g) =
      TauCeti.HopfAlgebra.extendPoint H' A (φ.mapDomain g) := by
  -- Both sides are post- and precomposition, which commute.
  rw [TauCeti.HopfAlgebra.extendPoint_apply, TauCeti.HopfAlgebra.extendPoint_apply,
    ← AlgHom.mapValue_apply, ← AlgHom.mapValue_apply]
  exact DFunLike.congr_fun (φ.mapValue_mapDomain (Algebra.ofId R A)) g

/-- Pre-composition with a surjective coordinate morphism is injective on points. -/
lemma _root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_injective_of_surjective
    {H K : CommHopfAlgCat.{v} R}
    (φ : H ⟶ K) (hφ : Function.Surjective φ.hom) (A : CommAlgCat.{w} R) :
    Function.Injective ((mapPointsFunctor φ).app A) :=
  BialgHom.mapDomain_injective_of_surjective (A := A) φ.hom hφ

/-- `mapPointsFunctor` sends the identity coordinate morphism to the identity natural
transformation. -/
@[simp]
lemma _root_.CommHopfAlgCat.Hom.mapPointsFunctor_id (H : CommHopfAlgCat.{v} R) :
    mapPointsFunctor (𝟙 H) =
      𝟙 (HopfAlgebra.pointsFunctor (R := R) (H := H) :
        CommAlgCat.{w} R ⥤ GrpCat.{max v w}) := by
  ext A f
  -- The `GrpCat.ofHom` component and `(𝟙 H).hom` hide the bialgebra identity
  -- expected by `mapDomain_id`; reduce those categorical wrappers while keeping
  -- `BialgHom.mapDomain` opaque.
  change BialgHom.mapDomain (BialgHom.id R H) f = f
  rw [BialgHom.mapDomain_id]
  rfl

/-- `mapPointsFunctor` sends coordinate-algebra composition to reverse composition of natural
transformations. -/
lemma _root_.CommHopfAlgCat.Hom.mapPointsFunctor_comp
    {H K L : CommHopfAlgCat.{v} R} (φ : H ⟶ K) (ψ : K ⟶ L) :
    mapPointsFunctor (φ ≫ ψ) =
      mapPointsFunctor ψ ≫ mapPointsFunctor φ := by
  ext A f
  -- Natural-transformation composition packages the point maps as `GrpCat.ofHom`,
  -- and `(φ ≫ ψ).hom` uses `CommHopfAlgCat` composition. Reduce those wrappers to
  -- expose the bialgebra composition expected by `mapDomain_comp`.
  change BialgHom.mapDomain (ψ.hom.comp φ.hom) f =
    BialgHom.mapDomain φ.hom (BialgHom.mapDomain ψ.hom f)
  rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- Pointwise form of contravariance of `mapPointsFunctor` under composition. -/
lemma _root_.CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply {H K L : CommHopfAlgCat.{v} R}
    (φ : H ⟶ K) (ψ : K ⟶ L) (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := L) A) :
    (mapPointsFunctor (φ ≫ ψ)).app A f =
      (mapPointsFunctor φ).app A ((mapPointsFunctor ψ).app A f) := by
  rw [mapPointsFunctor_comp, NatTrans.comp_app]
  exact GrpCat.comp_apply ((mapPointsFunctor ψ).app A) ((mapPointsFunctor φ).app A) f

/-- The contravariant functor assigning to a commutative Hopf algebra its group-valued
functor of points.

A coordinate Hopf algebra `H` is sent to the functor `A ↦ WithConv (H →ₐ[R] A)`. A morphism
`φ : H ⟶ K` is sent contravariantly to the natural transformation that pre-composes
`K`-points by `φ`. -/
@[expose] noncomputable def pointsFunctor :
    (CommHopfAlgCat.{v} R)ᵒᵖ ⥤ CommAlgCat.{w} R ⥤ GrpCat.{max v w} where
  obj H := HopfAlgebra.pointsFunctor (R := R) (H := H.unop)
  map φ := CommHopfAlgCat.Hom.mapPointsFunctor φ.unop
  map_id H := CommHopfAlgCat.Hom.mapPointsFunctor_id (R := R) H.unop
  map_comp φ ψ := CommHopfAlgCat.Hom.mapPointsFunctor_comp (R := R) ψ.unop φ.unop

/-- The object part of `pointsFunctor` is the points functor of the underlying commutative
Hopf algebra. -/
lemma pointsFunctor_obj (H : (CommHopfAlgCat.{v} R)ᵒᵖ) :
    (pointsFunctor (R := R)).obj H =
      HopfAlgebra.pointsFunctor (R := R) (H := H.unop) :=
  rfl

/-- The morphism part of `pointsFunctor` is pre-composition in the coordinate commutative
Hopf algebra. -/
lemma pointsFunctor_map {H K : (CommHopfAlgCat.{v} R)ᵒᵖ} (φ : H ⟶ K) :
    (pointsFunctor (R := R)).map φ =
      CommHopfAlgCat.Hom.mapPointsFunctor φ.unop :=
  rfl

/-- Pointwise form of the morphism part of `pointsFunctor`. -/
@[simp]
lemma pointsFunctor_map_app_apply_apply {H K : (CommHopfAlgCat.{v} R)ᵒᵖ}
    (φ : H ⟶ K) (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := H.unop) A) (h : K.unop) :
    ((((pointsFunctor (R := R)).map φ).app A f).ofConv) h =
      f.ofConv (φ.unop.hom h) := by
  rw [pointsFunctor_map]
  exact CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply (R := R) φ.unop A f h

/-- Restricting a point along a composite applies the two restrictions in reverse order. -/
theorem pointsFunctor_map_comp_app_apply {X Y Z : CommHopfAlgCat.{v} R}
    (f : X ⟶ Y) (g : Y ⟶ Z) (A : CommAlgCat.{w} R)
    (p : HopfAlgebra.points (R := R) (H := Z) A) :
    (pointsFunctor.map (f ≫ g).op).app A p =
      (pointsFunctor.map f.op).app A ((pointsFunctor.map g.op).app A p) := by
  simp only [pointsFunctor_map, Quiver.Hom.unop_op]
  exact CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply f g A p

/-- Restricting points along a coordinate morphism is the action of the points functor. -/
theorem mapDomain_eq_pointsFunctor_map {H K : CommHopfAlgCat.{v} R} (f : H ⟶ K)
    (A : CommAlgCat.{w} R) (p : HopfAlgebra.points (R := R) (H := K) A) :
    BialgHom.mapDomain f.hom p = ((pointsFunctor.map f.op).app A) p := by
  rw [pointsFunctor_map, Quiver.Hom.unop_op]
  exact (BialgHom.mapDomain_apply (A := A) f.hom p).trans
    (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply f A p).symm

/-- Transporting a point along an isomorphism of coordinate algebras means restricting it
along the inverse morphism. -/
theorem pointsFunctor_mapIso_symm_op_apply {H K : CommHopfAlgCat.{v} R} (e : H ≅ K)
    (A : CommAlgCat.{w} R) (p : HopfAlgebra.points (R := R) (H := H) A) :
    ((pointsFunctor.mapIso e.symm.op).app A).groupIsoToMulEquiv p =
      (pointsFunctor.map e.inv.op).app A p := by
  -- The forward function of `groupIsoToMulEquiv` is the group isomorphism's hom component.
  change ((pointsFunctor.mapIso e.symm.op).app A).hom p = _
  rw [Iso.app_hom, Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom]

end CommHopfAlgCat

end TauCeti
