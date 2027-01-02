/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.Bialgebra.Tensor.Product
import TauCeti.RingTheory.Flat.Descent
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Action
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.Algebra.Bialgebra.BaseChange
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.Algebra.Group.Subgroup.FiniteRange

/-!
# Base change of commutative Hopf algebras

This file packages the scalar extension `K ⊗[k] H` of a commutative Hopf `k`-algebra as a
commutative Hopf `K`-algebra, functorially in the bundled commutative Hopf algebra. It also
records the corresponding base-change equivalence on functors of points.

Geometric notions are studied after replacing the coordinate Hopf algebra `H` by `K ⊗[k] H`,
and the functor of points of this base-changed object is identified with the original points
evaluated on `K`-algebras.

## Main declarations

* `CommHopfAlgCat.baseChange`: the bundled Hopf `K`-algebra `K ⊗[k] H`.
* `CommHopfAlgCat.baseChangeAlgEquiv`: the underlying algebra of base change, available as
  `H.baseChangeAlgEquiv`.
* `CommHopfAlgCat.baseChangeMap`: scalar extension of a coordinate morphism. It acts as
  `LinearMap.lTensor` (`CommHopfAlgCat.hom_baseChangeMap_apply`).
* `CommHopfAlgCat.baseChangeMap_id` and `CommHopfAlgCat.baseChangeMap_comp`: scalar extension
  preserves identities and composition.
* `CommHopfAlgCat.baseChangeMap_injective_hom`: scalar extension along an injective algebra map
  distinguishes coordinate morphisms whose target is flat over the ground ring;
  `CommHopfAlgCat.baseChangeMap_injective_hom_of_injective_includeRight` is the form without
  flatness.
* `CommHopfAlgCat.baseChangeMap_unit_comp_counit`: base change preserves the trivial morphism.
* `CommHopfAlgCat.baseChangeMap_surjective`: base change preserves surjectivity.
* `CommHopfAlgCat.baseChangePointsMulEquiv_symm_mapDomain_baseChangeTowerIso`:
  restriction of points in a scalar tower is natural in the coordinate algebra.
* `CommHopfAlgCat.mapDomain_baseChangeTowerIso_hom_baseChangePointsMulEquiv`: the tower
  identification takes the base change of a point in one step to its base change in two steps.
* `CommHopfAlgCat.baseChangeMap_surjective_of_iso`: surjectivity in isomorphic presentations.
* `CommHopfAlgCat.baseChangeMap_injective`: flat base change preserves injectivity.
* `CommHopfAlgCat.Hom.faithfullyFlat_of_faithfullyFlat_baseChangeMap`: faithful flatness of a
  morphism descends along a faithfully flat extension of the base ring.
* `CommHopfAlgCat.baseChangeFunctor`: functorial base change on commutative Hopf algebras.
* `CommHopfAlgCat.baseChangeAction`: the action of a monoid on the base change that extends an
  action on the Hopf algebra.
* `CommHopfAlgCat.baseChangeAction_congr`: elements that act in the same way on the Hopf algebra act
  in the same way on the base change.
* `CommHopfAlgCat.orderOf_baseChangeAction`: along an injective algebra map, the base change of an
  action on a flat Hopf algebra acts by automorphisms of the same orders.
* `CommHopfAlgCat.baseChangeTowerIso` and `CommHopfAlgCat.baseChangeSelfIso`: base change
  composes in stages and is trivial along the identity. The comparisons are natural by
  `CommHopfAlgCat.Hom.baseChangeTowerIso_hom_naturality` and
  `CommHopfAlgCat.Hom.baseChangeSelfIso_hom_naturality`.
* `CommHopfAlgCat.mapDomain_baseChangeSelfIso_hom`: on points, the identification for the identity is
  the base change of points.
* `CommHopfAlgCat.conjAut_baseChangeAction_baseChangeAction` and
  `CommHopfAlgCat.conjAut_baseChangeAction_self`: the same laws for the base change of an action.
* `CommHopfAlgCat.baseChangeTensorProductIso`: the base change of a tensor product is the tensor
  product of the base changes, compatibly with the inclusions of the factors.
* `CommHopfAlgCat.baseChangeTensorProductDesc` and
  `CommHopfAlgCat.baseChange_tensorProduct_hom_ext`: a morphism out of the base change of a tensor
  product is uniquely determined by its restrictions to the base-changed factors.
* `CommHopfAlgCat.baseChangePointsMulEquiv`: the inherited point equivalence
  `(K ⊗[k] H →ₐ[K] A) ≃* (H →ₐ[k] A)`.
* `CommHopfAlgCat.baseChangePointsMulEquiv_symm_mapDomain_baseChangeMap_comp`: the effect of a
  composite `baseChangeMap f ≫ g` on points, read over the ground ring.
* `CommHopfAlgCat.baseChangeIsoPointsMulEquiv`: the same equivalence for a Hopf `K`-algebra
  presented as a scalar extension by an isomorphism `L ≅ K ⊗[k] H`.
* `CommHopfAlgCat.baseChangeIsoPointsMulEquiv_mapPointsFunctor`: point transport through such a
  presentation commutes with a compatible square of coordinate morphisms.

## See also

* `AlgHom.baseChangePointsMulEquiv`: unbundled base-change equivalence and naturality lemmas.
* `Bialgebra.TensorProduct.map`: tensor product map on bialgebras.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti

universe u v w x

namespace CommHopfAlgCat

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K] [Algebra k K]

/-- Base change of a commutative Hopf algebra along `k → K`.

The underlying coordinate Hopf algebra is `K ⊗[k] H`, with the tensor-product Hopf algebra
structure over `K`. -/
noncomputable abbrev baseChange (H : _root_.CommHopfAlgCat.{v} k) :
    _root_.CommHopfAlgCat.{max w v} K :=
  _root_.CommHopfAlgCat.of K (K ⊗[k] H)

/-- The underlying algebra of `TauCeti.CommHopfAlgCat.baseChange H` is `K ⊗[k] H`.

The constructor bundles this tensor product directly, so this equivalence is the identity.
Using this interface keeps the choice of bundled carrier local to the constructor. -/
noncomputable def _root_.CommHopfAlgCat.baseChangeAlgEquiv
    (H : _root_.CommHopfAlgCat.{v} k) :
    (TauCeti.CommHopfAlgCat.baseChange (K := K) H : Type (max w v)) ≃ₐ[K] K ⊗[k] (H : Type v) :=
  AlgEquiv.refl

/-- Scalar extension of a morphism of commutative Hopf algebras. -/
noncomputable abbrev baseChangeMap {H L : _root_.CommHopfAlgCat.{v} k}
    (φ : H ⟶ L) : baseChange (K := K) H ⟶ baseChange (K := K) L :=
  _root_.CommHopfAlgCat.ofHom
    (_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K) φ.hom)

/-- The underlying bialgebra hom of `baseChangeMap` is tensoring the morphism with
the identity on the new base. -/
@[simp]
lemma hom_baseChangeMap {H L : _root_.CommHopfAlgCat.{v} k}
    (φ : H ⟶ L) :
    (baseChangeMap (K := K) φ).hom =
      _root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K) φ.hom :=
  rfl

/-- On pure tensors, `baseChangeMap` applies the original morphism to the second factor. -/
lemma baseChangeMap_apply_tmul {H L : _root_.CommHopfAlgCat.{v} k}
    (φ : H ⟶ L) (s : K) (h : H) :
    (baseChangeMap (K := K) φ).hom (s ⊗ₜ[k] h) = s ⊗ₜ[k] φ.hom h := by
  rw [hom_baseChangeMap, _root_.Bialgebra.TensorProduct.map_tmul,
    _root_.BialgHom.id_apply]

/-- A base-changed morphism acts as `LinearMap.lTensor` of the original one. -/
theorem hom_baseChangeMap_apply {H L : _root_.CommHopfAlgCat.{v} k} (φ : H ⟶ L) (y : K ⊗[k] H) :
    (baseChangeMap (K := K) φ).hom y = (φ.hom : H →ₗ[k] L).lTensor K y := by
  induction y using TensorProduct.inductionOn with
  | tmul s h => rw [baseChangeMap_apply_tmul, LinearMap.lTensor_tmul, BialgHom.coe_toLinearMap]
  | add y z hy hz => rw [map_add, map_add, hy, hz]

/-- Scalar extension distinguishes coordinate morphisms to `L` if the map `L → K ⊗[k] L` is
injective. -/
theorem baseChangeMap_injective_hom_of_injective_includeRight {H L : _root_.CommHopfAlgCat.{v} k}
    (hL : Function.Injective (Algebra.TensorProduct.includeRight : L →ₐ[k] K ⊗[k] L)) :
    Function.Injective (baseChangeMap (K := K) (H := H) (L := L)) := by
  intro f g h
  apply _root_.CommHopfAlgCat.hom_ext
  ext x
  apply hL
  have hx := congrArg (fun φ => φ.hom (1 ⊗ₜ[k] x)) h
  rw [baseChangeMap_apply_tmul, baseChangeMap_apply_tmul] at hx
  exact hx

/-- Scalar extension along an injective algebra map distinguishes coordinate morphisms
whose target is flat over the ground ring. In particular this applies to field extensions. -/
theorem baseChangeMap_injective_hom {H L : _root_.CommHopfAlgCat.{v} k} [Module.Flat k L]
    (hK : Function.Injective (algebraMap k K)) :
    Function.Injective (baseChangeMap (K := K) (H := H) (L := L)) :=
  baseChangeMap_injective_hom_of_injective_includeRight
    (Algebra.TensorProduct.includeRight_injective hK)

/-- Scalar extension preserves the trivial morphism, the unit composed with the counit. -/
@[simp]
theorem baseChangeMap_unit_comp_counit {H L : _root_.CommHopfAlgCat.{v} k} :
    baseChangeMap (K := K) (_root_.CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom k L).comp (Bialgebra.counitBialgHom k H))) =
      _root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom K (baseChange (K := K) L)).comp
          (Bialgebra.counitBialgHom K (baseChange (K := K) H))) := by
  apply _root_.CommHopfAlgCat.hom_ext
  apply _root_.BialgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext'
  intro s x
  simp [Bialgebra.unitBialgHom, Algebra.algebraMap_eq_smul_one,
    Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']

/-- Base change along `k → K` preserves surjectivity of a morphism of commutative Hopf
algebras. -/
theorem baseChangeMap_surjective {H L : _root_.CommHopfAlgCat.{v} k}
    (φ : H ⟶ L) (hφ : Function.Surjective φ.hom) :
    Function.Surjective (baseChangeMap (K := K) φ).hom := by
  rw [hom_baseChangeMap]
  exact Algebra.TensorProduct.map_surjective (AlgHom.id k K) φ.hom.toAlgHom
    Function.surjective_id hφ

/-- Flat base change preserves injectivity of a morphism of commutative Hopf algebras. -/
theorem baseChangeMap_injective [Module.Flat k K] {H L : _root_.CommHopfAlgCat.{v} k}
    (φ : H ⟶ L) (hφ : Function.Injective φ.hom) :
    Function.Injective (baseChangeMap (K := K) φ).hom :=
  Module.Flat.lTensor_preserves_injective_linearMap φ.hom.toLinearMap hφ

/-- Faithful flatness of a morphism of commutative Hopf algebras descends along a faithfully flat
extension `K` of the base ring: if the scalar extension of `φ` is faithfully flat, then so is `φ`.
The extension `K` may lie in a different universe from the Hopf algebras. -/
theorem _root_.CommHopfAlgCat.Hom.faithfullyFlat_of_faithfullyFlat_baseChangeMap
    [Module.FaithfullyFlat k K] {H L : _root_.CommHopfAlgCat.{v} k}
    (φ : H ⟶ L) (h : (baseChangeMap (K := K) φ).hom.toAlgHom.toRingHom.FaithfullyFlat) :
    φ.hom.toAlgHom.toRingHom.FaithfullyFlat := by
  refine RingHom.FaithfullyFlat.of_lTensor (S := k) K (f := φ.hom.toAlgHom) ?_
  rwa [hom_baseChangeMap, Bialgebra.TensorProduct.map_toAlgHom, BialgHom.id_toAlgHom] at h

/-- Scalar extension preserves identities. -/
@[simp]
theorem baseChangeMap_id (H : _root_.CommHopfAlgCat.{v} k) :
    baseChangeMap (K := K) (𝟙 H) = 𝟙 (baseChange (K := K) H) :=
  _root_.CommHopfAlgCat.hom_ext (TauCeti.Bialgebra.TensorProduct.map_id k K K H)

/-- Scalar extension preserves composition. -/
@[simp]
theorem baseChangeMap_comp {H L M : _root_.CommHopfAlgCat.{v} k} (φ : H ⟶ L) (ψ : L ⟶ M) :
    baseChangeMap (K := K) (φ ≫ ψ) = baseChangeMap (K := K) φ ≫ baseChangeMap (K := K) ψ := by
  apply _root_.CommHopfAlgCat.hom_ext
  simp only [hom_baseChangeMap, CommHopfAlgCat.hom_comp,
    TauCeti.Bialgebra.TensorProduct.map_id_comp]

/-- Base change is functorial on commutative Hopf algebras. -/
noncomputable abbrev baseChangeFunctor :
    _root_.CommHopfAlgCat.{v} k ⥤ _root_.CommHopfAlgCat.{max w v} K where
  obj H := baseChange (K := K) H
  map φ := baseChangeMap (K := K) φ
  map_id H := baseChangeMap_id H
  map_comp φ ψ := baseChangeMap_comp φ ψ

/-- The object part of `baseChangeFunctor` is the bundled base-change object. -/
@[simp]
lemma baseChangeFunctor_obj (H : _root_.CommHopfAlgCat.{v} k) :
    (baseChangeFunctor (K := K)).obj H = baseChange (K := K) H :=
  (rfl)

/-- The morphism part of `baseChangeFunctor` is scalar extension of coordinate morphisms. -/
@[simp]
lemma baseChangeFunctor_map {H L : _root_.CommHopfAlgCat.{v} k} (φ : H ⟶ L) :
    (baseChangeFunctor (K := K)).map φ = baseChangeMap (K := K) φ :=
  (rfl)

section Action

variable {H : _root_.CommHopfAlgCat.{v} k} {Θ : Type*} [Monoid Θ]

variable (K) in
/-- The action of `Θ` on the base change of `H` to `K` that extends an action on `H`. -/
-- It unfolds in implicit arguments, because the base change of the restriction of `ρ` along
-- `Θ' → Θ` has to agree there with the restriction of the base change. Otherwise a statement that
-- compares objects over the two actions is not type-correct for `rw` and `simp`.
@[expose, implicit_reducible]
noncomputable def baseChangeAction (ρ : Θ →* Aut H) : Θ →* Aut (baseChange (K := K) H) :=
  ((baseChangeFunctor (K := K)).mapAut H).comp ρ

/-- An element `θ` acts on the base change by the scalar extension of its action on `H`. -/
@[simp]
theorem baseChangeAction_asIso_hom (ρ : Θ →* Aut H) (θ : Θ) :
    (baseChangeAction K ρ θ).asIso.hom = baseChangeMap (ρ θ).asIso.hom :=
  (rfl)

/-- The inverse of the automorphism by which `θ` acts on the base change is the scalar extension of
the inverse of `ρ θ`. -/
@[simp]
theorem baseChangeAction_asIso_inv (ρ : Θ →* Aut H) (θ : Θ) :
    (baseChangeAction K ρ θ).asIso.inv = baseChangeMap (ρ θ).asIso.inv :=
  (rfl)

variable (K) in
/-- The base change of an action through a homomorphism `η` is the base change of the action,
composed with `η`. -/
theorem baseChangeAction_comp {Γ : Type*} [Monoid Γ] (ρ : Θ →* Aut H) (η : Γ →* Θ) :
    baseChangeAction K (ρ.comp η) = (baseChangeAction K ρ).comp η :=
  (MonoidHom.comp_assoc _ _ _).symm

variable (K) in
/-- If `θ'` acts on `H` as `θ` does, then it acts on the base change as `θ` does. The two elements
can belong to different monoids, for example to a group and to a quotient of it. -/
theorem baseChangeAction_congr {Θ' : Type*} [Monoid Θ'] {ρ : Θ →* Aut H} {ρ' : Θ' →* Aut H} {θ : Θ}
    {θ' : Θ'} (h : ρ' θ' = ρ θ) : baseChangeAction K ρ' θ' = baseChangeAction K ρ θ :=
  Aut.ext <| Iso.ext <| by rw [baseChangeAction_asIso_hom, baseChangeAction_asIso_hom, h]

variable (K) in
/-- An element that acts trivially on `H` acts trivially on the base change. -/
theorem baseChangeAction_eq_one {ρ : Θ →* Aut H} {θ : Θ} (h : ρ θ = 1) :
    baseChangeAction K ρ θ = 1 := by
  rw [baseChangeAction_congr K (ρ := ρ) (θ := 1) (by rw [h, map_one]), map_one]

variable (K) in
/-- An element that acts on `H` by an automorphism of finite order acts on the base change by an
automorphism of finite order. -/
theorem isOfFinOrder_baseChangeAction {ρ : Θ →* Aut H} {θ : Θ} (h : IsOfFinOrder (ρ θ)) :
    IsOfFinOrder (baseChangeAction K ρ θ) :=
  ((baseChangeFunctor (K := K)).mapAut H).isOfFinOrder h

/-- The base change of an equivariant morphism is equivariant. -/
theorem baseChangeAction_comp_baseChangeMap {L : _root_.CommHopfAlgCat.{v} k} {Θ' : Type*}
    [Monoid Θ'] {ρ : Θ →* Aut H} {ρ' : Θ' →* Aut L} {φ : L ⟶ H} {θ : Θ} {θ' : Θ'}
    (h : (ρ' θ').asIso.hom ≫ φ = φ ≫ (ρ θ).asIso.hom) :
    (baseChangeAction K ρ' θ').asIso.hom ≫ baseChangeMap (K := K) φ =
      baseChangeMap (K := K) φ ≫ (baseChangeAction K ρ θ).asIso.hom := by
  rw [baseChangeAction_asIso_hom, baseChangeAction_asIso_hom, ← baseChangeMap_comp, h,
    baseChangeMap_comp]

/-- If `H` is flat over `k` and `k` embeds into `K`, then `θ` acts on `H` and on its base change by
automorphisms of the same order. -/
theorem orderOf_baseChangeAction [Module.Flat k H] (hK : Function.Injective (algebraMap k K))
    (ρ : Θ →* Aut H) (θ : Θ) : orderOf (baseChangeAction K ρ θ) = orderOf (ρ θ) := by
  refine orderOf_injective ((baseChangeFunctor (K := K)).mapAut H) (fun g g' h ↦ ?_) (ρ θ)
  have h' := congrArg (fun a ↦ a.asIso.hom) h
  rw [Functor.mapAut_apply_asIso, Functor.mapAut_apply_asIso, Functor.mapIso_hom,
    Functor.mapIso_hom, baseChangeFunctor_map, baseChangeFunctor_map] at h'
  exact Aut.ext <| Iso.ext <| baseChangeMap_injective_hom hK h'

/-- If `Θ` acts on `H` through a finite quotient, then it does so on the base change. -/
instance finite_range_baseChangeAction {Θ : Type*} [Group Θ] (ρ : Θ →* Aut H) [Finite ρ.range] :
    Finite (baseChangeAction K ρ).range :=
  MonoidHom.finite_range_comp_of_right _ ρ

end Action

/-- If a surjective coordinate map and its composite with a lift commute with base-change
identifications, then the lift itself commutes with those identifications. -/
theorem baseChangeMap_lift_comp_iso_hom
    {H Q L : _root_.CommHopfAlgCat.{v} k}
    {H' Q' L' : _root_.CommHopfAlgCat.{max w v} K}
    (f : H ⟶ Q) (hf : Function.Surjective f.hom) (lift : Q ⟶ L)
    (f' : H' ⟶ Q') (lift' : Q' ⟶ L')
    (eH : baseChange (K := K) H ≅ H')
    (eQ : baseChange (K := K) Q ≅ Q')
    (eL : baseChange (K := K) L ≅ L')
    (hf' : baseChangeMap f ≫ eQ.hom = eH.hom ≫ f')
    (hcomp : (eH.inv ≫ baseChangeMap (f ≫ lift)) ≫ eL.hom = f' ≫ lift') :
    baseChangeMap lift ≫ eL.hom = eQ.hom ≫ lift' := by
  let F := baseChangeFunctor (k := k) (K := K)
  have := ConcreteCategory.epi_of_surjective _ (baseChangeMap_surjective (K := K) f hf)
  rw [← baseChangeFunctor_map] at this ⊢
  apply (cancel_epi (F.map f)).mp
  rw [← Category.assoc, ← Functor.map_comp, baseChangeFunctor_map]
  rw [← Category.assoc, hf', Category.assoc]
  exact (Iso.inv_comp_eq eH).mp hcomp

section Tower

variable (k K) {E : Type v} [CommRing E] [Algebra k E] [Algebra E K] [IsScalarTower k E K]

/-- **Base change of commutative Hopf algebras composes in stages.** For a tower `k → E → K`,
extending a coordinate Hopf algebra to `E` and then to `K` agrees with extending it to `K` in one
step.

Contravariantly this says that the fibre of an affine group scheme over `K` may be computed
through an intermediate ring, which is how a group split by a finite extension is recognised
over an algebraic closure. -/
noncomputable def baseChangeTowerIso (H : _root_.CommHopfAlgCat.{v} k) :
    baseChange (K := K) (baseChange (K := E) H) ≅ baseChange (K := K) H :=
  _root_.CommHopfAlgCat.isoMk
    (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k E H K)

/-- The tower comparison of coordinate Hopf algebras absorbs the intermediate scalar. -/
@[simp]
lemma baseChangeTowerIso_hom_apply (H : _root_.CommHopfAlgCat.{v} k) (s : K) (e : E) (h : H) :
    (baseChangeTowerIso k K H).hom.hom (s ⊗ₜ[E] (e ⊗ₜ[k] h)) = (e • s) ⊗ₜ[k] h :=
  TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_tmul k E H K s e h

/-- The inverse tower comparison inserts the unit of the intermediate ring. -/
@[simp]
lemma baseChangeTowerIso_inv_apply (H : _root_.CommHopfAlgCat.{v} k) (s : K) (h : H) :
    (baseChangeTowerIso k K H).inv.hom (s ⊗ₜ[k] h) = s ⊗ₜ[E] (1 ⊗ₜ[k] h) :=
  TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul k E H K s h

/-- The tower comparison of coordinate Hopf algebras is the bialgebra equivalence
`Bialgebra.TensorProduct.baseChangeTowerBialgEquiv`. -/
lemma hom_baseChangeTowerIso_hom (H : _root_.CommHopfAlgCat.{v} k) :
    (baseChangeTowerIso (E := E) k K H).hom.hom =
      (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k E H K).toBialgHom :=
  (rfl)

/-- The inverse tower comparison is the inverse of the bialgebra tower equivalence. -/
lemma hom_baseChangeTowerIso_inv (H : _root_.CommHopfAlgCat.{v} k) :
    (baseChangeTowerIso (E := E) k K H).inv.hom =
      (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k E H K).symm.toBialgHom := by
  rw [baseChangeTowerIso, _root_.CommHopfAlgCat.isoMk_inv, _root_.CommHopfAlgCat.hom_ofHom]

variable {k K} in
/-- The tower comparison commutes with scalar extension of a Hopf algebra morphism. -/
@[reassoc (attr := simp)]
theorem _root_.CommHopfAlgCat.Hom.baseChangeTowerIso_hom_naturality
    {A B : _root_.CommHopfAlgCat.{v} k} (f : A ⟶ B) :
    baseChangeMap (K := K) (baseChangeMap (K := E) f) ≫ (baseChangeTowerIso k K B).hom =
      (baseChangeTowerIso (E := E) k K A).hom ≫ baseChangeMap (K := K) f := by
  apply _root_.CommHopfAlgCat.hom_ext
  simp only [_root_.CommHopfAlgCat.hom_comp, hom_baseChangeTowerIso_hom, hom_baseChangeMap]
  exact TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_naturality E K f.hom

variable {k K} in
/-- **Base change of an action composes in stages.** The action extended to `E` and then to `K`
corresponds under the tower comparison to the action extended to `K` in one step. -/
@[simp]
theorem conjAut_baseChangeAction_baseChangeAction {H : _root_.CommHopfAlgCat.{v} k} {Θ : Type*}
    [Monoid Θ] (ρ : Θ →* Aut H) (θ : Θ) :
    (baseChangeTowerIso k K H).conjAut (baseChangeAction K (baseChangeAction E ρ) θ) =
      baseChangeAction K ρ θ := by
  refine Aut.ext (Iso.ext ?_)
  simp [Iso.conjAut_apply]

/-- The tower comparison sends `1 ⊗ x` to the base change of `x ∈ E ⊗[k] H` along `E → K`. -/
lemma baseChangeTowerIso_hom_one_tmul (H : _root_.CommHopfAlgCat.{v} k) (x : E ⊗[k] H) :
    (baseChangeTowerIso k K H).hom.hom ((1 : K) ⊗ₜ[E] x) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k E K) (AlgHom.id k H) x :=
  _root_.TensorProduct.baseChangeTowerBialgEquiv_one_tmul k E H K x

variable {k K} in
/-- Restricting a point through a morphism after two extensions of scalars agrees with
first restricting the original point, then extending to the intermediate ring. -/
theorem baseChangePointsMulEquiv_symm_mapDomain_baseChangeTowerIso
    {A B : _root_.CommHopfAlgCat.{v} k} (f : A ⟶ B)
    {R : Type*} [CommSemiring R] [Algebra k R] [Algebra E R] [Algebra K R]
    [IsScalarTower k E R] [IsScalarTower k K R] [IsScalarTower E K R]
    (x : WithConv (baseChange (K := K) B →ₐ[K] R)) :
    (AlgHom.baseChangePointsMulEquiv (k := E) (K := K)
      (A := baseChange (K := E) A) (R := R)).symm
        ((baseChangeTowerIso (E := E) k K A).hom.hom.mapDomain
          ((baseChangeMap (K := K) f).hom.mapDomain x)) =
      AlgHom.baseChangePointsMulEquiv (k := k) (K := E)
        (f.hom.mapDomain
          ((AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := B) (R := R)).symm x)) := by
  apply (AlgHom.baseChangePointsMulEquiv (k := k) (K := E) (A := A) (R := R)).symm.injective
  rw [MulEquiv.symm_apply_apply]
  ext a
  rw [AlgHom.baseChangePointsMulEquiv_symm_apply, AlgHom.baseChangePointsMulEquiv_symm_apply,
    BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply, baseChangeTowerIso_hom_apply,
    one_smul, baseChangeMap_apply_tmul, BialgHom.mapDomain_apply_apply,
    AlgHom.baseChangePointsMulEquiv_symm_apply]

variable {k K} in
/-- **Base change of points composes in stages**: under the tower identification, the base change of
a point from `k` to `K` is its base change from `k` to `E`, followed by the one from `E` to `K`. -/
theorem mapDomain_baseChangeTowerIso_hom_baseChangePointsMulEquiv
    {H : _root_.CommHopfAlgCat.{v} k} {R : Type*} [CommSemiring R] [Algebra k R] [Algebra E R]
    [Algebra K R] [IsScalarTower k E R] [IsScalarTower k K R] [IsScalarTower E K R]
    (x : WithConv (H →ₐ[k] R)) :
    (baseChangeTowerIso (E := E) k K H).hom.hom.mapDomain
        (AlgHom.baseChangePointsMulEquiv (K := K) x) =
      AlgHom.baseChangePointsMulEquiv (K := K) (AlgHom.baseChangePointsMulEquiv (K := E) x) := by
  have h := baseChangePointsMulEquiv_symm_mapDomain_baseChangeTowerIso (E := E) (𝟙 H)
    (AlgHom.baseChangePointsMulEquiv (K := K) x)
  simpa only [baseChangeMap_id, MulEquiv.symm_apply_eq, hom_id_eq_bialgHom_id,
    BialgHom.mapDomain_id, MonoidHom.id_apply, MulEquiv.symm_apply_apply] using h

end Tower

section Self

/-- **Base change along the identity is trivial**: `k ⊗[k] H ≅ H`. -/
noncomputable def _root_.CommHopfAlgCat.baseChangeSelfIso (H : _root_.CommHopfAlgCat.{u} k) :
    TauCeti.CommHopfAlgCat.baseChange (K := k) H ≅ H :=
  _root_.CommHopfAlgCat.isoMk (_root_.Bialgebra.TensorProduct.lid k H)

/-- The identification `k ⊗[k] H ≅ H` multiplies the two factors. -/
@[simp]
lemma _root_.CommHopfAlgCat.baseChangeSelfIso_hom_apply (H : _root_.CommHopfAlgCat.{u} k) (c : k)
    (h : H) : H.baseChangeSelfIso.hom.hom (c ⊗ₜ[k] h) = c • h :=
  _root_.Bialgebra.TensorProduct.lid_tmul c h

/-- The inverse of the identification `k ⊗[k] H ≅ H` is `h ↦ 1 ⊗ h`. -/
@[simp]
lemma _root_.CommHopfAlgCat.baseChangeSelfIso_inv_apply (H : _root_.CommHopfAlgCat.{u} k)
    (h : H) : H.baseChangeSelfIso.inv.hom h = (1 : k) ⊗ₜ[k] h :=
  _root_.Bialgebra.TensorProduct.lid_symm_apply h

/-- The inverse of the identification `k ⊗[k] H ≅ H` is the inverse of the bialgebra equivalence
`Bialgebra.TensorProduct.lid`. -/
lemma _root_.CommHopfAlgCat.hom_baseChangeSelfIso_inv (H : _root_.CommHopfAlgCat.{u} k) :
    H.baseChangeSelfIso.inv.hom =
      ((_root_.Bialgebra.TensorProduct.lid k H).symm).toBialgHom :=
  (rfl)

/-- The identification `k ⊗[k] H ≅ H` is natural in `H`. -/
@[reassoc (attr := simp)]
theorem _root_.CommHopfAlgCat.Hom.baseChangeSelfIso_hom_naturality
    {A B : _root_.CommHopfAlgCat.{u} k} (f : A ⟶ B) :
    baseChangeMap (K := k) f ≫ B.baseChangeSelfIso.hom = A.baseChangeSelfIso.hom ≫ f := by
  rw [← Iso.inv_comp_eq]
  refine _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun a ↦ ?_)
  rw [_root_.CommHopfAlgCat.comp_apply, _root_.CommHopfAlgCat.baseChangeSelfIso_inv_apply,
    _root_.CommHopfAlgCat.comp_apply, baseChangeMap_apply_tmul,
    _root_.CommHopfAlgCat.baseChangeSelfIso_hom_apply, one_smul]

/-- On points, the identification `k ⊗[k] H ≅ H` is the base change of points along the identity. -/
theorem mapDomain_baseChangeSelfIso_hom {H : _root_.CommHopfAlgCat.{u} k} {R : Type*}
    [CommSemiring R] [Algebra k R] (x : WithConv (H →ₐ[k] R)) :
    H.baseChangeSelfIso.hom.hom.mapDomain x = AlgHom.baseChangePointsMulEquiv (K := k) x := by
  rw [← MulEquiv.symm_apply_eq]
  ext h
  rw [AlgHom.baseChangePointsMulEquiv_symm_apply, BialgHom.mapDomain_apply_apply,
    _root_.CommHopfAlgCat.baseChangeSelfIso_hom_apply, one_smul]

/-- **Base change of an action along the identity is trivial**, under the identification
`k ⊗[k] H ≅ H`. -/
@[simp]
theorem conjAut_baseChangeAction_self {H : _root_.CommHopfAlgCat.{u} k} {Θ : Type*} [Monoid Θ]
    (ρ : Θ →* Aut H) (θ : Θ) :
    H.baseChangeSelfIso.conjAut (baseChangeAction k ρ θ) = ρ θ := by
  refine Aut.ext (Iso.ext ?_)
  simp [Iso.conjAut_apply]

end Self

section TensorProduct

open _root_.CommHopfAlgCat (includeLeft includeRight tensorProductDesc tensorProduct_hom_ext)

variable (K) (H L : _root_.CommHopfAlgCat.{v} k)

/-- **Base change commutes with products of affine groups.** This is
`Bialgebra.TensorProduct.baseChangeTensorBialgEquiv` bundled as an isomorphism of commutative Hopf
algebras. -/
noncomputable def baseChangeTensorProductIso :
    baseChange (K := K) (_root_.CommHopfAlgCat.of k (H ⊗[k] L)) ≅
      _root_.CommHopfAlgCat.of K (baseChange (K := K) H ⊗[K] baseChange (K := K) L) :=
  _root_.CommHopfAlgCat.isoMk (Bialgebra.TensorProduct.baseChangeTensorBialgEquiv k K H L)

/-- The bialgebra map underlying the product/base-change isomorphism is the canonical
tensor-product comparison. -/
@[simp]
theorem hom_baseChangeTensorProductIso_hom :
    (baseChangeTensorProductIso K H L).hom.hom =
      (Bialgebra.TensorProduct.baseChangeTensorBialgEquiv k K H L).toBialgHom :=
  (rfl)

/-- The bialgebra map underlying the inverse of the product/base-change isomorphism is the inverse
of the canonical tensor-product comparison. -/
@[simp]
theorem hom_baseChangeTensorProductIso_inv :
    (baseChangeTensorProductIso K H L).inv.hom =
      (Bialgebra.TensorProduct.baseChangeTensorBialgEquiv k K H L).symm.toBialgHom :=
  (rfl)

/-- The product/base-change isomorphism carries the base change of the left coordinate inclusion
to the left coordinate inclusion between the base-changed factors. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_includeLeft_comp_baseChangeTensorProductIso_hom :
    baseChangeMap (K := K) (includeLeft H L) ≫ (baseChangeTensorProductIso K H L).hom =
      includeLeft (baseChange (K := K) H) (baseChange (K := K) L) := by
  apply _root_.CommHopfAlgCat.hom_ext
  apply _root_.BialgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext'
  intro s h
  simp [Algebra.TensorProduct.one_def]

/-- The product/base-change isomorphism carries the base change of the right coordinate inclusion
to the right coordinate inclusion between the base-changed factors. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_includeRight_comp_baseChangeTensorProductIso_hom :
    baseChangeMap (K := K) (includeRight H L) ≫ (baseChangeTensorProductIso K H L).hom =
      includeRight (baseChange (K := K) H) (baseChange (K := K) L) := by
  apply _root_.CommHopfAlgCat.hom_ext
  apply _root_.BialgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext'
  intro s l
  simpa [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul'] using
    TensorProduct.smul_tmul s ((1 : K) ⊗ₜ[k] (1 : H)) ((1 : K) ⊗ₜ[k] l)

/-- The inverse of the product/base-change isomorphism carries the left coordinate inclusion to
the base change of the left coordinate inclusion. -/
@[reassoc (attr := simp)]
theorem includeLeft_comp_baseChangeTensorProductIso_inv :
    includeLeft (baseChange (K := K) H) (baseChange (K := K) L) ≫
        (baseChangeTensorProductIso K H L).inv =
      baseChangeMap (K := K) (includeLeft H L) := by
  rw [Iso.comp_inv_eq, baseChangeMap_includeLeft_comp_baseChangeTensorProductIso_hom]

/-- The inverse of the product/base-change isomorphism carries the right coordinate inclusion to
the base change of the right coordinate inclusion. -/
@[reassoc (attr := simp)]
theorem includeRight_comp_baseChangeTensorProductIso_inv :
    includeRight (baseChange (K := K) H) (baseChange (K := K) L) ≫
        (baseChangeTensorProductIso K H L).inv =
      baseChangeMap (K := K) (includeRight H L) := by
  rw [Iso.comp_inv_eq, baseChangeMap_includeRight_comp_baseChangeTensorProductIso_hom]

variable {K H L} {M : _root_.CommHopfAlgCat.{max w v} K}

/-- The morphism out of the base change of a tensor product determined by a morphism on each
base-changed factor. -/
noncomputable def baseChangeTensorProductDesc (f : baseChange (K := K) H ⟶ M)
    (g : baseChange (K := K) L ⟶ M) :
    baseChange (K := K) (_root_.CommHopfAlgCat.of k (H ⊗[k] L)) ⟶ M :=
  (baseChangeTensorProductIso K H L).hom ≫ tensorProductDesc f g

/-- The induced morphism multiplies the images of a pure tensor's two factors, with the scalar
assigned to the left one. -/
@[simp]
theorem baseChangeTensorProductDesc_apply_tmul (f : baseChange (K := K) H ⟶ M)
    (g : baseChange (K := K) L ⟶ M) (s : K) (h : H) (l : L) :
    (baseChangeTensorProductDesc f g).hom (s ⊗ₜ[k] (h ⊗ₜ[k] l)) =
      f.hom (s ⊗ₜ[k] h) * g.hom (1 ⊗ₜ[k] l) := by
  simp only [baseChangeTensorProductDesc, _root_.CommHopfAlgCat.hom_comp,
    hom_baseChangeTensorProductIso_hom, _root_.BialgHom.comp_apply, BialgEquiv.coe_toBialgHom,
    Bialgebra.TensorProduct.baseChangeTensorBialgEquiv_tmul]
  exact _root_.CommHopfAlgCat.tensorProductDesc_apply_tmul f g _ _

/-- Restricting the induced morphism to the left base-changed factor recovers its left input. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_includeLeft_comp_baseChangeTensorProductDesc
    (f : baseChange (K := K) H ⟶ M) (g : baseChange (K := K) L ⟶ M) :
    baseChangeMap (includeLeft H L) ≫ baseChangeTensorProductDesc f g = f := by
  simp [baseChangeTensorProductDesc]

/-- Restricting the induced morphism to the right base-changed factor recovers its right input. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_includeRight_comp_baseChangeTensorProductDesc
    (f : baseChange (K := K) H ⟶ M) (g : baseChange (K := K) L ⟶ M) :
    baseChangeMap (includeRight H L) ≫ baseChangeTensorProductDesc f g = g := by
  simp [baseChangeTensorProductDesc]

/-- Two morphisms out of the base change of a tensor product agree if they agree on both
base-changed factors. -/
theorem baseChange_tensorProduct_hom_ext
    {f g : baseChange (K := K) (_root_.CommHopfAlgCat.of k (H ⊗[k] L)) ⟶ M}
    (hl : baseChangeMap (includeLeft H L) ≫ f = baseChangeMap (includeLeft H L) ≫ g)
    (hr : baseChangeMap (includeRight H L) ≫ f = baseChangeMap (includeRight H L) ≫ g) :
    f = g := by
  rw [← cancel_epi (baseChangeTensorProductIso K H L).inv]
  apply tensorProduct_hom_ext
  · simpa only [includeLeft_comp_baseChangeTensorProductIso_inv_assoc] using hl
  · simpa only [includeRight_comp_baseChangeTensorProductIso_inv_assoc] using hr

end TensorProduct

variable (A : CommAlgCat.{x} K)

/-- The points of the base-changed Hopf algebra are the original points evaluated
on the same algebra, with scalars restricted from `K` to `k`. -/
noncomputable def baseChangePointsMulEquiv (H : _root_.CommHopfAlgCat.{v} k) :
    HopfAlgebra.points (R := K) (H := baseChange (K := K) H) A ≃*
      HopfAlgebra.points (R := k) (H := H)
        (CommAlgCat.restrictScalarsObj (algebraMap k K) A) :=
  letI : Algebra k A := Algebra.compHom A (algebraMap k K)
  letI : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' rfl
  (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := A)).symm

/-- The bundled comparison of points is the inverse of the unbundled one,
`AlgHom.baseChangePointsMulEquiv`. -/
theorem _root_.CommAlgCat.algHomBaseChangePointsMulEquiv_symm_apply
    (H : _root_.CommHopfAlgCat.{v} k)
    (f : HopfAlgebra.points (R := K) (H := baseChange (K := K) H) A) :
    letI : Algebra k A := Algebra.compHom A (algebraMap k K)
    letI : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' rfl
    (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := A)).symm f =
      baseChangePointsMulEquiv (K := K) A H f :=
  (rfl)

/-- Applying the base-change points equivalence restricts a `K`-point along `h ↦ 1 ⊗ h`. -/
@[simp]
lemma baseChangePointsMulEquiv_apply_apply (H : _root_.CommHopfAlgCat.{v} k)
    (f : HopfAlgebra.points (R := K) (H := baseChange (K := K) H) A) (h : H) :
    (baseChangePointsMulEquiv (K := K) A H f).ofConv h = f.ofConv (1 ⊗ₜ[k] h) :=
  letI : Algebra k A := Algebra.compHom A (algebraMap k K)
  letI : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' rfl
  AlgHom.baseChangePointsMulEquiv_symm_apply f h

/-- The inverse base-change points equivalence sends a restricted point to
`s ⊗ h ↦ s • f h`. -/
@[simp]
lemma baseChangePointsMulEquiv_symm_apply_tmul
    (H : _root_.CommHopfAlgCat.{v} k)
    (f : HopfAlgebra.points (R := k) (H := H)
      (CommAlgCat.restrictScalarsObj (algebraMap k K) A))
    (s : K) (h : H) :
    ((baseChangePointsMulEquiv (K := K) A H).symm f).ofConv (s ⊗ₜ[k] h) = s • f.ofConv h :=
  letI : Algebra k A := Algebra.compHom A (algebraMap k K)
  letI : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' rfl
  AlgHom.baseChangePointsMulEquiv_apply_tmul f s h

variable {A}

/-- The base-change points equivalence is natural in the value algebra. -/
lemma baseChangePointsMulEquiv_mapValue
    {B : CommAlgCat.{x} K} (H : _root_.CommHopfAlgCat.{v} k)
    (χ : A ⟶ B) (f : HopfAlgebra.points (R := K) (H := baseChange (K := K) H) A) :
    baseChangePointsMulEquiv (K := K) B H (HopfAlgebra.mapPoints (H := baseChange (K := K) H) χ f) =
      HopfAlgebra.mapPoints (H := H)
        ((CommAlgCat.restrictScalars (algebraMap k K)).map χ)
      (baseChangePointsMulEquiv (K := K) A H f) := by
  let : Algebra k A := Algebra.compHom A (algebraMap k K)
  let : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra k B := Algebra.compHom B (algebraMap k K)
  let : IsScalarTower k K B := IsScalarTower.of_algebraMap_eq' rfl
  rw [CommAlgCat.restrictScalars_map]
  -- `HopfAlgebra.mapPoints` is definitionally the multiplicative map induced by
  -- `AlgHom.mapValue`; after rewriting the restricted categorical map, `change` exposes
  -- that underlying `AlgHom.mapValue` statement.
  change baseChangePointsMulEquiv (K := K) B H
      (HopfAlgebra.mapPoints (H := baseChange (K := K) H) χ f) =
    AlgHom.mapValue (H := H) (χ.hom.restrictScalars k)
      (baseChangePointsMulEquiv (K := K) A H f)
  simpa [baseChangePointsMulEquiv, HopfAlgebra.mapPoints,
    CommAlgCat.restrictScalarsMap, AlgHom.mapValue_apply]
    using AlgHom.baseChangePointsMulEquiv_symm_mapValue (k := k) (K := K) (A := H)
      (R := A) (S := B) χ.hom f

/-- The base-change points equivalence is natural in the coordinate Hopf algebra. -/
lemma baseChangePointsMulEquiv_mapDomain {H L : _root_.CommHopfAlgCat.{v} k}
    (φ : H ⟶ L) (f : HopfAlgebra.points (R := K) (H := baseChange (K := K) L) A) :
    baseChangePointsMulEquiv (K := K) A H
        (BialgHom.mapDomain (A := A) ((baseChangeMap (K := K) φ).hom) f) =
      BialgHom.mapDomain
        (A := CommAlgCat.restrictScalarsObj (algebraMap k K) A)
        φ.hom
        (baseChangePointsMulEquiv (K := K) A L f) := by
  let : Algebra k A := Algebra.compHom A (algebraMap k K)
  let : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' rfl
  simpa [baseChangePointsMulEquiv, hom_baseChangeMap]
    using BialgHom.baseChangePointsMulEquiv_symm_mapDomain (k := k) (K := K)
      (A := H) (B := L) (R := A) φ.hom f

/-- **Points of a composite with a base-changed morphism.** The point of `H` underlying the image
of `s` under `baseChangeMap f ≫ g` is the image under `f` of the point of `L` underlying the image
of `s` under `g`. -/
theorem baseChangePointsMulEquiv_symm_mapDomain_baseChangeMap_comp
    {H L : _root_.CommHopfAlgCat.{v} k} {M : _root_.CommHopfAlgCat.{max w v} K} (f : H ⟶ L)
    (g : baseChange (K := K) L ⟶ M) {B : Type*} [CommRing B] [Algebra K B] [Algebra k B]
    [IsScalarTower k K B] (s : WithConv (M →ₐ[K] B)) :
    (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := B)).symm
        (BialgHom.mapDomain (baseChangeMap f ≫ g).hom s) =
      BialgHom.mapDomain f.hom
        ((AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := L) (R := B)).symm
          (BialgHom.mapDomain g.hom s)) := by
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    hom_baseChangeMap, BialgHom.baseChangePointsMulEquiv_symm_mapDomain]

variable {H : _root_.CommHopfAlgCat.{v} k} {L : _root_.CommHopfAlgCat.{max w v} K}

/-- **The points of a commutative Hopf `K`-algebra presented as a scalar extension.** An
isomorphism `e : L ≅ K ⊗[k] H` identifies the points of `L` on a value algebra `A` with the
points of `H` on `A` with its scalars restricted to `k`; the carrier `L` need not be the tensor
product itself. This is `baseChangePointsMulEquiv` preceded by transport along `e`. -/
noncomputable def baseChangeIsoPointsMulEquiv (e : L ≅ baseChange (K := K) H)
    (A : CommAlgCat.{x} K) :
    HopfAlgebra.points (R := K) (H := L) A ≃*
      HopfAlgebra.points (R := k) (H := H)
        (CommAlgCat.restrictScalarsObj (algebraMap k K) A) :=
  letI : Algebra k A := Algebra.compHom A (algebraMap k K)
  letI : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' rfl
  BialgEquiv.restrictPointsMulEquiv (A := H) (_root_.CommHopfAlgCat.ofIso e.symm) A

/-- The presented point equivalence evaluates a point of `L` at the image of `1 ⊗ h` under the
presenting isomorphism. -/
@[simp]
lemma baseChangeIsoPointsMulEquiv_apply_apply (e : L ≅ baseChange (K := K) H)
    (A : CommAlgCat.{x} K) (f : HopfAlgebra.points (R := K) (H := L) A) (h : H) :
    (baseChangeIsoPointsMulEquiv e A f).ofConv h = f.ofConv (e.inv (1 ⊗ₜ[k] h)) := by
  let : Algebra k A := Algebra.compHom A (algebraMap k K)
  let : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' rfl
  unfold baseChangeIsoPointsMulEquiv
  rw [BialgEquiv.restrictPointsMulEquiv_apply]
  exact congrArg f.ofConv (_root_.CommHopfAlgCat.ofIso_apply e.symm _)

/-- Point transport through a scalar-extension presentation commutes with a compatible square of
coordinate morphisms. -/
lemma baseChangeIsoPointsMulEquiv_mapPointsFunctor
    {G : _root_.CommHopfAlgCat.{v} k}
    {HK GK : _root_.CommHopfAlgCat.{max w v} K}
    (e : HK ≅ baseChange (K := K) H)
    (gG : baseChange (K := K) G ⟶ GK)
    (f : H ⟶ G) (fK : HK ⟶ GK)
    (hcompat : e.hom ≫ baseChangeMap f ≫ gG = fK)
    (A : CommAlgCat.{x} K)
    (q : HopfAlgebra.points (R := K) (H := GK) A) :
    baseChangeIsoPointsMulEquiv e A
        (WithConv.toConv (q.ofConv.comp fK.hom.toAlgHom)) =
      WithConv.toConv
        ((baseChangePointsMulEquiv (K := K) A G
          (WithConv.toConv (q.ofConv.comp gG.hom.toAlgHom))).ofConv.comp
            f.hom.toAlgHom) := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro x
  rw [baseChangeIsoPointsMulEquiv_apply_apply]
  simp only [AlgHom.comp_apply]
  rw [baseChangePointsMulEquiv_apply_apply]
  simp only [AlgHom.comp_apply]
  rw [← hcompat, _root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp]
  -- Category composition is stored as nested `BialgHom.comp`, while the isomorphism cancellation
  -- and pure-tensor rules are stated for applications. This conversion exposes exactly those two
  -- public interfaces and keeps downstream proofs independent of categorical wrappers.
  change q.ofConv (gG.hom ((baseChangeMap f).hom
      (e.hom.hom (e.inv (1 ⊗ₜ[k] x))))) =
    q.ofConv (gG.hom (1 ⊗ₜ[k] f.hom x))
  rw [Iso.inv_hom_id_apply, baseChangeMap_apply_tmul]

/-- The presented point equivalence is natural in the value algebra. -/
lemma baseChangeIsoPointsMulEquiv_mapPoints (e : L ≅ baseChange (K := K) H)
    {A B : CommAlgCat.{x} K} (χ : A ⟶ B)
    (f : HopfAlgebra.points (R := K) (H := L) A) :
    baseChangeIsoPointsMulEquiv e B (HopfAlgebra.mapPoints (H := L) χ f) =
      HopfAlgebra.mapPoints (H := H)
        ((CommAlgCat.restrictScalars (algebraMap k K)).map χ)
        (baseChangeIsoPointsMulEquiv e A f) := by
  ext h
  rw [baseChangeIsoPointsMulEquiv_apply_apply]
  simpa [HopfAlgebra.mapPoints, CommAlgCat.restrictScalarsMap, AlgHom.mapValue_apply]
    using congrArg χ.hom (baseChangeIsoPointsMulEquiv_apply_apply e A f h).symm

end CommHopfAlgCat

end TauCeti

namespace CommHopfAlgCat

open CategoryTheory

/-- A surjective coordinate map remains surjective after scalar extension and transport through
isomorphic presentations of its source and target. -/
theorem baseChangeMap_surjective_of_iso
    {k : Type u} {K : Type w} [CommRing k] [CommRing K] [Algebra k K]
    {H L : CommHopfAlgCat.{v} k} {H' L' : CommHopfAlgCat.{max w v} K}
    (f : H ⟶ L) (hf : Function.Surjective f.hom)
    (eH : H' ≅ TauCeti.CommHopfAlgCat.baseChange (K := K) H)
    (eL : TauCeti.CommHopfAlgCat.baseChange (K := K) L ≅ L') :
    Function.Surjective
      (eH.hom ≫ TauCeti.CommHopfAlgCat.baseChangeMap (K := K) f ≫ eL.hom).hom := by
  rw [hom_comp, hom_comp, BialgHom.coe_comp, BialgHom.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso _).2.comp
    ((TauCeti.CommHopfAlgCat.baseChangeMap_surjective f hf).comp
      (ConcreteCategory.bijective_of_isIso _).2)

end CommHopfAlgCat
