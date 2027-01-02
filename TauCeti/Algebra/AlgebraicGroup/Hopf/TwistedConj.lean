/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.TwistedConj

import TauCeti.Algebra.Algebra.Equiv

/-!
# Twisted conjugacy on the points of an affine group

Let `H` be a Hopf algebra over `R`, for instance the coordinate ring of an affine group `G`, and
let `σ` be an `R`-algebra endomorphism of a commutative `R`-algebra `A`. Post-composition with `σ`
is the endomorphism `AlgHom.mapValue σ` of the group `G(A) = WithConv (H →ₐ[R] A)` of `A`-valued
points. This file specializes twisted conjugacy to it. The set `AlgHom.TwistedConjClasses σ H` is
the quotient of `G(A)` by `b ∼ g * b * σ(g)⁻¹`, and `AlgHom.TwistedConjGroupoid σ H` is the
groupoid with the same objects `b` and with the elements `g` as arrows. Both are abbreviations, so
the general results in the namespaces `MonoidHom.TwistedConjClasses` and
`MonoidHom.TwistedConjGroupoid` apply to them.

For `A` the completed maximal unramified extension of a local field `R` and `σ` its Frobenius, the
set of classes is Kottwitz's set `B(G)`.

A morphism of affine groups `G' → G` over `R` is a bialgebra morphism `φ : H →ₐc[R] H'` of
coordinate rings. It acts on points by pre-composition, which commutes with `σ`, so it induces a
map on classes and a functor on groupoids, compatibly with identities and composites.

If `H` is cocommutative, that is, if `G` is commutative, the classes form a commutative group and
the induced maps are homomorphisms.

## Main definitions

* `AlgHom.TwistedConjClasses σ H`: the `σ`-conjugacy classes of the `A`-valued points.
* `AlgHom.TwistedConjGroupoid σ H`: the groupoid of `σ`-twisted conjugation of the points.
* `AlgHom.TwistedConjClasses.mapDomain σ φ`: the map on classes induced by `φ`.
* `AlgHom.TwistedConjClasses.instCommGroup`: the group structure on the classes when `H` is
  cocommutative, with the projection `AlgHom.TwistedConjClasses.mkHom σ` and the induced
  homomorphisms `AlgHom.TwistedConjClasses.mapDomainHom σ φ`.
* `AlgHom.TwistedConjGroupoid.mapDomain σ φ`: the functor on groupoids induced by `φ`.
* `AlgHom.TwistedConjGroupoid.congrValue e he`: the equivalence of groupoids induced by an
  isomorphism `e` of value algebras.

## Main results

* `AlgHom.TwistedConjClasses.mapDomain_surjective`,
  `AlgHom.TwistedConjClasses.mapDomain_mk_eq_mapDomain_mk_iff`: surjectivity and fibres of the map
  on classes induced by a morphism that is surjective on `A`-valued points.

## References

* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985).
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition III.2.1.
-/

public section

open CategoryTheory WithConv

namespace AlgHom

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (σ : A →ₐ[R] A)
  {H H' H'' : Type*} [Semiring H] [HopfAlgebra R H] [Semiring H'] [HopfAlgebra R H']
  [Semiring H''] [HopfAlgebra R H'']

variable (H) in
/-- **The `σ`-conjugacy classes of the `A`-valued points** of a Hopf algebra `H` over `R`: the
quotient of the convolution group `WithConv (H →ₐ[R] A)` by the relation identifying `b` with
`g * b * (σ ∘ g)⁻¹`. -/
abbrev TwistedConjClasses : Type _ :=
  (mapValue (H := H) σ).TwistedConjClasses

variable (H) in
/-- **The groupoid of `σ`-twisted conjugation on the `A`-valued points** of a Hopf algebra `H`
over `R`. Its objects are the points, and an arrow `b ⟶ c` is a point `g` with
`g * b * (σ ∘ g)⁻¹ = c`. -/
abbrev TwistedConjGroupoid : Type _ :=
  (mapValue (H := H) σ).TwistedConjGroupoid

namespace TwistedConjClasses

/-- The map on `σ`-conjugacy classes of points induced by a morphism `φ : H →ₐc[R] H'` of
coordinate rings, that is, by a morphism of affine groups from that of `H'` to that of `H`. -/
noncomputable def mapDomain (φ : H →ₐc[R] H') :
    σ.TwistedConjClasses H' → σ.TwistedConjClasses H :=
  MonoidHom.TwistedConjClasses.map (BialgHom.mapDomain φ) (BialgHom.mapValue_mapDomain φ σ)

/-- The map induced by a morphism of coordinate rings is the map induced by the homomorphism
`BialgHom.mapDomain φ` of groups of points. -/
theorem mapDomain_eq_map (φ : H →ₐc[R] H') :
    mapDomain σ φ =
      MonoidHom.TwistedConjClasses.map (BialgHom.mapDomain φ) (BialgHom.mapValue_mapDomain φ σ) :=
  (rfl)

/-- The induced map sends the class of a point `b` to the class of `b ∘ φ`. -/
@[simp]
theorem mapDomain_mk (φ : H →ₐc[R] H') (b : WithConv (H' →ₐ[R] A)) :
    mapDomain σ φ (.mk _ b) = .mk (mapValue σ) (BialgHom.mapDomain φ b) :=
  MonoidHom.TwistedConjClasses.map_mk _ (BialgHom.mapValue_mapDomain φ σ) b

/-- The identity of the coordinate ring induces the identity on classes. -/
@[simp]
theorem mapDomain_id : mapDomain σ (BialgHom.id R H) = id := by
  refine (MonoidHom.TwistedConjClasses.mk_surjective _).injective_comp_right (funext fun b ↦ ?_)
  simp

/-- The map induced by a composite of morphisms of coordinate rings is the composite of the
induced maps, in the opposite order. -/
theorem mapDomain_comp (ψ : H' →ₐc[R] H'') (φ : H →ₐc[R] H') :
    mapDomain σ (ψ.comp φ) = mapDomain σ φ ∘ mapDomain σ ψ := by
  refine (MonoidHom.TwistedConjClasses.mk_surjective _).injective_comp_right (funext fun b ↦ ?_)
  simp only [Function.comp_apply, mapDomain_mk, BialgHom.mapDomain_comp, MonoidHom.comp_apply]

section Surjective

variable {σ} {φ : H →ₐc[R] H'} (hφ : Function.Surjective (BialgHom.mapDomain (A := A) φ))

include hφ

/-- A morphism of affine groups that is surjective on `A`-valued points is surjective on their
`σ`-conjugacy classes. -/
theorem mapDomain_surjective : Function.Surjective (mapDomain σ φ) :=
  MonoidHom.TwistedConjClasses.map_surjective (BialgHom.mapValue_mapDomain φ σ) hφ

/-- For a morphism of affine groups that is surjective on `A`-valued points, the `σ`-conjugacy
classes of `b` and `c` have the same image exactly when `b` is `σ`-conjugate to `z * c` for a point
`z` of the kernel. -/
theorem mapDomain_mk_eq_mapDomain_mk_iff {b c : WithConv (H' →ₐ[R] A)} :
    mapDomain σ φ (.mk _ b) = mapDomain σ φ (.mk _ c) ↔
      ∃ z, BialgHom.mapDomain φ z = 1 ∧ (.mk _ b : σ.TwistedConjClasses H') = .mk _ (z * c) :=
  MonoidHom.TwistedConjClasses.map_mk_eq_map_mk_iff (BialgHom.mapValue_mapDomain φ σ) hφ

end Surjective

section IsCocomm

variable {σ} [Coalgebra.IsCocomm R H] [Coalgebra.IsCocomm R H']

/-- The `σ`-conjugacy classes of the points of a commutative affine group form a commutative group.
This is `MonoidHom.TwistedConjClasses.instCommGroup`, which is not found by unification over rings
with several paths to their ring structure, such as completions. -/
noncomputable instance instCommGroup : CommGroup (σ.TwistedConjClasses H) :=
  inferInstance

variable (σ) in
/-- The projection of the points of a commutative affine group onto their `σ`-conjugacy classes, as
a homomorphism. The group laws on classes are computed on representatives by `map_mul`, `map_one`
and `map_inv` for this homomorphism. -/
noncomputable def mkHom : WithConv (H →ₐ[R] A) →* σ.TwistedConjClasses H :=
  MonoidHom.TwistedConjClasses.mkHom (A := WithConv (H →ₐ[R] A)) (mapValue σ)

@[simp]
theorem mkHom_apply (b : WithConv (H →ₐ[R] A)) : mkHom σ b = .mk _ b :=
  MonoidHom.TwistedConjClasses.mkHom_apply (A := WithConv (H →ₐ[R] A)) b

/-- The class of `b` is trivial exactly when `b` has the form `u / σ(u)`. -/
theorem mkHom_eq_one_iff {b : WithConv (H →ₐ[R] A)} :
    mkHom σ b = 1 ↔ b ∈ Set.range (MonoidHom.commutatorMap (mapValue (H := H) σ)) := by
  rw [mkHom_apply]
  exact MonoidHom.TwistedConjClasses.mk_eq_one_iff (A := WithConv (H →ₐ[R] A)) (σ := mapValue σ)

variable (σ) in
/-- For commutative affine groups, the map on `σ`-conjugacy classes of points induced by a morphism
of coordinate rings, as a homomorphism. -/
noncomputable def mapDomainHom (φ : H →ₐc[R] H') :
    σ.TwistedConjClasses H' →* σ.TwistedConjClasses H :=
  MonoidHom.TwistedConjClasses.mapHom (BialgHom.mapDomain φ) (BialgHom.mapValue_mapDomain φ σ)

@[simp]
theorem mapDomainHom_apply (φ : H →ₐc[R] H') (c : σ.TwistedConjClasses H') :
    mapDomainHom σ φ c = mapDomain σ φ c :=
  MonoidHom.TwistedConjClasses.mapHom_apply _ (BialgHom.mapValue_mapDomain φ σ) c

end IsCocomm

end TwistedConjClasses

namespace TwistedConjGroupoid

open MonoidHom.TwistedConjGroupoid

/-- The functor on the groupoids of `σ`-twisted conjugation of points induced by a morphism
`φ : H →ₐc[R] H'` of coordinate rings, that is, by a morphism of affine groups from that of `H'`
to that of `H`. -/
noncomputable def mapDomain (φ : H →ₐc[R] H') :
    σ.TwistedConjGroupoid H' ⥤ σ.TwistedConjGroupoid H :=
  map (BialgHom.mapDomain φ) (BialgHom.mapValue_mapDomain φ σ)

/-- The induced functor sends the object `b` to `b ∘ φ`. -/
@[simp]
theorem mapDomain_obj_objEquiv (φ : H →ₐc[R] H') (b : WithConv (H' →ₐ[R] A)) :
    (mapDomain σ φ).obj (objEquiv _ b) = objEquiv (mapValue σ) (BialgHom.mapDomain φ b) :=
  map_obj_objEquiv _ (BialgHom.mapValue_mapDomain φ σ) b

/-- The induced functor sends the conjugator `g` to `g ∘ φ`. -/
@[simp]
theorem conjugator_mapDomain (φ : H →ₐc[R] H') {a b : σ.TwistedConjGroupoid H'} (f : a ⟶ b) :
    conjugator ((mapDomain σ φ).map f) = BialgHom.mapDomain φ (conjugator f) :=
  conjugator_map _ (BialgHom.mapValue_mapDomain φ σ) f

/-- The identity of the coordinate ring induces the identity functor. -/
@[simp]
theorem mapDomain_id : mapDomain σ (BialgHom.id R H) = 𝟭 (σ.TwistedConjGroupoid H) :=
  (map_congr BialgHom.mapDomain_id _ (by simp)).trans (map_id _)

/-- The functor induced by a composite of morphisms of coordinate rings is the composite of the
induced functors, in the opposite order. -/
theorem mapDomain_comp (ψ : H' →ₐc[R] H'') (φ : H →ₐc[R] H') :
    mapDomain σ (ψ.comp φ) = mapDomain σ ψ ⋙ mapDomain σ φ :=
  (map_congr (BialgHom.mapDomain_comp ψ φ) (BialgHom.mapValue_mapDomain (ψ.comp φ) σ)
    (by rw [← BialgHom.mapDomain_comp, BialgHom.mapValue_mapDomain])).trans
    (map_comp _ _ _ _ _).symm

/-- A surjective morphism of coordinate rings, that is, the inclusion of a closed subgroup, induces
a faithful functor. -/
theorem faithful_mapDomain {φ : H →ₐc[R] H'} (hφ : Function.Surjective φ) :
    (mapDomain σ φ).Faithful :=
  faithful_map _ _ (BialgHom.mapDomain_injective_of_surjective φ hφ)

variable {σ} {B : Type*} [CommSemiring B] [Algebra R B] {τ : B →ₐ[R] B}

/-- An isomorphism `e : A ≃ₐ[R] B` of value algebras that intertwines `σ` with `τ` induces an
equivalence from the groupoid of `σ`-twisted conjugation of the `A`-valued points to that of
`τ`-twisted conjugation of the `B`-valued points. -/
noncomputable def congrValue (e : A ≃ₐ[R] B)
    (he : (e : A →ₐ[R] B).comp σ = τ.comp (e : A →ₐ[R] B)) :
    σ.TwistedConjGroupoid H ≌ τ.TwistedConjGroupoid H :=
  congr e.mapValueMulEquiv <| MonoidHom.ext fun b ↦ by
    simpa only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, AlgEquiv.mapValueMulEquiv_apply]
      using DFunLike.congr_fun (mapValue_comp_mapValue_eq (H := H) he) b

/-- The equivalence induced by an isomorphism of value algebras is the functor induced by its
action on points. -/
@[simp]
theorem congrValue_functor (e : A ≃ₐ[R] B)
    (he : (e : A →ₐ[R] B).comp σ = τ.comp (e : A →ₐ[R] B)) :
    (congrValue (H := H) e he).functor = map (mapValue (H := H) (e : A →ₐ[R] B))
      (mapValue_comp_mapValue_eq he) :=
  (congr_functor _ _).trans <|
    map_congr (MonoidHom.ext e.mapValueMulEquiv_apply) _ _

/-- The equivalence induced by an isomorphism `e` of value algebras applies `e` to conjugators. -/
@[simp]
theorem conjugator_congrValue_functor_map (e : A ≃ₐ[R] B)
    (he : (e : A →ₐ[R] B).comp σ = τ.comp (e : A →ₐ[R] B)) {b c : σ.TwistedConjGroupoid H}
    (g : b ⟶ c) : conjugator ((congrValue e he).functor.map g) =
      mapValue (e : A →ₐ[R] B) (conjugator g) :=
  conjugator_map_of_eq_map (congrValue_functor e he) g

/-- The inverse of the equivalence induced by an isomorphism of value algebras is the functor
induced by the action of the inverse isomorphism on points. -/
@[simp]
theorem congrValue_inverse (e : A ≃ₐ[R] B)
    (he : (e : A →ₐ[R] B).comp σ = τ.comp (e : A →ₐ[R] B)) :
    (congrValue (H := H) e he).inverse = map (mapValue (H := H) (e.symm : B →ₐ[R] A))
      (mapValue_comp_mapValue_eq (by rw [e.symm_comp_eq_comp_symm_iff, he])) :=
  (congr_inverse _ _).trans <|
    map_congr (MonoidHom.ext e.mapValueMulEquiv_symm_apply) _ _

/-- The inverse of the equivalence induced by an isomorphism `e` of value algebras applies `e.symm`
to conjugators. -/
@[simp]
theorem conjugator_congrValue_inverse_map (e : A ≃ₐ[R] B)
    (he : (e : A →ₐ[R] B).comp σ = τ.comp (e : A →ₐ[R] B)) {b c : τ.TwistedConjGroupoid H}
    (g : b ⟶ c) : conjugator ((congrValue e he).inverse.map g) =
      mapValue (e.symm : B →ₐ[R] A) (conjugator g) :=
  conjugator_map_of_eq_map (congrValue_inverse e he) g

/-- The unit of the equivalence induced by an isomorphism of value algebras has conjugator `1`. -/
@[simp]
theorem conjugator_congrValue_unit_app (e : A ≃ₐ[R] B)
    (he : (e : A →ₐ[R] B).comp σ = τ.comp (e : A →ₐ[R] B)) (b : σ.TwistedConjGroupoid H) :
    conjugator ((congrValue e he).unit.app b) = 1 :=
  conjugator_congr_unit_app _ _ b

/-- The inverse of the unit of the equivalence induced by an isomorphism of value algebras has
conjugator `1`. -/
@[simp]
theorem conjugator_congrValue_unitInv_app (e : A ≃ₐ[R] B)
    (he : (e : A →ₐ[R] B).comp σ = τ.comp (e : A →ₐ[R] B)) (b : σ.TwistedConjGroupoid H) :
    conjugator ((congrValue e he).unitInv.app b) = 1 :=
  conjugator_congr_unitInv_app _ _ b

/-- The counit of the equivalence induced by an isomorphism of value algebras has
conjugator `1`. -/
@[simp]
theorem conjugator_congrValue_counit_app (e : A ≃ₐ[R] B)
    (he : (e : A →ₐ[R] B).comp σ = τ.comp (e : A →ₐ[R] B)) (b : τ.TwistedConjGroupoid H) :
    conjugator ((congrValue e he).counit.app b) = 1 :=
  conjugator_congr_counit_app _ _ b

/-- The inverse of the counit of the equivalence induced by an isomorphism of value algebras has
conjugator `1`. -/
@[simp]
theorem conjugator_congrValue_counitInv_app (e : A ≃ₐ[R] B)
    (he : (e : A →ₐ[R] B).comp σ = τ.comp (e : A →ₐ[R] B)) (b : τ.TwistedConjGroupoid H) :
    conjugator ((congrValue e he).counitInv.app b) = 1 :=
  conjugator_congr_counitInv_app _ _ b

end TwistedConjGroupoid

end AlgHom
