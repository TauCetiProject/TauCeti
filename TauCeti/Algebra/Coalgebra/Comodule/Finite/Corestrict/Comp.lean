/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Whiskering
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic

/-!
# Corestriction of finite comodules along identities and composites

Corestriction `TauCeti.FGComoduleCat.corestrict` along a coalgebra morphism does not change the
underlying module or the underlying linear maps. Hence corestriction along the identity is
naturally isomorphic to the identity functor, and successive corestrictions are naturally
isomorphic to corestriction along the composite. All components of these isomorphisms are the
identity on the underlying module. The isomorphisms satisfy associativity and unit coherence.
For example, restriction of representations along a map of finite sets is such a corestriction.

## Main definitions

* `TauCeti.FGComoduleCat.corestrictCongr`: `corestrict f ≅ corestrict g` for `f = g`.
* `TauCeti.FGComoduleCat.corestrictId`: `corestrict (CoalgHom.id R C) ≅ 𝟭 _`.
* `TauCeti.FGComoduleCat.corestrictComp`: `corestrict f ⋙ corestrict g ≅ corestrict (g.comp f)`.

## Main results

* `TauCeti.FGComoduleCat.corestrictComp_hom_app_toLinearMap`: the components of
  `corestrictComp` are the identity linear map. The same holds for the inverse and for
  `corestrictId` and `corestrictCongr`.
* `TauCeti.FGComoduleCat.corestrictComp_assoc`: associativity coherence of `corestrictComp`.
* `TauCeti.FGComoduleCat.corestrictComp_id_left`,
  `TauCeti.FGComoduleCat.corestrictComp_id_right`: unit coherence of `corestrictComp` and
  `corestrictId`.

## References

Sweedler, *Hopf Algebras*, Chapter 2, for corestriction of comodules. The use of the coherence
for restriction along maps of finite sets follows L. Fargues and P. Scholze, *Geometrization of
the local Langlands correspondence*, arXiv:2102.13459 (2021), Chapter VIII.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v w x y

namespace FGComoduleCat

variable {R : Type u} [CommSemiring R]
variable {C : Type v} {D : Type w} {E : Type y}
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable [AddCommMonoid E] [Module R E] [Coalgebra R E]

/-- Corestriction along equal coalgebra morphisms gives isomorphic functors. -/
def corestrictCongr {f g : C →ₗc[R] D} (h : f = g) :
    corestrict.{u, v, w, x} f ≅ corestrict.{u, v, w, x} g :=
  eqToIso (congrArg _ h)

/-- The components of `corestrictCongr` are the identity linear map. -/
@[simp]
theorem corestrictCongr_hom_app_toLinearMap {f g : C →ₗc[R] D} (h : f = g)
    (V : FGComoduleCat.{u, v, x} R C) :
    ((corestrictCongr h).hom.app V).hom.toLinearMap = LinearMap.id := by
  subst h
  rfl

/-- The components of the inverse of `corestrictCongr` are the identity linear map. -/
@[simp]
theorem corestrictCongr_inv_app_toLinearMap {f g : C →ₗc[R] D} (h : f = g)
    (V : FGComoduleCat.{u, v, x} R C) :
    ((corestrictCongr h).inv.app V).hom.toLinearMap = LinearMap.id := by
  subst h
  rfl

variable (R C) in
/-- Corestriction along the identity coalgebra morphism is naturally isomorphic to the identity
functor. -/
def corestrictId : corestrict.{u, v, v, x} (CoalgHom.id R C) ≅ 𝟭 (FGComoduleCat.{u, v, x} R C) :=
  NatIso.ofComponents
    (fun V => isoOfLinearEquiv (LinearEquiv.refl R V) (by
      -- The carrier of a corestriction is the carrier of the comodule itself.
      change TensorProduct.map (LinearMap.id (R := R) (M := V)) LinearMap.id ∘ₗ _ = _
      rw [TensorProduct.map_id]
      exact corestrict_obj_coact_id V)) (by intros; rfl)

/-- The components of `corestrictId` are the identity linear map. -/
@[simp]
theorem corestrictId_hom_app_toLinearMap (V : FGComoduleCat.{u, v, x} R C) :
    ((corestrictId R C).hom.app V).hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- The components of the inverse of `corestrictId` are the identity linear map. -/
@[simp]
theorem corestrictId_inv_app_toLinearMap (V : FGComoduleCat.{u, v, x} R C) :
    ((corestrictId R C).inv.app V).hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- Successive corestrictions are naturally isomorphic to corestriction along the composite. -/
def corestrictComp (f : C →ₗc[R] D) (g : D →ₗc[R] E) :
    corestrict.{u, v, w, x} f ⋙ corestrict.{u, w, y, x} g ≅ corestrict.{u, v, y, x} (g.comp f) :=
  NatIso.ofComponents
    (fun V => isoOfLinearEquiv (LinearEquiv.refl R V) (by
      -- The carrier of a corestriction is the carrier of the comodule itself.
      change TensorProduct.map (LinearMap.id (R := R) (M := V)) LinearMap.id ∘ₗ _ = _
      rw [TensorProduct.map_id]
      exact (Comodule.corestrictCoact_comp (M := V) f g).symm)) (by intros; rfl)

/-- The components of `corestrictComp` are the identity linear map. -/
@[simp]
theorem corestrictComp_hom_app_toLinearMap (f : C →ₗc[R] D) (g : D →ₗc[R] E)
    (V : FGComoduleCat.{u, v, x} R C) :
    ((corestrictComp f g).hom.app V).hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- The components of the inverse of `corestrictComp` are the identity linear map. -/
@[simp]
theorem corestrictComp_inv_app_toLinearMap (f : C →ₗc[R] D) (g : D →ₗc[R] E)
    (V : FGComoduleCat.{u, v, x} R C) :
    ((corestrictComp f g).inv.app V).hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- Associativity coherence: the two isomorphisms from three successive corestrictions to
corestriction along the triple composite agree. -/
theorem corestrictComp_assoc {F : Type*} [AddCommMonoid F] [Module R F] [Coalgebra R F]
    (f : C →ₗc[R] D) (g : D →ₗc[R] E) (h : E →ₗc[R] F) :
    Functor.whiskerLeft (corestrict.{u, v, w, x} f) (corestrictComp g h).hom ≫
        (corestrictComp f (h.comp g)).hom =
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (corestrictComp f g).hom
        (corestrict h) ≫ (corestrictComp (g.comp f) h).hom ≫
        (corestrictCongr (CoalgHom.comp_assoc h g f).symm).hom := by
  refine NatTrans.ext (funext fun V ↦ hom_ext_toLinearMap ?_)
  -- All components are the identity on the underlying module.
  rfl

/-- Left unit coherence: corestriction along the identity followed by corestriction along `f`
agrees with `corestrictComp`. -/
theorem corestrictComp_id_left (f : C →ₗc[R] D) :
    Functor.whiskerRight (corestrictId R C).hom (corestrict.{u, v, w, x} f) ≫
        (Functor.leftUnitor _).hom =
      (corestrictComp (CoalgHom.id R C) f).hom ≫ (corestrictCongr (CoalgHom.comp_id f)).hom := by
  refine NatTrans.ext (funext fun V ↦ hom_ext_toLinearMap ?_)
  -- All components are the identity on the underlying module.
  rfl

/-- Right unit coherence: corestriction along `f` followed by corestriction along the identity
agrees with `corestrictComp`. -/
theorem corestrictComp_id_right (f : C →ₗc[R] D) :
    Functor.whiskerLeft (corestrict.{u, v, w, x} f) (corestrictId R D).hom ≫
        (Functor.rightUnitor _).hom =
      (corestrictComp f (CoalgHom.id R D)).hom ≫ (corestrictCongr (CoalgHom.id_comp f)).hom := by
  refine NatTrans.ext (funext fun V ↦ hom_ext_toLinearMap ?_)
  -- All components are the identity on the underlying module.
  rfl

end FGComoduleCat

end TauCeti
