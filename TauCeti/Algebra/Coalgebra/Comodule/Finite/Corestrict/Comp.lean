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
naturally isomorphic to the identity functor. This isomorphism and the isomorphism
`CoalgHom.corestrictCompIso` for a composite satisfy associativity and unit coherence.
For example, restriction of representations along a map of finite sets is such a corestriction.

## Main definitions

* `TauCeti.FGComoduleCat.corestrictCongr`: `corestrict f ≅ corestrict g` for `f = g`.
* `TauCeti.FGComoduleCat.corestrictId`: `corestrict (CoalgHom.id R C) ≅ 𝟭 _`.
* `CoalgHom.corestrictCompIsoOfEq`: `corestrict f ⋙ corestrict g ≅ corestrict h` for
  `g.comp f = h`.
* `CoalgHom.corestrictCompIsoOfCompEqId`: `corestrict f ⋙ corestrict g ≅ 𝟭 _` for
  `g.comp f = CoalgHom.id R C`.

## Main results

* `TauCeti.FGComoduleCat.corestrictId_hom_app_toLinearMap`: the components of `corestrictId` are
  the identity linear map.
* `TauCeti.FGComoduleCat.corestrictId_inv_app_toLinearMap`,
  `TauCeti.FGComoduleCat.corestrictCongr_hom_app_toLinearMap`,
  `TauCeti.FGComoduleCat.corestrictCongr_inv_app_toLinearMap`: the same for the inverse and for
  `corestrictCongr`.
* `CoalgHom.corestrictCompIso_associativity`: associativity coherence of
  `CoalgHom.corestrictCompIso`.
* `CoalgHom.corestrictCompIso_id_left`,
  `CoalgHom.corestrictCompIso_id_right`: unit coherence of
  `CoalgHom.corestrictCompIso` and `corestrictId`.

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

end FGComoduleCat

end TauCeti

namespace CoalgHom

open TauCeti TauCeti.FGComoduleCat

universe u v w x y

variable {R : Type u} [CommSemiring R]
variable {C : Type v} {D : Type w} {E : Type y}
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable [AddCommMonoid E] [Module R E] [Coalgebra R E]

/-- If `h` is the composite of `f` and `g`, then corestriction along `f` followed by corestriction
along `g` is corestriction along `h`. The components are identity maps. -/
def corestrictCompIsoOfEq (f : C →ₗc[R] D) (g : D →ₗc[R] E) {h : C →ₗc[R] E} (e : g.comp f = h) :
    corestrict.{u, v, w, x} f ⋙ corestrict g ≅ corestrict h :=
  (f.corestrictCompIso g).symm ≪≫ corestrictCongr e

/-- For the composite itself, `corestrictCompIsoOfEq` is the inverse of `corestrictCompIso`. -/
@[simp]
theorem corestrictCompIsoOfEq_rfl (f : C →ₗc[R] D) (g : D →ₗc[R] E) :
    f.corestrictCompIsoOfEq g rfl = (corestrictCompIso.{u, v, w, x} f g).symm := by
  rw [corestrictCompIsoOfEq, corestrictCongr, eqToIso_refl, Iso.trans_refl]

/-- The components of `CoalgHom.corestrictCompIsoOfEq` are the identity linear map. -/
@[simp]
theorem corestrictCompIsoOfEq_hom_app_toLinearMap (f : C →ₗc[R] D) (g : D →ₗc[R] E)
    {h : C →ₗc[R] E} (e : g.comp f = h) (M : FGComoduleCat.{u, v, x} R C) :
    ((f.corestrictCompIsoOfEq g e).hom.app M).hom.toLinearMap = LinearMap.id := by
  simp only [corestrictCompIsoOfEq, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    toLinearMap_comp, corestrictCompIso_inv_app_toLinearMap, corestrictCongr_hom_app_toLinearMap]
  -- Corestriction keeps the carrier, so both factors are the identity map of the carrier of `M`.
  exact LinearMap.comp_id _

/-- The components of the inverse of `CoalgHom.corestrictCompIsoOfEq` are the identity linear
map. -/
@[simp]
theorem corestrictCompIsoOfEq_inv_app_toLinearMap (f : C →ₗc[R] D) (g : D →ₗc[R] E)
    {h : C →ₗc[R] E} (e : g.comp f = h) (M : FGComoduleCat.{u, v, x} R C) :
    ((f.corestrictCompIsoOfEq g e).inv.app M).hom.toLinearMap = LinearMap.id := by
  simp only [corestrictCompIsoOfEq, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    toLinearMap_comp, corestrictCompIso_hom_app_toLinearMap, corestrictCongr_inv_app_toLinearMap]
  -- Corestriction keeps the carrier, so both factors are the identity map of the carrier of `M`.
  exact LinearMap.comp_id _

/-- If `g` is a retraction of `f`, then corestriction along `f` followed by corestriction along `g`
is the identity functor. The components are identity maps. -/
def corestrictCompIsoOfCompEqId (f : C →ₗc[R] D) (g : D →ₗc[R] C) (e : g.comp f = .id R C) :
    corestrict.{u, v, w, x} f ⋙ corestrict g ≅ 𝟭 _ :=
  f.corestrictCompIsoOfEq g e ≪≫ corestrictId R C

/-- The components of `CoalgHom.corestrictCompIsoOfCompEqId` are the identity linear map. -/
@[simp]
theorem corestrictCompIsoOfCompEqId_hom_app_toLinearMap (f : C →ₗc[R] D) (g : D →ₗc[R] C)
    (e : g.comp f = .id R C) (M : FGComoduleCat.{u, v, x} R C) :
    ((f.corestrictCompIsoOfCompEqId g e).hom.app M).hom.toLinearMap = LinearMap.id := by
  simp only [corestrictCompIsoOfCompEqId, Iso.trans_hom, NatTrans.comp_app, toLinearMap_comp,
    corestrictCompIsoOfEq_hom_app_toLinearMap, corestrictId_hom_app_toLinearMap]
  -- Corestriction keeps the carrier, so both factors are the identity map of the carrier of `M`.
  exact LinearMap.comp_id _

/-- The components of the inverse of `CoalgHom.corestrictCompIsoOfCompEqId` are the identity linear
map. -/
@[simp]
theorem corestrictCompIsoOfCompEqId_inv_app_toLinearMap (f : C →ₗc[R] D) (g : D →ₗc[R] C)
    (e : g.comp f = .id R C) (M : FGComoduleCat.{u, v, x} R C) :
    ((f.corestrictCompIsoOfCompEqId g e).inv.app M).hom.toLinearMap = LinearMap.id := by
  simp only [corestrictCompIsoOfCompEqId, Iso.trans_inv, NatTrans.comp_app, toLinearMap_comp,
    corestrictCompIsoOfEq_inv_app_toLinearMap, corestrictId_inv_app_toLinearMap]
  -- Corestriction keeps the carrier, so both factors are the identity map of the carrier of `M`.
  exact LinearMap.comp_id _

/-- Associativity coherence: the two isomorphisms from three successive corestrictions to
corestriction along the triple composite agree. -/
theorem corestrictCompIso_associativity {F : Type*} [AddCommMonoid F] [Module R F] [Coalgebra R F]
    (f : C →ₗc[R] D) (g : D →ₗc[R] E) (h : E →ₗc[R] F) :
    Functor.whiskerLeft (corestrict.{u, v, w, x} f) (g.corestrictCompIso h).inv ≫
        (f.corestrictCompIso (h.comp g)).inv =
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (f.corestrictCompIso g).inv
        (corestrict h) ≫ ((g.comp f).corestrictCompIso h).inv ≫
        (corestrictCongr (CoalgHom.comp_assoc h g f).symm).hom := by
  refine NatTrans.ext (funext fun V ↦ hom_ext_toLinearMap ?_)
  -- Corestriction keeps the carrier, so each natural isomorphism here has the identity map of the
  -- carrier of `V` as its component, and both sides are `LinearMap.id`.
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, toLinearMap_comp, toLinearMap_id, corestrict_map_toLinearMap,
    corestrictCompIso_inv_app_toLinearMap, corestrictCongr_hom_app_toLinearMap]
  rfl

/-- Left unit coherence: corestriction along the identity followed by corestriction along `f`
agrees with `CoalgHom.corestrictCompIso`. -/
theorem corestrictCompIso_id_left (f : C →ₗc[R] D) :
    Functor.whiskerRight (corestrictId R C).hom (corestrict.{u, v, w, x} f) ≫
        (Functor.leftUnitor _).hom =
      ((CoalgHom.id R C).corestrictCompIso f).inv ≫ (corestrictCongr (CoalgHom.comp_id f)).hom := by
  refine NatTrans.ext (funext fun V ↦ hom_ext_toLinearMap ?_)
  -- Corestriction keeps the carrier, so each natural isomorphism here has the identity map of the
  -- carrier of `V` as its component, and both sides are `LinearMap.id`.
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    toLinearMap_comp, toLinearMap_id, corestrict_map_toLinearMap,
    corestrictCompIso_inv_app_toLinearMap, corestrictCongr_hom_app_toLinearMap,
    corestrictId_hom_app_toLinearMap]
  rfl

/-- Right unit coherence: corestriction along `f` followed by corestriction along the identity
agrees with `CoalgHom.corestrictCompIso`. -/
theorem corestrictCompIso_id_right (f : C →ₗc[R] D) :
    Functor.whiskerLeft (corestrict.{u, v, w, x} f) (corestrictId R D).hom ≫
        (Functor.rightUnitor _).hom =
      (f.corestrictCompIso (CoalgHom.id R D)).inv ≫ (corestrictCongr (CoalgHom.id_comp f)).hom := by
  refine NatTrans.ext (funext fun V ↦ hom_ext_toLinearMap ?_)
  -- Corestriction keeps the carrier, so each natural isomorphism here has the identity map of the
  -- carrier of `V` as its component, and both sides are `LinearMap.id`.
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    toLinearMap_comp, toLinearMap_id, corestrictCompIso_inv_app_toLinearMap,
    corestrictCongr_hom_app_toLinearMap, corestrictId_hom_app_toLinearMap]
  rfl

end CoalgHom
