/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Presentation.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import TauCeti.CategoryTheory.Quotient.Pivotal
import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Transport

/-!
# The free pivotal category on a duality signature

The free pivotal category on a duality signature `S` is presented as a rigid monoidal category:
adjoin to `S`, for each generating object `a`, a coupon `a ⟶ aᘁᘁ` and a coupon `aᘁᘁ ⟶ a`, and
impose that these two coupons are mutually inverse and that every coupon `g` of `S` commutes
with the formal pivotal comparisons, `g ≫ j_{tgt g} = j_{src g} ≫ gᘁᘁ`. The formal comparison
`j_X : X ⟶ Xᘁᘁ` at a formal rigid object `X` is built from the pivotal coupons and the monoidal
and duality structure of the double right dual functor. A pivotal structure is a monoidal natural
isomorphism `𝟭 ≅ (-)ᘁᘁ` (`TauCeti.PivotalCategory`; the Freyd–Yetter compatibility with duals is
then automatic, Selinger, Lemma 4.11).

Only naturality for the coupons of `S` is imposed: naturality for all morphisms and monoidality
of the comparisons follow, because the comparisons at the classes of formal rigid objects are the
isomorphisms `FreeRigid.wordIso` induced by the pivotal coupons, and these assemble into a
monoidal natural isomorphism as soon as they commute with every coupon.

## Main definitions and results

* `TauCeti.DualitySignature.pivotalExtension`: the signature `S` with the pivotal coupons
  adjoined.
* `TauCeti.DualitySignature.pivotalHomPair`: the formal pivotal comparison `X ⟶ Xᘁᘁ` and its
  formal inverse at a formal rigid object.
* `TauCeti.DualitySignature.pivotalRelations`: the defining equations.
* `TauCeti.DualitySignature.FreePivotal`: the free pivotal category, with its pivotal structure
  `TauCeti.DualitySignature.FreePivotal.instPivotalCategory`, whose component at the class of a
  formal rigid object is the class of the formal comparison
  (`TauCeti.DualitySignature.FreePivotal.pivotalIsoApp_quotientFunctor_obj_hom`).
* `TauCeti.DualitySignature.FreePivotal.lift`: the strong monoidal functor to a pivotal category
  determined by images of the generating objects and of the coupons of `S`; it is pivotal
  (`TauCeti.DualitySignature.FreePivotal.instIsPivotalLift`). No compatibility condition on the
  images of the coupons is needed: in a pivotal category every morphism commutes with the pivotal
  structure (`TauCeti.DualitySignature.lift_map_eq_of_pivotalRelations`).
* `TauCeti.DualitySignature.FreePivotal.monoidalNatIso`: two pivotal functors out of the free
  pivotal category that agree up to isomorphism on the generating objects, compatibly with the
  coupons of `S`, are isomorphic by a monoidal natural isomorphism extending the given
  isomorphisms. Compatibility with the pivotal coupons is automatic.

## References

* [P. Freyd, D. Yetter, *Braided compact closed categories with applications to low-dimensional
  topology*][freydyetter1989]
* [P. Selinger, *A survey of graphical languages for monoidal categories*][selinger2011], §4.2,
  Lemma 4.11
-/

public section

universe u v u' v'

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.DualitySignature

variable (S : DualitySignature.{u, v})

/-- The coupons of the pivotal extension of a duality signature `S`: the coupons of `S`, and for
each generating object `a` a coupon `pivotal a : a ⟶ aᘁᘁ` and a coupon `pivotalInv a : aᘁᘁ ⟶ a`. -/
inductive PivotalCoupon : Type (max u v)
  /-- A coupon of `S`. -/
  | coupon (g : S.Coupon)
  /-- The pivotal comparison `a ⟶ aᘁᘁ` at a generating object. -/
  | pivotal (a : S.Obj)
  /-- The inverse pivotal comparison `aᘁᘁ ⟶ a` at a generating object. -/
  | pivotalInv (a : S.Obj)

/-- The pivotal extension of a duality signature `S`: the same generating objects, with the
coupons of `S` together with a coupon `a ⟶ aᘁᘁ` and a coupon `aᘁᘁ ⟶ a` for every generating
object `a`. -/
abbrev pivotalExtension : DualitySignature.{u, max u v} where
  Obj := S.Obj
  Coupon := S.PivotalCoupon
  src
    | .coupon g => S.src g
    | .pivotal a => .of a
    | .pivotalInv a => (RigidObject.of a).rightDual.rightDual
  tgt
    | .coupon g => S.tgt g
    | .pivotal a => (RigidObject.of a).rightDual.rightDual
    | .pivotalInv a => .of a

namespace PivotalCoupon

variable {S}

/-- The generating morphism of `S.pivotalExtension.FreeRigid` given by a coupon of `S`. -/
def freeCoupon (g : S.Coupon) :
    (⟨S.src g⟩ : S.pivotalExtension.FreeRigid) ⟶ ⟨S.tgt g⟩ :=
  FreeRigid.coupon (S := S.pivotalExtension) (.coupon g)

/-- The generating morphism `a ⟶ aᘁᘁ` of `S.pivotalExtension.FreeRigid`. -/
def freePivotal (a : S.Obj) :
    FreeRigid.of (S := S.pivotalExtension) a ⟶
      (((FreeRigid.of a : S.pivotalExtension.FreeRigid)ᘁ : S.pivotalExtension.FreeRigid)ᘁ :
        S.pivotalExtension.FreeRigid) :=
  FreeRigid.coupon (S := S.pivotalExtension) (.pivotal a)

/-- The generating morphism `aᘁᘁ ⟶ a` of `S.pivotalExtension.FreeRigid`. -/
def freePivotalInv (a : S.Obj) :
    (((FreeRigid.of a : S.pivotalExtension.FreeRigid)ᘁ : S.pivotalExtension.FreeRigid)ᘁ :
        S.pivotalExtension.FreeRigid) ⟶ FreeRigid.of (S := S.pivotalExtension) a :=
  FreeRigid.coupon (S := S.pivotalExtension) (.pivotalInv a)

/-- The coupon of the free rigid category at a coupon `g` of `S` is `freeCoupon g`. -/
@[simp]
theorem coupon_coupon (g : S.Coupon) :
    FreeRigid.coupon (S := S.pivotalExtension) (.coupon g) = freeCoupon g := (rfl)

/-- The coupon of the free rigid category at `pivotal a` is `freePivotal a`. -/
@[simp]
theorem coupon_pivotal (a : S.Obj) :
    FreeRigid.coupon (S := S.pivotalExtension) (.pivotal a) = freePivotal a := (rfl)

/-- The coupon of the free rigid category at `pivotalInv a` is `freePivotalInv a`. -/
@[simp]
theorem coupon_pivotalInv (a : S.Obj) :
    FreeRigid.coupon (S := S.pivotalExtension) (.pivotalInv a) = freePivotalInv a := (rfl)

end PivotalCoupon

open PivotalCoupon

/-- The formal pivotal comparison `X ⟶ Xᘁᘁ` of `S.pivotalExtension.FreeRigid` at every formal
rigid object `X`, paired with its formal inverse `Xᘁᘁ ⟶ X`. At a generating object these are the
pivotal coupons; at the unit and at tensor products they are built from the unit comparison and
the tensorator of the double right dual functor; at a right dual they are the right adjoint mates
of the formal inverse and of the comparison at `X`; at a left dual they are the left mates with
respect to the image under the double right dual functor of the pairing `(ᘁX, X)`. -/
noncomputable def pivotalHomPair : (X : RigidObject S.Obj) →
    ((⟨X⟩ : S.pivotalExtension.FreeRigid) ⟶
        (doubleRightDualFunctor S.pivotalExtension.FreeRigid).obj ⟨X⟩) ×
      ((doubleRightDualFunctor S.pivotalExtension.FreeRigid).obj ⟨X⟩ ⟶
        (⟨X⟩ : S.pivotalExtension.FreeRigid))
  | .of a => (freePivotal a, freePivotalInv a)
  | .unit => (ε (doubleRightDualFunctor S.pivotalExtension.FreeRigid),
      η (doubleRightDualFunctor S.pivotalExtension.FreeRigid))
  | .tensor X Y =>
    (((pivotalHomPair X).1 ⊗ₘ (pivotalHomPair Y).1) ≫
        μ (doubleRightDualFunctor S.pivotalExtension.FreeRigid) ⟨X⟩ ⟨Y⟩,
      (δ (doubleRightDualFunctor S.pivotalExtension.FreeRigid) ⟨X⟩ ⟨Y⟩ ≫
        ((pivotalHomPair X).2 ⊗ₘ (pivotalHomPair Y).2) :
          (doubleRightDualFunctor S.pivotalExtension.FreeRigid).obj (⟨X⟩ ⊗ ⟨Y⟩) ⟶ ⟨X⟩ ⊗ ⟨Y⟩))
  | .rightDual X => ((pivotalHomPair X).2ᘁ, (pivotalHomPair X).1ᘁ)
  | .leftDual X =>
    (ExactPairing.leftMate
        ((doubleRightDualFunctor S.pivotalExtension.FreeRigid).mapExactPairing
          (ᘁ(⟨X⟩ : S.pivotalExtension.FreeRigid)) ⟨X⟩)
        (HasLeftDual.exact (Y := (⟨X⟩ : S.pivotalExtension.FreeRigid))) (pivotalHomPair X).2,
      ExactPairing.leftMate (HasLeftDual.exact (Y := (⟨X⟩ : S.pivotalExtension.FreeRigid)))
        ((doubleRightDualFunctor S.pivotalExtension.FreeRigid).mapExactPairing
          (ᘁ(⟨X⟩ : S.pivotalExtension.FreeRigid)) ⟨X⟩)
        (pivotalHomPair X).1)

-- These equations are stated, like those of `FreeRigid.wordIso`, at the underlying formal rigid
-- object `X.as` of an object `X` of `S.pivotalExtension.FreeRigid`, the form in which
-- `pivotalHomPair` appears in the components of the pivotal structure of the free pivotal category.
/-- At a generating object, the formal pivotal comparison and its formal inverse are the pivotal
coupons. -/
@[simp]
theorem pivotalHomPair_of (a : S.Obj) :
    S.pivotalHomPair (FreeRigid.of (S := S.pivotalExtension) a).as =
      (freePivotal a, freePivotalInv a) := (rfl)

/-- At the unit, the formal pivotal comparison and its formal inverse are the unit comparisons of
the double right dual functor. -/
@[simp]
theorem pivotalHomPair_tensorUnit :
    S.pivotalHomPair (𝟙_ S.pivotalExtension.FreeRigid).as =
      (ε (doubleRightDualFunctor S.pivotalExtension.FreeRigid),
        η (doubleRightDualFunctor S.pivotalExtension.FreeRigid)) := (rfl)

/-- At a tensor product, the formal pivotal comparison and its formal inverse are the tensor
products of those at the factors, composed with the tensorator of the double right dual functor. -/
@[simp]
theorem pivotalHomPair_tensor (X Y : S.pivotalExtension.FreeRigid) :
    S.pivotalHomPair (X ⊗ Y).as =
      (((S.pivotalHomPair X.as).1 ⊗ₘ (S.pivotalHomPair Y.as).1) ≫
          μ (doubleRightDualFunctor S.pivotalExtension.FreeRigid) X Y,
        (δ (doubleRightDualFunctor S.pivotalExtension.FreeRigid) X Y ≫
          ((S.pivotalHomPair X.as).2 ⊗ₘ (S.pivotalHomPair Y.as).2) :
            (doubleRightDualFunctor S.pivotalExtension.FreeRigid).obj (X ⊗ Y) ⟶ X ⊗ Y)) := (rfl)

/-- At a right dual, the formal pivotal comparison and its formal inverse are the right adjoint
mates of the formal inverse and of the formal comparison at the object. -/
@[simp]
theorem pivotalHomPair_rightDual (X : S.pivotalExtension.FreeRigid) :
    S.pivotalHomPair Xᘁ.as = ((S.pivotalHomPair X.as).2ᘁ, (S.pivotalHomPair X.as).1ᘁ) := (rfl)

/-- At a left dual, the formal pivotal comparison and its formal inverse are the left mates of the
formal inverse and of the formal comparison at the object, with respect to the chosen pairing
`(ᘁX, X)` and its image under the double right dual functor. -/
@[simp]
theorem pivotalHomPair_leftDual (X : S.pivotalExtension.FreeRigid) :
    S.pivotalHomPair (ᘁX : S.pivotalExtension.FreeRigid).as =
      (ExactPairing.leftMate
          ((doubleRightDualFunctor S.pivotalExtension.FreeRigid).mapExactPairing
            (ᘁX : S.pivotalExtension.FreeRigid) X)
          (HasLeftDual.exact (Y := X)) (S.pivotalHomPair X.as).2,
        ExactPairing.leftMate (HasLeftDual.exact (Y := X))
          ((doubleRightDualFunctor S.pivotalExtension.FreeRigid).mapExactPairing
            (ᘁX : S.pivotalExtension.FreeRigid) X)
          (S.pivotalHomPair X.as).1) := (rfl)

/-- The defining equations of the free pivotal category, between morphisms of
`S.pivotalExtension.FreeRigid`: the pivotal coupons at each generating object are mutually
inverse, and every coupon `g` of `S` commutes with the formal pivotal comparisons,
`g ≫ j_{tgt g} = j_{src g} ≫ gᘁᘁ`. -/
inductive pivotalRelations : HomRel S.pivotalExtension.FreeRigid
  | pivotal_pivotalInv (a : S.Obj) :
    pivotalRelations (freePivotal a ≫ freePivotalInv a) (𝟙 _)
  | pivotalInv_pivotal (a : S.Obj) :
    pivotalRelations (freePivotalInv a ≫ freePivotal a) (𝟙 _)
  | naturality (g : S.Coupon) :
    pivotalRelations (freeCoupon g ≫ (S.pivotalHomPair (S.tgt g)).1)
      ((S.pivotalHomPair (S.src g)).1 ≫ (freeCoupon g)ᘁᘁ)

section WordIso

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  (H : S.pivotalExtension.FreeRigid ⥤ D) [H.Monoidal]
  (e : ∀ a : S.Obj, H.obj (FreeRigid.of a) ≅
    (doubleRightDualFunctor S.pivotalExtension.FreeRigid ⋙ H).obj (FreeRigid.of a))

/-- The inductive step of `wordIso_eq_map_pivotalHomPair` at a tensor product: the isomorphisms
`FreeRigid.wordIso` at the factors determine that at the product through the tensorators. -/
private theorem wordIso_eq_map_pivotalHomPair_tensor {X Y : RigidObject S.Obj}
    (hX : (FreeRigid.wordIso H (doubleRightDualFunctor _ ⋙ H) e X).hom =
        H.map (S.pivotalHomPair X).1 ∧
      (FreeRigid.wordIso H (doubleRightDualFunctor _ ⋙ H) e X).inv = H.map (S.pivotalHomPair X).2)
    (hY : (FreeRigid.wordIso H (doubleRightDualFunctor _ ⋙ H) e Y).hom =
        H.map (S.pivotalHomPair Y).1 ∧
      (FreeRigid.wordIso H (doubleRightDualFunctor _ ⋙ H) e Y).inv =
        H.map (S.pivotalHomPair Y).2) :
    (FreeRigid.wordIso H (doubleRightDualFunctor _ ⋙ H) e (X.tensor Y)).hom =
        H.map (S.pivotalHomPair (X.tensor Y)).1 ∧
      (FreeRigid.wordIso H (doubleRightDualFunctor _ ⋙ H) e (X.tensor Y)).inv =
        H.map (S.pivotalHomPair (X.tensor Y)).2 := by
  have h : (FreeRigid.wordIso H (doubleRightDualFunctor _ ⋙ H) e (X.tensor Y)).hom =
      H.map (S.pivotalHomPair (X.tensor Y)).1 := by
    -- The lemma is stated at `(⟨X⟩ ⊗ ⟨Y⟩).as`, which is `X.tensor Y` only after unfolding the
    -- tensor product of `FreeRigid`, so `rw` does not find it.
    refine (FreeRigid.wordIso_tensor_hom (S := S.pivotalExtension) _ _ _ ⟨X⟩ ⟨Y⟩).trans ?_
    rw [hX.1, hY.1, Functor.LaxMonoidal.comp_μ]
    simp only [pivotalHomPair, Functor.map_comp, Functor.Monoidal.map_tensor, Category.assoc]
  have eX : H.map (S.pivotalHomPair X).1 ≫ H.map (S.pivotalHomPair X).2 = 𝟙 _ := by
    rw [← hX.1, ← hX.2]
    exact Iso.hom_inv_id _
  have eY : H.map (S.pivotalHomPair Y).1 ≫ H.map (S.pivotalHomPair Y).2 = 𝟙 _ := by
    rw [← hY.1, ← hY.2]
    exact Iso.hom_inv_id _
  refine ⟨h, Iso.inv_ext ((congrArg (· ≫ _) h).trans ?_)⟩
  simp only [pivotalHomPair, ← Functor.map_comp, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    tensorHom_comp_tensorHom]
  rw [Functor.Monoidal.map_tensor, Functor.map_comp, Functor.map_comp, eX, eY]
  simp

/-- For a strong monoidal functor `H` out of `S.pivotalExtension.FreeRigid` and isomorphisms `e`
at the generating objects given by the images of the pivotal coupons, the isomorphisms
`FreeRigid.wordIso` from `H` to the double right dual functor followed by `H` are the images of
the formal pivotal comparisons and of their formal inverses. -/
theorem wordIso_eq_map_pivotalHomPair (hom : ∀ a, (e a).hom = H.map (freePivotal (S := S) a))
    (inv : ∀ a, (e a).inv = H.map (freePivotalInv (S := S) a)) (X : RigidObject S.Obj) :
    (FreeRigid.wordIso H (doubleRightDualFunctor _ ⋙ H) e X).hom =
        H.map (S.pivotalHomPair X).1 ∧
      (FreeRigid.wordIso H (doubleRightDualFunctor _ ⋙ H) e X).inv =
        H.map (S.pivotalHomPair X).2 := by
  -- The lemmas on `FreeRigid.wordIso` are stated at the underlying formal object of an object of
  -- `FreeRigid`, such as `(FreeRigid.of a).as`, `(𝟙_ _).as`, `⟨X⟩ᘁ.as` or `(ᘁ⟨X⟩).as`. These
  -- are the constructors `.of a`, `.unit`, `X.rightDual` and `X.leftDual` of the goals only after
  -- unfolding the structure of `FreeRigid`, so below the lemmas are applied as terms rather than
  -- by `rw`.
  induction X with
  | of a =>
    exact ⟨(congrArg Iso.hom (FreeRigid.wordIso_of (S := S.pivotalExtension) _ _ _ a)).trans
        (hom a),
      (congrArg Iso.inv (FreeRigid.wordIso_of (S := S.pivotalExtension) _ _ _ a)).trans (inv a)⟩
  | unit =>
    have h := FreeRigid.wordIso_tensorUnit_hom (S := S.pivotalExtension) H
      (doubleRightDualFunctor _ ⋙ H) e
    rw [Functor.LaxMonoidal.comp_ε, Functor.Monoidal.η_ε_assoc] at h
    replace h := h.trans (congrArg (fun p ↦ H.map p.1) (pivotalHomPair_tensorUnit S)).symm
    refine ⟨h, Iso.inv_ext ((congrArg (· ≫ _) h).trans ?_)⟩
    rw [pivotalHomPair_tensorUnit]
    -- The composite is typed at `(doubleRightDualFunctor _ ⋙ H).obj _`, which is the image under
    -- `H` only after unfolding the composite functor, so `rw` does not find `H.map_comp`.
    exact (H.map_comp _ _).symm.trans ((congrArg _ (Functor.Monoidal.ε_η _)).trans (H.map_id _))
  | tensor X Y hX hY => exact S.wordIso_eq_map_pivotalHomPair_tensor H e hX hY
  | rightDual X hX =>
    constructor
    · refine (FreeRigid.wordIso_rightDual_hom (S := S.pivotalExtension) _ _ _ ⟨X⟩).trans ?_
      rw [hX.2, doubleRightDualFunctor_comp_mapExactPairing]
      -- `(doubleRightDualFunctor _ ⋙ H).obj ⟨X⟩` is `H.obj ⟨X⟩ᘁᘁ` only after unfolding the
      -- composite functor, and `pivotalHomPair_rightDual` is stated at `⟨X⟩ᘁ.as`, which is
      -- `X.rightDual` only after unfolding the chosen right dual of `FreeRigid`.
      exact (H.map_rightAdjointMate (S.pivotalHomPair X).2).symm.trans
        (congrArg (fun p ↦ H.map p.1) (pivotalHomPair_rightDual S ⟨X⟩)).symm
    · refine (FreeRigid.wordIso_rightDual_inv (S := S.pivotalExtension) _ _ _ ⟨X⟩).trans ?_
      rw [hX.1, doubleRightDualFunctor_comp_mapExactPairing]
      -- As above, the source of the mate is `H.obj ⟨X⟩ᘁᘁ` only after unfolding the composite.
      exact (H.map_rightAdjointMate (S.pivotalHomPair X).1).symm.trans
        (congrArg (fun p ↦ H.map p.2) (pivotalHomPair_rightDual S ⟨X⟩)).symm
  | leftDual X hX =>
    constructor
    · refine (FreeRigid.wordIso_leftDual_hom (S := S.pivotalExtension) _ _ _ ⟨X⟩).trans ?_
      rw [hX.2, Functor.mapExactPairing_comp, ← Functor.map_leftMate]
      exact congrArg H.map (congrArg Prod.fst (pivotalHomPair_leftDual S ⟨X⟩)).symm
    · refine (FreeRigid.wordIso_leftDual_inv (S := S.pivotalExtension) _ _ _ ⟨X⟩).trans ?_
      rw [hX.1, Functor.mapExactPairing_comp, ← Functor.map_leftMate]
      exact congrArg H.map (congrArg Prod.snd (pivotalHomPair_leftDual S ⟨X⟩)).symm

end WordIso

section Lift

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RigidCategory D]
  [PivotalCategory D] (fo : S.Obj → D)
  (fc : ∀ g : S.Coupon, RigidObject.eval fo (S.src g) ⟶ RigidObject.eval fo (S.tgt g))

/-- The interpretation in a pivotal category `D` of the coupons of the pivotal extension of `S`,
given images `fo` of the generating objects and `fc` of the coupons of `S`: the pivotal coupons
at a generating object `a` go to the pivotal isomorphism of `D` at `fo a` and to its inverse. -/
noncomputable def pivotalCouponImage : ∀ g : S.pivotalExtension.Coupon,
    RigidObject.eval fo (S.pivotalExtension.src g) ⟶ RigidObject.eval fo (S.pivotalExtension.tgt g)
  | .coupon g => fc g
  | .pivotal a => (pivotalIsoApp (fo a)).hom
  | .pivotalInv a => (pivotalIsoApp (fo a)).inv

/-- The interpretation of a coupon `g` of `S` is `fc g`. -/
@[simp]
theorem pivotalCouponImage_coupon (g : S.Coupon) :
    S.pivotalCouponImage fo fc (.coupon g) = fc g := (rfl)

/-- The interpretation of `pivotal a` is the pivotal isomorphism of `D` at `fo a`. -/
@[simp]
theorem pivotalCouponImage_pivotal (a : S.Obj) :
    S.pivotalCouponImage fo fc (.pivotal a) = (pivotalIsoApp (fo a)).hom := (rfl)

/-- The interpretation of `pivotalInv a` is the inverse pivotal isomorphism of `D` at `fo a`. -/
@[simp]
theorem pivotalCouponImage_pivotalInv (a : S.Obj) :
    S.pivotalCouponImage fo fc (.pivotalInv a) = (pivotalIsoApp (fo a)).inv := (rfl)

/-- The interpretation of `S.pivotalExtension` in a pivotal category sends `freeCoupon g` to
`fc g`. -/
@[simp]
theorem lift_map_freeCoupon (g : S.Coupon) :
    (FreeRigid.lift (S := S.pivotalExtension) fo (S.pivotalCouponImage fo fc)).map
      (freeCoupon g) = fc g :=
  FreeRigid.lift_map_coupon (S := S.pivotalExtension) fo (S.pivotalCouponImage fo fc) (.coupon g)

/-- The interpretation of `S.pivotalExtension` in a pivotal category sends `freePivotal a` to the
pivotal isomorphism at `fo a`. -/
@[simp]
theorem lift_map_freePivotal (a : S.Obj) :
    (FreeRigid.lift (S := S.pivotalExtension) fo (S.pivotalCouponImage fo fc)).map
      (freePivotal a) = (pivotalIsoApp (fo a)).hom :=
  FreeRigid.lift_map_coupon (S := S.pivotalExtension) fo (S.pivotalCouponImage fo fc) (.pivotal a)

/-- The interpretation of `S.pivotalExtension` in a pivotal category sends `freePivotalInv a` to the
inverse pivotal isomorphism at `fo a`. -/
@[simp]
theorem lift_map_freePivotalInv (a : S.Obj) :
    (FreeRigid.lift (S := S.pivotalExtension) fo (S.pivotalCouponImage fo fc)).map
      (freePivotalInv a) = (pivotalIsoApp (fo a)).inv :=
  FreeRigid.lift_map_coupon (S := S.pivotalExtension) fo (S.pivotalCouponImage fo fc)
    (.pivotalInv a)

/-- The interpretation of `S.pivotalExtension` in a pivotal category sends the formal pivotal
comparison at a formal rigid object `X`, and its formal inverse, to the pivotal isomorphism of
`D` at the evaluation of `X` and to its inverse. -/
@[simp]
theorem lift_map_pivotalHomPair (X : RigidObject S.Obj) :
    (FreeRigid.lift (S := S.pivotalExtension) fo (S.pivotalCouponImage fo fc)).map
        (S.pivotalHomPair X).1 =
        (pivotalIsoApp (RigidObject.eval fo X)).hom ∧
      (FreeRigid.lift (S := S.pivotalExtension) fo (S.pivotalCouponImage fo fc)).map
        (S.pivotalHomPair X).2 =
        (pivotalIsoApp (RigidObject.eval fo X)).inv := by
  let L := FreeRigid.lift (S := S.pivotalExtension) fo (S.pivotalCouponImage fo fc)
  -- The pivotal structure of `D` transported along `L`, as a monoidal natural isomorphism.
  let θ : L ≅ doubleRightDualFunctor _ ⋙ L := L.leftUnitor.symm ≪≫ L.pivotalIsoComp
  have hθ (Y : S.pivotalExtension.FreeRigid) : θ.app Y = pivotalIsoApp (L.obj Y) := by
    ext
    simp only [θ, L, Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, Iso.symm_hom,
      Functor.leftUnitor_inv_app, Functor.pivotalIsoComp_hom_app,
      FreeRigid.lift_mapDoubleRightDualIso, Iso.refl_inv]
    -- The identities are typed at `(𝟭 _ ⋙ L).obj Y` and at the image of `Yᘁᘁ`, which are `L.obj Y`
    -- and its chosen bidual only after unfolding `lift`, so `simp` cannot cancel them.
    exact (Category.id_comp _).trans (Category.comp_id _)
  have h := S.wordIso_eq_map_pivotalHomPair L (fun a ↦ θ.app (FreeRigid.of a))
    (fun a ↦ (congrArg Iso.hom (hθ _)).trans (S.lift_map_freePivotal fo fc a).symm)
    (fun a ↦ (congrArg Iso.inv (hθ _)).trans (S.lift_map_freePivotalInv fo fc a).symm) X
  rw [FreeRigid.wordIso_app θ X, hθ] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- The interpretation of `S.pivotalExtension` in a pivotal category identifies the two sides of
every pivotal relation: the pivotal isomorphisms of `D` are mutually inverse and natural. -/
theorem lift_map_eq_of_pivotalRelations ⦃X Y : S.pivotalExtension.FreeRigid⦄ ⦃f g : X ⟶ Y⦄
    (h : S.pivotalRelations f g) :
    (FreeRigid.lift (S := S.pivotalExtension) fo (S.pivotalCouponImage fo fc)).map f =
      (FreeRigid.lift (S := S.pivotalExtension) fo (S.pivotalCouponImage fo fc)).map g := by
  let L := FreeRigid.lift (S := S.pivotalExtension) fo (S.pivotalCouponImage fo fc)
  -- In the two inverse cases the composites are typed at `L.obj (FreeRigid.of a)` and at the image
  -- of its bidual, which are `fo a` and `(fo a)ᘁᘁ` only after unfolding `FreeRigid.lift`, so the
  -- lemmas at `fo a` are applied as terms rather than by `rw`.
  cases h with
  | pivotal_pivotalInv a =>
    refine (L.map_comp _ _).trans (Eq.trans ?_ (L.map_id _).symm)
    exact (congrArg₂ (· ≫ ·) (S.lift_map_freePivotal fo fc a)
      (S.lift_map_freePivotalInv fo fc a)).trans (Iso.hom_inv_id (pivotalIsoApp (fo a)))
  | pivotalInv_pivotal a =>
    refine (L.map_comp _ _).trans (Eq.trans ?_ (L.map_id _).symm)
    exact (congrArg₂ (· ≫ ·) (S.lift_map_freePivotalInv fo fc a)
      (S.lift_map_freePivotal fo fc a)).trans (Iso.inv_hom_id (pivotalIsoApp (fo a)))
  | naturality g =>
    have hc : L.map (freeCoupon g) = fc g := S.lift_map_freeCoupon fo fc g
    have h := Functor.mapDoubleRightDualIso_hom_naturality (F := L) (freeCoupon g)
    rw [FreeRigid.lift_mapDoubleRightDualIso, FreeRigid.lift_mapDoubleRightDualIso, hc] at h
    refine (L.map_comp _ _).trans (Eq.trans ?_ (L.map_comp _ _).symm)
    rw [(S.lift_map_pivotalHomPair fo fc _).1, (S.lift_map_pivotalHomPair fo fc _).1, hc]
    refine (pivotalIsoApp_hom_naturality (fc g)).trans ?_
    -- The bidual comparisons of `L` are identities, typed at the images of the double duals.
    exact congrArg (_ ≫ ·) (((Category.id_comp _).symm.trans h.symm).trans (Category.comp_id _))

end Lift

/-- The free pivotal category on a duality signature `S`: the rigid monoidal category presented
by the pivotal extension of `S` and the pivotal relations. -/
abbrev FreePivotal : Type u :=
  S.pivotalExtension.PresentedRigid S.pivotalRelations

namespace FreePivotal

variable {S}

open PresentedRigid

/-- The isomorphism `a ≅ aᘁᘁ` of the free pivotal category at a generating object `a`, given by
the classes of the two pivotal coupons, as an isomorphism between the images of `a` under the
quotient functor and under the double right dual functor followed by the quotient functor. -/
private noncomputable def pivotalIsoOf (a : S.Obj) :
    (quotientFunctor S.pivotalRelations).obj (.of a) ≅
      (doubleRightDualFunctor _ ⋙ quotientFunctor S.pivotalRelations).obj (.of a) where
  hom := (quotientFunctor S.pivotalRelations).map (freePivotal a)
  inv := (quotientFunctor S.pivotalRelations).map (freePivotalInv a)
  -- The composites are typed at `(doubleRightDualFunctor _ ⋙ quotientFunctor _).obj _`, which is
  -- the class of `aᘁᘁ` only after unfolding the composite, so `rw` does not find `map_comp`.
  hom_inv_id := ((quotientFunctor _).map_comp _ _).symm.trans
    ((sound (.pivotal_pivotalInv a)).trans ((quotientFunctor _).map_id _))
  inv_hom_id := ((quotientFunctor _).map_comp _ _).symm.trans
    ((sound (.pivotalInv_pivotal a)).trans ((quotientFunctor _).map_id _))

/-- The formal pivotal comparisons are identified, in the free pivotal category, with the
isomorphisms `FreeRigid.wordIso` between the quotient functor and the double right dual functor
followed by the quotient functor, induced by the pivotal isomorphisms at the generating objects. -/
private theorem wordIso_pivotalIsoOf (X : RigidObject S.Obj) :
    (FreeRigid.wordIso (quotientFunctor S.pivotalRelations)
        (doubleRightDualFunctor _ ⋙ quotientFunctor S.pivotalRelations) (pivotalIsoOf (S := S))
          X).hom =
      (quotientFunctor S.pivotalRelations).map (S.pivotalHomPair X).1 ∧
    (FreeRigid.wordIso (quotientFunctor S.pivotalRelations)
        (doubleRightDualFunctor _ ⋙ quotientFunctor S.pivotalRelations) (pivotalIsoOf (S := S))
          X).inv =
      (quotientFunctor S.pivotalRelations).map (S.pivotalHomPair X).2 :=
  S.wordIso_eq_map_pivotalHomPair _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) X

/-- Every coupon of the pivotal extension commutes with the isomorphisms `FreeRigid.wordIso`
induced by the pivotal isomorphisms at the generating objects. -/
private theorem map_coupon_comp_wordIso_hom (g : S.pivotalExtension.Coupon) :
    (quotientFunctor S.pivotalRelations).map (FreeRigid.coupon g) ≫
        (FreeRigid.wordIso (quotientFunctor S.pivotalRelations)
          (doubleRightDualFunctor _ ⋙ quotientFunctor S.pivotalRelations) (pivotalIsoOf (S := S))
            (S.pivotalExtension.tgt g)).hom =
      (FreeRigid.wordIso (quotientFunctor S.pivotalRelations)
          (doubleRightDualFunctor _ ⋙ quotientFunctor S.pivotalRelations) (pivotalIsoOf (S := S))
            (S.pivotalExtension.src g)).hom ≫
        (doubleRightDualFunctor _ ⋙ quotientFunctor S.pivotalRelations).map
          (FreeRigid.coupon g) := by
  rw [(wordIso_pivotalIsoOf _).1, (wordIso_pivotalIsoOf _).1, Functor.comp_map,
    ← Functor.map_comp, ← Functor.map_comp]
  cases g with
  | coupon g => exact sound (.naturality g)
  | pivotal a =>
    -- The comparison `j_{aᘁᘁ}` is the double mate `(j_a)ᘁᘁ` of the pivotal coupon `j_a`, by
    -- unfolding `pivotalHomPair` at the two right duals (`pivotalHomPair_rightDual`) and at `a`
    -- (`pivotalHomPair_of`), so both sides are the class of `j_a ≫ (j_a)ᘁᘁ`.
    rfl
  | pivotalInv a =>
    -- Both sides are identities: the left side by the inverse relation, the right side because
    -- the double mate of the other composite of the pivotal coupons descends to an identity.
    -- The boundaries of the pivotal coupons and the comparisons at a generating object and at
    -- its double dual reduce to the pivotal coupons and their double mates.
    change (quotientFunctor S.pivotalRelations).map (freePivotalInv a ≫ freePivotal a) =
      (quotientFunctor S.pivotalRelations).map ((freePivotal a)ᘁᘁ ≫ (freePivotalInv a)ᘁᘁ)
    refine (sound (.pivotalInv_pivotal a)).trans ?_
    have h : (quotientFunctor S.pivotalRelations).map (freePivotal a ≫ freePivotalInv a) =
        (quotientFunctor S.pivotalRelations).map (𝟙 _) := sound (.pivotal_pivotalInv a)
    rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, ← Quotient.rightAdjointMate_map,
      ← Quotient.rightAdjointMate_map, h, Quotient.rightAdjointMate_map,
      Quotient.rightAdjointMate_map]
    simp

/-- The monoidal natural isomorphism from the quotient functor onto the free pivotal category to
the double right dual functor followed by the quotient functor, extending the pivotal
isomorphisms at the generating objects. -/
noncomputable def quotientFunctorIso :
    quotientFunctor S.pivotalRelations ≅
      doubleRightDualFunctor _ ⋙ quotientFunctor S.pivotalRelations :=
  FreeRigid.monoidalNatIso map_coupon_comp_wordIso_hom

/-- The natural isomorphism `quotientFunctorIso` is monoidal. -/
instance : NatTrans.IsMonoidal (quotientFunctorIso (S := S)).hom :=
  FreeRigid.isMonoidal_monoidalNatIso_hom map_coupon_comp_wordIso_hom

/-- The components of `quotientFunctorIso` are the classes of the formal pivotal comparisons. -/
@[simp]
theorem quotientFunctorIso_hom_app (X : S.pivotalExtension.FreeRigid) :
    (quotientFunctorIso (S := S)).hom.app X =
      (quotientFunctor S.pivotalRelations).map (S.pivotalHomPair X.as).1 :=
  (FreeRigid.monoidalNatIso_hom_app map_coupon_comp_wordIso_hom X).trans
    (wordIso_pivotalIsoOf (S := S) X.as).1

/-- The inverse components of `quotientFunctorIso` are the classes of the formal inverse pivotal
comparisons. -/
@[simp]
theorem quotientFunctorIso_inv_app (X : S.pivotalExtension.FreeRigid) :
    (quotientFunctorIso (S := S)).inv.app X =
      (quotientFunctor S.pivotalRelations).map (S.pivotalHomPair X.as).2 := by
  refine (Iso.app_inv _ _).symm.trans (Iso.inv_ext ?_)
  rw [Iso.app_hom, quotientFunctorIso_hom_app, ← (wordIso_pivotalIsoOf (S := S) X.as).1,
    ← (wordIso_pivotalIsoOf (S := S) X.as).2]
  exact Iso.hom_inv_id _

/-- The pivotal structure of the free pivotal category. Its component at the class of a formal
rigid object `X` is the class of the formal pivotal comparison `X ⟶ Xᘁᘁ`; at a generating object
it is the class of the pivotal coupon. -/
noncomputable instance instPivotalCategory : PivotalCategory S.FreePivotal :=
  Quotient.pivotalCategoryOfIso quotientFunctorIso

-- This lemma and the next are not `simp` lemmas because `simp` already rewrites their left sides
-- to their right sides, with `Quotient.pivotalIsoApp_pivotalCategoryOfIso_hom` and
-- `quotientFunctorIso_hom_app` and the corresponding lemmas for the inverses; the same holds for
-- the two lemmas at a generating object below, using also `pivotalHomPair_of`.
/-- The component of the pivotal structure of the free pivotal category at the class of a formal
rigid object `X` is the class of the formal pivotal comparison at `X`. -/
theorem pivotalIsoApp_quotientFunctor_obj_hom (X : S.pivotalExtension.FreeRigid) :
    (pivotalIsoApp ((quotientFunctor S.pivotalRelations).obj X)).hom =
      (quotientFunctor S.pivotalRelations).map (S.pivotalHomPair X.as).1 :=
  (Quotient.pivotalIsoApp_pivotalCategoryOfIso_hom _ X).trans (quotientFunctorIso_hom_app X)

/-- The inverse of the component of the pivotal structure of the free pivotal category at the
class of a formal rigid object `X` is the class of the formal inverse pivotal comparison. -/
theorem pivotalIsoApp_quotientFunctor_obj_inv (X : S.pivotalExtension.FreeRigid) :
    (pivotalIsoApp ((quotientFunctor S.pivotalRelations).obj X)).inv =
      (quotientFunctor S.pivotalRelations).map (S.pivotalHomPair X.as).2 :=
  (Quotient.pivotalIsoApp_pivotalCategoryOfIso_inv _ X).trans (quotientFunctorIso_inv_app X)

/-- At a generating object `a`, the pivotal structure of the free pivotal category is the class of
the pivotal coupon `a ⟶ aᘁᘁ`. -/
theorem pivotalIsoApp_quotientFunctor_obj_of_hom (a : S.Obj) :
    (pivotalIsoApp ((quotientFunctor S.pivotalRelations).obj (FreeRigid.of a))).hom =
      (quotientFunctor S.pivotalRelations).map (freePivotal a) :=
  pivotalIsoApp_quotientFunctor_obj_hom _

/-- At a generating object `a`, the inverse of the pivotal structure of the free pivotal category
is the class of the pivotal coupon `aᘁᘁ ⟶ a`. -/
theorem pivotalIsoApp_quotientFunctor_obj_of_inv (a : S.Obj) :
    (pivotalIsoApp ((quotientFunctor S.pivotalRelations).obj (FreeRigid.of a))).inv =
      (quotientFunctor S.pivotalRelations).map (freePivotalInv a) :=
  pivotalIsoApp_quotientFunctor_obj_inv _

section Lift

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RigidCategory D]
  [PivotalCategory D] (fo : S.Obj → D)
  (fc : ∀ g : S.Coupon, RigidObject.eval fo (S.src g) ⟶ RigidObject.eval fo (S.tgt g))

/-- The strong monoidal functor out of the free pivotal category on `S` to a pivotal category
`D` determined by images `fo` of the generating objects and `fc` of the coupons of `S`. It sends
the pivotal structure of `S.FreePivotal` to that of `D` (`FreePivotal.instIsPivotalLift`). -/
noncomputable abbrev lift : S.FreePivotal ⥤ D :=
  PresentedRigid.lift fo (S.pivotalCouponImage fo fc) (S.lift_map_eq_of_pivotalRelations fo fc)

-- Not a `simp` lemma: `simp` rewrites the left side with `PresentedRigid.lift_map` and then with
-- `TauCeti.DualitySignature.lift_map_freeCoupon`; likewise for the pivotal coupons.
/-- `lift fo fc` sends the class of a coupon `g` of `S` to `fc g`. -/
theorem lift_map_freeCoupon (g : S.Coupon) :
    (lift fo fc).map ((quotientFunctor S.pivotalRelations).map (freeCoupon g)) = fc g :=
  S.lift_map_freeCoupon fo fc g

/-- The strong monoidal functor `lift fo fc` is pivotal. -/
instance instIsPivotalLift : (lift fo fc).IsPivotal := by
  rw [Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom]
  rintro ⟨X⟩
  -- The bidual comparison of `lift fo fc` is the identity, typed at the image of `Xᘁᘁ`.
  exact (congrArg (_ ≫ ·) (congrArg Iso.hom
    (PresentedRigid.lift_mapDoubleRightDualIso _ _ _ _))).trans ((Category.comp_id _).trans
    ((congrArg (lift fo fc).map (pivotalIsoApp_quotientFunctor_obj_hom X)).trans
      (S.lift_map_pivotalHomPair fo fc X.as).1))

end Lift

section Uniqueness

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RigidCategory D]
  [PivotalCategory D]

/-- A pivotal functor out of the free pivotal category sends the class of the pivotal coupon at `a`,
followed by the bidual comparison, to the pivotal isomorphism of the target. -/
private theorem map_freePivotal_comp_mapDoubleRightDualIso_hom (F : S.FreePivotal ⥤ D) [F.Monoidal]
    [F.IsPivotal] (a : S.Obj) :
    F.map ((quotientFunctor S.pivotalRelations).map (freePivotal a)) ≫
        ((quotientFunctor S.pivotalRelations ⋙ F).mapDoubleRightDualIso (FreeRigid.of a)).hom =
      (pivotalIsoApp (F.obj ((quotientFunctor S.pivotalRelations).obj (FreeRigid.of a)))).hom := by
  rw [Functor.mapDoubleRightDualIso_comp, Quotient.functor_mapDoubleRightDualIso,
    ← pivotalIsoApp_quotientFunctor_obj_of_hom]
  -- The identity is typed at the image of `aᘁᘁ`, which is the bidual of the image of `a` only after
  -- unfolding the duals of the quotient, so `simp` does not cancel it.
  exact (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (F.map_id _)).trans (Category.id_comp _))).trans
    (Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom.mp ‹_› _)

variable (F G : S.FreePivotal ⥤ D) [F.Monoidal] [G.Monoidal]
  (e : ∀ a : S.Obj, F.obj ((quotientFunctor S.pivotalRelations).obj (FreeRigid.of a)) ≅
    G.obj ((quotientFunctor S.pivotalRelations).obj (FreeRigid.of a)))

/-- Between pivotal functors, the isomorphisms `FreeRigid.wordIso` are compatible with the pivotal
coupon `a ⟶ aᘁᘁ`. -/
private theorem map_freePivotal_comp_wordIso_hom [F.IsPivotal] [G.IsPivotal] (a : S.Obj) :
    F.map ((quotientFunctor S.pivotalRelations).map (freePivotal a)) ≫
        (FreeRigid.wordIso (quotientFunctor S.pivotalRelations ⋙ F)
          (quotientFunctor S.pivotalRelations ⋙ G) e
            (FreeRigid.of (S := S.pivotalExtension) a)ᘁᘁ.as).hom =
      (e a).hom ≫ G.map ((quotientFunctor S.pivotalRelations).map (freePivotal a)) := by
  -- The composites are typed at the values of `quotientFunctor _ ⋙ F` and `quotientFunctor _ ⋙ G`,
  -- which are the values of `F` and `G` at classes only after unfolding the composite functors, so
  -- the lemmas are applied as terms rather than by `rw`.
  refine (cancel_mono ((quotientFunctor S.pivotalRelations ⋙ G).mapDoubleRightDualIso
    (FreeRigid.of a)).hom).mp ?_
  have hW := FreeRigid.wordIso_rightDual_rightDual_hom_comp_mapDoubleRightDualIso_hom
    (S := S.pivotalExtension) (quotientFunctor S.pivotalRelations ⋙ F)
    (quotientFunctor S.pivotalRelations ⋙ G) e (FreeRigid.of a)
  rw [FreeRigid.wordIso_of] at hW
  refine (Category.assoc _ _ _).trans ((congrArg
    (F.map ((quotientFunctor S.pivotalRelations).map (freePivotal a)) ≫ ·) hW).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ((e a).hom)ᘁᘁ)
    (map_freePivotal_comp_mapDoubleRightDualIso_hom F a)).trans ?_)
  exact (pivotalIsoApp_hom_naturality (e a).hom).symm.trans ((congrArg ((e a).hom ≫ ·)
    (map_freePivotal_comp_mapDoubleRightDualIso_hom G a)).symm.trans (Category.assoc _ _ _).symm)

variable {F G e}

/-- Between pivotal functors, compatibility of `FreeRigid.wordIso` with the coupons of `S` implies
compatibility with all coupons of the pivotal extension. -/
private theorem map_coupon_comp_wordIso_hom_of_isPivotal [F.IsPivotal] [G.IsPivotal]
    (he : ∀ g : S.Coupon, F.map ((quotientFunctor S.pivotalRelations).map (freeCoupon g)) ≫
        (FreeRigid.wordIso (quotientFunctor S.pivotalRelations ⋙ F)
          (quotientFunctor S.pivotalRelations ⋙ G) e (S.tgt g)).hom =
      (FreeRigid.wordIso (quotientFunctor S.pivotalRelations ⋙ F)
          (quotientFunctor S.pivotalRelations ⋙ G) e (S.src g)).hom ≫
        G.map ((quotientFunctor S.pivotalRelations).map (freeCoupon g)))
    (g : S.pivotalExtension.Coupon) :
    F.map ((quotientFunctor S.pivotalRelations).map (FreeRigid.coupon g)) ≫
        (FreeRigid.wordIso (quotientFunctor S.pivotalRelations ⋙ F)
          (quotientFunctor S.pivotalRelations ⋙ G) e (S.pivotalExtension.tgt g)).hom =
      (FreeRigid.wordIso (quotientFunctor S.pivotalRelations ⋙ F)
          (quotientFunctor S.pivotalRelations ⋙ G) e (S.pivotalExtension.src g)).hom ≫
        G.map ((quotientFunctor S.pivotalRelations).map (FreeRigid.coupon g)) := by
  -- The boundaries of the pivotal coupons are `(FreeRigid.of a).as` and `(FreeRigid.of a)ᘁᘁ.as`
  -- only after unfolding `pivotalExtension`, so the lemmas are applied as terms.
  have hW (a : S.Obj) := FreeRigid.wordIso_of (S := S.pivotalExtension)
    (quotientFunctor S.pivotalRelations ⋙ F) (quotientFunctor S.pivotalRelations ⋙ G) e a
  cases g with
  | coupon g => exact he g
  | pivotal a =>
    rw [coupon_pivotal]
    exact (map_freePivotal_comp_wordIso_hom F G e a).trans (congrArg (fun w ↦ Iso.hom w ≫
      G.map ((quotientFunctor S.pivotalRelations).map (freePivotal a))) (hW a).symm)
  | pivotalInv a =>
    rw [coupon_pivotalInv]
    -- The two pivotal coupons are mutually inverse, so this is the previous case inverted.
    refine (congrArg (fun w ↦ F.map ((quotientFunctor S.pivotalRelations).map (freePivotalInv a)) ≫
      Iso.hom w) (hW a)).trans ?_
    exact (Iso.inv_comp_eq (F.mapIso (pivotalIsoOf a))).mpr
      (((Iso.eq_comp_inv (G.mapIso (pivotalIsoOf a))).mpr
        (map_freePivotal_comp_wordIso_hom F G e a).symm).trans (Category.assoc _ _ _))

variable (F G e)

/-- Two pivotal functors out of the free pivotal category on `S` that agree up to isomorphisms `e`
on the generating objects, compatibly with every coupon of `S` via `FreeRigid.wordIso`, are
isomorphic by a monoidal natural isomorphism extending `e`. This is the uniqueness half of the
universal property: no compatibility with the pivotal coupons is assumed. -/
noncomputable def monoidalNatIso [F.IsPivotal] [G.IsPivotal]
    (he : ∀ g : S.Coupon, F.map ((quotientFunctor S.pivotalRelations).map (freeCoupon g)) ≫
        (FreeRigid.wordIso (quotientFunctor S.pivotalRelations ⋙ F)
          (quotientFunctor S.pivotalRelations ⋙ G) e (S.tgt g)).hom =
      (FreeRigid.wordIso (quotientFunctor S.pivotalRelations ⋙ F)
          (quotientFunctor S.pivotalRelations ⋙ G) e (S.src g)).hom ≫
        G.map ((quotientFunctor S.pivotalRelations).map (freeCoupon g))) :
    F ≅ G :=
  PresentedRigid.monoidalNatIso F G e (map_coupon_comp_wordIso_hom_of_isPivotal he)

variable {F G e} [F.IsPivotal] [G.IsPivotal]
  (he : ∀ g : S.Coupon, F.map ((quotientFunctor S.pivotalRelations).map (freeCoupon g)) ≫
      (FreeRigid.wordIso (quotientFunctor S.pivotalRelations ⋙ F)
        (quotientFunctor S.pivotalRelations ⋙ G) e (S.tgt g)).hom =
    (FreeRigid.wordIso (quotientFunctor S.pivotalRelations ⋙ F)
        (quotientFunctor S.pivotalRelations ⋙ G) e (S.src g)).hom ≫
      G.map ((quotientFunctor S.pivotalRelations).map (freeCoupon g)))

/-- The component of `monoidalNatIso F G e he` at the class of a formal rigid object. -/
@[simp]
theorem monoidalNatIso_hom_app (X : S.pivotalExtension.FreeRigid) :
    (monoidalNatIso F G e he).hom.app ((quotientFunctor S.pivotalRelations).obj X) =
      (FreeRigid.wordIso (quotientFunctor S.pivotalRelations ⋙ F)
        (quotientFunctor S.pivotalRelations ⋙ G) e X.as).hom :=
  PresentedRigid.monoidalNatIso_hom_app (map_coupon_comp_wordIso_hom_of_isPivotal he) X

/-- The inverse component of `monoidalNatIso F G e he` at the class of a formal rigid object. -/
@[simp]
theorem monoidalNatIso_inv_app (X : S.pivotalExtension.FreeRigid) :
    (monoidalNatIso F G e he).inv.app ((quotientFunctor S.pivotalRelations).obj X) =
      (FreeRigid.wordIso (quotientFunctor S.pivotalRelations ⋙ F)
        (quotientFunctor S.pivotalRelations ⋙ G) e X.as).inv :=
  PresentedRigid.monoidalNatIso_inv_app (map_coupon_comp_wordIso_hom_of_isPivotal he) X

/-- At a generating object `a`, the component of `monoidalNatIso F G e he` is `(e a).hom`. -/
theorem monoidalNatIso_hom_app_of (a : S.Obj) :
    (monoidalNatIso F G e he).hom.app
      ((quotientFunctor S.pivotalRelations).obj (FreeRigid.of a)) = (e a).hom :=
  PresentedRigid.monoidalNatIso_hom_app_of (map_coupon_comp_wordIso_hom_of_isPivotal he) a

/-- At a generating object `a`, the inverse component of `monoidalNatIso F G e he` is
`(e a).inv`. -/
theorem monoidalNatIso_inv_app_of (a : S.Obj) :
    (monoidalNatIso F G e he).inv.app
      ((quotientFunctor S.pivotalRelations).obj (FreeRigid.of a)) = (e a).inv :=
  PresentedRigid.monoidalNatIso_inv_app_of (map_coupon_comp_wordIso_hom_of_isPivotal he) a

/-- The natural isomorphism `monoidalNatIso F G e he` is monoidal. -/
instance isMonoidal_monoidalNatIso_hom : NatTrans.IsMonoidal (monoidalNatIso F G e he).hom :=
  inferInstanceAs (NatTrans.IsMonoidal (PresentedRigid.monoidalNatIso F G e
    (map_coupon_comp_wordIso_hom_of_isPivotal he)).hom)

end Uniqueness

end FreePivotal

end TauCeti.DualitySignature
