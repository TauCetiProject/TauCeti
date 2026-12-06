/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.DualitySignature.Interpretation
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic

/-!
# Interpreting oriented ribbon terms and their right closure

The source is the existing free rigid category on an augmented duality signature. Its extra
coupons record crossings, twists and pivotal comparisons, in addition to the user's coupons.
The input and output words remember the orientation of every port. The cup and cap macros carry
the formal double-dual comparison, so reversing an oriented port does not identify a double dual
with the original object by definition.

An interpretation uses the specified braiding, balance and pivotal structure of the target.
It is the existing `DualitySignature.FreeRigid.lift`, with these actual coupon images. The right
closure of every source endomorphism on a forward colour evaluates to the native right trace.
No relation on source terms is defined by equality of evaluations. In particular this source is
not asserted to be the free ribbon category or an independently geometric tangle category.

For a ribbon target the intended pivotal structure is `pivotalOfBalanced`. The closure theorem
itself uses a chosen pivotal structure and does not require ribbon dual compatibility, linearity,
finite dimensionality or invertible quantum dimension. Geometric framed isotopy, the combined
ribbon presentation and ordinary-knot normalization are separate downstream obligations.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing

universe u v u₁ v₁

namespace TauCeti

/-- A colour with an oriented port; a dual port evaluates to the chosen right dual. -/
structure RibbonPort (Color : Type u) where
  /-- The colour of this port. -/
  color : Color
  /-- Whether this is the oppositely oriented, dual port. -/
  isDual : Bool

namespace RibbonPort

variable {Color : Type u}

/-- The forward port of a colour. -/
@[expose] def forward (c : Color) : RibbonPort Color := ⟨c, false⟩

/-- The backward port of a colour. -/
@[expose] def backward (c : Color) : RibbonPort Color := ⟨c, true⟩

/-- Reverse the orientation without changing the colour. -/
@[expose] def flip (p : RibbonPort Color) : RibbonPort Color := ⟨p.color, !p.isDual⟩

/-- Reversing a port twice restores its orientation. -/
@[simp] theorem flip_flip (p : RibbonPort Color) : p.flip.flip = p := by
  cases p with
  | mk c dual => cases dual <;> rfl

/-- The formal rigid object of a port, without identifying two right duals. -/
@[expose] def object (p : RibbonPort Color) : RigidObject Color :=
  match p.isDual with
  | true => (RigidObject.of p.color).rightDual
  | false => RigidObject.of p.color

end RibbonPort

/-- A coloured, oriented coupon signature. Empty words allow nullary coupons. -/
structure RibbonSignature where
  /-- The colours of the strands. -/
  Color : Type u
  /-- The user's generating coupons. -/
  Coupon : Type v
  /-- The complete ordered input word of each coupon. -/
  source : Coupon → List (RibbonPort Color)
  /-- The complete ordered output word of each coupon. -/
  target : Coupon → List (RibbonPort Color)

namespace RibbonSignature

/-- The formal object of an ordered word. A singleton has no terminal tensor unit. -/
@[expose] def wordObject (S : RibbonSignature) : List (RibbonPort S.Color) → RigidObject S.Color
  | [] => .unit
  | [p] => p.object
  | p :: q :: a => p.object.tensor (wordObject S (q :: a))

/-- Ribbon-specific formal labels added to the user's coupons. -/
inductive Generator (S : RibbonSignature) where
  /-- A user's coupon, with its full source and target words. -/
  | coupon (g : S.Coupon)
  /-- A signed crossing from the ordered pair to the reversed ordered pair. -/
  | cross (positive : Bool) (p q : RibbonPort S.Color)
  /-- A signed twist on a single oriented port. -/
  | twist (positive : Bool) (p : RibbonPort S.Color)
  /-- A signed comparison between a colour and its formal double right dual. -/
  | pivotal (positive : Bool) (c : S.Color)

namespace Generator

variable {S : RibbonSignature}

/-- The complete formal source object of a ribbon label. -/
@[expose] def sourceObject : S.Generator → RigidObject S.Color
  | .coupon g => S.wordObject (S.source g)
  | .cross _ p q => S.wordObject [p, q]
  | .twist _ p => S.wordObject [p]
  | .pivotal true c => RigidObject.of c
  | .pivotal false c => (RigidObject.of c).rightDual.rightDual

/-- The complete formal target object of a ribbon label. -/
@[expose] def targetObject : S.Generator → RigidObject S.Color
  | .coupon g => S.wordObject (S.target g)
  | .cross _ p q => S.wordObject [q, p]
  | .twist _ p => S.wordObject [p]
  | .pivotal true c => (RigidObject.of c).rightDual.rightDual
  | .pivotal false c => RigidObject.of c

end Generator

/-- The user's word-typed coupons as an existing native duality signature. -/
@[expose, reducible] def couponSignature (S : RibbonSignature) : DualitySignature where
  Obj := S.Color
  Coupon := S.Coupon
  src g := S.wordObject (S.source g)
  tgt g := S.wordObject (S.target g)

/-- The augmented signature for the existing free rigid category. -/
@[expose, reducible] def toDualitySignature (S : RibbonSignature) : DualitySignature where
  Obj := S.Color
  Coupon := S.Generator
  src := Generator.sourceObject
  tgt := Generator.targetObject

/-- Source terms on oriented words are morphisms of the existing free rigid category. -/
abbrev Term (S : RibbonSignature) (a b : List (RibbonPort S.Color)) :=
  (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid) ⟶ ⟨S.wordObject b⟩

noncomputable section

/-- Concatenation of word objects is tensor product through actual unitors and associators. -/
@[expose] def wordAppendIso (S : RibbonSignature) : (a b : List (RibbonPort S.Color)) →
    (⟨S.wordObject (a ++ b)⟩ : S.toDualitySignature.FreeRigid) ≅
      (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid) ⊗ ⟨S.wordObject b⟩
  | [], b => (λ_ (⟨S.wordObject b⟩ : S.toDualitySignature.FreeRigid)).symm
  | [p], [] => (ρ_ (⟨p.object⟩ : S.toDualitySignature.FreeRigid)).symm
  | [_p], _ :: _ => Iso.refl _
  | p :: q :: a, b =>
      whiskerLeftIso (⟨p.object⟩ : S.toDualitySignature.FreeRigid)
        (wordAppendIso S (q :: a) b) ≪≫ (α_ _ _ _).symm

/-- Juxtapose source terms, preserving the entire ordered concatenation of their boundaries. -/
@[expose] def tensor (S : RibbonSignature) {a b c d : List (RibbonPort S.Color)}
    (f : S.Term a b) (g : S.Term c d) : S.Term (a ++ c) (b ++ d) :=
  (S.wordAppendIso a c).hom ≫ (f ⊗ₘ g) ≫ (S.wordAppendIso b d).inv

/-- The source term for a user coupon. -/
def coupon (S : RibbonSignature) (g : S.Coupon) : S.Term (S.source g) (S.target g) :=
  DualitySignature.FreeRigid.coupon (S := S.toDualitySignature)
    (Generator.coupon (S := S) g)

/-- The source term for a crossing, with both signs having the same ordered endpoints. -/
def cross (S : RibbonSignature) (positive : Bool) (p q : RibbonPort S.Color) :
    S.Term [p, q] [q, p] :=
  DualitySignature.FreeRigid.coupon (S := S.toDualitySignature)
    (Generator.cross (S := S) positive p q)

/-- The source term for a twist of an oriented strand. -/
def twist (S : RibbonSignature) (positive : Bool) (p : RibbonPort S.Color) : S.Term [p] [p] :=
  DualitySignature.FreeRigid.coupon (S := S.toDualitySignature)
    (Generator.twist (S := S) positive p)

/-- The formal pivotal comparison, with its displayed forward or reverse endpoints. -/
def pivotal (S : RibbonSignature) (positive : Bool) (c : S.Color) :
    (⟨(Generator.pivotal (S := S) positive c).sourceObject⟩ : S.toDualitySignature.FreeRigid) ⟶
      ⟨(Generator.pivotal (S := S) positive c).targetObject⟩ :=
  DualitySignature.FreeRigid.coupon (S := S.toDualitySignature)
    (Generator.pivotal (S := S) positive c)

/-- The cup on an oriented port; the backward cup carries an inverse pivotal comparison. -/
-- The native wrapping equations identify the same formal word endpoints with the chosen
-- tensor and dual objects; the cup and its pivotal coupon are not changed.
def cup (S : RibbonSignature) : (p : RibbonPort S.Color) → S.Term [] [p, p.flip]
  | ⟨c, false⟩ => by
      let X : S.toDualitySignature.FreeRigid := ⟨RigidObject.of c⟩
      dsimp only [Term, wordObject, RibbonPort.object, RibbonPort.flip,
        Bool.not_false, Bool.not_true]
      dsimp only [DualitySignature.FreeRigid.mk_unit, DualitySignature.FreeRigid.mk_tensor,
        DualitySignature.FreeRigid.mk_rightDual]
      exact η_ X Xᘁ
  | ⟨c, true⟩ => by
      let X : S.toDualitySignature.FreeRigid := ⟨RigidObject.of c⟩
      let D : S.toDualitySignature.FreeRigid := Xᘁ
      let DD : S.toDualitySignature.FreeRigid := Dᘁ
      have hpivot : DD ⟶ X := by
        have h := S.pivotal false c
        dsimp only [Generator.sourceObject, Generator.targetObject,
          DualitySignature.FreeRigid.mk_rightDual] at h
        exact h
      dsimp only [Term, wordObject, RibbonPort.object, RibbonPort.flip,
        Bool.not_false, Bool.not_true]
      dsimp only [DualitySignature.FreeRigid.mk_unit, DualitySignature.FreeRigid.mk_tensor,
        DualitySignature.FreeRigid.mk_rightDual]
      exact η_ D DD ≫ D ◁ hpivot

/-- The cap on an oriented port; the forward cap carries a forward pivotal comparison. -/
def cap (S : RibbonSignature) : (p : RibbonPort S.Color) → S.Term [p, p.flip] []
  | ⟨c, false⟩ => by
      let X : S.toDualitySignature.FreeRigid := ⟨RigidObject.of c⟩
      let D : S.toDualitySignature.FreeRigid := Xᘁ
      let DD : S.toDualitySignature.FreeRigid := Dᘁ
      have hpivot : X ⟶ DD := by
        have h := S.pivotal true c
        dsimp only [Generator.sourceObject, Generator.targetObject,
          DualitySignature.FreeRigid.mk_rightDual] at h
        exact h
      dsimp only [Term, wordObject, RibbonPort.object, RibbonPort.flip,
        Bool.not_false, Bool.not_true]
      dsimp only [DualitySignature.FreeRigid.mk_unit, DualitySignature.FreeRigid.mk_tensor,
        DualitySignature.FreeRigid.mk_rightDual]
      exact hpivot ▷ D ≫ ε_ D DD
  | ⟨c, true⟩ => by
      let X : S.toDualitySignature.FreeRigid := ⟨RigidObject.of c⟩
      dsimp only [Term, wordObject, RibbonPort.object, RibbonPort.flip,
        Bool.not_false, Bool.not_true]
      dsimp only [DualitySignature.FreeRigid.mk_unit, DualitySignature.FreeRigid.mk_tensor,
        DualitySignature.FreeRigid.mk_rightDual]
      exact ε_ X Xᘁ

/-- Close a whole source endomorphism with the forward cup and cap; no target value is used. -/
def closeRight (S : RibbonSignature) (c : S.Color)
    (f : S.Term [RibbonPort.forward c] [RibbonPort.forward c]) : S.Term [] [] :=
  S.cup (RibbonPort.forward c) ≫
    S.tensor (a := [RibbonPort.forward c]) (b := [RibbonPort.forward c])
      (c := [RibbonPort.backward c]) (d := [RibbonPort.backward c]) f (𝟙 _) ≫
    S.cap (RibbonPort.forward c)

/-- The forward snake made from the forward cup and backward cap, with its actual unitors. -/
def snakeForward (S : RibbonSignature) (c : S.Color) :
    S.Term [RibbonPort.forward c] [RibbonPort.forward c] := by
  let X : S.toDualitySignature.FreeRigid := ⟨RigidObject.of c⟩
  have hcup : 𝟙_ S.toDualitySignature.FreeRigid ⟶ X ⊗ Xᘁ := by
    have h := S.cup (RibbonPort.forward c)
    dsimp only [Term, wordObject, RibbonPort.forward, RibbonPort.flip, RibbonPort.object,
      DualitySignature.FreeRigid.mk_unit, DualitySignature.FreeRigid.mk_tensor,
      DualitySignature.FreeRigid.mk_rightDual, Bool.not_false, Bool.not_true] at h
    exact h
  have hcap : Xᘁ ⊗ X ⟶ 𝟙_ S.toDualitySignature.FreeRigid := by
    have h := S.cap (RibbonPort.backward c)
    dsimp only [Term, wordObject, RibbonPort.backward, RibbonPort.flip, RibbonPort.object,
      DualitySignature.FreeRigid.mk_unit, DualitySignature.FreeRigid.mk_tensor,
      DualitySignature.FreeRigid.mk_rightDual, Bool.not_false, Bool.not_true] at h
    exact h
  dsimp only [Term, wordObject, RibbonPort.forward, RibbonPort.object]
  exact (λ_ X).inv ≫ hcup ▷ X ≫ (α_ X Xᘁ X).hom ≫ X ◁ hcap ≫ (ρ_ X).hom

/-- The backward snake uses both formal pivotal coupons; no source inverse relation is imposed. -/
def snakeBackward (S : RibbonSignature) (c : S.Color) :
    S.Term [RibbonPort.backward c] [RibbonPort.backward c] := by
  let X : S.toDualitySignature.FreeRigid := ⟨RigidObject.of c⟩
  let D : S.toDualitySignature.FreeRigid := Xᘁ
  have hcup : 𝟙_ S.toDualitySignature.FreeRigid ⟶ D ⊗ X := by
    have h := S.cup (RibbonPort.backward c)
    dsimp only [Term, wordObject, RibbonPort.backward, RibbonPort.flip, RibbonPort.object,
      DualitySignature.FreeRigid.mk_unit, DualitySignature.FreeRigid.mk_tensor,
      DualitySignature.FreeRigid.mk_rightDual, Bool.not_false, Bool.not_true] at h
    exact h
  have hcap : X ⊗ D ⟶ 𝟙_ S.toDualitySignature.FreeRigid := by
    have h := S.cap (RibbonPort.forward c)
    dsimp only [Term, wordObject, RibbonPort.forward, RibbonPort.flip, RibbonPort.object,
      DualitySignature.FreeRigid.mk_unit, DualitySignature.FreeRigid.mk_tensor,
      DualitySignature.FreeRigid.mk_rightDual, Bool.not_false, Bool.not_true] at h
    exact h
  dsimp only [Term, wordObject, RibbonPort.backward, RibbonPort.object]
  dsimp only [DualitySignature.FreeRigid.mk_rightDual]
  exact (λ_ D).inv ≫ hcup ▷ D ≫ (α_ D X D).hom ≫ D ◁ hcap ≫ (ρ_ D).hom

end

end RibbonSignature

namespace DualitySignature.Interpretation

noncomputable section

variable {S : RibbonSignature} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RigidCategory C] [BraidedCategory C] [BalancedCategory C] [PivotalCategory C]

/-- Interpret every extra label by the specified target structure, alongside the actual coupons. -/
def ribbonGeneratorMap (I : S.couponSignature.Interpretation C) : (g : S.Generator) →
    RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) g.sourceObject ⟶
      RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) g.targetObject
  | .coupon g => I.coupon g
  | .cross true p q => (β_ (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) p.object)
      (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) q.object)).hom
  | .cross false p q => (β_ (RigidObject.eval
    (fun c : S.toDualitySignature.Obj => I.obj c) q.object)
      (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) p.object)).inv
  | .twist true p => BalancedCategory.twist.hom.app (RigidObject.eval
    (fun c : S.toDualitySignature.Obj => I.obj c) p.object)
  | .twist false p => BalancedCategory.twist.inv.app (RigidObject.eval
    (fun c : S.toDualitySignature.Obj => I.obj c) p.object)
  | .pivotal true c => (pivotalIsoApp (I.obj c)).hom
  | .pivotal false c => (pivotalIsoApp (I.obj c)).inv

/-- The actual categorical interpreter is the existing free rigid lift. -/
@[expose] def ribbonEvaluation (I : S.couponSignature.Interpretation C) :
    S.toDualitySignature.FreeRigid ⥤ C :=
  DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap

/-- The interpreter inherits the lift's strong monoidal structure. -/
instance (I : S.couponSignature.Interpretation C) : I.ribbonEvaluation.Monoidal := by
  dsimp only [ribbonEvaluation]
  infer_instance

/-- Evaluate a whole source term between the full word objects. -/
@[expose] def ribbonEval (I : S.couponSignature.Interpretation C) {a b : List (RibbonPort S.Color)}
    (f : S.Term a b) :
    RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) (S.wordObject a) ⟶
      RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) (S.wordObject b) :=
  I.ribbonEvaluation.map f

/-- User coupons evaluate to their specified actual morphisms. -/
@[simp] theorem ribbonEval_coupon (I : S.couponSignature.Interpretation C) (g : S.Coupon) :
    I.ribbonEval (S.coupon g) = I.coupon g := by
  exact DualitySignature.FreeRigid.lift_map_coupon (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap
    (RibbonSignature.Generator.coupon g)

/-- Both crossing signs preserve the typed endpoints, using the inverse of the reversed braid. -/
@[simp] theorem ribbonEval_cross (I : S.couponSignature.Interpretation C) (positive : Bool)
    (p q : RibbonPort S.Color) :
    I.ribbonEval (S.cross positive p q) =
      if positive then (β_ (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) p.object)
        (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) q.object)).hom
      else (β_ (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) q.object)
        (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) p.object)).inv := by
  cases positive <;>
    exact DualitySignature.FreeRigid.lift_map_coupon (S := S.toDualitySignature)
      (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap _

/-- Twists evaluate to the specified twist and its inverse. -/
@[simp] theorem ribbonEval_twist (I : S.couponSignature.Interpretation C) (positive : Bool)
    (p : RibbonPort S.Color) :
    I.ribbonEval (S.twist positive p) =
      if positive then BalancedCategory.twist.hom.app (RigidObject.eval
        (fun c : S.toDualitySignature.Obj => I.obj c) p.object)
      else BalancedCategory.twist.inv.app (RigidObject.eval
        (fun c : S.toDualitySignature.Obj => I.obj c) p.object) := by
  cases positive <;>
    exact DualitySignature.FreeRigid.lift_map_coupon (S := S.toDualitySignature)
      (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap _

/-- A crossing followed by its typed inverse evaluates to the identity on the complete pair. -/
theorem ribbonEval_cross_inverse (I : S.couponSignature.Interpretation C)
    (p q : RibbonPort S.Color) :
    I.ribbonEval (S.cross true p q ≫ S.cross false q p) =
      𝟙 (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) (S.wordObject [p, q])) := by
  change I.ribbonEvaluation.map (S.cross true p q ≫ S.cross false q p) = _
  rw [Functor.map_comp]
  change I.ribbonEval (S.cross true p q) ≫ I.ribbonEval (S.cross false q p) = _
  rw [I.ribbonEval_cross, I.ribbonEval_cross]
  exact (β_ (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) p.object)
    (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) q.object)).hom_inv_id

/-- A positive and negative source twist evaluate to mutually inverse target twists. -/
theorem ribbonEval_twist_inverse (I : S.couponSignature.Interpretation C) (p : RibbonPort S.Color) :
    I.ribbonEval (S.twist true p ≫ S.twist false p) =
      𝟙 (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) (S.wordObject [p])) := by
  change I.ribbonEvaluation.map (S.twist true p ≫ S.twist false p) = _
  rw [Functor.map_comp]
  change I.ribbonEval (S.twist true p) ≫ I.ribbonEval (S.twist false p) = _
  rw [I.ribbonEval_twist, I.ribbonEval_twist]
  simpa only [RibbonSignature.wordObject, Iso.app_hom, Iso.app_inv, Functor.id_obj,
    Bool.false_eq_true, ↓reduceIte] using
    (BalancedCategory.twist.app (RigidObject.eval
      (fun c : S.toDualitySignature.Obj => I.obj c) p.object)).hom_inv_id

/-- The forward cup is the chosen right coevaluation. -/
@[simp] theorem ribbonEval_cup_forward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.cup (RibbonPort.forward c)) = (by
      dsimp only [RibbonSignature.wordObject, RibbonPort.forward,
        RibbonPort.object, RibbonPort.flip, Bool.not_false, Bool.not_true]
      dsimp only [RigidObject.eval]
      exact η_ (I.obj c) (I.obj c)ᘁ) := by
  let fo : S.toDualitySignature.Obj → C := fun c => I.obj c
  let X : S.toDualitySignature.FreeRigid := ⟨RigidObject.of c⟩
  change (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap).map (η_ X Xᘁ) =
      η_ (I.obj c) (I.obj c)ᘁ
  have h := DualitySignature.FreeRigid.lift_map_coevaluation_rightDual
    (S := S.toDualitySignature) fo I.ribbonGeneratorMap X
  simpa only [fo, X, DualitySignature.FreeRigid.lift_obj, RigidObject.eval_of] using h

/-- The backward cup is the coevaluation of the actual pivotal pairing. -/
@[simp] theorem ribbonEval_cup_backward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.cup (RibbonPort.backward c)) =
      (by
      dsimp only [RibbonSignature.wordObject, RibbonPort.backward,
        RibbonPort.object, RibbonPort.flip, Bool.not_false, Bool.not_true]
      dsimp only [RigidObject.eval]
      exact @coevaluation C _ _ (I.obj c)ᘁ (I.obj c) (pivotalExactPairing (I.obj c))) := by
  let fo : S.toDualitySignature.Obj → C := fun c => I.obj c
  let X : S.toDualitySignature.FreeRigid := ⟨RigidObject.of c⟩
  let D : S.toDualitySignature.FreeRigid := Xᘁ
  let v : Dᘁ ⟶ X := DualitySignature.FreeRigid.coupon
    (S := S.toDualitySignature) (RibbonSignature.Generator.pivotal false c)
  change (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap).map (η_ D Dᘁ ≫ D ◁ v) =
      @coevaluation C _ _ (I.obj c)ᘁ (I.obj c) (pivotalExactPairing (I.obj c))
  rw [pivotalExactPairing_coevaluation, Functor.map_comp]
  rw [DualitySignature.FreeRigid.lift_map_coevaluation_rightDual
    (S := S.toDualitySignature) fo I.ribbonGeneratorMap D]
  rw [DualitySignature.FreeRigid.lift_map_whiskerLeft
    (S := S.toDualitySignature) fo I.ribbonGeneratorMap D v]
  have hv := DualitySignature.FreeRigid.lift_map_coupon (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap (RibbonSignature.Generator.pivotal false c)
  change (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap).map v =
      (pivotalIsoApp (I.obj c)).inv at hv
  rw [hv]
  have hX := DualitySignature.FreeRigid.lift_obj (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap X
  change (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap).obj X = I.obj c at hX
  have hD := DualitySignature.FreeRigid.lift_obj_rightDual (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap X
  simp only [D, hD, hX]

/-- The forward cap is the evaluation of the actual pivotal pairing. -/
@[simp] theorem ribbonEval_cap_forward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.cap (RibbonPort.forward c)) =
      (by
      dsimp only [RibbonSignature.wordObject, RibbonPort.forward,
        RibbonPort.object, RibbonPort.flip, Bool.not_false, Bool.not_true]
      dsimp only [RigidObject.eval]
      exact @ExactPairing.evaluation C _ _ (I.obj c)ᘁ (I.obj c)
        (pivotalExactPairing (I.obj c))) := by
  let fo : S.toDualitySignature.Obj → C := fun c => I.obj c
  let X : S.toDualitySignature.FreeRigid := ⟨RigidObject.of c⟩
  let D : S.toDualitySignature.FreeRigid := Xᘁ
  let v : X ⟶ Dᘁ := DualitySignature.FreeRigid.coupon
    (S := S.toDualitySignature) (RibbonSignature.Generator.pivotal true c)
  change (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap).map (v ▷ D ≫ ε_ D Dᘁ) =
      @ExactPairing.evaluation C _ _ (I.obj c)ᘁ (I.obj c)
        (pivotalExactPairing (I.obj c))
  rw [pivotalExactPairing_evaluation, Functor.map_comp]
  rw [DualitySignature.FreeRigid.lift_map_whiskerRight
    (S := S.toDualitySignature) fo I.ribbonGeneratorMap v D]
  rw [DualitySignature.FreeRigid.lift_map_evaluation_rightDual
    (S := S.toDualitySignature) fo I.ribbonGeneratorMap D]
  have hv := DualitySignature.FreeRigid.lift_map_coupon (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap (RibbonSignature.Generator.pivotal true c)
  change (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap).map v =
      (pivotalIsoApp (I.obj c)).hom at hv
  rw [hv]
  have hX := DualitySignature.FreeRigid.lift_obj (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap X
  change (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap).obj X = I.obj c at hX
  have hD := DualitySignature.FreeRigid.lift_obj_rightDual (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap X
  simp only [D, hD, hX]

/-- The backward cap is the chosen right evaluation. -/
@[simp] theorem ribbonEval_cap_backward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.cap (RibbonPort.backward c)) = (by
      dsimp only [RibbonSignature.wordObject, RibbonPort.backward,
        RibbonPort.object, RibbonPort.flip, Bool.not_false, Bool.not_true]
      dsimp only [RigidObject.eval]
      exact ε_ (I.obj c) (I.obj c)ᘁ) := by
  let fo : S.toDualitySignature.Obj → C := fun c => I.obj c
  let X : S.toDualitySignature.FreeRigid := ⟨RigidObject.of c⟩
  change (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap).map (ε_ X Xᘁ) =
      ε_ (I.obj c) (I.obj c)ᘁ
  have h := DualitySignature.FreeRigid.lift_map_evaluation_rightDual
    (S := S.toDualitySignature) fo I.ribbonGeneratorMap X
  simpa only [fo, X, DualitySignature.FreeRigid.lift_obj, RigidObject.eval_of] using h

/-- The actual forward snake evaluates to the identity, by the chosen right exact pairing. -/
-- Normalize target word computations before forming the typed categorical identity.
theorem ribbonEval_snakeForward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.snakeForward c) = (by
      dsimp only [RibbonSignature.wordObject, RibbonPort.forward, RibbonPort.object]
      dsimp only [RigidObject.eval]
      exact 𝟙 (I.obj c)) := by
  let fo : S.toDualitySignature.Obj → C := fun c => I.obj c
  let X : S.toDualitySignature.FreeRigid := ⟨RigidObject.of c⟩
  let D : S.toDualitySignature.FreeRigid := Xᘁ
  let u : 𝟙_ S.toDualitySignature.FreeRigid ⟶ X ⊗ D :=
    S.cup (RibbonPort.forward c)
  let v : D ⊗ X ⟶ 𝟙_ S.toDualitySignature.FreeRigid :=
    S.cap (RibbonPort.backward c)
  have hcup := I.ribbonEval_cup_forward c
  have hcap := I.ribbonEval_cap_backward c
  change (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap).map u =
      η_ (I.obj c) (I.obj c)ᘁ at hcup
  change (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap).map v =
      ε_ (I.obj c) (I.obj c)ᘁ at hcap
  change (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap).map
      ((λ_ X).inv ≫ u ▷ X ≫ (α_ X D X).hom ≫ X ◁ v ≫ (ρ_ X).hom) =
        𝟙 (I.obj c)
  simp only [Functor.map_comp]
  rw [DualitySignature.FreeRigid.lift_map_leftUnitor_inv
    (S := S.toDualitySignature) fo I.ribbonGeneratorMap X]
  rw [DualitySignature.FreeRigid.lift_map_whiskerRight
    (S := S.toDualitySignature) fo I.ribbonGeneratorMap u X]
  rw [DualitySignature.FreeRigid.lift_map_associator_hom
    (S := S.toDualitySignature) fo I.ribbonGeneratorMap X D X]
  rw [DualitySignature.FreeRigid.lift_map_whiskerLeft
    (S := S.toDualitySignature) fo I.ribbonGeneratorMap X v]
  rw [DualitySignature.FreeRigid.lift_map_rightUnitor_hom
    (S := S.toDualitySignature) fo I.ribbonGeneratorMap X]
  rw [hcup, hcap]
  have hX := DualitySignature.FreeRigid.lift_obj (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap X
  change (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap).obj X = I.obj c at hX
  have hD := DualitySignature.FreeRigid.lift_obj_rightDual (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap X
  simp only [D, hD, hX]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id] using
    congrArg (fun k => (λ_ (I.obj c)).inv ≫ k ≫ (ρ_ (I.obj c)).hom)
      (ExactPairing.evaluation_coevaluation (I.obj c) (I.obj c)ᘁ)

/-- The backward snake evaluates to the identity by the actual pivotal exact pairing. -/
-- The target boundary is the chosen right dual; no double dual is identified by definition.
theorem ribbonEval_snakeBackward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.snakeBackward c) = (by
      dsimp only [RibbonSignature.wordObject, RibbonPort.backward, RibbonPort.object]
      dsimp only [RigidObject.eval]
      exact 𝟙 ((I.obj c)ᘁ)) := by
  let fo : S.toDualitySignature.Obj → C := fun c => I.obj c
  let X : S.toDualitySignature.FreeRigid := ⟨RigidObject.of c⟩
  let D : S.toDualitySignature.FreeRigid := Xᘁ
  let u : 𝟙_ S.toDualitySignature.FreeRigid ⟶ D ⊗ X :=
    S.cup (RibbonPort.backward c)
  let v : X ⊗ D ⟶ 𝟙_ S.toDualitySignature.FreeRigid :=
    S.cap (RibbonPort.forward c)
  have hcup := I.ribbonEval_cup_backward c
  have hcap := I.ribbonEval_cap_forward c
  change (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap).map u =
      @coevaluation C _ _ (I.obj c)ᘁ (I.obj c) (pivotalExactPairing (I.obj c)) at hcup
  change (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap).map v =
      @ExactPairing.evaluation C _ _ (I.obj c)ᘁ (I.obj c)
        (pivotalExactPairing (I.obj c)) at hcap
  change (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap).map
      ((λ_ D).inv ≫ u ▷ D ≫ (α_ D X D).hom ≫ D ◁ v ≫ (ρ_ D).hom) =
        𝟙 (I.obj c)ᘁ
  simp only [Functor.map_comp]
  rw [DualitySignature.FreeRigid.lift_map_leftUnitor_inv
    (S := S.toDualitySignature) fo I.ribbonGeneratorMap D]
  rw [DualitySignature.FreeRigid.lift_map_whiskerRight
    (S := S.toDualitySignature) fo I.ribbonGeneratorMap u D]
  rw [DualitySignature.FreeRigid.lift_map_associator_hom
    (S := S.toDualitySignature) fo I.ribbonGeneratorMap D X D]
  rw [DualitySignature.FreeRigid.lift_map_whiskerLeft
    (S := S.toDualitySignature) fo I.ribbonGeneratorMap D v]
  rw [DualitySignature.FreeRigid.lift_map_rightUnitor_hom
    (S := S.toDualitySignature) fo I.ribbonGeneratorMap D]
  rw [hcup, hcap]
  have hX := DualitySignature.FreeRigid.lift_obj (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap X
  change (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap).obj X = I.obj c at hX
  have hD := DualitySignature.FreeRigid.lift_obj_rightDual (S := S.toDualitySignature)
    fo I.ribbonGeneratorMap X
  simp only [D, hD, hX]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id] using
    congrArg (fun k => (λ_ (I.obj c)ᘁ).inv ≫ k ≫ (ρ_ (I.obj c)ᘁ).hom)
      (@ExactPairing.evaluation_coevaluation C _ _ (I.obj c)ᘁ (I.obj c)
        (pivotalExactPairing (I.obj c)))

/-- Inserting the backward snake in any whole source context preserves its evaluated morphism. -/
theorem ribbonEval_snakeBackward_context (I : S.couponSignature.Interpretation C) (c : S.Color)
    {a b : List (RibbonPort S.Color)}
    (f : S.Term a [RibbonPort.backward c]) (g : S.Term [RibbonPort.backward c] b) :
    I.ribbonEval (f ≫ S.snakeBackward c ≫ g) = I.ribbonEval (f ≫ g) := by
  let F : S.toDualitySignature.FreeRigid ⥤ C := DualitySignature.FreeRigid.lift
    (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap
  let Y : S.toDualitySignature.FreeRigid := ⟨S.wordObject [RibbonPort.backward c]⟩
  have hsnake : F.map (S.snakeBackward c) =
      𝟙 (F.obj Y) := by
    have h := I.ribbonEval_snakeBackward c
    change F.map (S.snakeBackward c) = 𝟙 (I.obj c)ᘁ at h
    simpa only [F, Y, DualitySignature.FreeRigid.lift_obj, RibbonSignature.wordObject,
      RibbonPort.backward, RibbonPort.object, RigidObject.eval_rightDual,
      RigidObject.eval_of] using h
  change F.map (f ≫ S.snakeBackward c ≫ g) =
    F.map (f ≫ g)
  calc
    F.map (f ≫ S.snakeBackward c ≫ g) =
        F.map f ≫
          (F.map (S.snakeBackward c) ≫ F.map g) := by
      rw [Functor.map_comp, Functor.map_comp]
    _ = F.map f ≫ F.map g :=
      congrArg (fun k => F.map f ≫ k)
        ((congrArg (fun k => k ≫ F.map g) hsnake).trans
          (Category.id_comp (F.map g)))
    _ = F.map (f ≫ g) := (Functor.map_comp _ _).symm

/-- Evaluation of juxtaposition uses the derived boundary comparisons on the whole words. -/
theorem ribbonEval_tensor (I : S.couponSignature.Interpretation C)
    {a b c d : List (RibbonPort S.Color)}
    (f : S.Term a b) (g : S.Term c d) :
    I.ribbonEval (S.tensor f g) = I.ribbonEvaluation.map (S.wordAppendIso a c).hom ≫
      (I.ribbonEval f ⊗ₘ I.ribbonEval g) ≫ I.ribbonEvaluation.map (S.wordAppendIso b d).inv := by
  dsimp only [ribbonEval, RibbonSignature.tensor]
  rw [Functor.map_comp, Functor.map_comp]
  exact congrArg (fun k => I.ribbonEvaluation.map (S.wordAppendIso a c).hom ≫ k ≫
    I.ribbonEvaluation.map (S.wordAppendIso b d).inv)
    (DualitySignature.FreeRigid.lift_map_tensorHom (S := S.toDualitySignature)
      (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap f g)

/-- The literal closure of any whole source endomorphism evaluates to its native right trace. -/
theorem ribbonEval_closeRight (I : S.couponSignature.Interpretation C) (c : S.Color)
    (f : S.Term [RibbonPort.forward c] [RibbonPort.forward c]) :
    I.ribbonEval (S.closeRight c f) = (by
      dsimp only [RibbonSignature.wordObject, RigidObject.eval]
      exact rightTrace (I.ribbonEval f)) := by
  let F : S.toDualitySignature.FreeRigid ⥤ C := DualitySignature.FreeRigid.lift
    (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap
  let X : S.toDualitySignature.FreeRigid := ⟨RigidObject.of c⟩
  let D : S.toDualitySignature.FreeRigid := Xᘁ
  let f' : X ⟶ X := f
  let u : 𝟙_ S.toDualitySignature.FreeRigid ⟶ X ⊗ D :=
    S.cup (RibbonPort.forward c)
  let v : X ⊗ D ⟶ 𝟙_ S.toDualitySignature.FreeRigid :=
    S.cap (RibbonPort.forward c)
  let t : X ⊗ D ⟶ X ⊗ D := S.tensor
    (a := [RibbonPort.forward c]) (b := [RibbonPort.forward c])
    (c := [RibbonPort.backward c]) (d := [RibbonPort.backward c]) f (𝟙 D)
  have hcup := I.ribbonEval_cup_forward c
  have hcap := I.ribbonEval_cap_forward c
  change F.map u = η_ (I.obj c) (I.obj c)ᘁ at hcup
  change F.map v = @ExactPairing.evaluation C _ _ (I.obj c)ᘁ (I.obj c)
    (pivotalExactPairing (I.obj c)) at hcap
  have htensor := I.ribbonEval_tensor f
    (𝟙 (⟨S.wordObject [RibbonPort.backward c]⟩ : S.toDualitySignature.FreeRigid))
  change F.map t = F.map (𝟙 (X ⊗ D)) ≫
    (F.map f' ⊗ₘ F.map (𝟙 D)) ≫
      F.map (𝟙 (X ⊗ D)) at htensor
  simp only [Functor.map_id, Category.id_comp, Category.comp_id,
    MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id] at htensor
  have hX := DualitySignature.FreeRigid.lift_obj (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap X
  change F.obj X = I.obj c at hX
  have hD := DualitySignature.FreeRigid.lift_obj_rightDual (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap X
  change F.obj D = (F.obj X)ᘁ at hD
  have hwidth : F.obj D = (I.obj c)ᘁ :=
    hD.trans (congrArg (fun Y : C => Yᘁ) hX)
  -- Both sides now have the actual functor image of the source tensor unit as boundary.
  change F.map (u ≫ t ≫ v) = rightTrace (F.map f')
  calc
    F.map (u ≫ t ≫ v) = η_ (I.obj c) (I.obj c)ᘁ ≫
        F.map f' ▷ (I.obj c)ᘁ ≫
        @ExactPairing.evaluation C _ _ (I.obj c)ᘁ (I.obj c)
          (pivotalExactPairing (I.obj c)) := by
      have hm : F.map (u ≫ t ≫ v) = F.map u ≫
          (F.map t ≫ F.map v) := by
        rw [Functor.map_comp, Functor.map_comp]
      rw [hcup, htensor, hcap] at hm
      simpa only [hwidth] using hm
    _ = rightTrace (F.map f') := (rightTrace_def _).symm

omit [PivotalCategory C] in
/-- The ribbon specialization uses the induced pivotal structure and preserves dual twists. -/
theorem ribbonEval_twist_rightDual [RibbonCategory C]
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    letI : PivotalCategory C := pivotalOfBalanced C
    I.ribbonEval (S.twist true (RibbonPort.backward c)) =
      (by
        dsimp only [RibbonSignature.wordObject, RibbonPort.forward, RibbonPort.backward,
          RibbonPort.object, RigidObject.eval]
        exact (I.ribbonEval (S.twist true (RibbonPort.forward c)))ᘁ) := by
  let : PivotalCategory C := pivotalOfBalanced C
  rw [I.ribbonEval_twist, I.ribbonEval_twist]
  change BalancedCategory.twist.hom.app (I.obj c)ᘁ =
    (BalancedCategory.twist.hom.app (I.obj c))ᘁ
  exact RibbonCategory.twist_rightDual (I.obj c)

end

end DualitySignature.Interpretation

end TauCeti
