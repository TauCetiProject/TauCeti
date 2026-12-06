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
  if p.isDual then (.of p.color).rightDual else .of p.color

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
  | .pivotal true c => .of c
  | .pivotal false c => (.of c).rightDual.rightDual

/-- The complete formal target object of a ribbon label. -/
@[expose] def targetObject : S.Generator → RigidObject S.Color
  | .coupon g => S.wordObject (S.target g)
  | .cross _ p q => S.wordObject [q, p]
  | .twist _ p => S.wordObject [p]
  | .pivotal true c => (.of c).rightDual.rightDual
  | .pivotal false c => .of c

end Generator

/-- The user's word-typed coupons as an existing native duality signature. -/
@[expose] def couponSignature (S : RibbonSignature) : DualitySignature where
  Obj := S.Color
  Coupon := S.Coupon
  src g := S.wordObject (S.source g)
  tgt g := S.wordObject (S.target g)

/-- The augmented signature for the existing free rigid category. -/
@[expose] def toDualitySignature (S : RibbonSignature) : DualitySignature where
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
  | [p], _ :: _ => Iso.refl _
  | p :: q :: a, b =>
      whiskerLeftIso (⟨p.object⟩ : S.toDualitySignature.FreeRigid)
        (wordAppendIso S (q :: a) b) ≪≫ (α_ _ _ _).symm

/-- Juxtapose source terms, preserving the entire ordered concatenation of their boundaries. -/
@[expose] def tensor (S : RibbonSignature) {a b c d : List (RibbonPort S.Color)}
    (f : S.Term a b) (g : S.Term c d) : S.Term (a ++ c) (b ++ d) :=
  (S.wordAppendIso a c).hom ≫ (f ⊗ₘ g) ≫ (S.wordAppendIso b d).inv

/-- The source term for a user coupon. -/
def coupon (S : RibbonSignature) (g : S.Coupon) : S.Term (S.source g) (S.target g) :=
  DualitySignature.FreeRigid.coupon (.coupon g)

/-- The source term for a crossing, with both signs having the same ordered endpoints. -/
def cross (S : RibbonSignature) (positive : Bool) (p q : RibbonPort S.Color) :
    S.Term [p, q] [q, p] :=
  DualitySignature.FreeRigid.coupon (.cross positive p q)

/-- The source term for a twist of an oriented strand. -/
def twist (S : RibbonSignature) (positive : Bool) (p : RibbonPort S.Color) : S.Term [p] [p] :=
  DualitySignature.FreeRigid.coupon (.twist positive p)

/-- The formal pivotal comparison, with its displayed forward or reverse endpoints. -/
def pivotal (S : RibbonSignature) (positive : Bool) (c : S.Color) :
    (⟨(Generator.pivotal positive c).sourceObject⟩ : S.toDualitySignature.FreeRigid) ⟶
      ⟨(Generator.pivotal positive c).targetObject⟩ :=
  DualitySignature.FreeRigid.coupon (.pivotal positive c)

/-- The cup on an oriented port; the backward cup carries an inverse pivotal comparison. -/
def cup (S : RibbonSignature) : (p : RibbonPort S.Color) → S.Term [] [p, p.flip]
  | ⟨c, false⟩ =>
      let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
      η_ X Xᘁ
  | ⟨c, true⟩ =>
      let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
      η_ Xᘁ Xᘁᘁ ≫ Xᘁ ◁ S.pivotal false c

/-- The cap on an oriented port; the forward cap carries a forward pivotal comparison. -/
def cap (S : RibbonSignature) : (p : RibbonPort S.Color) → S.Term [p, p.flip] []
  | ⟨c, false⟩ =>
      let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
      S.pivotal true c ▷ Xᘁ ≫ ε_ Xᘁ Xᘁᘁ
  | ⟨c, true⟩ =>
      let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
      ε_ X Xᘁ

/-- Close a whole source endomorphism with the forward cup and cap; no target value is used. -/
def closeRight (S : RibbonSignature) (c : S.Color)
    (f : S.Term [RibbonPort.forward c] [RibbonPort.forward c]) : S.Term [] [] :=
  S.cup (RibbonPort.forward c) ≫
    S.tensor (a := [RibbonPort.forward c]) (b := [RibbonPort.forward c])
      (c := [RibbonPort.backward c]) (d := [RibbonPort.backward c]) f (𝟙 _) ≫
    S.cap (RibbonPort.forward c)

/-- The forward snake made from the forward cup and backward cap, with its actual unitors. -/
def snakeForward (S : RibbonSignature) (c : S.Color) :
    S.Term [RibbonPort.forward c] [RibbonPort.forward c] :=
  let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
  (λ_ X).inv ≫ S.cup (RibbonPort.forward c) ▷ X ≫ (α_ X Xᘁ X).hom ≫
    X ◁ S.cap (RibbonPort.backward c) ≫ (ρ_ X).hom

/-- The backward snake uses both formal pivotal coupons; no source inverse relation is imposed. -/
def snakeBackward (S : RibbonSignature) (c : S.Color) :
    S.Term [RibbonPort.backward c] [RibbonPort.backward c] :=
  let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
  (λ_ Xᘁ).inv ≫ S.cup (RibbonPort.backward c) ▷ Xᘁ ≫ (α_ Xᘁ X Xᘁ).hom ≫
    Xᘁ ◁ S.cap (RibbonPort.forward c) ≫ (ρ_ Xᘁ).hom

end

end RibbonSignature

namespace DualitySignature.Interpretation

noncomputable section

variable {S : RibbonSignature} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RigidCategory C] [BraidedCategory C] [BalancedCategory C] [PivotalCategory C]

/-- Interpret every extra label by the specified target structure, alongside the actual coupons. -/
def ribbonGeneratorMap (I : S.couponSignature.Interpretation C) : (g : S.Generator) →
    RigidObject.eval I.obj g.sourceObject ⟶ RigidObject.eval I.obj g.targetObject
  | .coupon g => I.coupon g
  | .cross true p q => (β_ (RigidObject.eval I.obj p.object)
      (RigidObject.eval I.obj q.object)).hom
  | .cross false p q => (β_ (RigidObject.eval I.obj q.object)
      (RigidObject.eval I.obj p.object)).inv
  | .twist true p => BalancedCategory.twist.hom.app (RigidObject.eval I.obj p.object)
  | .twist false p => BalancedCategory.twist.inv.app (RigidObject.eval I.obj p.object)
  | .pivotal true c => (pivotalIsoApp (I.obj c)).hom
  | .pivotal false c => (pivotalIsoApp (I.obj c)).inv

/-- The actual categorical interpreter is the existing free rigid lift. -/
@[expose] def ribbonEvaluation (I : S.couponSignature.Interpretation C) :
    S.toDualitySignature.FreeRigid ⥤ C :=
  DualitySignature.FreeRigid.lift I.obj I.ribbonGeneratorMap

/-- The interpreter inherits the lift's strong monoidal structure. -/
instance (I : S.couponSignature.Interpretation C) : I.ribbonEvaluation.Monoidal := by
  change (DualitySignature.FreeRigid.lift I.obj I.ribbonGeneratorMap).Monoidal
  infer_instance

/-- Evaluate a whole source term between the full word objects. -/
@[expose] def ribbonEval (I : S.couponSignature.Interpretation C) {a b : List (RibbonPort S.Color)}
    (f : S.Term a b) :
    RigidObject.eval I.obj (S.wordObject a) ⟶ RigidObject.eval I.obj (S.wordObject b) :=
  I.ribbonEvaluation.map f

/-- User coupons evaluate to their specified actual morphisms. -/
@[simp] theorem ribbonEval_coupon (I : S.couponSignature.Interpretation C) (g : S.Coupon) :
    I.ribbonEval (S.coupon g) = I.coupon g := by
  simp only [ribbonEval, ribbonEvaluation, RibbonSignature.coupon,
    DualitySignature.FreeRigid.lift_map_coupon, ribbonGeneratorMap]

/-- Both crossing signs preserve the typed endpoints, using the inverse of the reversed braid. -/
@[simp] theorem ribbonEval_cross (I : S.couponSignature.Interpretation C) (positive : Bool)
    (p q : RibbonPort S.Color) :
    I.ribbonEval (S.cross positive p q) =
      if positive then (β_ (RigidObject.eval I.obj p.object)
        (RigidObject.eval I.obj q.object)).hom
      else (β_ (RigidObject.eval I.obj q.object)
        (RigidObject.eval I.obj p.object)).inv := by
  cases positive <;>
    exact DualitySignature.FreeRigid.lift_map_coupon I.obj I.ribbonGeneratorMap _

/-- Twists evaluate to the specified twist and its inverse. -/
@[simp] theorem ribbonEval_twist (I : S.couponSignature.Interpretation C) (positive : Bool)
    (p : RibbonPort S.Color) :
    I.ribbonEval (S.twist positive p) =
      if positive then BalancedCategory.twist.hom.app (RigidObject.eval I.obj p.object)
      else BalancedCategory.twist.inv.app (RigidObject.eval I.obj p.object) := by
  cases positive <;>
    exact DualitySignature.FreeRigid.lift_map_coupon I.obj I.ribbonGeneratorMap _

/-- A crossing followed by its typed inverse evaluates to the identity on the complete pair. -/
theorem ribbonEval_cross_inverse (I : S.couponSignature.Interpretation C)
    (p q : RibbonPort S.Color) :
    I.ribbonEval (S.cross true p q ≫ S.cross false q p) =
      𝟙 (RigidObject.eval I.obj (S.wordObject [p, q])) := by
  change I.ribbonEvaluation.map (S.cross true p q ≫ S.cross false q p) = _
  rw [Functor.map_comp]
  change I.ribbonEval (S.cross true p q) ≫ I.ribbonEval (S.cross false q p) = _
  rw [I.ribbonEval_cross, I.ribbonEval_cross]
  exact (β_ (RigidObject.eval I.obj p.object)
    (RigidObject.eval I.obj q.object)).hom_inv_id

/-- A positive and negative source twist evaluate to mutually inverse target twists. -/
theorem ribbonEval_twist_inverse (I : S.couponSignature.Interpretation C) (p : RibbonPort S.Color) :
    I.ribbonEval (S.twist true p ≫ S.twist false p) =
      𝟙 (RigidObject.eval I.obj (S.wordObject [p])) := by
  change I.ribbonEvaluation.map (S.twist true p ≫ S.twist false p) = _
  rw [Functor.map_comp]
  change I.ribbonEval (S.twist true p) ≫ I.ribbonEval (S.twist false p) = _
  rw [I.ribbonEval_twist, I.ribbonEval_twist]
  simpa only [Iso.app_hom, Iso.app_inv] using
    (BalancedCategory.twist.app (RigidObject.eval I.obj p.object)).hom_inv_id

/-- The forward cup is the chosen right coevaluation. -/
@[simp] theorem ribbonEval_cup_forward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.cup (RibbonPort.forward c)) = η_ (I.obj c) (I.obj c)ᘁ := by
  simp only [ribbonEval, ribbonEvaluation, RibbonSignature.cup, RibbonPort.forward,
    DualitySignature.FreeRigid.lift_map_coevaluation_rightDual,
    DualitySignature.FreeRigid.lift_obj_of]

/-- The backward cup is the coevaluation of the actual pivotal pairing. -/
@[simp] theorem ribbonEval_cup_backward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.cup (RibbonPort.backward c)) =
      @coevaluation C _ _ (I.obj c)ᘁ (I.obj c) (pivotalExactPairing (I.obj c)) := by
  rw [pivotalExactPairing_coevaluation]
  simp only [ribbonEval, ribbonEvaluation, RibbonSignature.cup, RibbonPort.backward,
    RibbonSignature.pivotal, Functor.map_comp,
    DualitySignature.FreeRigid.lift_map_coevaluation_rightDual,
    DualitySignature.FreeRigid.lift_map_whiskerLeft,
    DualitySignature.FreeRigid.lift_map_coupon, ribbonGeneratorMap,
    DualitySignature.FreeRigid.lift_obj_rightDual, DualitySignature.FreeRigid.lift_obj_of]

/-- The forward cap is the evaluation of the actual pivotal pairing. -/
@[simp] theorem ribbonEval_cap_forward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.cap (RibbonPort.forward c)) =
      @ExactPairing.evaluation C _ _ (I.obj c)ᘁ (I.obj c)
        (pivotalExactPairing (I.obj c)) := by
  rw [pivotalExactPairing_evaluation]
  simp only [ribbonEval, ribbonEvaluation, RibbonSignature.cap, RibbonPort.forward,
    RibbonSignature.pivotal, Functor.map_comp,
    DualitySignature.FreeRigid.lift_map_whiskerRight,
    DualitySignature.FreeRigid.lift_map_evaluation_rightDual,
    DualitySignature.FreeRigid.lift_map_coupon, ribbonGeneratorMap,
    DualitySignature.FreeRigid.lift_obj_rightDual, DualitySignature.FreeRigid.lift_obj_of]

/-- The backward cap is the chosen right evaluation. -/
@[simp] theorem ribbonEval_cap_backward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.cap (RibbonPort.backward c)) = ε_ (I.obj c) (I.obj c)ᘁ := by
  simp only [ribbonEval, ribbonEvaluation, RibbonSignature.cap, RibbonPort.backward,
    DualitySignature.FreeRigid.lift_map_evaluation_rightDual,
    DualitySignature.FreeRigid.lift_obj_of]

/-- The actual forward snake evaluates to the identity, by the chosen right exact pairing. -/
theorem ribbonEval_snakeForward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.snakeForward c) = 𝟙 (I.obj c) := by
  have hcup : I.ribbonEvaluation.map (S.cup (RibbonPort.forward c)) =
      η_ (I.obj c) (I.obj c)ᘁ := I.ribbonEval_cup_forward c
  have hcap : I.ribbonEvaluation.map (S.cap (RibbonPort.backward c)) =
      ε_ (I.obj c) (I.obj c)ᘁ := I.ribbonEval_cap_backward c
  unfold ribbonEvaluation at hcup hcap
  have hmap : I.ribbonEval (S.snakeForward c) =
      (λ_ (I.obj c)).inv ≫ η_ (I.obj c) (I.obj c)ᘁ ▷ I.obj c ≫
        (α_ (I.obj c) (I.obj c)ᘁ (I.obj c)).hom ≫
        I.obj c ◁ ε_ (I.obj c) (I.obj c)ᘁ ≫ (ρ_ (I.obj c)).hom := by
    simp only [ribbonEval, RibbonSignature.snakeForward, ribbonEvaluation, Functor.map_comp,
      DualitySignature.FreeRigid.lift_map_leftUnitor_inv,
      DualitySignature.FreeRigid.lift_map_whiskerRight,
      DualitySignature.FreeRigid.lift_map_associator_hom,
      DualitySignature.FreeRigid.lift_map_whiskerLeft,
      DualitySignature.FreeRigid.lift_map_rightUnitor_hom,
      DualitySignature.FreeRigid.lift_obj_of, hcup, hcap]
  rw [hmap]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id] using
    congrArg (fun k => (λ_ (I.obj c)).inv ≫ k ≫ (ρ_ (I.obj c)).hom)
      (ExactPairing.evaluation_coevaluation (I.obj c) (I.obj c)ᘁ)

/-- The backward snake evaluates to the identity by the actual pivotal exact pairing. -/
theorem ribbonEval_snakeBackward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.snakeBackward c) = 𝟙 ((I.obj c)ᘁ) := by
  have hcup : I.ribbonEvaluation.map (S.cup (RibbonPort.backward c)) =
      @coevaluation C _ _ (I.obj c)ᘁ (I.obj c)
        (pivotalExactPairing (I.obj c)) := I.ribbonEval_cup_backward c
  have hcap : I.ribbonEvaluation.map (S.cap (RibbonPort.forward c)) =
      @ExactPairing.evaluation C _ _ (I.obj c)ᘁ (I.obj c)
        (pivotalExactPairing (I.obj c)) := I.ribbonEval_cap_forward c
  unfold ribbonEvaluation at hcup hcap
  have hmap : I.ribbonEval (S.snakeBackward c) =
      (λ_ (I.obj c)ᘁ).inv ≫
        @coevaluation C _ _ (I.obj c)ᘁ (I.obj c)
          (pivotalExactPairing (I.obj c)) ▷ (I.obj c)ᘁ ≫
        (α_ (I.obj c)ᘁ (I.obj c) (I.obj c)ᘁ).hom ≫
        (I.obj c)ᘁ ◁ @ExactPairing.evaluation C _ _ (I.obj c)ᘁ (I.obj c)
          (pivotalExactPairing (I.obj c)) ≫ (ρ_ (I.obj c)ᘁ).hom := by
    simp only [ribbonEval, RibbonSignature.snakeBackward, ribbonEvaluation, Functor.map_comp,
      DualitySignature.FreeRigid.lift_map_leftUnitor_inv,
      DualitySignature.FreeRigid.lift_map_whiskerRight,
      DualitySignature.FreeRigid.lift_map_associator_hom,
      DualitySignature.FreeRigid.lift_map_whiskerLeft,
      DualitySignature.FreeRigid.lift_map_rightUnitor_hom,
      DualitySignature.FreeRigid.lift_obj_rightDual,
      DualitySignature.FreeRigid.lift_obj_of, hcup, hcap]
  rw [hmap]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id] using
    congrArg (fun k => (λ_ (I.obj c)ᘁ).inv ≫ k ≫ (ρ_ (I.obj c)ᘁ).hom)
      (@ExactPairing.evaluation_coevaluation C _ _ (I.obj c)ᘁ (I.obj c)
        (pivotalExactPairing (I.obj c)))

/-- Inserting the backward snake in any whole source context preserves its evaluated morphism. -/
theorem ribbonEval_snakeBackward_context (I : S.couponSignature.Interpretation C) (c : S.Color)
    {a b : List (RibbonPort S.Color)}
    (f : S.Term a [RibbonPort.backward c]) (g : S.Term [RibbonPort.backward c] b) :
    I.ribbonEval (f ≫ S.snakeBackward c ≫ g) = I.ribbonEval (f ≫ g) := by
  have hsnake : I.ribbonEvaluation.map (S.snakeBackward c) = 𝟙 ((I.obj c)ᘁ) :=
    I.ribbonEval_snakeBackward c
  simp only [ribbonEval, Functor.map_comp, hsnake, Category.id_comp]

/-- Evaluation of juxtaposition uses the derived boundary comparisons on the whole words. -/
theorem ribbonEval_tensor (I : S.couponSignature.Interpretation C)
    {a b c d : List (RibbonPort S.Color)}
    (f : S.Term a b) (g : S.Term c d) :
    I.ribbonEval (S.tensor f g) = I.ribbonEvaluation.map (S.wordAppendIso a c).hom ≫
      (I.ribbonEval f ⊗ₘ I.ribbonEval g) ≫ I.ribbonEvaluation.map (S.wordAppendIso b d).inv := by
  simp only [ribbonEval, RibbonSignature.tensor, ribbonEvaluation, Functor.map_comp,
    DualitySignature.FreeRigid.lift_map_tensorHom]

/-- The literal closure of any whole source endomorphism evaluates to its native right trace. -/
theorem ribbonEval_closeRight (I : S.couponSignature.Interpretation C) (c : S.Color)
    (f : S.Term [RibbonPort.forward c] [RibbonPort.forward c]) :
    I.ribbonEval (S.closeRight c f) = rightTrace (I.ribbonEval f) := by
  have hcup : I.ribbonEvaluation.map (S.cup (RibbonPort.forward c)) =
      η_ (I.obj c) (I.obj c)ᘁ := I.ribbonEval_cup_forward c
  have hcap : I.ribbonEvaluation.map (S.cap (RibbonPort.forward c)) =
      @ExactPairing.evaluation C _ _ (I.obj c)ᘁ (I.obj c)
        (pivotalExactPairing (I.obj c)) := I.ribbonEval_cap_forward c
  have htensor :
      I.ribbonEvaluation.map (S.tensor (a := [RibbonPort.forward c])
        (b := [RibbonPort.forward c]) (c := [RibbonPort.backward c])
        (d := [RibbonPort.backward c]) f (𝟙 _)) = I.ribbonEval f ▷ (I.obj c)ᘁ := by
    simp only [RibbonSignature.tensor, RibbonSignature.wordAppendIso, Iso.refl_hom,
      Iso.refl_inv, Category.id_comp,
      Category.comp_id, ribbonEvaluation, DualitySignature.FreeRigid.lift_map_tensorHom,
      Functor.map_id, ribbonEval, MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id]
  calc
    I.ribbonEval (S.closeRight c f) = η_ (I.obj c) (I.obj c)ᘁ ≫
        I.ribbonEval f ▷ (I.obj c)ᘁ ≫
        @ExactPairing.evaluation C _ _ (I.obj c)ᘁ (I.obj c)
          (pivotalExactPairing (I.obj c)) := by
      simp only [ribbonEval, RibbonSignature.closeRight, Functor.map_comp, hcup, htensor, hcap]
    _ = rightTrace (I.ribbonEval f) := (rightTrace_def _).symm

omit [PivotalCategory C] in
/-- The ribbon specialization uses the induced pivotal structure and preserves dual twists. -/
theorem ribbonEval_twist_rightDual [RibbonCategory C]
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    letI : PivotalCategory C := pivotalOfBalanced C
    I.ribbonEval (S.twist true (RibbonPort.backward c)) =
      (I.ribbonEval (S.twist true (RibbonPort.forward c)))ᘁ := by
  letI : PivotalCategory C := pivotalOfBalanced C
  rw [I.ribbonEval_twist, I.ribbonEval_twist]
  change BalancedCategory.twist.hom.app (I.obj c)ᘁ =
    (BalancedCategory.twist.hom.app (I.obj c))ᘁ
  exact RibbonCategory.twist_rightDual (I.obj c)

end

end DualitySignature.Interpretation

end TauCeti
