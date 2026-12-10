/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.DualitySignature.Basic

/-!
# Oriented ribbon source terms

Ordered ports, user coupons and signed ribbon generators are interpreted in the existing
free rigid category on the augmented duality signature. No ribbon relations or geometric
isotopy relation are imposed on these terms. Reversing a port does not identify its formal
double right dual with the original object.

## References

Reshetikhin and Turaev, *Ribbon graphs and their invariants derived from quantum groups*,
Communications in Mathematical Physics 127 (1990), 1–26, §4.2 and Theorem 5.1, describe
the ribbon orientation and evaluation conventions underlying this syntax.
This module defines source
terms; it does not prove the full ribbon-graph invariant theorem.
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

/-- Flipping a forward port gives the backward port of the same colour. -/
@[simp] theorem flip_forward (c : Color) : (forward c).flip = backward c := rfl

/-- Flipping a backward port gives the forward port of the same colour. -/
@[simp] theorem flip_backward (c : Color) : (backward c).flip = forward c := rfl

/-- Reversing a port twice restores its orientation. -/
@[simp] theorem flip_flip (p : RibbonPort Color) : p.flip.flip = p := by
  cases p with
  | mk c dual => cases dual <;> rfl

/-- The formal rigid object of a port, without identifying two right duals. -/
@[expose] def object (p : RibbonPort Color) : RigidObject Color :=
  match p.isDual with
  | true => (RigidObject.of p.color).rightDual
  | false => RigidObject.of p.color

/-- The object of a forward port is its generating object. -/
@[simp] theorem object_forward (c : Color) : (forward c).object = RigidObject.of c := rfl

/-- The object of a backward port is the formal right dual, not a double-dual identification. -/
@[simp] theorem object_backward (c : Color) :
    (backward c).object = (RigidObject.of c).rightDual := rfl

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

/-- The empty word is the formal tensor unit. -/
@[simp] theorem wordObject_nil (S : RibbonSignature) : S.wordObject [] = .unit := rfl

/-- A singleton has exactly its port object. -/
@[simp] theorem wordObject_singleton (S : RibbonSignature) (p : RibbonPort S.Color) :
    S.wordObject [p] = p.object := rfl

/-- A word of length at least two is the head object tensored with the remaining word. -/
@[simp] theorem wordObject_cons_cons (S : RibbonSignature) (p q : RibbonPort S.Color)
    (a : List (RibbonPort S.Color)) :
    S.wordObject (p :: q :: a) = p.object.tensor (S.wordObject (q :: a)) := rfl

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

/-- A coupon retains its complete ordered source word. -/
@[simp] theorem sourceObject_coupon (g : S.Coupon) :
    (Generator.coupon (S := S) g).sourceObject = S.wordObject (S.source g) := rfl

/-- A coupon retains its complete ordered target word. -/
@[simp] theorem targetObject_coupon (g : S.Coupon) :
    (Generator.coupon (S := S) g).targetObject = S.wordObject (S.target g) := rfl

/-- A crossing has the input ports in their original order for either sign. -/
@[simp] theorem sourceObject_cross (positive : Bool) (p q : RibbonPort S.Color) :
    (Generator.cross (S := S) positive p q).sourceObject = S.wordObject [p, q] := rfl

/-- A crossing reverses the ordered pair for either sign. -/
@[simp] theorem targetObject_cross (positive : Bool) (p q : RibbonPort S.Color) :
    (Generator.cross (S := S) positive p q).targetObject = S.wordObject [q, p] := rfl

/-- A twist has the single input port for either sign. -/
@[simp] theorem sourceObject_twist (positive : Bool) (p : RibbonPort S.Color) :
    (Generator.twist (S := S) positive p).sourceObject = S.wordObject [p] := rfl

/-- A twist retains the single output port for either sign. -/
@[simp] theorem targetObject_twist (positive : Bool) (p : RibbonPort S.Color) :
    (Generator.twist (S := S) positive p).targetObject = S.wordObject [p] := rfl

/-- The positive pivotal source is the formal generating object. -/
@[simp] theorem sourceObject_pivotal_positive (c : S.Color) :
    (Generator.pivotal (S := S) true c).sourceObject = RigidObject.of c := rfl

/-- The positive pivotal target is the formal double right dual. -/
@[simp] theorem targetObject_pivotal_positive (c : S.Color) :
    (Generator.pivotal (S := S) true c).targetObject =
      (RigidObject.of c).rightDual.rightDual := rfl

/-- The negative pivotal source is the formal double right dual. -/
@[simp] theorem sourceObject_pivotal_negative (c : S.Color) :
    (Generator.pivotal (S := S) false c).sourceObject =
      (RigidObject.of c).rightDual.rightDual := rfl

/-- The negative pivotal target is the formal generating object. -/
@[simp] theorem targetObject_pivotal_negative (c : S.Color) :
    (Generator.pivotal (S := S) false c).targetObject = RigidObject.of c := rfl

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

/-- The empty source word has the native tensor-unit boundary. -/
theorem mk_wordObject_nil (S : RibbonSignature) :
    (⟨S.wordObject []⟩ : S.toDualitySignature.FreeRigid) =
      𝟙_ S.toDualitySignature.FreeRigid := rfl

/-- The forward singleton has the native generating-object boundary. -/
theorem mk_wordObject_forward (S : RibbonSignature) (c : S.Color) :
    (⟨S.wordObject [RibbonPort.forward c]⟩ : S.toDualitySignature.FreeRigid) =
      DualitySignature.FreeRigid.of c := rfl

/-- The backward singleton has the chosen formal right-dual boundary. -/
theorem mk_wordObject_backward (S : RibbonSignature) (c : S.Color) :
    (⟨S.wordObject [RibbonPort.backward c]⟩ : S.toDualitySignature.FreeRigid) =
      (DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)ᘁ := rfl

/-- A word of length at least two has its native complete ordered tensor boundary. -/
@[simp] theorem mk_wordObject_cons_cons (S : RibbonSignature) (p q : RibbonPort S.Color)
    (a : List (RibbonPort S.Color)) :
    (⟨S.wordObject (p :: q :: a)⟩ : S.toDualitySignature.FreeRigid) =
      (⟨p.object⟩ : S.toDualitySignature.FreeRigid) ⊗ ⟨S.wordObject (q :: a)⟩ := by
  rw [wordObject_cons_cons]
  exact DualitySignature.FreeRigid.mk_tensor _ _

/-- The forward/backward pair retains the complete ordered tensor boundary. -/
theorem mk_wordObject_forward_backward (S : RibbonSignature) (c : S.Color) :
    (⟨S.wordObject [RibbonPort.forward c, RibbonPort.backward c]⟩ :
      S.toDualitySignature.FreeRigid) =
      DualitySignature.FreeRigid.of c ⊗ (DualitySignature.FreeRigid.of c :
        S.toDualitySignature.FreeRigid)ᘁ := rfl

/-- The backward/forward pair reverses the ordered tensor boundary. -/
theorem mk_wordObject_backward_forward (S : RibbonSignature) (c : S.Color) :
    (⟨S.wordObject [RibbonPort.backward c, RibbonPort.forward c]⟩ :
      S.toDualitySignature.FreeRigid) =
      (DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)ᘁ ⊗
        DualitySignature.FreeRigid.of c := rfl

noncomputable section

/-- Concatenation of word objects is tensor product through actual unitors and associators. -/
def wordAppendIso (S : RibbonSignature) : (a b : List (RibbonPort S.Color)) →
    (⟨S.wordObject (a ++ b)⟩ : S.toDualitySignature.FreeRigid) ≅
      (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid) ⊗ ⟨S.wordObject b⟩
  | [], b => (λ_ (⟨S.wordObject b⟩ : S.toDualitySignature.FreeRigid)).symm
  | [p], [] => (ρ_ (⟨p.object⟩ : S.toDualitySignature.FreeRigid)).symm
  | [_p], _ :: _ => Iso.refl _
  | p :: q :: a, b =>
      whiskerLeftIso (⟨p.object⟩ : S.toDualitySignature.FreeRigid)
        (wordAppendIso S (q :: a) b) ≪≫ (α_ _ _ _).symm

/-- Empty left concatenation is the inverse native left unitor. -/
@[simp] theorem wordAppendIso_nil (S : RibbonSignature)
    (b : List (RibbonPort S.Color)) :
    S.wordAppendIso [] b =
      (λ_ (⟨S.wordObject b⟩ : S.toDualitySignature.FreeRigid)).symm := by
  simp only [wordAppendIso]
  rfl

/-- A singleton followed by the empty word is the inverse native right unitor. -/
@[simp] theorem wordAppendIso_singleton_nil (S : RibbonSignature)
    (p : RibbonPort S.Color) :
    S.wordAppendIso [p] [] = (ρ_ (⟨p.object⟩ : S.toDualitySignature.FreeRigid)).symm := by
  simp only [wordAppendIso]
  rfl

/-- Nonempty concatenation following a singleton already has the chosen tensor boundary. -/
@[simp] theorem wordAppendIso_singleton_cons (S : RibbonSignature)
    (p q : RibbonPort S.Color) (b : List (RibbonPort S.Color)) :
    S.wordAppendIso [p] (q :: b) = Iso.refl _ := by
  simp only [wordAppendIso]
  rfl

/-- Longer concatenation is the same recursive comparison followed by the inverse associator. -/
@[simp] theorem wordAppendIso_cons_cons (S : RibbonSignature) (p q : RibbonPort S.Color)
    (a b : List (RibbonPort S.Color)) :
    S.wordAppendIso (p :: q :: a) b =
      whiskerLeftIso (⟨p.object⟩ : S.toDualitySignature.FreeRigid)
        (S.wordAppendIso (q :: a) b) ≪≫ (α_ _ _ _).symm := by
  simp only [wordAppendIso]
  rfl

/-- Juxtapose source terms, preserving the entire ordered concatenation of their boundaries. -/
def tensor (S : RibbonSignature) {a b c d : List (RibbonPort S.Color)}
    (f : S.Term a b) (g : S.Term c d) : S.Term (a ++ c) (b ++ d) :=
  (S.wordAppendIso a c).hom ≫ (f ⊗ₘ g) ≫ (S.wordAppendIso b d).inv

/-- Juxtaposition is this exact native tensor composite with the complete boundary isomorphisms. -/
theorem tensor_def (S : RibbonSignature) {a b c d : List (RibbonPort S.Color)}
    (f : S.Term a b) (g : S.Term c d) :
    S.tensor f g = (S.wordAppendIso a c).hom ≫ (f ⊗ₘ g) ≫
      (S.wordAppendIso b d).inv := by
  simp only [tensor]

/-- Juxtaposition of identities is the identity on the complete concatenated word. -/
@[simp] theorem tensor_id (S : RibbonSignature) (a b : List (RibbonPort S.Color)) :
    S.tensor (𝟙 (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid))
      (𝟙 (⟨S.wordObject b⟩ : S.toDualitySignature.FreeRigid)) =
        𝟙 (⟨S.wordObject (a ++ b)⟩ : S.toDualitySignature.FreeRigid) := by
  simp only [tensor, MonoidalCategory.id_tensorHom_id, Category.id_comp, Iso.hom_inv_id]

/-- Juxtaposition preserves composition through the same intermediate boundary comparison. -/
theorem tensor_comp (S : RibbonSignature)
    {a b c d e f : List (RibbonPort S.Color)}
    (u : S.Term a b) (v : S.Term b c) (w : S.Term d e) (z : S.Term e f) :
    S.tensor (u ≫ v) (w ≫ z) = S.tensor u w ≫ S.tensor v z := by
  simp only [tensor]
  rw [← MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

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

/-- A generating object's formal double right dual has its native constructor boundary. -/
theorem mk_of_rightDual_rightDual (S : RibbonSignature) (c : S.Color) :
    (⟨(RigidObject.of c).rightDual.rightDual⟩ : S.toDualitySignature.FreeRigid) =
      ((DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)ᘁ)ᘁ := rfl

/-- The cup on an oriented port; the backward cup carries an inverse pivotal comparison. -/
def cup (S : RibbonSignature) : (p : RibbonPort S.Color) → S.Term [] [p, p.flip]
  | ⟨c, false⟩ =>
      eqToHom (S.mk_wordObject_nil) ≫
        η_ (DualitySignature.FreeRigid.of c) (DualitySignature.FreeRigid.of c :
          S.toDualitySignature.FreeRigid)ᘁ ≫
          eqToHom (S.mk_wordObject_forward_backward c).symm
  | ⟨c, true⟩ =>
      let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
      let D := Xᘁ
      let v : Dᘁ ⟶ X := eqToHom (S.mk_of_rightDual_rightDual c).symm ≫
        S.pivotal false c ≫ eqToHom (S.mk_wordObject_forward c)
      eqToHom (S.mk_wordObject_nil) ≫ (η_ D Dᘁ ≫ D ◁ v) ≫
        eqToHom (S.mk_wordObject_backward_forward c).symm

/-- The cap on an oriented port; the forward cap carries a forward pivotal comparison. -/
def cap (S : RibbonSignature) : (p : RibbonPort S.Color) → S.Term [p, p.flip] []
  | ⟨c, false⟩ =>
      let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
      let D := Xᘁ
      let v : X ⟶ Dᘁ := eqToHom (S.mk_wordObject_forward c).symm ≫
        S.pivotal true c ≫ eqToHom (S.mk_of_rightDual_rightDual c)
      eqToHom (S.mk_wordObject_forward_backward c) ≫ (v ▷ D ≫ ε_ D Dᘁ) ≫
        eqToHom (S.mk_wordObject_nil).symm
  | ⟨c, true⟩ =>
      eqToHom (S.mk_wordObject_backward_forward c) ≫
        ε_ (DualitySignature.FreeRigid.of c) (DualitySignature.FreeRigid.of c :
          S.toDualitySignature.FreeRigid)ᘁ ≫
          eqToHom (S.mk_wordObject_nil).symm

/-- Reverse the ordered boundary and flip every port orientation. -/
@[expose] def dualWord {Color : Type*} (a : List (RibbonPort Color)) :
    List (RibbonPort Color) := a.reverse.map RibbonPort.flip

@[simp] theorem dualWord_nil {Color : Type*} :
    dualWord ([] : List (RibbonPort Color)) = [] := rfl

@[simp] theorem dualWord_cons {Color : Type*} (p : RibbonPort Color)
    (a : List (RibbonPort Color)) :
    dualWord (p :: a) = dualWord a ++ [p.flip] := by
  simp [dualWord]

private theorem nestedBoundary (S : RibbonSignature) (p : RibbonPort S.Color)
    (a : List (RibbonPort S.Color)) :
    ([p] ++ (a ++ dualWord a)) ++ [p.flip] = (p :: a) ++ dualWord (p :: a) := by
  simp [List.append_assoc]

/-- Insert the inner word's actual source cup between a port and its flip. -/
def cupWord (S : RibbonSignature) : (a : List (RibbonPort S.Color)) →
    S.Term [] (a ++ dualWord a)
  | [] => 𝟙 _
  | p :: a =>
      S.cup p ≫
        S.tensor (S.tensor (𝟙 (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))
          (cupWord S a))
          (𝟙 (⟨S.wordObject [p.flip]⟩ : S.toDualitySignature.FreeRigid)) ≫
        eqToHom (congrArg
          (fun w => (⟨S.wordObject w⟩ : S.toDualitySignature.FreeRigid))
          (nestedBoundary S p a))

/-- Contract the inner word before applying the outer port's actual source cap. -/
def capWord (S : RibbonSignature) : (a : List (RibbonPort S.Color)) →
    S.Term (a ++ dualWord a) []
  | [] => 𝟙 _
  | p :: a =>
      eqToHom (congrArg
        (fun w => (⟨S.wordObject w⟩ : S.toDualitySignature.FreeRigid))
        (nestedBoundary S p a).symm) ≫
        S.tensor (S.tensor (𝟙 (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))
          (capWord S a))
          (𝟙 (⟨S.wordObject [p.flip]⟩ : S.toDualitySignature.FreeRigid)) ≫
        S.cap p

/-- Close any ordered word endomorphism; the empty word is included. -/
def closeRight (S : RibbonSignature) (a : List (RibbonPort S.Color))
    (f : S.Term a a) : S.Term [] [] :=
  cupWord S a ≫ S.tensor f
    (𝟙 (⟨S.wordObject (dualWord a)⟩ : S.toDualitySignature.FreeRigid)) ≫ capWord S a

@[simp] theorem cupWord_nil (S : RibbonSignature) : cupWord S [] = 𝟙 _ := by
  simp only [cupWord]
  rfl
@[simp] theorem capWord_nil (S : RibbonSignature) : capWord S [] = 𝟙 _ := by
  simp only [capWord]
  rfl

/-- Ordered dual words reverse concatenation. -/
@[simp] theorem dualWord_append {Color : Type*} (a b : List (RibbonPort Color)) :
    dualWord (a ++ b) = dualWord b ++ dualWord a := by
  simp [dualWord]

/-- Reverse orientation and order twice to recover the original word. -/
@[simp] theorem dualWord_dualWord {Color : Type*} (a : List (RibbonPort Color)) :
    dualWord (dualWord a) = a := by
  simp [dualWord, List.map_reverse, List.map_map, Function.comp_def]

@[simp] theorem dualWord_singleton {Color : Type*} (p : RibbonPort Color) :
    dualWord [p] = [p.flip] := by
  simp only [dualWord_cons, dualWord_nil, List.nil_append]

/-- A singleton cup is the existing oriented port cup, with no extra coupon. -/
@[simp] theorem cupWord_singleton (S : RibbonSignature) (p : RibbonPort S.Color) :
    cupWord S [p] = S.cup p := by
  simp only [cupWord, dualWord_nil, List.nil_append, tensor_id]
  -- The singleton boundary casts have identical endpoints after list normalization.
  change S.cup p ≫ 𝟙 (⟨S.wordObject [p, p.flip]⟩ : S.toDualitySignature.FreeRigid) ≫
    𝟙 _ = S.cup p
  simp only [Category.comp_id]

/-- A singleton cap is the existing oriented port cap, with no extra coupon. -/
@[simp] theorem capWord_singleton (S : RibbonSignature) (p : RibbonPort S.Color) :
    capWord S [p] = S.cap p := by
  simp only [capWord, dualWord_nil, List.nil_append, tensor_id, Category.id_comp]
  -- Normalize the remaining equality cast on the complete singleton-pair boundary.
  change 𝟙 (⟨S.wordObject [p, p.flip]⟩ : S.toDualitySignature.FreeRigid) ≫ S.cap p =
    S.cap p
  exact Category.id_comp _

/-- Singleton right closure is the original complete oriented source composite. -/
theorem closeRight_singleton (S : RibbonSignature) (p : RibbonPort S.Color)
    (f : S.Term [p] [p]) : S.closeRight [p] f =
      S.cup p ≫ S.tensor f
        (𝟙 (⟨S.wordObject [p.flip]⟩ : S.toDualitySignature.FreeRigid)) ≫ S.cap p := by
  simp only [closeRight, cupWord_singleton, capWord_singleton]
  rfl


/-- The forward snake made from the actual cup, cap and native unitors. -/
def snakeForward (S : RibbonSignature) (c : S.Color) :
    S.Term [RibbonPort.forward c] [RibbonPort.forward c] :=
  let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
  let u : 𝟙_ S.toDualitySignature.FreeRigid ⟶ X ⊗ Xᘁ :=
    eqToHom (S.mk_wordObject_nil).symm ≫ S.cup (RibbonPort.forward c) ≫
      eqToHom (S.mk_wordObject_forward_backward c)
  let v : Xᘁ ⊗ X ⟶ 𝟙_ S.toDualitySignature.FreeRigid :=
    eqToHom (S.mk_wordObject_backward_forward c).symm ≫ S.cap (RibbonPort.backward c) ≫
      eqToHom (S.mk_wordObject_nil)
  eqToHom (S.mk_wordObject_forward c) ≫
    ((λ_ X).inv ≫ u ▷ X ≫ (α_ X Xᘁ X).hom ≫ X ◁ v ≫ (ρ_ X).hom) ≫
      eqToHom (S.mk_wordObject_forward c).symm

/-- The backward snake retains both formal pivotal coupons and the full ordered boundaries. -/
def snakeBackward (S : RibbonSignature) (c : S.Color) :
    S.Term [RibbonPort.backward c] [RibbonPort.backward c] :=
  let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
  let D := Xᘁ
  let u : 𝟙_ S.toDualitySignature.FreeRigid ⟶ D ⊗ X :=
    eqToHom (S.mk_wordObject_nil).symm ≫ S.cup (RibbonPort.backward c) ≫
      eqToHom (S.mk_wordObject_backward_forward c)
  let v : X ⊗ D ⟶ 𝟙_ S.toDualitySignature.FreeRigid :=
    eqToHom (S.mk_wordObject_forward_backward c).symm ≫ S.cap (RibbonPort.forward c) ≫
      eqToHom (S.mk_wordObject_nil)
  eqToHom (S.mk_wordObject_backward c) ≫
    ((λ_ D).inv ≫ u ▷ D ≫ (α_ D X D).hom ≫ D ◁ v ≫ (ρ_ D).hom) ≫
      eqToHom (S.mk_wordObject_backward c).symm

-- The macros stay opaque. Exported equations explicitly rewrite their local definitions;
-- term `rfl` cannot unfold these definitions across the native module boundary.

/-- The coupon macro is the same augmented native coupon. -/
theorem coupon_def (S : RibbonSignature) (g : S.Coupon) :
    S.coupon g = DualitySignature.FreeRigid.coupon (S := S.toDualitySignature)
      (Generator.coupon (S := S) g) := by
  simp only [coupon]
  rfl

/-- The crossing macro is the same signed augmented native coupon. -/
theorem cross_def (S : RibbonSignature) (positive : Bool)
    (p q : RibbonPort S.Color) :
    S.cross positive p q = DualitySignature.FreeRigid.coupon (S := S.toDualitySignature)
      (Generator.cross (S := S) positive p q) := by
  simp only [cross]
  rfl

/-- The twist macro is the same signed augmented native coupon. -/
theorem twist_def (S : RibbonSignature) (positive : Bool) (p : RibbonPort S.Color) :
    S.twist positive p = DualitySignature.FreeRigid.coupon (S := S.toDualitySignature)
      (Generator.twist (S := S) positive p) := by
  simp only [twist]
  rfl

/-- The pivotal macro keeps its actual double-dual endpoints and native coupon. -/
theorem pivotal_def (S : RibbonSignature) (positive : Bool) (c : S.Color) :
    S.pivotal positive c = DualitySignature.FreeRigid.coupon (S := S.toDualitySignature)
      (Generator.pivotal (S := S) positive c) := by
  simp only [pivotal]

/-- The cup forward has this complete native term with its word-boundary transports. -/
theorem cup_forward (S : RibbonSignature) (c : S.Color) :
    S.cup (RibbonPort.forward c) =
      eqToHom (S.mk_wordObject_nil) ≫
        η_ (DualitySignature.FreeRigid.of c) (DualitySignature.FreeRigid.of c :
          S.toDualitySignature.FreeRigid)ᘁ ≫
          eqToHom (S.mk_wordObject_forward_backward c).symm := by
  simp only [cup, RibbonPort.forward]
  rfl

/-- The cup backward has this complete native term with its word-boundary transports. -/
theorem cup_backward (S : RibbonSignature) (c : S.Color) :
    S.cup (RibbonPort.backward c) =
      eqToHom (S.mk_wordObject_nil) ≫ (η_ ((DualitySignature.FreeRigid.of c :
        S.toDualitySignature.FreeRigid)ᘁ) ((DualitySignature.FreeRigid.of c :
        S.toDualitySignature.FreeRigid)ᘁ)ᘁ ≫ ((DualitySignature.FreeRigid.of c :
        S.toDualitySignature.FreeRigid)ᘁ) ◁ (eqToHom (S.mk_of_rightDual_rightDual c).symm ≫
          S.pivotal false
        c ≫ eqToHom (S.mk_wordObject_forward c) : ((DualitySignature.FreeRigid.of c :
        S.toDualitySignature.FreeRigid)ᘁ)ᘁ ⟶ (DualitySignature.FreeRigid.of c :
        S.toDualitySignature.FreeRigid))) ≫
        eqToHom (S.mk_wordObject_backward_forward c).symm := by
  simp only [cup, RibbonPort.backward]
  rfl

/-- The cap forward has this complete native term with its word-boundary transports. -/
theorem cap_forward (S : RibbonSignature) (c : S.Color) :
    S.cap (RibbonPort.forward c) =
      eqToHom (S.mk_wordObject_forward_backward c) ≫ ((eqToHom (S.mk_wordObject_forward c).symm ≫
        S.pivotal
        true c ≫ eqToHom (S.mk_of_rightDual_rightDual c) : (DualitySignature.FreeRigid.of c :
        S.toDualitySignature.FreeRigid) ⟶ ((DualitySignature.FreeRigid.of c :
        S.toDualitySignature.FreeRigid)ᘁ)ᘁ) ▷ ((DualitySignature.FreeRigid.of c :
        S.toDualitySignature.FreeRigid)ᘁ) ≫ ε_ ((DualitySignature.FreeRigid.of c :
        S.toDualitySignature.FreeRigid)ᘁ) ((DualitySignature.FreeRigid.of c :
        S.toDualitySignature.FreeRigid)ᘁ)ᘁ) ≫
        eqToHom (S.mk_wordObject_nil).symm := by
  simp only [cap, RibbonPort.forward]
  rfl

/-- The cap backward has this complete native term with its word-boundary transports. -/
theorem cap_backward (S : RibbonSignature) (c : S.Color) :
    S.cap (RibbonPort.backward c) =
      eqToHom (S.mk_wordObject_backward_forward c) ≫
        ε_ (DualitySignature.FreeRigid.of c) (DualitySignature.FreeRigid.of c :
          S.toDualitySignature.FreeRigid)ᘁ ≫
          eqToHom (S.mk_wordObject_nil).symm := by
  simp only [cap, RibbonPort.backward]
  rfl

/-- Every generalized closure uses the entire arbitrary word endomorphism. -/
theorem closeRight_def (S : RibbonSignature) (a : List (RibbonPort S.Color))
    (f : S.Term a a) : closeRight S a f =
      cupWord S a ≫ S.tensor f
        (𝟙 (⟨S.wordObject (dualWord a)⟩ : S.toDualitySignature.FreeRigid)) ≫
          capWord S a := by
  simp only [closeRight]

/-- The snakeForward macro retains this whole source composite and its boundary transports. -/
theorem snakeForward_def (S : RibbonSignature) (c : S.Color) :
    S.snakeForward c =
    eqToHom (S.mk_wordObject_forward c) ≫
    ((λ_ (DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)).inv ≫ (eqToHom
      (S.mk_wordObject_nil).symm ≫ S.cup (RibbonPort.forward c) ≫ eqToHom
        (S.mk_wordObject_forward_backward
      c) : 𝟙_ S.toDualitySignature.FreeRigid ⟶ (DualitySignature.FreeRigid.of c :
      S.toDualitySignature.FreeRigid) ⊗ (DualitySignature.FreeRigid.of c :
        S.toDualitySignature.FreeRigid)ᘁ)
      ▷ (DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid) ≫ (α_
      (DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)
        (DualitySignature.FreeRigid.of c :
      S.toDualitySignature.FreeRigid)ᘁ (DualitySignature.FreeRigid.of c :
      S.toDualitySignature.FreeRigid)).hom ≫ (DualitySignature.FreeRigid.of c :
      S.toDualitySignature.FreeRigid) ◁ (eqToHom (S.mk_wordObject_backward_forward c).symm ≫ S.cap
      (RibbonPort.backward c) ≫ eqToHom (S.mk_wordObject_nil) : (DualitySignature.FreeRigid.of c :
      S.toDualitySignature.FreeRigid)ᘁ ⊗ (DualitySignature.FreeRigid.of c :
        S.toDualitySignature.FreeRigid)
      ⟶ 𝟙_ S.toDualitySignature.FreeRigid) ≫ (ρ_ (DualitySignature.FreeRigid.of c :
      S.toDualitySignature.FreeRigid)).hom) ≫
      eqToHom (S.mk_wordObject_forward c).symm := by
  simp only [snakeForward]

/-- The snakeBackward macro retains this whole source composite and its boundary transports. -/
theorem snakeBackward_def (S : RibbonSignature) (c : S.Color) :
    S.snakeBackward c =
    eqToHom (S.mk_wordObject_backward c) ≫
    ((λ_ ((DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)ᘁ)).inv ≫ (eqToHom
      (S.mk_wordObject_nil).symm ≫ S.cup (RibbonPort.backward c) ≫ eqToHom
        (S.mk_wordObject_backward_forward
      c) : 𝟙_ S.toDualitySignature.FreeRigid ⟶ ((DualitySignature.FreeRigid.of c :
      S.toDualitySignature.FreeRigid)ᘁ) ⊗ (DualitySignature.FreeRigid.of c :
      S.toDualitySignature.FreeRigid)) ▷ ((DualitySignature.FreeRigid.of c :
      S.toDualitySignature.FreeRigid)ᘁ) ≫ (α_ ((DualitySignature.FreeRigid.of c :
      S.toDualitySignature.FreeRigid)ᘁ) (DualitySignature.FreeRigid.of c :
        S.toDualitySignature.FreeRigid)
      ((DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)ᘁ)).hom ≫
      ((DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)ᘁ) ◁ (eqToHom
      (S.mk_wordObject_forward_backward c).symm ≫ S.cap (RibbonPort.forward c) ≫ eqToHom
      (S.mk_wordObject_nil) : (DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid) ⊗
      ((DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)ᘁ) ⟶ 𝟙_
      S.toDualitySignature.FreeRigid) ≫ (ρ_ ((DualitySignature.FreeRigid.of c :
      S.toDualitySignature.FreeRigid)ᘁ)).hom) ≫
      eqToHom (S.mk_wordObject_backward c).symm := by
  simp only [snakeBackward]

end

end RibbonSignature

end TauCeti
