/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Diagram.Ribbon.Basic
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

## References

Reshetikhin and Turaev, *Ribbon graphs and their invariants derived from quantum groups*,
Communications in Mathematical Physics 127 (1990), 1–26, §4.2 and Theorem 5.1, give
the coloured oriented ribbon-graph evaluation construction underlying these conventions.
This adapter does not establish their
full isotopy-invariance theorem.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing

universe u v u₁ v₁

namespace TauCeti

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

/-- The interpreter evaluates a formal word using the underlying native rigid evaluator. -/
theorem ribbonEvaluation_obj_wordObject (I : S.couponSignature.Interpretation C)
    (a : List (RibbonPort S.Color)) :
    I.ribbonEvaluation.obj (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid) =
      RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) (S.wordObject a) :=
  DualitySignature.FreeRigid.lift_obj (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap _

/-- The empty word evaluates to the native tensor unit. -/
@[simp] theorem ribbonEvaluation_obj_nil (I : S.couponSignature.Interpretation C) :
    I.ribbonEvaluation.obj (⟨S.wordObject []⟩ : S.toDualitySignature.FreeRigid) = 𝟙_ C := by
  dsimp only [ribbonEvaluation]
  rw [S.wordObjectObj_nil]
  exact DualitySignature.FreeRigid.lift_obj_tensorUnit (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap

/-- A singleton evaluates its one oriented port, without an extra terminal unit. -/
@[simp] theorem ribbonEvaluation_obj_singleton (I : S.couponSignature.Interpretation C)
    (p : RibbonPort S.Color) :
    I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid) =
      RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) p.object := by
  rw [I.ribbonEvaluation_obj_wordObject, S.wordObject_singleton]

/-- A longer word preserves its head and its entire ordered tail under the native tensor map. -/
@[simp] theorem ribbonEvaluation_obj_cons_cons (I : S.couponSignature.Interpretation C)
    (p q : RibbonPort S.Color) (a : List (RibbonPort S.Color)) :
    I.ribbonEvaluation.obj (⟨S.wordObject (p :: q :: a)⟩ : S.toDualitySignature.FreeRigid) =
      I.ribbonEvaluation.obj (⟨p.object⟩ : S.toDualitySignature.FreeRigid) ⊗
        I.ribbonEvaluation.obj (⟨S.wordObject (q :: a)⟩ : S.toDualitySignature.FreeRigid) := by
  dsimp only [ribbonEvaluation]
  rw [S.wordObjectObj_cons_cons]
  exact DualitySignature.FreeRigid.lift_obj_tensor (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap _ _

/-- A forward singleton evaluates to its given colour object. -/
@[simp] theorem ribbonEvaluation_obj_forward (I : S.couponSignature.Interpretation C)
    (c : S.Color) :
    I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.forward c]⟩ :
      S.toDualitySignature.FreeRigid) = I.obj c := by
  dsimp only [ribbonEvaluation]
  rw [S.wordObjectObj_forward]
  exact DualitySignature.FreeRigid.lift_obj_of (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap c

/-- A backward singleton evaluates to the chosen right dual of its given colour object. -/
@[simp] theorem ribbonEvaluation_obj_backward (I : S.couponSignature.Interpretation C)
    (c : S.Color) :
    I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.backward c]⟩ :
      S.toDualitySignature.FreeRigid) = (I.obj c)ᘁ := by
  dsimp only [ribbonEvaluation]
  rw [S.wordObjectObj_backward]
  rw [DualitySignature.FreeRigid.lift_obj_rightDual,
    DualitySignature.FreeRigid.lift_obj_of]

/-- The ordered forward/backward pair evaluates to the same ordered tensor product. -/
@[simp] theorem ribbonEvaluation_obj_forward_backward
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.forward c, RibbonPort.backward c]⟩ :
      S.toDualitySignature.FreeRigid) = I.obj c ⊗ (I.obj c)ᘁ := by
  dsimp only [ribbonEvaluation]
  rw [S.wordObjectObj_forward_backward, DualitySignature.FreeRigid.lift_obj_tensor,
    DualitySignature.FreeRigid.lift_obj_rightDual, DualitySignature.FreeRigid.lift_obj_of]

/-- The backward/forward pair keeps the reversed ordered tensor product. -/
@[simp] theorem ribbonEvaluation_obj_backward_forward
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.backward c, RibbonPort.forward c]⟩ :
      S.toDualitySignature.FreeRigid) = (I.obj c)ᘁ ⊗ I.obj c := by
  dsimp only [ribbonEvaluation]
  rw [S.wordObjectObj_backward_forward, DualitySignature.FreeRigid.lift_obj_tensor,
    DualitySignature.FreeRigid.lift_obj_rightDual, DualitySignature.FreeRigid.lift_obj_of]

/-- The positive pivotal coupon has this evaluated source boundary. -/
@[simp] theorem ribbonEvaluation_obj_pivotal_positive_source
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.obj
      (⟨(RibbonSignature.Generator.pivotal (S := S) true c).sourceObject⟩ :
        S.toDualitySignature.FreeRigid) = I.obj c := by
  dsimp only [ribbonEvaluation]
  rw [S.pivotal_source_positive c]
  exact DualitySignature.FreeRigid.lift_obj_of (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap c

/-- The positive pivotal coupon has this evaluated target boundary. -/
@[simp] theorem ribbonEvaluation_obj_pivotal_positive_target
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.obj
      (⟨(RibbonSignature.Generator.pivotal (S := S) true c).targetObject⟩ :
        S.toDualitySignature.FreeRigid) = ((I.obj c)ᘁ)ᘁ := by
  dsimp only [ribbonEvaluation]
  rw [S.pivotal_target_positive c]
  rw [DualitySignature.FreeRigid.lift_obj_rightDual,
    DualitySignature.FreeRigid.lift_obj_rightDual, DualitySignature.FreeRigid.lift_obj_of]

/-- The negative pivotal coupon has this evaluated source boundary. -/
@[simp] theorem ribbonEvaluation_obj_pivotal_negative_source
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.obj
      (⟨(RibbonSignature.Generator.pivotal (S := S) false c).sourceObject⟩ :
        S.toDualitySignature.FreeRigid) = ((I.obj c)ᘁ)ᘁ := by
  dsimp only [ribbonEvaluation]
  rw [S.pivotal_source_negative c]
  rw [DualitySignature.FreeRigid.lift_obj_rightDual,
    DualitySignature.FreeRigid.lift_obj_rightDual, DualitySignature.FreeRigid.lift_obj_of]

/-- The negative pivotal coupon has this evaluated target boundary. -/
@[simp] theorem ribbonEvaluation_obj_pivotal_negative_target
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.obj
      (⟨(RibbonSignature.Generator.pivotal (S := S) false c).targetObject⟩ :
        S.toDualitySignature.FreeRigid) = I.obj c := by
  dsimp only [ribbonEvaluation]
  rw [S.pivotal_target_negative c]
  exact DualitySignature.FreeRigid.lift_obj_of (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap c

/-- The positive pivotal source coupon evaluates to the actual pivotal comparison. -/
@[simp] theorem ribbonEvaluation_map_pivotal_positive
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.map (S.pivotal true c) =
      eqToHom (I.ribbonEvaluation_obj_pivotal_positive_source c) ≫
        (pivotalIsoApp (I.obj c)).hom ≫
          eqToHom (I.ribbonEvaluation_obj_pivotal_positive_target c).symm := by
  apply (conj_eqToHom_iff_heq _ _
    (I.ribbonEvaluation_obj_pivotal_positive_source c)
    (I.ribbonEvaluation_obj_pivotal_positive_target c)).2
  dsimp only [ribbonEvaluation]
  rw [S.pivotal_eq]
  have h := DualitySignature.FreeRigid.lift_map_coupon (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap
    (RibbonSignature.Generator.pivotal true c)
  simp only [ribbonGeneratorMap] at h
  exact heq_of_eq h

/-- The negative pivotal source coupon evaluates to the actual pivotal comparison. -/
@[simp] theorem ribbonEvaluation_map_pivotal_negative
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.map (S.pivotal false c) =
      eqToHom (I.ribbonEvaluation_obj_pivotal_negative_source c) ≫
        (pivotalIsoApp (I.obj c)).inv ≫
          eqToHom (I.ribbonEvaluation_obj_pivotal_negative_target c).symm := by
  apply (conj_eqToHom_iff_heq _ _
    (I.ribbonEvaluation_obj_pivotal_negative_source c)
    (I.ribbonEvaluation_obj_pivotal_negative_target c)).2
  dsimp only [ribbonEvaluation]
  rw [S.pivotal_eq]
  have h := DualitySignature.FreeRigid.lift_map_coupon (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap
    (RibbonSignature.Generator.pivotal false c)
  simp only [ribbonGeneratorMap] at h
  exact heq_of_eq h

/-- The nil concatenation hom evaluates to the native left unitor
with its explicit complete-word tensor boundary. -/
@[simp] theorem ribbonEvaluation_map_wordAppendIso_nil_hom
    (I : S.couponSignature.Interpretation C) (b : List (RibbonPort S.Color)) :
    let F := I.ribbonEvaluation
    let B : S.toDualitySignature.FreeRigid := ⟨S.wordObject b⟩
    let e := (DualitySignature.FreeRigid.lift_obj_tensor (S := S.toDualitySignature)
      (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap ⟨S.wordObject []⟩ B).trans
        (congrArg (fun Z => Z ⊗ F.obj B) I.ribbonEvaluation_obj_nil)
    F.map (S.wordAppendIso [] b).hom = (λ_ (F.obj B)).inv ≫ eqToHom e.symm := by
  let F : S.toDualitySignature.FreeRigid ⥤ C := DualitySignature.FreeRigid.lift
    (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
    I.ribbonGeneratorMap
  let B : S.toDualitySignature.FreeRigid := ⟨S.wordObject b⟩
  let e := (DualitySignature.FreeRigid.lift_obj_tensor (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap ⟨S.wordObject []⟩ B).trans
      (congrArg (fun Z => Z ⊗ F.obj B) I.ribbonEvaluation_obj_nil)
  -- Retain the full functor-image boundary while reusing the native structural map equation.
  change F.map (S.wordAppendIso [] b).hom = (λ_ (F.obj B)).inv ≫ eqToHom e.symm
  have hs := congrArg (fun i => F.map i.hom) (S.wordAppendIso_nil b)
  have hn := DualitySignature.FreeRigid.lift_map_leftUnitor_inv
    (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
      I.ribbonGeneratorMap B
  have hc : (λ_ (F.obj B)).inv ≫ eqToHom e.symm = (λ_ (F.obj B)).inv := by
    exact eq_of_heq (comp_eqToHom_heq _ e.symm)
  exact hs.trans (hn.trans hc.symm)

/-- The nil concatenation inv evaluates to the native left unitor
with its explicit complete-word tensor boundary. -/
@[simp] theorem ribbonEvaluation_map_wordAppendIso_nil_inv
    (I : S.couponSignature.Interpretation C) (b : List (RibbonPort S.Color)) :
    let F := I.ribbonEvaluation
    let B : S.toDualitySignature.FreeRigid := ⟨S.wordObject b⟩
    let e := (DualitySignature.FreeRigid.lift_obj_tensor (S := S.toDualitySignature)
      (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap ⟨S.wordObject []⟩ B).trans
        (congrArg (fun Z => Z ⊗ F.obj B) I.ribbonEvaluation_obj_nil)
    F.map (S.wordAppendIso [] b).inv = eqToHom e ≫ (λ_ (F.obj B)).hom := by
  let F : S.toDualitySignature.FreeRigid ⥤ C := DualitySignature.FreeRigid.lift
    (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
    I.ribbonGeneratorMap
  let B : S.toDualitySignature.FreeRigid := ⟨S.wordObject b⟩
  let e := (DualitySignature.FreeRigid.lift_obj_tensor (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap ⟨S.wordObject []⟩ B).trans
      (congrArg (fun Z => Z ⊗ F.obj B) I.ribbonEvaluation_obj_nil)
  -- Retain the full functor-image boundary while reusing the native structural map equation.
  change F.map (S.wordAppendIso [] b).inv = eqToHom e ≫ (λ_ (F.obj B)).hom
  have hs := congrArg (fun i => F.map i.inv) (S.wordAppendIso_nil b)
  have hn := DualitySignature.FreeRigid.lift_map_leftUnitor_hom
    (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
      I.ribbonGeneratorMap B
  have hc : eqToHom e ≫ (λ_ (F.obj B)).hom = (λ_ (F.obj B)).hom := by
    exact eq_of_heq (eqToHom_comp_heq _ e)
  exact hs.trans (hn.trans hc.symm)

/-- The singleton nil concatenation hom evaluates to the native right unitor
with its explicit complete-word tensor boundary. -/
@[simp] theorem ribbonEvaluation_map_wordAppendIso_singleton_nil_hom
    (I : S.couponSignature.Interpretation C) (p : RibbonPort S.Color) :
    let F := I.ribbonEvaluation
    let B : S.toDualitySignature.FreeRigid := ⟨p.object⟩
    let e := (DualitySignature.FreeRigid.lift_obj_tensor (S := S.toDualitySignature)
      (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap B ⟨S.wordObject []⟩).trans
        (congrArg (fun Z => F.obj B ⊗ Z) I.ribbonEvaluation_obj_nil)
    F.map (S.wordAppendIso [p] []).hom = (ρ_ (F.obj B)).inv ≫ eqToHom e.symm := by
  let F : S.toDualitySignature.FreeRigid ⥤ C := DualitySignature.FreeRigid.lift
    (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
    I.ribbonGeneratorMap
  let B : S.toDualitySignature.FreeRigid := ⟨p.object⟩
  let e := (DualitySignature.FreeRigid.lift_obj_tensor (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap B ⟨S.wordObject []⟩).trans
      (congrArg (fun Z => F.obj B ⊗ Z) I.ribbonEvaluation_obj_nil)
  -- Retain the full functor-image boundary while reusing the native structural map equation.
  change F.map (S.wordAppendIso [p] []).hom = (ρ_ (F.obj B)).inv ≫ eqToHom e.symm
  have hs := congrArg (fun i => F.map i.hom) (S.wordAppendIso_singleton_nil p)
  have hn := DualitySignature.FreeRigid.lift_map_rightUnitor_inv
    (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
      I.ribbonGeneratorMap B
  have hc : (ρ_ (F.obj B)).inv ≫ eqToHom e.symm = (ρ_ (F.obj B)).inv := by
    exact eq_of_heq (comp_eqToHom_heq _ e.symm)
  exact hs.trans (hn.trans hc.symm)

/-- The singleton nil concatenation inv evaluates to the native right unitor
with its explicit complete-word tensor boundary. -/
@[simp] theorem ribbonEvaluation_map_wordAppendIso_singleton_nil_inv
    (I : S.couponSignature.Interpretation C) (p : RibbonPort S.Color) :
    let F := I.ribbonEvaluation
    let B : S.toDualitySignature.FreeRigid := ⟨p.object⟩
    let e := (DualitySignature.FreeRigid.lift_obj_tensor (S := S.toDualitySignature)
      (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap B ⟨S.wordObject []⟩).trans
        (congrArg (fun Z => F.obj B ⊗ Z) I.ribbonEvaluation_obj_nil)
    F.map (S.wordAppendIso [p] []).inv = eqToHom e ≫ (ρ_ (F.obj B)).hom := by
  let F : S.toDualitySignature.FreeRigid ⥤ C := DualitySignature.FreeRigid.lift
    (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
    I.ribbonGeneratorMap
  let B : S.toDualitySignature.FreeRigid := ⟨p.object⟩
  let e := (DualitySignature.FreeRigid.lift_obj_tensor (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap B ⟨S.wordObject []⟩).trans
      (congrArg (fun Z => F.obj B ⊗ Z) I.ribbonEvaluation_obj_nil)
  -- Retain the full functor-image boundary while reusing the native structural map equation.
  change F.map (S.wordAppendIso [p] []).inv = eqToHom e ≫ (ρ_ (F.obj B)).hom
  have hs := congrArg (fun i => F.map i.inv) (S.wordAppendIso_singleton_nil p)
  have hn := DualitySignature.FreeRigid.lift_map_rightUnitor_hom
    (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
      I.ribbonGeneratorMap B
  have hc : eqToHom e ≫ (ρ_ (F.obj B)).hom = (ρ_ (F.obj B)).hom := by
    exact eq_of_heq (eqToHom_comp_heq _ e)
  exact hs.trans (hn.trans hc.symm)

/-- A singleton followed by a nonempty word has only its exact tensor-boundary transport. -/
@[simp] theorem ribbonEvaluation_map_wordAppendIso_singleton_cons_hom
    (I : S.couponSignature.Interpretation C) (p q : RibbonPort S.Color)
    (b : List (RibbonPort S.Color)) :
    let F := I.ribbonEvaluation
    let e := congrArg F.obj (S.wordObjectObj_cons_cons p q b)
    F.map (S.wordAppendIso [p] (q :: b)).hom = eqToHom e := by
  let F : S.toDualitySignature.FreeRigid ⥤ C := DualitySignature.FreeRigid.lift
    (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
    I.ribbonGeneratorMap
  let e := congrArg F.obj (S.wordObjectObj_cons_cons p q b)
  change F.map (S.wordAppendIso [p] (q :: b)).hom = eqToHom e
  have hs := congrArg (fun i => F.map i.hom) (S.wordAppendIso_singleton_cons p q b)
  have hn := F.map_id (⟨S.wordObject (p :: q :: b)⟩ : S.toDualitySignature.FreeRigid)
  have hc : 𝟙 (F.obj (⟨S.wordObject (p :: q :: b)⟩ : S.toDualitySignature.FreeRigid)) =
      eqToHom e := by
    exact eq_of_heq (eqToHom_heq_id_dom _ _ e).symm
  exact hs.trans (hn.trans hc)

/-- A singleton followed by a nonempty word has only its exact tensor-boundary transport. -/
@[simp] theorem ribbonEvaluation_map_wordAppendIso_singleton_cons_inv
    (I : S.couponSignature.Interpretation C) (p q : RibbonPort S.Color)
    (b : List (RibbonPort S.Color)) :
    let F := I.ribbonEvaluation
    let e := congrArg F.obj (S.wordObjectObj_cons_cons p q b)
    F.map (S.wordAppendIso [p] (q :: b)).inv = eqToHom e.symm := by
  let F : S.toDualitySignature.FreeRigid ⥤ C := DualitySignature.FreeRigid.lift
    (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
    I.ribbonGeneratorMap
  let e := congrArg F.obj (S.wordObjectObj_cons_cons p q b)
  change F.map (S.wordAppendIso [p] (q :: b)).inv = eqToHom e.symm
  have hs := congrArg (fun i => F.map i.inv) (S.wordAppendIso_singleton_cons p q b)
  have hn := F.map_id ((⟨p.object⟩ : S.toDualitySignature.FreeRigid) ⊗
    ⟨S.wordObject (q :: b)⟩ : S.toDualitySignature.FreeRigid)
  have hc : 𝟙 (F.obj ((⟨p.object⟩ : S.toDualitySignature.FreeRigid) ⊗
      ⟨S.wordObject (q :: b)⟩ : S.toDualitySignature.FreeRigid)) = eqToHom e.symm := by
    exact eq_of_heq (eqToHom_heq_id_dom _ _ e.symm).symm
  exact hs.trans (hn.trans hc)

/-- Recursive concatenation uses the same tail comparison and the target inverse associator.
The monoidal comparison maps retain both full functor-image tensor boundaries. -/
theorem ribbonEvaluation_map_wordAppendIso_cons_cons_hom
    (I : S.couponSignature.Interpretation C) (p q : RibbonPort S.Color)
    (a b : List (RibbonPort S.Color)) :
    let F := I.ribbonEvaluation
    let P : S.toDualitySignature.FreeRigid := ⟨p.object⟩
    let A : S.toDualitySignature.FreeRigid := ⟨S.wordObject (q :: a)⟩
    let B : S.toDualitySignature.FreeRigid := ⟨S.wordObject b⟩
    let U : S.toDualitySignature.FreeRigid := ⟨S.wordObject ((q :: a) ++ b)⟩
    let es := S.wordObjectObj_cons_cons p q (a ++ b)
    let et := congrArg (fun Z => Z ⊗ B) (S.wordObjectObj_cons_cons p q a)
    F.map (S.wordAppendIso (p :: q :: a) b).hom =
      eqToHom (congrArg F.obj es) ≫ Functor.OplaxMonoidal.δ F P U ≫
        F.obj P ◁ (F.map (S.wordAppendIso (q :: a) b).hom ≫
          Functor.OplaxMonoidal.δ F A B) ≫
            (α_ (F.obj P) (F.obj A) (F.obj B)).inv ≫
              Functor.LaxMonoidal.μ F P A ▷ F.obj B ≫
                Functor.LaxMonoidal.μ F (P ⊗ A) B ≫ eqToHom (congrArg F.obj et.symm) := by
  let F : S.toDualitySignature.FreeRigid ⥤ C := DualitySignature.FreeRigid.lift
    (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
    I.ribbonGeneratorMap
  let P : S.toDualitySignature.FreeRigid := ⟨p.object⟩
  let A : S.toDualitySignature.FreeRigid := ⟨S.wordObject (q :: a)⟩
  let B : S.toDualitySignature.FreeRigid := ⟨S.wordObject b⟩
  let U : S.toDualitySignature.FreeRigid := ⟨S.wordObject ((q :: a) ++ b)⟩
  let es := S.wordObjectObj_cons_cons p q (a ++ b)
  let et := congrArg (fun Z => Z ⊗ B) (S.wordObjectObj_cons_cons p q a)
  let k := (S.wordAppendIso (q :: a) b).hom
  have hs : (S.wordAppendIso (p :: q :: a) b).hom =
      eqToHom es ≫ P ◁ k ≫ (α_ P A B).inv ≫ eqToHom et.symm := by
    rw [← Category.assoc (P ◁ k)]
    apply (conj_eqToHom_iff_heq _ _ es et).2
    rw [S.wordAppendIso_cons_cons]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    rfl

  -- First map the complete source composite; the strong-monoidal laws supply the comparisons.
  rw [hs]
  simp only [Functor.map_comp, eqToHom_map]
  rw [Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator_inv]
  dsimp only [P, A, B, U, k]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]
  rfl

/-- The inverse recursive comparison has the reverse associator and the reverse tail order. -/
theorem ribbonEvaluation_map_wordAppendIso_cons_cons_inv
    (I : S.couponSignature.Interpretation C) (p q : RibbonPort S.Color)
    (a b : List (RibbonPort S.Color)) :
    let F := I.ribbonEvaluation
    let P : S.toDualitySignature.FreeRigid := ⟨p.object⟩
    let A : S.toDualitySignature.FreeRigid := ⟨S.wordObject (q :: a)⟩
    let B : S.toDualitySignature.FreeRigid := ⟨S.wordObject b⟩
    let U : S.toDualitySignature.FreeRigid := ⟨S.wordObject ((q :: a) ++ b)⟩
    let es := S.wordObjectObj_cons_cons p q (a ++ b)
    let et := congrArg (fun Z => Z ⊗ B) (S.wordObjectObj_cons_cons p q a)
    F.map (S.wordAppendIso (p :: q :: a) b).inv =
      eqToHom (congrArg F.obj et) ≫ Functor.OplaxMonoidal.δ F (P ⊗ A) B ≫
        Functor.OplaxMonoidal.δ F P A ▷ F.obj B ≫
          (α_ (F.obj P) (F.obj A) (F.obj B)).hom ≫
            F.obj P ◁ (Functor.LaxMonoidal.μ F A B ≫
              F.map (S.wordAppendIso (q :: a) b).inv) ≫
                Functor.LaxMonoidal.μ F P U ≫ eqToHom (congrArg F.obj es.symm) := by
  let F : S.toDualitySignature.FreeRigid ⥤ C := DualitySignature.FreeRigid.lift
    (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
    I.ribbonGeneratorMap
  let P : S.toDualitySignature.FreeRigid := ⟨p.object⟩
  let A : S.toDualitySignature.FreeRigid := ⟨S.wordObject (q :: a)⟩
  let B : S.toDualitySignature.FreeRigid := ⟨S.wordObject b⟩
  let U : S.toDualitySignature.FreeRigid := ⟨S.wordObject ((q :: a) ++ b)⟩
  let es := S.wordObjectObj_cons_cons p q (a ++ b)
  let et := congrArg (fun Z => Z ⊗ B) (S.wordObjectObj_cons_cons p q a)
  let k := (S.wordAppendIso (q :: a) b).inv
  have hs : (S.wordAppendIso (p :: q :: a) b).inv =
      eqToHom et ≫ (α_ P A B).hom ≫ P ◁ k ≫ eqToHom es.symm := by
    rw [← Category.assoc (α_ P A B).hom]
    apply (conj_eqToHom_iff_heq _ _ et es).2
    rw [S.wordAppendIso_cons_cons]
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
    rfl

  rw [hs]
  simp only [Functor.map_comp, eqToHom_map]
  rw [Functor.Monoidal.map_associator, Functor.Monoidal.map_whiskerLeft]
  dsimp only [P, A, B, U, k]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]

/-- Evaluate a whole source term between the full word objects. -/
def ribbonEval (I : S.couponSignature.Interpretation C) {a b : List (RibbonPort S.Color)}
    (f : S.Term a b) :
    RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) (S.wordObject a) ⟶
      RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) (S.wordObject b) :=
  I.ribbonEvaluation.map f

/-- Word evaluation is exactly the map of the native rigid interpreter. -/
theorem ribbonEval_eq_map (I : S.couponSignature.Interpretation C)
    {a b : List (RibbonPort S.Color)} (f : S.Term a b) :
    I.ribbonEval f = I.ribbonEvaluation.map f := by
  simp only [ribbonEval]
  rfl

/-- Evaluation preserves the identity of every complete source word. -/
@[simp] theorem ribbonEval_id (I : S.couponSignature.Interpretation C)
    (a : List (RibbonPort S.Color)) :
    I.ribbonEval (𝟙 (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid)) =
      𝟙 (I.ribbonEvaluation.obj (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid)) :=
  I.ribbonEvaluation.map_id _

/-- Evaluation preserves composition with its complete ordered intermediate word. -/
@[simp] theorem ribbonEval_comp (I : S.couponSignature.Interpretation C)
    {a b d : List (RibbonPort S.Color)} (f : S.Term a b) (g : S.Term b d) :
    I.ribbonEval (f ≫ g) = I.ribbonEval f ≫ I.ribbonEval g :=
  I.ribbonEvaluation.map_comp f g

/-- User coupons evaluate to their specified actual morphisms. -/
@[simp] theorem ribbonEval_coupon (I : S.couponSignature.Interpretation C) (g : S.Coupon) :
    I.ribbonEval (S.coupon g) = I.coupon g := by
  rw [I.ribbonEval_eq_map, S.coupon_eq]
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
  cases positive <;> rw [I.ribbonEval_eq_map, S.cross_eq] <;>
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
  cases positive <;> rw [I.ribbonEval_eq_map, S.twist_eq] <;>
    exact DualitySignature.FreeRigid.lift_map_coupon (S := S.toDualitySignature)
      (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap _

/-- Either crossing sign followed by the opposite sign evaluates to the identity. -/
@[simp] theorem ribbonEval_cross_comp_cross (I : S.couponSignature.Interpretation C)
    (positive : Bool) (p q : RibbonPort S.Color) :
    I.ribbonEval (S.cross positive p q ≫ S.cross (!positive) q p) =
      𝟙 (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c)
        (S.wordObject [p, q])) := by
  cases positive with
  | false =>
    rw [I.ribbonEval_comp, I.ribbonEval_cross, I.ribbonEval_cross]
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    simpa only [RibbonSignature.wordObject_cons_cons, RibbonSignature.wordObject_singleton,
      RigidObject.eval_tensor] using
      (β_ (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) q.object)
      (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) p.object)).inv_hom_id
  | true =>
    rw [I.ribbonEval_comp, I.ribbonEval_cross, I.ribbonEval_cross]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simpa only [RibbonSignature.wordObject_cons_cons, RibbonSignature.wordObject_singleton,
      RigidObject.eval_tensor] using
      (β_ (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) p.object)
      (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) q.object)).hom_inv_id

/-- Either twist sign followed by the opposite sign evaluates to the identity. -/
@[simp] theorem ribbonEval_twist_comp_twist (I : S.couponSignature.Interpretation C)
    (positive : Bool) (p : RibbonPort S.Color) :
    I.ribbonEval (S.twist positive p ≫ S.twist (!positive) p) =
      𝟙 (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c)
        (S.wordObject [p])) := by
  cases positive with
  | false =>
    rw [I.ribbonEval_comp, I.ribbonEval_twist, I.ribbonEval_twist]
    simpa only [RibbonSignature.wordObject_singleton, Iso.app_hom, Iso.app_inv,
      Functor.id_obj, Bool.not_false, Bool.false_eq_true, ↓reduceIte] using
      (BalancedCategory.twist.app (RigidObject.eval
        (fun c : S.toDualitySignature.Obj => I.obj c) p.object)).inv_hom_id
  | true =>
    rw [I.ribbonEval_comp, I.ribbonEval_twist, I.ribbonEval_twist]
    simpa only [RibbonSignature.wordObject_singleton, Iso.app_hom, Iso.app_inv,
      Functor.id_obj, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using
      (BalancedCategory.twist.app (RigidObject.eval
        (fun c : S.toDualitySignature.Obj => I.obj c) p.object)).hom_inv_id

/-- The common native image calculation for the complete source snake composite. -/
private theorem ribbonEvaluation_map_snake (I : S.couponSignature.Interpretation C)
    (X Y : S.toDualitySignature.FreeRigid)
    (u : 𝟙_ S.toDualitySignature.FreeRigid ⟶ X ⊗ Y)
    (v : Y ⊗ X ⟶ 𝟙_ S.toDualitySignature.FreeRigid) :
    let F := I.ribbonEvaluation
    let u₀ := eqToHom (DualitySignature.FreeRigid.lift_obj_tensorUnit
      (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
      I.ribbonGeneratorMap).symm ≫ F.map u ≫
        eqToHom (DualitySignature.FreeRigid.lift_obj_tensor
          (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
          I.ribbonGeneratorMap X Y)
    let v₀ := eqToHom (DualitySignature.FreeRigid.lift_obj_tensor
      (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
      I.ribbonGeneratorMap Y X).symm ≫ F.map v ≫
        eqToHom (DualitySignature.FreeRigid.lift_obj_tensorUnit
          (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
          I.ribbonGeneratorMap)
    F.map ((λ_ X).inv ≫ u ▷ X ≫ (α_ X Y X).hom ≫ X ◁ v ≫ (ρ_ X).hom) =
      (λ_ (F.obj X)).inv ≫ u₀ ▷ F.obj X ≫
        (α_ (F.obj X) (F.obj Y) (F.obj X)).hom ≫
          F.obj X ◁ v₀ ≫ (ρ_ (F.obj X)).hom := by
  dsimp only
  -- Expose only the local functor name; computation uses the native map and object APIs.
  dsimp only [ribbonEvaluation]
  simp only [Functor.map_comp]
  rw [DualitySignature.FreeRigid.lift_map_leftUnitor_inv,
    DualitySignature.FreeRigid.lift_map_whiskerRight,
    DualitySignature.FreeRigid.lift_map_associator_hom,
    DualitySignature.FreeRigid.lift_map_whiskerLeft,
    DualitySignature.FreeRigid.lift_map_rightUnitor_hom]
  have hu :
      eqToHom (DualitySignature.FreeRigid.lift_obj_tensorUnit
        (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
        I.ribbonGeneratorMap).symm ≫ I.ribbonEvaluation.map u ≫
          eqToHom (DualitySignature.FreeRigid.lift_obj_tensor
            (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
            I.ribbonGeneratorMap X Y) = I.ribbonEvaluation.map u := by
    exact eq_of_heq ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
  have hv :
      eqToHom (DualitySignature.FreeRigid.lift_obj_tensor
        (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
        I.ribbonGeneratorMap Y X).symm ≫ I.ribbonEvaluation.map v ≫
          eqToHom (DualitySignature.FreeRigid.lift_obj_tensorUnit
            (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
            I.ribbonGeneratorMap) = I.ribbonEvaluation.map v := by
    exact eq_of_heq ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
  dsimp only [ribbonEvaluation] at hu hv
  rw [hu, hv]
  rfl

/-- The forward cup is the chosen right coevaluation. -/
@[simp] theorem ribbonEval_cup_forward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.cup (RibbonPort.forward c)) =
      eqToHom I.ribbonEvaluation_obj_nil ≫ η_ (I.obj c) (I.obj c)ᘁ ≫
        eqToHom (I.ribbonEvaluation_obj_forward_backward c).symm := by
  rw [I.ribbonEval_eq_map]
  apply (conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_nil)
    (I.ribbonEvaluation_obj_forward_backward c)).2
  simp only [RibbonPort.flip_forward]
  rw [S.cup_forward]
  dsimp only [ribbonEvaluation]
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  have h := DualitySignature.FreeRigid.lift_map_coevaluation_rightDual
    (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
    I.ribbonGeneratorMap (DualitySignature.FreeRigid.of c)
  exact heq_of_eq h

/-- The backward cup is the coevaluation of the actual pivotal pairing. -/
@[simp] theorem ribbonEval_cup_backward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.cup (RibbonPort.backward c)) =
      eqToHom I.ribbonEvaluation_obj_nil ≫
        @coevaluation C _ _ (I.obj c)ᘁ (I.obj c) (pivotalExactPairing (I.obj c)) ≫
          eqToHom (I.ribbonEvaluation_obj_backward_forward c).symm := by
  let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
  let D : S.toDualitySignature.FreeRigid := Xᘁ
  let vp : Dᘁ ⟶ X := eqToHom (S.pivotal_source_negative c).symm ≫
    S.pivotal false c ≫ eqToHom (S.pivotal_target_negative c)
  have hp₀ : I.ribbonEvaluation.map (S.pivotal false c) =
      (pivotalIsoApp (I.obj c)).inv := by
    rw [S.pivotal_eq]
    have h := DualitySignature.FreeRigid.lift_map_coupon (S := S.toDualitySignature)
      (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap
      (RibbonSignature.Generator.pivotal false c)
    simp only [ribbonGeneratorMap] at h
    exact h
  have hp : I.ribbonEvaluation.map vp = (pivotalIsoApp (I.obj c)).inv := by
    dsimp only [vp]
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
    rw [hp₀]
    exact eq_of_heq ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
  dsimp only [vp, ribbonEvaluation] at hp
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map] at hp
  rw [I.ribbonEval_eq_map]
  apply (conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_nil)
    (I.ribbonEvaluation_obj_backward_forward c)).2
  simp only [RibbonPort.flip_backward]
  rw [S.cup_backward]
  dsimp only
  dsimp only [ribbonEvaluation]
  rw [pivotalExactPairing_coevaluation]
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rw [DualitySignature.FreeRigid.lift_map_coevaluation_rightDual,
    DualitySignature.FreeRigid.lift_map_whiskerLeft]
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
  rw [hp]
  rfl

/-- The forward cap is the evaluation of the actual pivotal pairing. -/
@[simp] theorem ribbonEval_cap_forward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.cap (RibbonPort.forward c)) =
      eqToHom (I.ribbonEvaluation_obj_forward_backward c) ≫
        @ExactPairing.evaluation C _ _ (I.obj c)ᘁ (I.obj c)
          (pivotalExactPairing (I.obj c)) ≫ eqToHom I.ribbonEvaluation_obj_nil.symm := by
  let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
  let D : S.toDualitySignature.FreeRigid := Xᘁ
  let vp : X ⟶ Dᘁ := eqToHom (S.pivotal_source_positive c).symm ≫
    S.pivotal true c ≫ eqToHom (S.pivotal_target_positive c)
  have hp₀ : I.ribbonEvaluation.map (S.pivotal true c) =
      (pivotalIsoApp (I.obj c)).hom := by
    rw [S.pivotal_eq]
    have h := DualitySignature.FreeRigid.lift_map_coupon (S := S.toDualitySignature)
      (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap
      (RibbonSignature.Generator.pivotal true c)
    simp only [ribbonGeneratorMap] at h
    exact h
  have hp : I.ribbonEvaluation.map vp = (pivotalIsoApp (I.obj c)).hom := by
    dsimp only [vp]
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
    rw [hp₀]
    exact eq_of_heq ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
  dsimp only [vp, ribbonEvaluation] at hp
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map] at hp
  rw [I.ribbonEval_eq_map]
  apply (conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_forward_backward c)
    (I.ribbonEvaluation_obj_nil)).2
  simp only [RibbonPort.flip_forward]
  rw [S.cap_forward]
  dsimp only
  dsimp only [ribbonEvaluation]
  rw [pivotalExactPairing_evaluation]
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rw [DualitySignature.FreeRigid.lift_map_evaluation_rightDual,
    DualitySignature.FreeRigid.lift_map_whiskerRight]
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
  rw [hp]
  rfl

/-- The backward cap is the chosen right evaluation. -/
@[simp] theorem ribbonEval_cap_backward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.cap (RibbonPort.backward c)) =
      eqToHom (I.ribbonEvaluation_obj_backward_forward c) ≫ ε_ (I.obj c) (I.obj c)ᘁ ≫
        eqToHom I.ribbonEvaluation_obj_nil.symm := by
  rw [I.ribbonEval_eq_map]
  apply (conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_backward_forward c)
    (I.ribbonEvaluation_obj_nil)).2
  simp only [RibbonPort.flip_backward]
  rw [S.cap_backward]
  dsimp only [ribbonEvaluation]
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  have h := DualitySignature.FreeRigid.lift_map_evaluation_rightDual
    (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
    I.ribbonGeneratorMap (DualitySignature.FreeRigid.of c)
  exact heq_of_eq h

/-- Mapping source-boundary transports preserves the actual morphism heterogeneously. -/
private theorem ribbonEvaluation_map_conj_heq (I : S.couponSignature.Interpretation C)
    {W X Y Z : S.toDualitySignature.FreeRigid} (p : W = X) (q : Y = Z) (f : X ⟶ Y) :
    I.ribbonEvaluation.map (eqToHom p ≫ f ≫ eqToHom q) ≍ I.ribbonEvaluation.map f := by
  cases p
  cases q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The common interpreted snake law for the actual chosen target exact pairing. -/
private theorem ribbonEvaluation_map_snake_eq_id (I : S.couponSignature.Interpretation C)
    (X Y : S.toDualitySignature.FreeRigid)
    [ExactPairing (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y)]
    (u : 𝟙_ S.toDualitySignature.FreeRigid ⟶ X ⊗ Y)
    (v : Y ⊗ X ⟶ 𝟙_ S.toDualitySignature.FreeRigid)
    (huM : I.ribbonEvaluation.map u ≍ η_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y))
    (hvM : I.ribbonEvaluation.map v ≍ ε_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y)) :
    I.ribbonEvaluation.map ((λ_ X).inv ≫ u ▷ X ≫ (α_ X Y X).hom ≫
      X ◁ v ≫ (ρ_ X).hom) = 𝟙 (I.ribbonEvaluation.obj X) := by
  have h := I.ribbonEvaluation_map_snake X Y u v
  dsimp only at h
  have hu : eqToHom (DualitySignature.FreeRigid.lift_obj_tensorUnit
      (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
      I.ribbonGeneratorMap).symm ≫ I.ribbonEvaluation.map u ≫
        eqToHom (DualitySignature.FreeRigid.lift_obj_tensor
          (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
          I.ribbonGeneratorMap X Y) = η_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y) := by
    exact eq_of_heq (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans huM)
  have hv : eqToHom (DualitySignature.FreeRigid.lift_obj_tensor
      (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
      I.ribbonGeneratorMap Y X).symm ≫ I.ribbonEvaluation.map v ≫
        eqToHom (DualitySignature.FreeRigid.lift_obj_tensorUnit
          (S := S.toDualitySignature) (fun c : S.toDualitySignature.Obj => I.obj c)
          I.ribbonGeneratorMap) = ε_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y) := by
    exact eq_of_heq (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans hvM)
  rw [hu, hv] at h
  have ht : (λ_ (I.ribbonEvaluation.obj X)).inv ≫
      η_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y) ▷ I.ribbonEvaluation.obj X ≫
        (α_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y) (I.ribbonEvaluation.obj X)).hom ≫
          I.ribbonEvaluation.obj X ◁ ε_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y) ≫
            (ρ_ (I.ribbonEvaluation.obj X)).hom = 𝟙 (I.ribbonEvaluation.obj X) := by
    simp only [ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  exact h.trans ht

/-- The actual forward snake evaluates to the identity, by the chosen right exact pairing. -/
-- Normalize target word computations before forming the typed categorical identity.
@[simp] theorem ribbonEval_snakeForward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.snakeForward c) =
      𝟙 (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.forward c]⟩ :
        S.toDualitySignature.FreeRigid)) := by
  let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
  let D : S.toDualitySignature.FreeRigid := Xᘁ
  let u : 𝟙_ S.toDualitySignature.FreeRigid ⟶ X ⊗ D :=
    eqToHom S.wordObjectObj_nil.symm ≫ S.cup (RibbonPort.forward c) ≫
      eqToHom (S.wordObjectObj_forward_backward c)
  let v : D ⊗ X ⟶ 𝟙_ S.toDualitySignature.FreeRigid :=
    eqToHom (S.wordObjectObj_backward_forward c).symm ≫ S.cap (RibbonPort.backward c) ≫
      eqToHom S.wordObjectObj_nil
  have hcup := I.ribbonEval_cup_forward c
  have hcap := I.ribbonEval_cap_backward c
  rw [I.ribbonEval_eq_map] at hcup hcap
  have huM : I.ribbonEvaluation.map u ≍ (η_ (I.obj c) (I.obj c)ᘁ) := by
    exact (I.ribbonEvaluation_map_conj_heq (S.wordObjectObj_nil.symm)
      (S.wordObjectObj_forward_backward c)
      (S.cup (RibbonPort.forward c))).trans
        ((conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_nil)
          (I.ribbonEvaluation_obj_forward_backward c)).1 hcup)
  have hvM : I.ribbonEvaluation.map v ≍ (ε_ (I.obj c) (I.obj c)ᘁ) := by
    exact (I.ribbonEvaluation_map_conj_heq ((S.wordObjectObj_backward_forward c).symm)
      (S.wordObjectObj_nil)
      (S.cap (RibbonPort.backward c))).trans
        ((conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_backward_forward c)
          (I.ribbonEvaluation_obj_nil)).1 hcap)
  let : ExactPairing (I.ribbonEvaluation.obj (DualitySignature.FreeRigid.of c :
    S.toDualitySignature.FreeRigid))
      (I.ribbonEvaluation.obj ((DualitySignature.FreeRigid.of c :
        S.toDualitySignature.FreeRigid)ᘁ)) :=
    inferInstanceAs (ExactPairing (I.obj c) (I.obj c)ᘁ)
  have hid := I.ribbonEvaluation_map_snake_eq_id X D u v huM hvM
  have hn : I.ribbonEvaluation.map (S.snakeForward c) =
      𝟙 (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.forward c]⟩ :
        S.toDualitySignature.FreeRigid)) := by
    rw [S.snakeForward_eq]
    dsimp only
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      eqToHom_map, eqToHom_map, hid]
    let e := congrArg I.ribbonEvaluation.obj (S.wordObjectObj_forward c)
    exact eq_of_heq
      (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
        ((eqToHom_heq_id_cod _ _ e).symm.trans (eqToHom_heq_id_dom _ _ e)))
  rw [I.ribbonEval_eq_map]
  exact hn

/-- The backward snake evaluates to the identity by the actual pivotal exact pairing. -/
-- The target boundary is the chosen right dual; no double dual is identified by definition.
@[simp] theorem ribbonEval_snakeBackward (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEval (S.snakeBackward c) =
      𝟙 (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.backward c]⟩ :
        S.toDualitySignature.FreeRigid)) := by
  let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
  let D : S.toDualitySignature.FreeRigid := Xᘁ
  let u : 𝟙_ S.toDualitySignature.FreeRigid ⟶ D ⊗ X :=
    eqToHom S.wordObjectObj_nil.symm ≫ S.cup (RibbonPort.backward c) ≫
      eqToHom (S.wordObjectObj_backward_forward c)
  let v : X ⊗ D ⟶ 𝟙_ S.toDualitySignature.FreeRigid :=
    eqToHom (S.wordObjectObj_forward_backward c).symm ≫ S.cap (RibbonPort.forward c) ≫
      eqToHom S.wordObjectObj_nil
  have hcup := I.ribbonEval_cup_backward c
  have hcap := I.ribbonEval_cap_forward c
  rw [I.ribbonEval_eq_map] at hcup hcap
  have huM : I.ribbonEvaluation.map u ≍ (@coevaluation C _ _ (I.obj c)ᘁ (I.obj c)
    (pivotalExactPairing (I.obj c))) := by
    exact (I.ribbonEvaluation_map_conj_heq (S.wordObjectObj_nil.symm)
      (S.wordObjectObj_backward_forward c)
      (S.cup (RibbonPort.backward c))).trans
        ((conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_nil)
          (I.ribbonEvaluation_obj_backward_forward c)).1 hcup)
  have hvM : I.ribbonEvaluation.map v ≍ (@ExactPairing.evaluation C _ _ (I.obj c)ᘁ (I.obj c)
    (pivotalExactPairing (I.obj c))) := by
    exact (I.ribbonEvaluation_map_conj_heq ((S.wordObjectObj_forward_backward c).symm)
      (S.wordObjectObj_nil)
      (S.cap (RibbonPort.forward c))).trans
        ((conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_forward_backward c)
          (I.ribbonEvaluation_obj_nil)).1 hcap)
  let : ExactPairing (I.ribbonEvaluation.obj ((DualitySignature.FreeRigid.of c :
    S.toDualitySignature.FreeRigid)ᘁ))
      (I.ribbonEvaluation.obj (DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)) :=
    pivotalExactPairing (I.obj c)
  have hid := I.ribbonEvaluation_map_snake_eq_id D X u v huM hvM
  have hn : I.ribbonEvaluation.map (S.snakeBackward c) =
      𝟙 (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.backward c]⟩ :
        S.toDualitySignature.FreeRigid)) := by
    rw [S.snakeBackward_eq]
    dsimp only
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      eqToHom_map, eqToHom_map, hid]
    let e := congrArg I.ribbonEvaluation.obj (S.wordObjectObj_backward c)
    exact eq_of_heq
      (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
        ((eqToHom_heq_id_cod _ _ e).symm.trans (eqToHom_heq_id_dom _ _ e)))
  rw [I.ribbonEval_eq_map]
  exact hn

/-- Inserting the backward snake in any whole source context preserves its evaluated morphism. -/
theorem ribbonEval_comp_snakeBackward_comp (I : S.couponSignature.Interpretation C) (c : S.Color)
    {a b : List (RibbonPort S.Color)}
    (f : S.Term a [RibbonPort.backward c]) (g : S.Term [RibbonPort.backward c] b) :
    I.ribbonEval (f ≫ S.snakeBackward c ≫ g) = I.ribbonEval (f ≫ g) := by
  rw [I.ribbonEval_eq_map, I.ribbonEval_eq_map]
  have hsnake := I.ribbonEval_snakeBackward c
  rw [I.ribbonEval_eq_map] at hsnake
  simp only [Functor.map_comp, hsnake, Category.id_comp]
  rfl

/-- The actual interpreter maps juxtaposition through its complete word-boundary comparisons. -/
theorem ribbonEvaluation_map_tensor (I : S.couponSignature.Interpretation C)
    {a b c d : List (RibbonPort S.Color)} (f : S.Term a b) (g : S.Term c d) :
    I.ribbonEvaluation.map (S.tensor f g) =
      I.ribbonEvaluation.map (S.wordAppendIso a c).hom ≫
        (I.ribbonEvaluation.map f ⊗ₘ I.ribbonEvaluation.map g) ≫
          I.ribbonEvaluation.map (S.wordAppendIso b d).inv := by
  rw [S.tensor_eq, Functor.map_comp, Functor.map_comp]
  exact congrArg (fun k => I.ribbonEvaluation.map (S.wordAppendIso a c).hom ≫ k ≫
    I.ribbonEvaluation.map (S.wordAppendIso b d).inv)
    (DualitySignature.FreeRigid.lift_map_tensorHom (S := S.toDualitySignature)
      (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap f g)

/-- The actual singleton juxtaposition, transported to the chosen colour tensor its right dual. -/
private theorem ribbonEvaluation_map_forward_tensor
    (I : S.couponSignature.Interpretation C) (c : S.Color)
    (f : S.Term [RibbonPort.forward c] [RibbonPort.forward c]) :
    eqToHom (I.ribbonEvaluation_obj_forward_backward c).symm ≫
      I.ribbonEvaluation.map (S.tensor f
        (𝟙 (⟨S.wordObject [RibbonPort.backward c]⟩ : S.toDualitySignature.FreeRigid))) ≫
          eqToHom (I.ribbonEvaluation_obj_forward_backward c) =
      (eqToHom (I.ribbonEvaluation_obj_forward c).symm ≫ I.ribbonEval f ≫
        eqToHom (I.ribbonEvaluation_obj_forward c)) ⊗ₘ 𝟙 (I.obj c)ᘁ := by
  have ht := I.ribbonEvaluation_map_tensor f
    (𝟙 (⟨S.wordObject [RibbonPort.backward c]⟩ : S.toDualitySignature.FreeRigid))
  rw [I.ribbonEvaluation_map_wordAppendIso_singleton_cons_hom,
    I.ribbonEvaluation_map_wordAppendIso_singleton_cons_inv, CategoryTheory.Functor.map_id] at ht
  let e := congrArg I.ribbonEvaluation.obj
    (S.wordObjectObj_cons_cons (RibbonPort.forward c) (RibbonPort.backward c) [])
  have hb : I.ribbonEvaluation.map (S.tensor f
      (𝟙 (⟨S.wordObject [RibbonPort.backward c]⟩ : S.toDualitySignature.FreeRigid))) ≍
      I.ribbonEvaluation.map f ⊗ₘ
        𝟙 (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.backward c]⟩ :
          S.toDualitySignature.FreeRigid)) := (conj_eqToHom_iff_heq _ _ e e).1 ht
  rw [I.ribbonEval_eq_map]
  have hf : eqToHom (I.ribbonEvaluation_obj_forward c).symm ≫
      I.ribbonEvaluation.map f ≫ eqToHom (I.ribbonEvaluation_obj_forward c) ≍
      I.ribbonEvaluation.map f :=
    (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  apply eq_of_heq
  apply ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
  apply hb.trans
  congr! 1
  exact eq_of_heq hf.symm

/-- The literal closure of any whole source endomorphism evaluates to its native right trace. -/
@[simp] theorem ribbonEval_closeRight (I : S.couponSignature.Interpretation C) (c : S.Color)
    (f : S.Term [RibbonPort.forward c] [RibbonPort.forward c]) :
    I.ribbonEval (S.closeRight c f) =
      eqToHom I.ribbonEvaluation_obj_nil ≫ rightTrace (I.ribbonEval f) ≫
        eqToHom I.ribbonEvaluation_obj_nil.symm := by
  let hf := I.ribbonEvaluation_obj_forward c
  let h0 := I.ribbonEvaluation_obj_nil
  let hp := I.ribbonEvaluation_obj_forward_backward c
  let f₀ : I.obj c ⟶ I.obj c := eqToHom hf.symm ≫ I.ribbonEvaluation.map f ≫ eqToHom hf
  let ctx := fun k : I.obj c ⊗ (I.obj c)ᘁ ⟶ I.obj c ⊗ (I.obj c)ᘁ =>
    eqToHom h0 ≫ (η_ (I.obj c) (I.obj c)ᘁ ≫ k ≫
      @ExactPairing.evaluation C _ _ (I.obj c)ᘁ (I.obj c)
        (pivotalExactPairing (I.obj c))) ≫ eqToHom h0.symm
  have hcup := I.ribbonEval_cup_forward c
  have hcap := I.ribbonEval_cap_forward c
  rw [I.ribbonEval_eq_map] at hcup hcap
  have ht := I.ribbonEvaluation_map_forward_tensor c f
  rw [I.ribbonEval_eq_map] at ht
  have htrace := rightTrace_conj (eqToIso hf) (I.ribbonEvaluation.map f)
  have hm : I.ribbonEvaluation.map (S.cup (RibbonPort.forward c) ≫
      S.tensor f (𝟙 (⟨S.wordObject [RibbonPort.backward c]⟩ : S.toDualitySignature.FreeRigid)) ≫
        S.cap (RibbonPort.forward c)) = I.ribbonEvaluation.map (S.cup (RibbonPort.forward c)) ≫
          I.ribbonEvaluation.map
            (S.tensor f (𝟙 (⟨S.wordObject [RibbonPort.backward c]⟩ :
              S.toDualitySignature.FreeRigid))) ≫
              I.ribbonEvaluation.map (S.cap (RibbonPort.forward c)) := by
    exact (I.ribbonEvaluation.map_comp _ _).trans
      (congrArg (fun k => I.ribbonEvaluation.map (S.cup (RibbonPort.forward c)) ≫ k)
        (I.ribbonEvaluation.map_comp _ _))
  have hn := congrArg
    (fun k : I.obj c ⊗ (I.obj c)ᘁ ⟶ I.obj c ⊗ (I.obj c)ᘁ =>
      η_ (I.obj c) (I.obj c)ᘁ ≫ k ≫
        @ExactPairing.evaluation C _ _ (I.obj c)ᘁ (I.obj c)
          (pivotalExactPairing (I.obj c))) (MonoidalCategory.tensorHom_id f₀ (I.obj c)ᘁ)
  have hn : I.ribbonEvaluation.map (S.closeRight c f) =
      eqToHom I.ribbonEvaluation_obj_nil ≫ rightTrace (I.ribbonEvaluation.map f) ≫
        eqToHom I.ribbonEvaluation_obj_nil.symm := by
    calc
      I.ribbonEvaluation.map (S.closeRight c f) = ctx (eqToHom hp.symm ≫
          I.ribbonEvaluation.map (S.tensor f
            (𝟙 (⟨S.wordObject [RibbonPort.backward c]⟩ : S.toDualitySignature.FreeRigid))) ≫
              eqToHom hp) := by
        rw [S.closeRight_eq]
        apply hm.trans
        exact (congrArg₂
          (fun (u : I.ribbonEvaluation.obj ⟨S.wordObject []⟩ ⟶
              I.ribbonEvaluation.obj ⟨S.wordObject [RibbonPort.forward c, RibbonPort.backward c]⟩)
            (v : I.ribbonEvaluation.obj ⟨S.wordObject [RibbonPort.forward c,
              RibbonPort.backward c]⟩ ⟶
              I.ribbonEvaluation.obj ⟨S.wordObject []⟩) =>
            u ≫ I.ribbonEvaluation.map (S.tensor f
              (𝟙 (⟨S.wordObject [RibbonPort.backward c]⟩ : S.toDualitySignature.FreeRigid))) ≫ v)
          hcup hcap).trans (by simp only [ctx, Category.assoc])
      _ = ctx (f₀ ⊗ₘ 𝟙 (I.obj c)ᘁ) := congrArg ctx ht
      _ = eqToHom h0 ≫ rightTrace f₀ ≫ eqToHom h0.symm :=
        congrArg (fun z : 𝟙_ C ⟶ 𝟙_ C => eqToHom h0 ≫ z ≫ eqToHom h0.symm)
          (hn.trans (rightTrace_def f₀).symm)
      _ = eqToHom h0 ≫ rightTrace (I.ribbonEvaluation.map f) ≫ eqToHom h0.symm :=
        congrArg (fun z : 𝟙_ C ⟶ 𝟙_ C => eqToHom h0 ≫ z ≫ eqToHom h0.symm) htrace
  rw [I.ribbonEval_eq_map, I.ribbonEval_eq_map]
  exact hn

omit [PivotalCategory C] in
/-- Ribbon dual compatibility, with the exact singleton boundary transports. -/
theorem ribbonEval_twist_rightDual [RibbonCategory C]
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    letI : PivotalCategory C := pivotalOfBalanced C
    I.ribbonEval (S.twist true (RibbonPort.backward c)) =
      eqToHom (I.ribbonEvaluation_obj_backward c) ≫
        (eqToHom (I.ribbonEvaluation_obj_forward c).symm ≫
          I.ribbonEval (S.twist true (RibbonPort.forward c)) ≫
            eqToHom (I.ribbonEvaluation_obj_forward c))ᘁ ≫
              eqToHom (I.ribbonEvaluation_obj_backward c).symm := by
  let : PivotalCategory C := pivotalOfBalanced C
  have hf : eqToHom (I.ribbonEvaluation_obj_forward c).symm ≫
      I.ribbonEval (S.twist true (RibbonPort.forward c)) ≫
        eqToHom (I.ribbonEvaluation_obj_forward c) =
      BalancedCategory.twist.hom.app (I.obj c) := by
    rw [I.ribbonEval_twist]
    simp only [↓reduceIte]
    exact eq_of_heq ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
  rw [hf]
  apply (conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_backward c)
    (I.ribbonEvaluation_obj_backward c)).2
  rw [I.ribbonEval_twist]
  simp only [↓reduceIte]
  exact heq_of_eq (RibbonCategory.twist_rightDual (I.obj c))

end

end DualitySignature.Interpretation

end TauCeti
