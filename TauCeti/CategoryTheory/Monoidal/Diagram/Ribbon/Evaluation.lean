/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.EqToHom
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
closure of every source endomorphism on either oriented port evaluates to the native right trace.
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

namespace RibbonPort

variable {Color : Type*} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategory C]

/-- Flipping a port gives a right dual of its interpreted object.
For a backward port this is the chosen pivotal isomorphism, not a definitional
identification of an object with its double dual. -/
noncomputable def evalFlipIso (fo : Color → C) : (p : RibbonPort Color) →
    RigidObject.eval fo p.flip.object ≅ (RigidObject.eval fo p.object)ᘁ
  | ⟨c, false⟩ => Iso.refl ((fo c)ᘁ)
  | ⟨c, true⟩ => pivotalIsoApp (fo c)

@[simp] theorem evalFlipIso_forward (fo : Color → C) (c : Color) :
    evalFlipIso fo (forward c) = Iso.refl ((fo c)ᘁ) := by
  simp only [forward, evalFlipIso]
  rfl

@[simp] theorem evalFlipIso_backward (fo : Color → C) (c : Color) :
    evalFlipIso fo (backward c) = pivotalIsoApp (fo c) := by
  simp only [backward, evalFlipIso]
  rfl

end RibbonPort

namespace DualitySignature.Interpretation

noncomputable section

variable {S : RibbonSignature} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RigidCategory C] [BraidedCategory C] [BalancedCategory C] [PivotalCategory C]

/-- Interpret every extra label by the specified target structure, alongside the actual coupons. -/
def ribbonGeneratorMap (I : S.couponSignature.Interpretation C) : (g : S.Generator) →
    RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) g.sourceObject ⟶
      RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) g.targetObject
  | .coupon g => I.coupon g
  | .cross true p q => (β_ (RigidObject.eval
    (fun c : S.toDualitySignature.Obj => I.obj c) p.object)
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
def ribbonEvaluation (I : S.couponSignature.Interpretation C) :
    S.toDualitySignature.FreeRigid ⥤ C :=
  DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap

/-- The interpreter is the native free rigid lift with the given generator images. -/
theorem ribbonEvaluation_def (I : S.couponSignature.Interpretation C) :
    I.ribbonEvaluation = DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
      (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap :=
  (rfl)

/-- The interpreter inherits the lift's strong monoidal structure. -/
instance ribbonEvaluationMonoidal (I : S.couponSignature.Interpretation C) :
    I.ribbonEvaluation.Monoidal := by
  exact inferInstanceAs ((DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap).Monoidal)

/-- The interpreter inherits the actual strong monoidal data of the native lift. -/
theorem ribbonEvaluation_monoidal_def (I : S.couponSignature.Interpretation C) :
    MonoidalFunctor.of I.ribbonEvaluation =
      MonoidalFunctor.of (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
        (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap) := by
  dsimp only [ribbonEvaluation,
    ribbonEvaluationMonoidal]
  rfl

/-- Every dependent monoidal datum of the interpreter agrees with that of the native lift.
This transports the chosen monoidal structure, not merely its underlying functor. -/
theorem ribbonEvaluation_monoidal_data_heq (I : S.couponSignature.Interpretation C)
    {P : MonoidalFunctor S.toDualitySignature.FreeRigid C → Sort*}
    (datum : (F : MonoidalFunctor S.toDualitySignature.FreeRigid C) → P F) :
    datum (MonoidalFunctor.of I.ribbonEvaluation) ≍
      datum (MonoidalFunctor.of (DualitySignature.FreeRigid.lift
        (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap)) := by
  exact Eq.rec (motive := fun G _ => datum (MonoidalFunctor.of I.ribbonEvaluation) ≍ datum G)
    HEq.rfl I.ribbonEvaluation_monoidal_def

/-- The interpreter preserves the native tensor object, with a public endpoint comparison. -/
theorem ribbonEvaluation_obj_tensor (I : S.couponSignature.Interpretation C)
    (X Y : S.toDualitySignature.FreeRigid) :
    I.ribbonEvaluation.obj (X ⊗ Y) = I.ribbonEvaluation.obj X ⊗ I.ribbonEvaluation.obj Y := by
  dsimp only [ribbonEvaluation]
  exact DualitySignature.FreeRigid.lift_obj_tensor (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap X Y

/-- The complete concatenated boundary evaluates through the actual source comparison
and the interpreter's tensor-object transport. -/
def ribbonEvaluation_wordAppendIso (I : S.couponSignature.Interpretation C)
    (a b : List (RibbonPort S.Color)) :
    I.ribbonEvaluation.obj (⟨S.wordObject (a ++ b)⟩ : S.toDualitySignature.FreeRigid) ≅
      I.ribbonEvaluation.obj (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid) ⊗
        I.ribbonEvaluation.obj (⟨S.wordObject b⟩ : S.toDualitySignature.FreeRigid) :=
  I.ribbonEvaluation.mapIso (S.wordAppendIso a b) ≪≫
    eqToIso (I.ribbonEvaluation_obj_tensor _ _)

/-- The interpreter's native tensor-unit object has a public endpoint comparison. -/
theorem ribbonEvaluation_obj_tensorUnit (I : S.couponSignature.Interpretation C) :
    I.ribbonEvaluation.obj (𝟙_ S.toDualitySignature.FreeRigid) = 𝟙_ C := by
  dsimp only [ribbonEvaluation]
  exact DualitySignature.FreeRigid.lift_obj_tensorUnit (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap

/-- The chosen inverse tensorator is the canonical tensor-object transport. -/
theorem ribbonEvaluation_δ (I : S.couponSignature.Interpretation C)
    (X Y : S.toDualitySignature.FreeRigid) :
    Functor.OplaxMonoidal.δ I.ribbonEvaluation X Y =
      eqToHom (I.ribbonEvaluation_obj_tensor X Y) := by
  have h : Functor.OplaxMonoidal.δ I.ribbonEvaluation X Y ≍
      Functor.OplaxMonoidal.δ (DualitySignature.FreeRigid.lift
        (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap) X Y :=
    I.ribbonEvaluation_monoidal_data_heq
      (fun F : MonoidalFunctor S.toDualitySignature.FreeRigid C =>
        Functor.OplaxMonoidal.δ F.toFunctor X Y)
  rw [DualitySignature.FreeRigid.lift_δ] at h
  have e := congrArg (fun F : S.toDualitySignature.FreeRigid ⥤ C => F.obj (X ⊗ Y))
    I.ribbonEvaluation_def
  have hid := (eqToHom_heq_id_cod _ _ e).symm.trans (eqToHom_heq_id_dom _ _ e)
  exact eq_of_heq ((h.trans hid).trans
    (eqToHom_heq_id_dom _ _ (I.ribbonEvaluation_obj_tensor X Y)).symm)

/-- The actual forward tensorator is the inverse of the already proved canonical cast.
This uses the chosen evaluator instance and native strong-monoidal cancellation. -/
theorem ribbonEvaluation_μ (I : S.couponSignature.Interpretation C)
    (X Y : S.toDualitySignature.FreeRigid) :
    CategoryTheory.Functor.LaxMonoidal.μ I.ribbonEvaluation X Y =
      eqToHom (I.ribbonEvaluation_obj_tensor X Y).symm := by
  apply (cancel_epi (CategoryTheory.Functor.OplaxMonoidal.δ I.ribbonEvaluation X Y)).1
  rw [CategoryTheory.Functor.Monoidal.δ_μ, DualitySignature.Interpretation.ribbonEvaluation_δ]
  simp only [eqToHom_trans, eqToHom_refl]

/-- Tensoring arbitrary word-typed morphisms evaluates through the complete source
concatenation comparison. Neither morphism is restricted to an identity or a coupon. -/
theorem ribbonEvaluation_map_tensor (I : S.couponSignature.Interpretation C)
    {a b c d : List (RibbonPort S.Color)} (f : S.Term a b) (g : S.Term c d) :
    I.ribbonEvaluation.map (S.tensor f g) =
      (I.ribbonEvaluation_wordAppendIso a c).hom ≫
        (I.ribbonEvaluation.map f ⊗ₘ I.ribbonEvaluation.map g) ≫
          (I.ribbonEvaluation_wordAppendIso b d).inv := by
  have ht : I.ribbonEvaluation.map (f ⊗ₘ g) =
      eqToHom (I.ribbonEvaluation_obj_tensor _ _) ≫
        (I.ribbonEvaluation.map f ⊗ₘ I.ribbonEvaluation.map g) ≫
          eqToHom (I.ribbonEvaluation_obj_tensor _ _).symm := by
    apply (cancel_mono (eqToHom (I.ribbonEvaluation_obj_tensor _ _))).1
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      I.ribbonEvaluation_δ] using
      (CategoryTheory.Functor.OplaxMonoidal.δ_natural I.ribbonEvaluation f g).symm
  rw [S.tensor_def, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ht]
  simp only [ribbonEvaluation_wordAppendIso, Iso.trans_hom, Iso.trans_inv,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv, Category.assoc]
  rfl

/-- The native word comparison has the identity image at the interpreted rigid object. -/
theorem ribbonEvaluation_mapWordIso_hom_heq (I : S.couponSignature.Interpretation C)
    (X : RigidObject S.toDualitySignature.Obj) :
    (DualitySignature.FreeRigid.mapWordIso I.ribbonEvaluation X).hom ≍
      𝟙 (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) X) := by
  have h : (DualitySignature.FreeRigid.mapWordIso I.ribbonEvaluation X).hom ≍
      (DualitySignature.FreeRigid.mapWordIso (DualitySignature.FreeRigid.lift
        (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap) X).hom :=
    I.ribbonEvaluation_monoidal_data_heq
      (fun F : MonoidalFunctor S.toDualitySignature.FreeRigid C =>
        (DualitySignature.FreeRigid.mapWordIso F.toFunctor X).hom)
  rw [DualitySignature.FreeRigid.mapWordIso_lift, Iso.refl_hom] at h
  exact h

/-- The interpreter evaluates any formal rigid object by the native rigid evaluator. -/
theorem ribbonEvaluation_obj_mk (I : S.couponSignature.Interpretation C)
    (X : RigidObject S.Color) :
    I.ribbonEvaluation.obj (⟨X⟩ : S.toDualitySignature.FreeRigid) =
      RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) X :=
  DualitySignature.FreeRigid.lift_obj (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap
      (⟨X⟩ : S.toDualitySignature.FreeRigid)

/-- A generating object evaluates to its assigned colour. -/
theorem ribbonEvaluation_obj_of (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.obj (DualitySignature.FreeRigid.of c) = I.obj c := by
  dsimp only [ribbonEvaluation]
  exact DualitySignature.FreeRigid.lift_obj_of (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap c

/-- The canonical evaluated-colour comparison, retaining the evaluator's object equality. -/
def evaluationColor (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.obj (DualitySignature.FreeRigid.of c) ≅ I.obj c :=
  eqToIso (I.ribbonEvaluation_obj_of c)

/-- The evaluated-colour comparison is the canonical equality isomorphism. -/
private theorem evaluationColor_def_aux (I : S.couponSignature.Interpretation C)
    (c : S.Color) : I.evaluationColor c = eqToIso (I.ribbonEvaluation_obj_of c) := rfl

/-- The evaluated-colour comparison is the canonical equality isomorphism. -/
theorem evaluationColor_def (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.evaluationColor c = eqToIso (I.ribbonEvaluation_obj_of c) :=
  evaluationColor_def_aux I c

/-- The chosen evaluator's native word comparison extends its single color iso. -/
theorem ribbonEvaluation_mapWordIso_trans_evalIso_evaluationColor
    (I : S.couponSignature.Interpretation C) (X : RigidObject S.Color) :
    DualitySignature.FreeRigid.mapWordIso I.ribbonEvaluation X ≪≫
      RigidObject.evalIso I.evaluationColor X = eqToIso (I.ribbonEvaluation_obj_mk X) := by
  let f : S.Color → C := fun c => I.ribbonEvaluation.obj (DualitySignature.FreeRigid.of c)
  let g : S.Color → C := fun c => I.obj c
  let h : ∀ c, f c = g c := fun c => I.ribbonEvaluation_obj_of c
  have hA := I.ribbonEvaluation_obj_mk X
  have hB : RigidObject.eval f X = RigidObject.eval g X :=
    congrArg (fun k : S.Color → C => RigidObject.eval k X) (funext h)
  have hevalEq : RigidObject.evalIso I.evaluationColor X = eqToIso hB := by
    have he : I.evaluationColor = (fun c => eqToIso (h c)) := by
      funext c
      exact I.evaluationColor_def c
    rw [he]
    exact RigidObject.evalIso_eqToIso h X
  have heval : (RigidObject.evalIso I.evaluationColor X).hom ≍
      𝟙 (RigidObject.eval g X) := by
    rw [hevalEq, eqToIso.hom]
    exact eqToHom_heq_id_cod _ _ hB
  have hword := ribbonEvaluation_mapWordIso_hom_heq I X
  have hcomp := heq_comp hA hB rfl hword heval
  have hcast : (DualitySignature.FreeRigid.mapWordIso I.ribbonEvaluation X).hom ≫
      (RigidObject.evalIso I.evaluationColor X).hom = eqToHom hA :=
    eq_of_heq ((hcomp.trans (heq_of_eq (Category.id_comp _))).trans
      (eqToHom_heq_id_cod _ _ hA).symm)
  apply Iso.ext
  exact (Iso.trans_hom _ _).trans (hcast.trans (eqToIso.hom hA).symm)

/-- The empty word evaluates to the native tensor unit. -/
theorem ribbonEvaluation_obj_nil (I : S.couponSignature.Interpretation C) :
    I.ribbonEvaluation.obj (⟨S.wordObject []⟩ : S.toDualitySignature.FreeRigid) = 𝟙_ C := by
  rw [S.mk_wordObject_nil]
  exact I.ribbonEvaluation_obj_tensorUnit

/-- A singleton evaluates its one oriented port, without an extra terminal unit. -/
theorem ribbonEvaluation_obj_singleton (I : S.couponSignature.Interpretation C)
    (p : RibbonPort S.Color) :
    I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid) =
      RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) p.object := by
  rw [I.ribbonEvaluation_obj_mk, S.wordObject_singleton]

/-- The singleton dual comparison retains the actual interpreted boundary casts. -/
def ribbonEvaluation_singletonDualIso (I : S.couponSignature.Interpretation C)
    (p : RibbonPort S.Color) :
    I.ribbonEvaluation.obj (⟨S.wordObject [p.flip]⟩ : S.toDualitySignature.FreeRigid) ≅
      (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))ᘁ :=
  eqToIso (I.ribbonEvaluation_obj_singleton p.flip) ≪≫
    RibbonPort.evalFlipIso (fun c : S.Color => I.obj c) p ≪≫
      eqToIso (congrArg (fun X : C => Xᘁ) (I.ribbonEvaluation_obj_singleton p).symm)

/-- A longer word preserves its head and its entire ordered tail under the native tensor map. -/
theorem ribbonEvaluation_obj_cons_cons (I : S.couponSignature.Interpretation C)
    (p q : RibbonPort S.Color) (a : List (RibbonPort S.Color)) :
    I.ribbonEvaluation.obj (⟨S.wordObject (p :: q :: a)⟩ : S.toDualitySignature.FreeRigid) =
      I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid) ⊗
        I.ribbonEvaluation.obj (⟨S.wordObject (q :: a)⟩ : S.toDualitySignature.FreeRigid) := by
  rw [S.wordObject_singleton, S.mk_wordObject_cons_cons]
  exact I.ribbonEvaluation_obj_tensor _ _

/-- The reversed, flipped word evaluates to a chosen right dual of the whole word.
Concatenation uses the actual evaluated source comparison, and the last comparison
transports the chosen dual across the whole-word tensor boundary. -/
def ribbonEvaluation_wordDualIso (I : S.couponSignature.Interpretation C) :
    (a : List (RibbonPort S.Color)) →
      I.ribbonEvaluation.obj (⟨S.wordObject (RibbonSignature.dualWord a)⟩ :
        S.toDualitySignature.FreeRigid) ≅
          (I.ribbonEvaluation.obj (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid))ᘁ
  | [] =>
      eqToIso I.ribbonEvaluation_obj_nil ≪≫
        (rightDualUnitIso C).symm ≪≫
          eqToIso (congrArg (fun X : C => Xᘁ) I.ribbonEvaluation_obj_nil.symm)
  | [p] => I.ribbonEvaluation_singletonDualIso p
  | p :: q :: a =>
      eqToIso (congrArg
        (fun w => I.ribbonEvaluation.obj
          (⟨S.wordObject w⟩ : S.toDualitySignature.FreeRigid))
        (RibbonSignature.dualWord_cons p (q :: a))) ≪≫
        I.ribbonEvaluation_wordAppendIso (RibbonSignature.dualWord (q :: a)) [p.flip] ≪≫
          tensorIso (ribbonEvaluation_wordDualIso I (q :: a))
            (I.ribbonEvaluation_singletonDualIso p) ≪≫
              (rightDualTensorIso
                (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))
                (I.ribbonEvaluation.obj
                  (⟨S.wordObject (q :: a)⟩ : S.toDualitySignature.FreeRigid))).symm ≪≫
                eqToIso (congrArg (fun X : C => Xᘁ)
                  (I.ribbonEvaluation_obj_cons_cons p q a).symm)

/-- A forward singleton evaluates to its given colour object. -/
theorem ribbonEvaluation_obj_forward (I : S.couponSignature.Interpretation C)
    (c : S.Color) :
    I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.forward c]⟩ :
      S.toDualitySignature.FreeRigid) = I.obj c := by
  rw [S.mk_wordObject_forward]
  exact I.ribbonEvaluation_obj_of c

/-- A backward singleton evaluates to the chosen right dual of its given colour object. -/
theorem ribbonEvaluation_obj_backward (I : S.couponSignature.Interpretation C)
    (c : S.Color) :
    I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.backward c]⟩ :
      S.toDualitySignature.FreeRigid) = (I.obj c)ᘁ := by
  dsimp only [ribbonEvaluation]
  rw [S.mk_wordObject_backward]
  rw [DualitySignature.FreeRigid.lift_obj_rightDual,
    DualitySignature.FreeRigid.lift_obj_of]

/-- The ordered forward/backward pair evaluates to the same ordered tensor product. -/
theorem ribbonEvaluation_obj_forward_backward
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.forward c, RibbonPort.backward c]⟩ :
      S.toDualitySignature.FreeRigid) = I.obj c ⊗ (I.obj c)ᘁ := by
  dsimp only [ribbonEvaluation]
  rw [S.mk_wordObject_forward_backward, DualitySignature.FreeRigid.lift_obj_tensor,
    DualitySignature.FreeRigid.lift_obj_rightDual, DualitySignature.FreeRigid.lift_obj_of]

/-- The backward/forward pair keeps the reversed ordered tensor product. -/
theorem ribbonEvaluation_obj_backward_forward
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.backward c, RibbonPort.forward c]⟩ :
      S.toDualitySignature.FreeRigid) = (I.obj c)ᘁ ⊗ I.obj c := by
  dsimp only [ribbonEvaluation]
  rw [S.mk_wordObject_backward_forward, DualitySignature.FreeRigid.lift_obj_tensor,
    DualitySignature.FreeRigid.lift_obj_rightDual, DualitySignature.FreeRigid.lift_obj_of]

/-- The formal double right dual evaluates to the chosen target double right dual. -/
theorem ribbonEvaluation_obj_of_rightDual_rightDual
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.obj
      (⟨(RigidObject.of c).rightDual.rightDual⟩ : S.toDualitySignature.FreeRigid) =
        ((I.obj c)ᘁ)ᘁ := by
  dsimp only [ribbonEvaluation]
  rw [S.mk_of_rightDual_rightDual, DualitySignature.FreeRigid.lift_obj_rightDual,
    DualitySignature.FreeRigid.lift_obj_rightDual, DualitySignature.FreeRigid.lift_obj_of]

/-- The positive pivotal source coupon evaluates to the actual pivotal comparison. -/
@[simp] theorem ribbonEvaluation_map_pivotal_positive
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.map (S.pivotal true c) =
      eqToHom (I.ribbonEvaluation_obj_forward c) ≫
        (pivotalIsoApp (I.obj c)).hom ≫
          eqToHom (I.ribbonEvaluation_obj_of_rightDual_rightDual c).symm := by
  apply (conj_eqToHom_iff_heq _ _
    (I.ribbonEvaluation_obj_forward c)
    (I.ribbonEvaluation_obj_of_rightDual_rightDual c)).2
  dsimp only [ribbonEvaluation]
  rw [S.pivotal_def]
  have h := DualitySignature.FreeRigid.lift_map_coupon (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap
    (RibbonSignature.Generator.pivotal true c)
  simp only [ribbonGeneratorMap] at h
  exact heq_of_eq h

/-- The negative pivotal source coupon evaluates to the actual pivotal comparison. -/
@[simp] theorem ribbonEvaluation_map_pivotal_negative
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.map (S.pivotal false c) =
      eqToHom (I.ribbonEvaluation_obj_of_rightDual_rightDual c) ≫
        (pivotalIsoApp (I.obj c)).inv ≫
          eqToHom (I.ribbonEvaluation_obj_forward c).symm := by
  apply (conj_eqToHom_iff_heq _ _
    (I.ribbonEvaluation_obj_of_rightDual_rightDual c)
    (I.ribbonEvaluation_obj_forward c)).2
  dsimp only [ribbonEvaluation]
  rw [S.pivotal_def]
  have h := DualitySignature.FreeRigid.lift_map_coupon (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap
    (RibbonSignature.Generator.pivotal false c)
  simp only [ribbonGeneratorMap] at h
  exact heq_of_eq h

/-- A singleton followed by a nonempty word has only its exact tensor-boundary transport. -/
theorem ribbonEvaluation_map_wordAppendIso_singleton_cons_hom
    (I : S.couponSignature.Interpretation C) (p q : RibbonPort S.Color)
    (b : List (RibbonPort S.Color)) :
    (I.ribbonEvaluation).map (S.wordAppendIso [p] (q :: b)).hom = eqToHom (congrArg
      (I.ribbonEvaluation).obj
      (S.mk_wordObject_cons_cons p q b)) := by
  have hs := congrArg (fun i => I.ribbonEvaluation.map i.hom)
    (S.wordAppendIso_singleton_cons p q b)
  exact hs.trans ((I.ribbonEvaluation.map_id _).trans
    (eq_of_heq (eqToHom_heq_id_dom _ _
      (congrArg I.ribbonEvaluation.obj (S.mk_wordObject_cons_cons p q b))).symm))

/-- A singleton followed by a nonempty word has only its exact tensor-boundary transport. -/
theorem ribbonEvaluation_map_wordAppendIso_singleton_cons_inv
    (I : S.couponSignature.Interpretation C) (p q : RibbonPort S.Color)
    (b : List (RibbonPort S.Color)) :
    (I.ribbonEvaluation).map (S.wordAppendIso [p] (q :: b)).inv = eqToHom (congrArg
      (I.ribbonEvaluation).obj
      (S.mk_wordObject_cons_cons p q b)).symm := by
  have hs := congrArg (fun i => I.ribbonEvaluation.map i.inv)
    (S.wordAppendIso_singleton_cons p q b)
  exact hs.trans ((I.ribbonEvaluation.map_id _).trans
    (eq_of_heq (eqToHom_heq_id_dom _ _
      (congrArg I.ribbonEvaluation.obj (S.mk_wordObject_cons_cons p q b)).symm).symm))

/-- User coupons evaluate to their specified actual morphisms. -/
@[simp] theorem ribbonEvaluation_map_coupon
    (I : S.couponSignature.Interpretation C) (g : S.Coupon) :
    I.ribbonEvaluation.map (S.coupon g) =
      eqToHom (I.ribbonEvaluation_obj_mk (S.wordObject (S.source g))) ≫ I.coupon g ≫
        eqToHom (I.ribbonEvaluation_obj_mk (S.wordObject (S.target g))).symm := by
  apply (conj_eqToHom_iff_heq _ _
    (I.ribbonEvaluation_obj_mk (S.wordObject (S.source g)))
    (I.ribbonEvaluation_obj_mk (S.wordObject (S.target g)))).2
  dsimp only [ribbonEvaluation]
  rw [S.coupon_def]
  exact heq_of_eq (DualitySignature.FreeRigid.lift_map_coupon (S := S.toDualitySignature)
    (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap
    (RibbonSignature.Generator.coupon g))

/-- Both crossing signs preserve the typed endpoints, using the inverse of the reversed braid. -/
@[simp] theorem ribbonEvaluation_map_cross (I : S.couponSignature.Interpretation C)
    (positive : Bool) (p q : RibbonPort S.Color) :
    I.ribbonEvaluation.map (S.cross positive p q) =
      eqToHom ((I.ribbonEvaluation_obj_cons_cons p q []).trans
        (congrArg₂ (fun A B : C => A ⊗ B)
          (I.ribbonEvaluation_obj_singleton p) (I.ribbonEvaluation_obj_singleton q))) ≫
        (if positive then
          (β_ (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) p.object)
            (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) q.object)).hom
         else
          (β_ (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) q.object)
            (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) p.object)).inv) ≫
        eqToHom ((I.ribbonEvaluation_obj_cons_cons q p []).trans
        (congrArg₂ (fun A B : C => A ⊗ B)
          (I.ribbonEvaluation_obj_singleton q) (I.ribbonEvaluation_obj_singleton p))).symm := by
  apply (conj_eqToHom_iff_heq _ _ ((I.ribbonEvaluation_obj_cons_cons p q []).trans
        (congrArg₂ (fun A B : C => A ⊗ B)
          (I.ribbonEvaluation_obj_singleton p) (I.ribbonEvaluation_obj_singleton q)))
            ((I.ribbonEvaluation_obj_cons_cons q p []).trans
        (congrArg₂ (fun A B : C => A ⊗ B)
          (I.ribbonEvaluation_obj_singleton q) (I.ribbonEvaluation_obj_singleton p)))).2
  dsimp only [ribbonEvaluation]
  cases positive <;> rw [S.cross_def] <;>
    exact heq_of_eq (DualitySignature.FreeRigid.lift_map_coupon (S := S.toDualitySignature)
      (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap _)

/-- Twists evaluate to the specified twist and its inverse. -/
@[simp] theorem ribbonEvaluation_map_twist (I : S.couponSignature.Interpretation C)
    (positive : Bool) (p : RibbonPort S.Color) :
    I.ribbonEvaluation.map (S.twist positive p) =
      eqToHom (I.ribbonEvaluation_obj_singleton p) ≫
        (if positive then BalancedCategory.twist.hom.app (RigidObject.eval
          (fun c : S.toDualitySignature.Obj => I.obj c) p.object)
         else BalancedCategory.twist.inv.app (RigidObject.eval
          (fun c : S.toDualitySignature.Obj => I.obj c) p.object)) ≫
        eqToHom (I.ribbonEvaluation_obj_singleton p).symm := by
  apply (conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_singleton p)
    (I.ribbonEvaluation_obj_singleton p)).2
  dsimp only [ribbonEvaluation]
  cases positive <;> rw [S.twist_def] <;>
    exact heq_of_eq (DualitySignature.FreeRigid.lift_map_coupon (S := S.toDualitySignature)
      (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap _)

/-- Either crossing sign followed by the opposite sign evaluates to the identity. -/
theorem ribbonEvaluation_map_cross_comp_cross
    (I : S.couponSignature.Interpretation C) (positive : Bool) (p q : RibbonPort S.Color) :
    I.ribbonEvaluation.map (S.cross positive p q ≫ S.cross (!positive) q p) =
      𝟙 (I.ribbonEvaluation.obj
        (⟨S.wordObject [p, q]⟩ : S.toDualitySignature.FreeRigid)) := by
  cases positive <;>
    rw [CategoryTheory.Functor.map_comp, I.ribbonEvaluation_map_cross,
      I.ribbonEvaluation_map_cross] <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]

/-- Either twist sign followed by the opposite sign evaluates to the identity. -/
theorem ribbonEvaluation_map_twist_comp_twist
    (I : S.couponSignature.Interpretation C) (positive : Bool) (p : RibbonPort S.Color) :
    I.ribbonEvaluation.map (S.twist positive p ≫ S.twist (!positive) p) =
      𝟙 (I.ribbonEvaluation.obj
        (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid)) := by
  cases positive <;>
    rw [CategoryTheory.Functor.map_comp, I.ribbonEvaluation_map_twist,
      I.ribbonEvaluation_map_twist] <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc]

/-- The common native image calculation for the complete source snake composite. -/
private theorem ribbonEvaluation_map_snake (I : S.couponSignature.Interpretation C)
    (X Y : S.toDualitySignature.FreeRigid)
    (u : 𝟙_ S.toDualitySignature.FreeRigid ⟶ X ⊗ Y)
    (v : Y ⊗ X ⟶ 𝟙_ S.toDualitySignature.FreeRigid) :
    I.ribbonEvaluation.map
      ((λ_ X).inv ≫ u ▷ X ≫ (α_ X Y X).hom ≫ X ◁ v ≫ (ρ_ X).hom) =
        (λ_ (I.ribbonEvaluation.obj X)).inv ≫
          I.ribbonEvaluation.map u ▷ I.ribbonEvaluation.obj X ≫
            (α_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y)
              (I.ribbonEvaluation.obj X)).hom ≫
                I.ribbonEvaluation.obj X ◁ I.ribbonEvaluation.map v ≫
                  (ρ_ (I.ribbonEvaluation.obj X)).hom := by
  dsimp only [ribbonEvaluation]
  simp only [CategoryTheory.Functor.map_comp]
  rw [DualitySignature.FreeRigid.lift_map_leftUnitor_inv,
    DualitySignature.FreeRigid.lift_map_whiskerRight,
    DualitySignature.FreeRigid.lift_map_associator_hom,
    DualitySignature.FreeRigid.lift_map_whiskerLeft,
    DualitySignature.FreeRigid.lift_map_rightUnitor_hom]
  -- This chosen native lift evaluates tensor/unit objects by definition. After the native
  -- map equations, both sides are the same unit/associator/whiskering composite.
  rfl

/-- The native lift maps both transported pivotal composites to the chosen target pivotal maps. -/
private theorem ribbonEvaluation_lift_map_pivotal (I : S.couponSignature.Interpretation C)
    (c : S.Color) (positive : Bool) :
    match positive with
    | true =>
      (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
        (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap).map
          (eqToHom (S.mk_wordObject_forward c).symm ≫ S.pivotal true c ≫
            eqToHom (S.mk_of_rightDual_rightDual c)) = (pivotalIsoApp (I.obj c)).hom
    | false =>
      (DualitySignature.FreeRigid.lift (S := S.toDualitySignature)
        (fun c : S.toDualitySignature.Obj => I.obj c) I.ribbonGeneratorMap).map
          (eqToHom (S.mk_of_rightDual_rightDual c).symm ≫ S.pivotal false c ≫
            eqToHom (S.mk_wordObject_forward c)) = (pivotalIsoApp (I.obj c)).inv := by
  let O : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
  let Od : S.toDualitySignature.FreeRigid := Oᘁ
  let Odd : S.toDualitySignature.FreeRigid := Odᘁ
  cases positive <;> apply eq_of_heq
  · let v : Odd ⟶ O :=
      eqToHom (S.mk_of_rightDual_rightDual c).symm ≫ S.pivotal false c ≫
        eqToHom (S.mk_wordObject_forward c)
    refine (CategoryTheory.Functor.hcongr_hom I.ribbonEvaluation_def v).symm.trans ?_
    have hv : I.ribbonEvaluation.map v ≍ I.ribbonEvaluation.map (S.pivotal false c) :=
      CategoryTheory.Functor.map_heq I.ribbonEvaluation
        (S.mk_of_rightDual_rightDual c).symm (S.mk_wordObject_forward c).symm
        ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
    exact hv.trans ((conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_of_rightDual_rightDual c)
      (I.ribbonEvaluation_obj_forward c)).1 (I.ribbonEvaluation_map_pivotal_negative c))
  · let v : O ⟶ Odd :=
      eqToHom (S.mk_wordObject_forward c).symm ≫ S.pivotal true c ≫
        eqToHom (S.mk_of_rightDual_rightDual c)
    refine (CategoryTheory.Functor.hcongr_hom I.ribbonEvaluation_def v).symm.trans ?_
    have hv : I.ribbonEvaluation.map v ≍ I.ribbonEvaluation.map (S.pivotal true c) :=
      CategoryTheory.Functor.map_heq I.ribbonEvaluation
        (S.mk_wordObject_forward c).symm (S.mk_of_rightDual_rightDual c).symm
        ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
    exact hv.trans ((conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_forward c)
      (I.ribbonEvaluation_obj_of_rightDual_rightDual c)).1
        (I.ribbonEvaluation_map_pivotal_positive c))

/-- The forward cup is the chosen right coevaluation. -/
@[simp] theorem ribbonEvaluation_map_cup_forward (I : S.couponSignature.Interpretation C) (c :
  S.Color) :
    I.ribbonEvaluation.map (S.cup (RibbonPort.forward c)) =
      eqToHom I.ribbonEvaluation_obj_nil ≫ η_ (I.obj c) (I.obj c)ᘁ ≫
        eqToHom (I.ribbonEvaluation_obj_forward_backward c).symm := by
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
@[simp] theorem ribbonEvaluation_map_cup_backward (I : S.couponSignature.Interpretation C) (c :
  S.Color) :
    I.ribbonEvaluation.map (S.cup (RibbonPort.backward c)) =
      eqToHom I.ribbonEvaluation_obj_nil ≫
        @coevaluation C _ _ (I.obj c)ᘁ (I.obj c) (pivotalExactPairing (I.obj c)) ≫
          eqToHom (I.ribbonEvaluation_obj_backward_forward c).symm := by
  have hp := I.ribbonEvaluation_lift_map_pivotal c false
  dsimp only at hp
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map] at hp
  apply (conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_nil)
    (I.ribbonEvaluation_obj_backward_forward c)).2
  simp only [RibbonPort.flip_backward]
  rw [S.cup_backward]
  dsimp only [ribbonEvaluation]
  rw [pivotalExactPairing_coevaluation]
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rw [DualitySignature.FreeRigid.lift_map_coevaluation_rightDual,
    DualitySignature.FreeRigid.lift_map_whiskerLeft]
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
  rw [hp]
  simp only [DualitySignature.FreeRigid.lift_obj_tensor,
    DualitySignature.FreeRigid.lift_obj_rightDual, DualitySignature.FreeRigid.lift_obj_of]
  exact HEq.rfl

/-- The forward cap is the evaluation of the actual pivotal pairing. -/
@[simp] theorem ribbonEvaluation_map_cap_forward (I : S.couponSignature.Interpretation C) (c :
  S.Color) :
    I.ribbonEvaluation.map (S.cap (RibbonPort.forward c)) =
      eqToHom (I.ribbonEvaluation_obj_forward_backward c) ≫
        @ExactPairing.evaluation C _ _ (I.obj c)ᘁ (I.obj c)
          (pivotalExactPairing (I.obj c)) ≫ eqToHom I.ribbonEvaluation_obj_nil.symm := by
  have hp := I.ribbonEvaluation_lift_map_pivotal c true
  dsimp only at hp
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map] at hp
  apply (conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_forward_backward c)
    (I.ribbonEvaluation_obj_nil)).2
  simp only [RibbonPort.flip_forward]
  rw [S.cap_forward]
  dsimp only [ribbonEvaluation]
  rw [pivotalExactPairing_evaluation]
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rw [DualitySignature.FreeRigid.lift_map_evaluation_rightDual,
    DualitySignature.FreeRigid.lift_map_whiskerRight]
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
  rw [hp]
  simp only [DualitySignature.FreeRigid.lift_obj_tensor,
    DualitySignature.FreeRigid.lift_obj_rightDual, DualitySignature.FreeRigid.lift_obj_of]
  exact HEq.rfl

/-- The backward cap is the chosen right evaluation. -/
@[simp] theorem ribbonEvaluation_map_cap_backward (I : S.couponSignature.Interpretation C) (c :
  S.Color) :
    I.ribbonEvaluation.map (S.cap (RibbonPort.backward c)) =
      eqToHom (I.ribbonEvaluation_obj_backward_forward c) ≫ ε_ (I.obj c) (I.obj c)ᘁ ≫
        eqToHom I.ribbonEvaluation_obj_nil.symm := by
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

omit [BraidedCategory C] [BalancedCategory C] [PivotalCategory C] in
/-- Move a chosen-dual cup along explicit equalities of both boundary objects. -/
private theorem transport_dual_cup {X X' Y Y' : C} (hX : X = X') (hY : Y = Y')
    (e : Y' ≅ X'ᘁ) :
    η_ X Xᘁ ≫ X ◁
        (eqToIso hY ≪≫ e ≪≫ eqToIso (congrArg (fun Z : C => Zᘁ) hX.symm)).inv =
      η_ X' X'ᘁ ≫ X' ◁ e.inv ≫ eqToHom (congrArg₂ (· ⊗ ·) hX hY).symm := by
  cases hX
  cases hY
  simp [eqToIso]

omit [BraidedCategory C] [BalancedCategory C] in
/-- Move the pivotal cap along explicit equalities of both boundary objects. -/
private theorem transport_dual_cap {X X' Y Y' : C} (hX : X = X') (hY : Y = Y')
    (e : Y' ≅ X'ᘁ) :
    X ◁ (eqToIso hY ≪≫ e ≪≫ eqToIso (congrArg (fun Z : C => Zᘁ) hX.symm)).hom ≫
        @evaluation C _ _ Xᘁ X (pivotalExactPairing X) =
      eqToHom (congrArg₂ (· ⊗ ·) hX hY) ≫ X' ◁ e.hom ≫
        @evaluation C _ _ X'ᘁ X' (pivotalExactPairing X') := by
  cases hX
  cases hY
  simp [eqToIso]

/-- The evaluated singleton concatenation comparison is its complete boundary equality. -/
private theorem ribbonEvaluation_wordAppendIso_singleton_inv
    (I : S.couponSignature.Interpretation C) (p q : RibbonPort S.Color) :
    (I.ribbonEvaluation_wordAppendIso [p] [q]).inv =
      eqToHom (I.ribbonEvaluation_obj_cons_cons p q []).symm := by
  dsimp only [ribbonEvaluation_wordAppendIso]
  rw [Iso.trans_inv, CategoryTheory.Functor.mapIso_inv,
    I.ribbonEvaluation_map_wordAppendIso_singleton_cons_inv p q []]
  change eqToHom (I.ribbonEvaluation_obj_tensor _ _).symm ≫
      eqToHom (congrArg I.ribbonEvaluation.obj (S.mk_wordObject_cons_cons p q [])).symm = _
  rw [eqToHom_trans]
  rfl

/-- The forward singleton comparison has the same complete boundary equality. -/
private theorem ribbonEvaluation_wordAppendIso_singleton_hom
    (I : S.couponSignature.Interpretation C) (p q : RibbonPort S.Color) :
    (I.ribbonEvaluation_wordAppendIso [p] [q]).hom =
      eqToHom (I.ribbonEvaluation_obj_cons_cons p q []) := by
  dsimp only [ribbonEvaluation_wordAppendIso]
  rw [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    I.ribbonEvaluation_map_wordAppendIso_singleton_cons_hom p q []]
  change eqToHom (congrArg I.ribbonEvaluation.obj (S.mk_wordObject_cons_cons p q [])) ≫
      eqToHom (I.ribbonEvaluation_obj_tensor _ _) = _
  rw [eqToHom_trans]
  rfl

/-- The forward singleton cup retains the actual chosen-dual boundary. -/
private theorem ribbonEvaluation_map_cupWord_forward_dual
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.map (S.cupWord [RibbonPort.forward c]) =
      eqToHom I.ribbonEvaluation_obj_nil ≫
        η_ (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.forward c]⟩ :
        S.toDualitySignature.FreeRigid))
          (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.forward c]⟩ :
        S.toDualitySignature.FreeRigid))ᘁ ≫
        (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.forward c]⟩ :
        S.toDualitySignature.FreeRigid)) ◁
          (I.ribbonEvaluation_wordDualIso [RibbonPort.forward c]).inv ≫
        (I.ribbonEvaluation_wordAppendIso [RibbonPort.forward c] (RibbonSignature.dualWord
        [RibbonPort.forward c])).inv := by
  let X : C := I.ribbonEvaluation.obj
    (⟨S.wordObject [⟨c, false⟩]⟩ : S.toDualitySignature.FreeRigid)
  let Y : C := I.ribbonEvaluation.obj
    (⟨S.wordObject [⟨c, true⟩]⟩ : S.toDualitySignature.FreeRigid)
  let t : S.Term [] [⟨c, false⟩, ⟨c, true⟩] := S.cup ⟨c, false⟩
  let e : Y ≅ Xᘁ := I.ribbonEvaluation_singletonDualIso ⟨c, false⟩
  have hx : X = I.obj c := by
    convert I.ribbonEvaluation_obj_forward c using 1; rfl
  have hy : Y = (I.obj c)ᘁ := by
    convert I.ribbonEvaluation_obj_backward c using 1; rfl
  have hb : I.ribbonEvaluation.obj (⟨S.wordObject [⟨c, false⟩, ⟨c, true⟩]⟩ :
      S.toDualitySignature.FreeRigid) = (I.obj c) ⊗ ((I.obj c)ᘁ) := by
    convert I.ribbonEvaluation_obj_forward_backward c using 1; rfl
  have hc : I.ribbonEvaluation.map t =
      eqToHom I.ribbonEvaluation_obj_nil ≫ η_ (I.obj c) (I.obj c)ᘁ ≫ eqToHom hb.symm := by
    convert I.ribbonEvaluation_map_cup_forward c using 1; rfl
  have ht : η_ X Xᘁ ≫ X ◁ e.inv =
    η_ (I.obj c) (I.obj c)ᘁ ≫ eqToHom (congrArg₂ (· ⊗ ·)
      hx hy).symm := by
    have h := transport_dual_cup hx
        hy (Iso.refl ((I.obj c)ᘁ))
    simp only [Iso.refl_inv, whiskerLeft_id, Category.id_comp] at h
    convert h using 1; rfl
  rw [RibbonSignature.cupWord_singleton]
  dsimp only [ribbonEvaluation_wordDualIso, RibbonSignature.dualWord]
  change I.ribbonEvaluation.map t =
    eqToHom I.ribbonEvaluation_obj_nil ≫ η_ X Xᘁ ≫
      X ◁
        e.inv ≫ (I.ribbonEvaluation_wordAppendIso [⟨c, false⟩] [⟨c, true⟩]).inv
  rw [I.ribbonEvaluation_wordAppendIso_singleton_inv, hc]
  rw [reassoc_of% ht]
  simp only [eqToHom_trans]

/-- The backward singleton cup retains the actual chosen-dual boundary. -/
private theorem ribbonEvaluation_map_cupWord_backward_dual
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.map (S.cupWord [RibbonPort.backward c]) =
      eqToHom I.ribbonEvaluation_obj_nil ≫
        η_ (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.backward c]⟩ :
        S.toDualitySignature.FreeRigid))
          (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.backward c]⟩ :
        S.toDualitySignature.FreeRigid))ᘁ ≫
        (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.backward c]⟩ :
        S.toDualitySignature.FreeRigid)) ◁
          (I.ribbonEvaluation_wordDualIso [RibbonPort.backward c]).inv ≫
        (I.ribbonEvaluation_wordAppendIso [RibbonPort.backward c] (RibbonSignature.dualWord
        [RibbonPort.backward c])).inv := by
  let X : C := I.ribbonEvaluation.obj
    (⟨S.wordObject [⟨c, true⟩]⟩ : S.toDualitySignature.FreeRigid)
  let Y : C := I.ribbonEvaluation.obj
    (⟨S.wordObject [⟨c, false⟩]⟩ : S.toDualitySignature.FreeRigid)
  let t : S.Term [] [⟨c, true⟩, ⟨c, false⟩] := S.cup ⟨c, true⟩
  let e : Y ≅ Xᘁ := I.ribbonEvaluation_singletonDualIso ⟨c, true⟩
  have hx : X = (I.obj c)ᘁ := by
    convert I.ribbonEvaluation_obj_backward c using 1; rfl
  have hy : Y = I.obj c := by
    convert I.ribbonEvaluation_obj_forward c using 1; rfl
  have hb : I.ribbonEvaluation.obj (⟨S.wordObject [⟨c, true⟩, ⟨c, false⟩]⟩ :
      S.toDualitySignature.FreeRigid) = ((I.obj c)ᘁ) ⊗ (I.obj c) := by
    convert I.ribbonEvaluation_obj_backward_forward c using 1; rfl
  have hc : I.ribbonEvaluation.map t =
      eqToHom I.ribbonEvaluation_obj_nil ≫ @coevaluation C _ _ (I.obj c)ᘁ (I.obj c)
        (pivotalExactPairing (I.obj c)) ≫ eqToHom hb.symm := by
    convert I.ribbonEvaluation_map_cup_backward c using 1; rfl
  have ht : η_ X Xᘁ ≫ X ◁ e.inv =
    η_ (I.obj c)ᘁ ((I.obj c)ᘁ : C)ᘁ ≫ (I.obj c)ᘁ ◁ (pivotalIsoApp (I.obj c)).inv ≫
      eqToHom (congrArg₂ (· ⊗ ·) hx
        hy).symm := by
    have h := transport_dual_cup
        hx hy
        (pivotalIsoApp (I.obj c))
    convert h using 1; rfl
  rw [RibbonSignature.cupWord_singleton]
  dsimp only [ribbonEvaluation_wordDualIso, RibbonSignature.dualWord]
  change I.ribbonEvaluation.map t =
    eqToHom I.ribbonEvaluation_obj_nil ≫ η_ X Xᘁ ≫
      X ◁
        e.inv ≫ (I.ribbonEvaluation_wordAppendIso [⟨c, true⟩] [⟨c, false⟩]).inv
  rw [I.ribbonEvaluation_wordAppendIso_singleton_inv,
    hc, pivotalExactPairing_coevaluation]
  simp only [Category.assoc]
  rw [reassoc_of% ht]
  simp only [eqToHom_trans]

/-- The singleton cup image uses the actual recursive whole-word dual comparison. -/
theorem ribbonEvaluation_map_cupWord_singleton_dual
    (I : S.couponSignature.Interpretation C) (p : RibbonPort S.Color) :
    I.ribbonEvaluation.map (S.cupWord [p]) =
      eqToHom I.ribbonEvaluation_obj_nil ≫
        η_ (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))
          (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))ᘁ ≫
        (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid)) ◁
          (I.ribbonEvaluation_wordDualIso [p]).inv ≫
        (I.ribbonEvaluation_wordAppendIso [p] (RibbonSignature.dualWord [p])).inv := by
  let P (p : RibbonPort S.Color) : Prop :=
    I.ribbonEvaluation.map (S.cupWord [p]) =
      eqToHom I.ribbonEvaluation_obj_nil ≫
        η_ (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))
          (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))ᘁ ≫
        (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid)) ◁
          (I.ribbonEvaluation_wordDualIso [p]).inv ≫
        (I.ribbonEvaluation_wordAppendIso [p] (RibbonSignature.dualWord [p])).inv
  change P p
  cases p with
  | mk c dual =>
    cases dual with
    | false =>
      change P (RibbonPort.forward c)
      exact I.ribbonEvaluation_map_cupWord_forward_dual c
    | true =>
      change P (RibbonPort.backward c)
      exact I.ribbonEvaluation_map_cupWord_backward_dual c

/-- The forward singleton cap retains the actual chosen-dual boundary. -/
private theorem ribbonEvaluation_map_capWord_forward_dual
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.map (S.capWord [RibbonPort.forward c]) =
      (I.ribbonEvaluation_wordAppendIso [RibbonPort.forward c] (RibbonSignature.dualWord
        [RibbonPort.forward c])).hom ≫
        (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.forward c]⟩ :
        S.toDualitySignature.FreeRigid)) ◁
          (I.ribbonEvaluation_wordDualIso [RibbonPort.forward c]).hom ≫
        @evaluation C _ _
          (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.forward c]⟩ :
        S.toDualitySignature.FreeRigid))ᘁ
          (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.forward c]⟩ :
        S.toDualitySignature.FreeRigid))
          (pivotalExactPairing
            (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.forward c]⟩ :
        S.toDualitySignature.FreeRigid))) ≫
        eqToHom I.ribbonEvaluation_obj_nil.symm := by
  let X : C := I.ribbonEvaluation.obj
    (⟨S.wordObject [⟨c, false⟩]⟩ : S.toDualitySignature.FreeRigid)
  let Y : C := I.ribbonEvaluation.obj
    (⟨S.wordObject [⟨c, true⟩]⟩ : S.toDualitySignature.FreeRigid)
  let t : S.Term [⟨c, false⟩, ⟨c, true⟩] [] := S.cap ⟨c, false⟩
  let e : Y ≅ Xᘁ := I.ribbonEvaluation_singletonDualIso ⟨c, false⟩
  have hx : X = I.obj c := by
    convert I.ribbonEvaluation_obj_forward c using 1; rfl
  have hy : Y = (I.obj c)ᘁ := by
    convert I.ribbonEvaluation_obj_backward c using 1; rfl
  have hb : I.ribbonEvaluation.obj (⟨S.wordObject [⟨c, false⟩, ⟨c, true⟩]⟩ :
      S.toDualitySignature.FreeRigid) = (I.obj c) ⊗ ((I.obj c)ᘁ) := by
    convert I.ribbonEvaluation_obj_forward_backward c using 1; rfl
  have hc : I.ribbonEvaluation.map t =
      eqToHom hb ≫ @evaluation C _ _ (I.obj c)ᘁ (I.obj c) (pivotalExactPairing (I.obj c)) ≫
        eqToHom I.ribbonEvaluation_obj_nil.symm := by
    convert I.ribbonEvaluation_map_cap_forward c using 1; rfl
  have ht : X ◁
        e.hom ≫
      @evaluation C _ _
        Xᘁ
        X
        (pivotalExactPairing X) =
    eqToHom (congrArg₂ (· ⊗ ·) hx
      hy) ≫
      @evaluation C _ _ (I.obj c)ᘁ (I.obj c) (pivotalExactPairing (I.obj c)) := by
    have h := transport_dual_cap hx
        hy (Iso.refl ((I.obj c)ᘁ))
    simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp] at h
    convert h using 1; rfl
  rw [RibbonSignature.capWord_singleton]
  dsimp only [ribbonEvaluation_wordDualIso, RibbonSignature.dualWord]
  change I.ribbonEvaluation.map t =
    (I.ribbonEvaluation_wordAppendIso [⟨c, false⟩] [⟨c, true⟩]).hom ≫ X ◁ e.hom ≫
      @evaluation C _ _ Xᘁ X (pivotalExactPairing X) ≫
        eqToHom I.ribbonEvaluation_obj_nil.symm
  rw [I.ribbonEvaluation_wordAppendIso_singleton_hom, hc]
  rw [reassoc_of% ht]
  simp only [eqToHom_trans_assoc]

/-- The backward singleton cap retains the actual chosen-dual boundary. -/
private theorem ribbonEvaluation_map_capWord_backward_dual
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.map (S.capWord [RibbonPort.backward c]) =
      (I.ribbonEvaluation_wordAppendIso [RibbonPort.backward c] (RibbonSignature.dualWord
        [RibbonPort.backward c])).hom ≫
        (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.backward c]⟩ :
        S.toDualitySignature.FreeRigid)) ◁
          (I.ribbonEvaluation_wordDualIso [RibbonPort.backward c]).hom ≫
        @evaluation C _ _
          (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.backward c]⟩ :
        S.toDualitySignature.FreeRigid))ᘁ
          (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.backward c]⟩ :
        S.toDualitySignature.FreeRigid))
          (pivotalExactPairing
            (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.backward c]⟩ :
        S.toDualitySignature.FreeRigid))) ≫
        eqToHom I.ribbonEvaluation_obj_nil.symm := by
  let X : C := I.ribbonEvaluation.obj
    (⟨S.wordObject [⟨c, true⟩]⟩ : S.toDualitySignature.FreeRigid)
  let Y : C := I.ribbonEvaluation.obj
    (⟨S.wordObject [⟨c, false⟩]⟩ : S.toDualitySignature.FreeRigid)
  have hε : (I.obj c)ᘁ ◁ (pivotalIsoApp (I.obj c)).hom ≫
      @evaluation C _ _ (((I.obj c)ᘁ : C)ᘁ : C) ((I.obj c)ᘁ : C)
        (pivotalExactPairing ((I.obj c)ᘁ : C)) = ε_ (I.obj c) (I.obj c)ᘁ := by
    rw [pivotalExactPairing_evaluation, whisker_exchange_assoc, ← tensorHom_def_assoc]
    exact pivotalIsoApp_tensorHom_comp_evaluation (I.obj c)
  let t : S.Term [⟨c, true⟩, ⟨c, false⟩] [] := S.cap ⟨c, true⟩
  let e : Y ≅ Xᘁ := I.ribbonEvaluation_singletonDualIso ⟨c, true⟩
  have hx : X = (I.obj c)ᘁ := by
    convert I.ribbonEvaluation_obj_backward c using 1; rfl
  have hy : Y = I.obj c := by
    convert I.ribbonEvaluation_obj_forward c using 1; rfl
  have hb : I.ribbonEvaluation.obj (⟨S.wordObject [⟨c, true⟩, ⟨c, false⟩]⟩ :
      S.toDualitySignature.FreeRigid) = ((I.obj c)ᘁ) ⊗ (I.obj c) := by
    convert I.ribbonEvaluation_obj_backward_forward c using 1; rfl
  have hc : I.ribbonEvaluation.map t =
      eqToHom hb ≫ ε_ (I.obj c) (I.obj c)ᘁ ≫ eqToHom I.ribbonEvaluation_obj_nil.symm := by
    convert I.ribbonEvaluation_map_cap_backward c using 1; rfl
  have ht : X ◁
        e.hom ≫
      @evaluation C _ _
        Xᘁ
        X
        (pivotalExactPairing X) =
    eqToHom (congrArg₂ (· ⊗ ·) hx
      hy) ≫
      (I.obj c)ᘁ ◁ (pivotalIsoApp (I.obj c)).hom ≫
      @evaluation C _ _ (((I.obj c)ᘁ : C)ᘁ : C) ((I.obj c)ᘁ : C)
        (pivotalExactPairing ((I.obj c)ᘁ : C)) := by
    have h := transport_dual_cap
        hx hy
        (pivotalIsoApp (I.obj c))
    convert h using 1; rfl
  rw [RibbonSignature.capWord_singleton]
  dsimp only [ribbonEvaluation_wordDualIso, RibbonSignature.dualWord]
  change I.ribbonEvaluation.map t =
    (I.ribbonEvaluation_wordAppendIso [⟨c, true⟩] [⟨c, false⟩]).hom ≫ X ◁ e.hom ≫
      @evaluation C _ _ Xᘁ X (pivotalExactPairing X) ≫
        eqToHom I.ribbonEvaluation_obj_nil.symm
  rw [I.ribbonEvaluation_wordAppendIso_singleton_hom, hc]
  rw [reassoc_of% ht]
  rw [reassoc_of% hε]
  simp only [eqToHom_trans_assoc]

/-- The singleton cap image uses the actual recursive whole-word dual comparison. -/
theorem ribbonEvaluation_map_capWord_singleton_dual
    (I : S.couponSignature.Interpretation C) (p : RibbonPort S.Color) :
    I.ribbonEvaluation.map (S.capWord [p]) =
      (I.ribbonEvaluation_wordAppendIso [p] (RibbonSignature.dualWord [p])).hom ≫
        (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid)) ◁
          (I.ribbonEvaluation_wordDualIso [p]).hom ≫
        @evaluation C _ _
          (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))ᘁ
          (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))
          (pivotalExactPairing
            (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))) ≫
        eqToHom I.ribbonEvaluation_obj_nil.symm := by
  let P (p : RibbonPort S.Color) : Prop :=
    I.ribbonEvaluation.map (S.capWord [p]) =
      (I.ribbonEvaluation_wordAppendIso [p] (RibbonSignature.dualWord [p])).hom ≫
        (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid)) ◁
          (I.ribbonEvaluation_wordDualIso [p]).hom ≫
        @evaluation C _ _
          (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))ᘁ
          (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))
          (pivotalExactPairing
            (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))) ≫
        eqToHom I.ribbonEvaluation_obj_nil.symm
  change P p
  cases p with
  | mk c dual =>
    cases dual with
    | false =>
      change P (RibbonPort.forward c)
      exact I.ribbonEvaluation_map_capWord_forward_dual c
    | true =>
      change P (RibbonPort.backward c)
      exact I.ribbonEvaluation_map_capWord_backward_dual c

/-- Interpret a transported source snake from its two public cup/cap equations. -/
private theorem ribbonEvaluation_map_transported_snake_eq_id
    (I : S.couponSignature.Interpretation C)
    (p : RibbonPort S.Color) (X Y : S.toDualitySignature.FreeRigid)
    [ExactPairing (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y)]
    (hx : (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid) = X)
    (hxy : (⟨S.wordObject [p, p.flip]⟩ : S.toDualitySignature.FreeRigid) = X ⊗ Y)
    (hyx : (⟨S.wordObject [p.flip, p.flip.flip]⟩ : S.toDualitySignature.FreeRigid) = Y ⊗ X)
    (hcup : I.ribbonEvaluation.map (S.cup p) ≍
      η_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y))
    (hcap : I.ribbonEvaluation.map (S.cap p.flip) ≍
      ε_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y)) :
    I.ribbonEvaluation.map (eqToHom hx ≫
      ((λ_ X).inv ≫ (eqToHom S.mk_wordObject_nil.symm ≫ S.cup p ≫ eqToHom hxy) ▷ X ≫
        (α_ X Y X).hom ≫ X ◁ (eqToHom hyx.symm ≫ S.cap p.flip ≫
          eqToHom S.mk_wordObject_nil) ≫ (ρ_ X).hom) ≫ eqToHom hx.symm) =
            𝟙 (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ :
              S.toDualitySignature.FreeRigid)) := by
  let u : 𝟙_ S.toDualitySignature.FreeRigid ⟶ X ⊗ Y :=
    eqToHom S.mk_wordObject_nil.symm ≫ S.cup p ≫ eqToHom hxy
  let v : Y ⊗ X ⟶ 𝟙_ S.toDualitySignature.FreeRigid :=
    eqToHom hyx.symm ≫ S.cap p.flip ≫ eqToHom S.mk_wordObject_nil
  have huM : I.ribbonEvaluation.map u ≍
      η_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y) := by
    dsimp only [u]
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    exact hcup
  have hvM : I.ribbonEvaluation.map v ≍
      ε_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y) := by
    dsimp only [v]
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    exact hcap
  have h := I.ribbonEvaluation_map_snake X Y u v
  have hu : I.ribbonEvaluation.map u =
      η_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y) := eq_of_heq huM
  have hv : I.ribbonEvaluation.map v =
      ε_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y) := eq_of_heq hvM
  rw [hu, hv] at h
  have ht : (λ_ (I.ribbonEvaluation.obj X)).inv ≫
      η_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y) ▷ I.ribbonEvaluation.obj X ≫
        (α_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y)
          (I.ribbonEvaluation.obj X)).hom ≫
          I.ribbonEvaluation.obj X ◁ ε_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y) ≫
            (ρ_ (I.ribbonEvaluation.obj X)).hom = 𝟙 (I.ribbonEvaluation.obj X) := by
    simp only [ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  have hid := h.trans ht
  simp only [CategoryTheory.Functor.map_comp] at hid
  let e := congrArg I.ribbonEvaluation.obj hx
  apply eq_of_heq
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact (heq_of_eq hid).trans
    ((eqToHom_heq_id_cod _ _ e).symm.trans (eqToHom_heq_id_dom _ _ e))

/-- The actual forward snake evaluates to the identity, by the chosen right exact pairing. -/
@[simp] theorem ribbonEvaluation_map_snakeForward (I : S.couponSignature.Interpretation C) (c :
  S.Color) :
    I.ribbonEvaluation.map (S.snakeForward c) =
      𝟙 (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.forward c]⟩ :
        S.toDualitySignature.FreeRigid)) := by
  let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
  let D : S.toDualitySignature.FreeRigid := Xᘁ
  let : ExactPairing (I.ribbonEvaluation.obj (DualitySignature.FreeRigid.of c :
    S.toDualitySignature.FreeRigid))
      (I.ribbonEvaluation.obj ((DualitySignature.FreeRigid.of c :
        S.toDualitySignature.FreeRigid)ᘁ)) :=
    inferInstanceAs (ExactPairing (I.obj c) (I.obj c)ᘁ)
  rw [S.snakeForward_def]
  simpa only [RibbonPort.flip_forward, RibbonPort.flip_backward] using
    I.ribbonEvaluation_map_transported_snake_eq_id (RibbonPort.forward c) X D
      (S.mk_wordObject_forward c)
      (S.mk_wordObject_forward_backward c)
      (S.mk_wordObject_backward_forward c)
      (by exact
        ((conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_nil)
          (I.ribbonEvaluation_obj_forward_backward c)).1
          (I.ribbonEvaluation_map_cup_forward c)))
      (by exact
        ((conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_backward_forward c)
          (I.ribbonEvaluation_obj_nil)).1
          (I.ribbonEvaluation_map_cap_backward c)))

/-- The backward snake evaluates to the identity by the actual pivotal exact pairing. -/
@[simp] theorem ribbonEvaluation_map_snakeBackward (I : S.couponSignature.Interpretation C) (c :
  S.Color) :
    I.ribbonEvaluation.map (S.snakeBackward c) =
      𝟙 (I.ribbonEvaluation.obj (⟨S.wordObject [RibbonPort.backward c]⟩ :
        S.toDualitySignature.FreeRigid)) := by
  let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
  let D : S.toDualitySignature.FreeRigid := Xᘁ
  let : ExactPairing (I.ribbonEvaluation.obj ((DualitySignature.FreeRigid.of c :
    S.toDualitySignature.FreeRigid)ᘁ))
      (I.ribbonEvaluation.obj (DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)) :=
    pivotalExactPairing (I.obj c)
  rw [S.snakeBackward_def]
  simpa only [RibbonPort.flip_forward, RibbonPort.flip_backward] using
    I.ribbonEvaluation_map_transported_snake_eq_id (RibbonPort.backward c) D X
      (S.mk_wordObject_backward c)
      (S.mk_wordObject_backward_forward c)
      (S.mk_wordObject_forward_backward c)
      (by exact
        ((conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_nil)
          (I.ribbonEvaluation_obj_backward_forward c)).1
          (I.ribbonEvaluation_map_cup_backward c)))
      (by exact
        ((conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_forward_backward c)
          (I.ribbonEvaluation_obj_nil)).1
          (I.ribbonEvaluation_map_cap_forward c)))


/-- Singleton tensoring uses the same native comparison for either orientation. -/
private theorem ribbonEvaluation_map_singleton_tensor_of_obj_eq
    (I : S.couponSignature.Interpretation C) (p q : RibbonPort S.Color)
    (f : S.Term [p] [p]) {X Y : C}
    (hx : I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid) = X)
    (hy : I.ribbonEvaluation.obj (⟨S.wordObject [q]⟩ : S.toDualitySignature.FreeRigid) = Y)
    (hp : I.ribbonEvaluation.obj (⟨S.wordObject [p, q]⟩ :
      S.toDualitySignature.FreeRigid) = X ⊗ Y) :
    eqToHom hp.symm ≫
      I.ribbonEvaluation.map (S.tensor f
        (𝟙 (⟨S.wordObject [q]⟩ : S.toDualitySignature.FreeRigid))) ≫ eqToHom hp =
      (eqToHom hx.symm ≫ I.ribbonEvaluation.map f ≫ eqToHom hx) ⊗ₘ 𝟙 Y := by
  subst X
  subst Y
  have ht : I.ribbonEvaluation.map (S.tensor f
      (𝟙 (⟨S.wordObject [q]⟩ : S.toDualitySignature.FreeRigid))) ≍
      I.ribbonEvaluation.map f ⊗ₘ
        𝟙 (I.ribbonEvaluation.obj
          (⟨S.wordObject [q]⟩ : S.toDualitySignature.FreeRigid)) := by
    rw [S.tensor_def, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      I.ribbonEvaluation_map_wordAppendIso_singleton_cons_hom,
      I.ribbonEvaluation_map_wordAppendIso_singleton_cons_inv]
    apply ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
    dsimp only [ribbonEvaluation]
    rw [DualitySignature.FreeRigid.lift_map_tensorHom, CategoryTheory.Functor.map_id]
    -- The exposed lift object map computes the singleton tensor boundary.
    rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact eq_of_heq
    (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ht)

/-- Actual cup and cap images give one closure calculation for both oriented pairings. -/
private theorem ribbonEvaluation_map_closeRight_of_pairing
    (I : S.couponSignature.Interpretation C) (p : RibbonPort S.Color)
    (f : S.Term [p] [p]) {X Y : C}
    (hx : I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid) = X)
    (hy : I.ribbonEvaluation.obj (⟨S.wordObject [p.flip]⟩ : S.toDualitySignature.FreeRigid) = Y)
    (hp : I.ribbonEvaluation.obj (⟨S.wordObject [p, p.flip]⟩ :
      S.toDualitySignature.FreeRigid) = X ⊗ Y)
    (u : 𝟙_ C ⟶ X ⊗ Y) (v : X ⊗ Y ⟶ 𝟙_ C)
    (hcup : I.ribbonEvaluation.map (S.cup p) =
      eqToHom I.ribbonEvaluation_obj_nil ≫ u ≫ eqToHom hp.symm)
    (hcap : I.ribbonEvaluation.map (S.cap p) =
      eqToHom hp ≫ v ≫ eqToHom I.ribbonEvaluation_obj_nil.symm)
    (hpairing : ∀ g : X ⟶ X, u ≫ g ▷ Y ≫ v = rightTrace g) :
    I.ribbonEvaluation.map (S.closeRight [p] f) =
      eqToHom I.ribbonEvaluation_obj_nil ≫ rightTrace (I.ribbonEvaluation.map f) ≫
        eqToHom I.ribbonEvaluation_obj_nil.symm := by
  let h0 := I.ribbonEvaluation_obj_nil
  let f₀ : X ⟶ X := eqToHom hx.symm ≫ I.ribbonEvaluation.map f ≫ eqToHom hx
  let ctx := fun k : X ⊗ Y ⟶ X ⊗ Y => eqToHom h0 ≫ (u ≫ k ≫ v) ≫ eqToHom h0.symm
  have ht := I.ribbonEvaluation_map_singleton_tensor_of_obj_eq p p.flip f hx hy hp
  calc
    I.ribbonEvaluation.map (S.closeRight [p] f) = ctx (eqToHom hp.symm ≫
        I.ribbonEvaluation.map (S.tensor f
          (𝟙 (⟨S.wordObject [p.flip]⟩ : S.toDualitySignature.FreeRigid))) ≫
            eqToHom hp) := by
      rw [S.closeRight_singleton, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp, hcup, hcap]
      simp only [ctx, Category.assoc]
    _ = ctx (f₀ ⊗ₘ 𝟙 Y) := congrArg ctx ht
    _ = eqToHom h0 ≫ rightTrace f₀ ≫ eqToHom h0.symm :=
      congrArg (fun z : 𝟙_ C ⟶ 𝟙_ C => eqToHom h0 ≫ z ≫ eqToHom h0.symm)
        ((congrArg (fun k : X ⊗ Y ⟶ X ⊗ Y => u ≫ k ≫ v)
          (MonoidalCategory.tensorHom_id f₀ Y)).trans (hpairing f₀))
    _ = eqToHom h0 ≫ rightTrace (I.ribbonEvaluation.map f) ≫ eqToHom h0.symm :=
      congrArg (fun z : 𝟙_ C ⟶ 𝟙_ C => eqToHom h0 ≫ z ≫ eqToHom h0.symm)
        (rightTrace_conj (eqToIso hx) (I.ribbonEvaluation.map f))

/-- The terminal arbitrary-word calculation uses actual cup/cap images under a dual
boundary isomorphism. The induction establishing those images is a separate obligation. -/
private theorem ribbonEvaluation_map_closeRight_of_dual_images
    (I : S.couponSignature.Interpretation C) (a : List (RibbonPort S.Color))
    (f : S.Term a a)
    (e : I.ribbonEvaluation.obj (⟨S.wordObject (RibbonSignature.dualWord a)⟩ :
      S.toDualitySignature.FreeRigid) ≅
        (I.ribbonEvaluation.obj (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid))ᘁ)
    (hcup : I.ribbonEvaluation.map (S.cupWord a) =
      eqToHom I.ribbonEvaluation_obj_nil ≫
        η_ (I.ribbonEvaluation.obj (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid))
          (I.ribbonEvaluation.obj (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid))ᘁ ≫
        (I.ribbonEvaluation.obj (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid)) ◁ e.inv ≫
        (I.ribbonEvaluation_wordAppendIso a (RibbonSignature.dualWord a)).inv)
    (hcap : I.ribbonEvaluation.map (S.capWord a) =
      (I.ribbonEvaluation_wordAppendIso a (RibbonSignature.dualWord a)).hom ≫
        (I.ribbonEvaluation.obj (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid)) ◁ e.hom ≫
        @evaluation C _ _
          (I.ribbonEvaluation.obj (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid))ᘁ
          (I.ribbonEvaluation.obj (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid))
          (pivotalExactPairing
            (I.ribbonEvaluation.obj (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid))) ≫
        eqToHom I.ribbonEvaluation_obj_nil.symm) :
    I.ribbonEvaluation.map (S.closeRight a f) =
      eqToHom I.ribbonEvaluation_obj_nil ≫ rightTrace (I.ribbonEvaluation.map f) ≫
        eqToHom I.ribbonEvaluation_obj_nil.symm := by
  rw [S.closeRight_def, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, hcup, hcap, I.ribbonEvaluation_map_tensor]
  simp only [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id,
    Category.assoc, Iso.inv_hom_id_assoc]
  simpa only [Category.assoc] using congrArg
    (fun g : 𝟙_ C ⟶ 𝟙_ C => eqToHom I.ribbonEvaluation_obj_nil ≫ g ≫
      eqToHom I.ribbonEvaluation_obj_nil.symm)
    (rightTrace_eq_of_rightDualIso e (I.ribbonEvaluation.map f)).symm

/-- Every whole source endomorphism on either oriented port evaluates to its right trace. -/
@[simp] theorem ribbonEvaluation_map_closeRight_singleton (I : S.couponSignature.Interpretation C)
    (p : RibbonPort S.Color) (f : S.Term [p] [p]) :
    I.ribbonEvaluation.map (S.closeRight [p] f) =
      eqToHom I.ribbonEvaluation_obj_nil ≫ rightTrace (I.ribbonEvaluation.map f) ≫
        eqToHom I.ribbonEvaluation_obj_nil.symm := by
  cases p with
  | mk c dual =>
    cases dual with
    | false =>
      exact I.ribbonEvaluation_map_closeRight_of_pairing (RibbonPort.forward c) f
        (I.ribbonEvaluation_obj_forward c) (I.ribbonEvaluation_obj_backward c)
        (I.ribbonEvaluation_obj_forward_backward c)
        (η_ (I.obj c) (I.obj c)ᘁ)
        (@ExactPairing.evaluation C _ _ (I.obj c)ᘁ (I.obj c)
          (pivotalExactPairing (I.obj c)))
        (I.ribbonEvaluation_map_cup_forward c) (I.ribbonEvaluation_map_cap_forward c)
        (fun g => (rightTrace_def g).symm)
    | true =>
      exact I.ribbonEvaluation_map_closeRight_of_pairing (RibbonPort.backward c) f
        (I.ribbonEvaluation_obj_backward c) (I.ribbonEvaluation_obj_forward c)
        (I.ribbonEvaluation_obj_backward_forward c)
        (@coevaluation C _ _ (I.obj c)ᘁ (I.obj c) (pivotalExactPairing (I.obj c)))
        (ε_ (I.obj c) (I.obj c)ᘁ)
        (I.ribbonEvaluation_map_cup_backward c) (I.ribbonEvaluation_map_cap_backward c)
        (fun g => (rightTrace_rightDual_eq_pivotalExactPairing g).symm)

/-- Closing the identity on a forward port gives the right dimension of its colour. -/
theorem ribbonEvaluation_map_closeRight_forward_id (I : S.couponSignature.Interpretation C)
    (c : S.Color) :
    I.ribbonEvaluation.map (S.closeRight [RibbonPort.forward c]
      (𝟙 (⟨S.wordObject [RibbonPort.forward c]⟩ : S.toDualitySignature.FreeRigid))) =
      eqToHom I.ribbonEvaluation_obj_nil ≫ rightDim (I.obj c) ≫
        eqToHom I.ribbonEvaluation_obj_nil.symm := by
  rw [I.ribbonEvaluation_map_closeRight_singleton, CategoryTheory.Functor.map_id, rightTrace_id,
    rightDim_congr (eqToIso (I.ribbonEvaluation_obj_forward c))]

/-- Closing the identity on a backward port gives the left dimension of its colour. -/
theorem ribbonEvaluation_map_closeRight_backward_id (I : S.couponSignature.Interpretation C)
    (c : S.Color) :
    I.ribbonEvaluation.map (S.closeRight [RibbonPort.backward c]
      (𝟙 (⟨S.wordObject [RibbonPort.backward c]⟩ : S.toDualitySignature.FreeRigid))) =
      eqToHom I.ribbonEvaluation_obj_nil ≫ leftDim (I.obj c) ≫
        eqToHom I.ribbonEvaluation_obj_nil.symm := by
  rw [I.ribbonEvaluation_map_closeRight_singleton, CategoryTheory.Functor.map_id, rightTrace_id,
    rightDim_congr (eqToIso (I.ribbonEvaluation_obj_backward c)), rightDim_rightDual]

/-- Ribbon dual compatibility for either signed twist, with exact singleton transports. -/
theorem ribbonEvaluation_map_twist_rightDual [RibbonCategory C]
    (I : S.couponSignature.Interpretation C) (positive : Bool) (c : S.Color) :
    I.ribbonEvaluation.map (S.twist positive (RibbonPort.backward c)) =
      eqToHom (I.ribbonEvaluation_obj_backward c) ≫
        (eqToHom (I.ribbonEvaluation_obj_forward c).symm ≫
          I.ribbonEvaluation.map (S.twist positive (RibbonPort.forward c)) ≫
            eqToHom (I.ribbonEvaluation_obj_forward c))ᘁ ≫
              eqToHom (I.ribbonEvaluation_obj_backward c).symm := by
  have hf : eqToHom (I.ribbonEvaluation_obj_forward c).symm ≫
      I.ribbonEvaluation.map (S.twist positive (RibbonPort.forward c)) ≫
        eqToHom (I.ribbonEvaluation_obj_forward c) =
      if positive then BalancedCategory.twist.hom.app (I.obj c)
        else BalancedCategory.twist.inv.app (I.obj c) := by
    have hm := (conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_singleton
      (RibbonPort.forward c)) (I.ribbonEvaluation_obj_singleton (RibbonPort.forward c))).1
      (I.ribbonEvaluation_map_twist positive (RibbonPort.forward c))
    have ht : I.ribbonEvaluation.map (S.twist positive (RibbonPort.forward c)) ≍
        (if positive then BalancedCategory.twist.hom.app (I.obj c)
          else BalancedCategory.twist.inv.app (I.obj c)) := by
      simpa only [RibbonPort.object_forward, RigidObject.eval_of] using hm
    apply eq_of_heq
    exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ht
  rw [hf]
  apply (conj_eqToHom_iff_heq _ _ (I.ribbonEvaluation_obj_backward c)
    (I.ribbonEvaluation_obj_backward c)).2
  rw [I.ribbonEvaluation_map_twist]
  cases positive <;>
    simp only [Bool.false_eq_true, ↓reduceIte, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  · exact heq_of_eq (RibbonCategory.twist_inv_rightDual (I.obj c))
  · exact heq_of_eq (RibbonCategory.twist_rightDual (I.obj c))

end

end DualitySignature.Interpretation

end TauCeti
