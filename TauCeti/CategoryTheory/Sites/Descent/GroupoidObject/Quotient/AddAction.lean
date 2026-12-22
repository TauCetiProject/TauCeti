/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Canonical
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Equivalence
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Gerbe
public import TauCeti.CategoryTheory.Sites.GroupoidObject.AddAction

/-!
# The quotient stack of an action of an additive group object

Let `C` be a cartesian monoidal category with a subcanonical topology and `E` an additive group
object of `C` acting on an object `X`. The presheaf of arrows of the action groupoid of `E` on `X`
(`TauCeti.CategoryTheory.AddModObj.actionGroupoid`) is representable, so it is a sheaf and the
action groupoid is a prestack. Its stackification is the quotient stack `[X/E]`. This file
determines it in three cases.

* If `E` is trivial, then `[X/E]` is `X`.
* The quotient of `E` by its action on itself by translation is a point.
* The quotient of a point by `E` is a gerbe, the classifying stack `BE`.

## Main declarations

* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.isPrestack_toPseudofunctor`: the action groupoid
  is a prestack.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.isEquivalence_π_app`: the projection
  `X ⟶ [X/E]` is an equivalence if `E` is trivial.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.isEquivalence_terminal_lift_app_regular`: the
  quotient stack `[E/E]` of the translation action is terminal.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.isRelativeGerbe_terminal_lift_unit`: the quotient
  stack of an action on the terminal object is a gerbe.
-/

public section

universe w' v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Bicategory
  Pseudofunctor
open scoped AddMonObj

namespace TauCeti.CategoryTheory.AddModObj.actionGroupoid

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (J : GrothendieckTopology C)
  [J.Subcanonical] (E X : C) [AddGrpObj E] [AddModObj E X]

/-- The pseudofunctor of the action groupoid of an additive group object is a prestack for every
subcanonical topology, since its presheaf of arrows is representable. -/
instance isPrestack_toPseudofunctor :
    (GroupoidObject.toPseudofunctor.{w'} (actionGroupoid E X)).IsPrestack J :=
  GroupoidObject.isPrestack_toPseudofunctor
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

variable [HasPullbacks C]

/-- **The quotient by a trivial group.** If `E` is trivial, then the projection `X ⟶ [X/E]` is an
equivalence on fibres. -/
theorem isEquivalence_π_app [IsIso (toUnit E)] (T : C) :
    ((Stack.quotient.π J (actionGroupoid E X)).app (.mk (op T))).toFunctor.IsEquivalence :=
  Stack.quotient.isEquivalence_π_app J (actionGroupoid E X)
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
    -- a section `r` of the presheaf of arrows is a morphism to `E ⊗ X`, and its source is `r ≫ snd`
    (fun U (r : unop U ⟶ E ⊗ X) ↦ show r = (r ≫ snd E X) ≫ lift 0 (𝟙 X) by
      ext
      · exact (cancel_mono (toUnit E)).1 (toUnit_unique _ _)
      · simp) T

attribute [local instance] AddModObj.regular in
/-- **The quotient by translation is a point.** If `E` acts on itself by translation, then the
projection of `[E/E]` to the terminal pseudofunctor is an equivalence on fibres. -/
theorem isEquivalence_terminal_lift_app_regular
    [(Stack.quotient J (actionGroupoid E E)).IsStack J] (T : C) :
    ((Stack.terminal.lift (Stack.quotient J (actionGroupoid E E))).app
      (.mk (op T))).toFunctor.IsEquivalence :=
  Stack.quotient.isEquivalence_terminal_lift_app J (G := actionGroupoid E E)
    (fun U (x y : unop U ⟶ E) ↦ by
      -- the arrow from `x` to `y` is `(y - x, x)`
      -- the action of `E` on itself is addition, by definition of `AddModObj.regular`
      have hvadd (e e' : unop U ⟶ E) : e +ᵥ e' = e + e' := rfl
      refine ⟨lift (y + -x) x, ⟨lift_snd _ _, ?_⟩, fun (r : unop U ⟶ E ⊗ E)
        ⟨(hs : r ≫ snd E E = x), (ht : r ≫ δ[E,E] = y)⟩ ↦ ?_⟩
      · -- the target of an arrow `r` is `r ≫ δ[E,E]`
        change lift (y + -x) x ≫ δ[E,E] = y
        rw [comp_vadd, lift_fst, lift_snd, hvadd, neg_add_cancel_right]
      · rw [comp_vadd, hs, hvadd] at ht
        subst ht
        rw [add_neg_cancel_right, ← hs, ← comp_lift, lift_fst_snd, Category.comp_id])
    (fun U ↦ ⟨⊤, J.top_mem U, fun V _ _ ↦ ⟨(0 : V ⟶ E)⟩⟩) T

/-- **The quotient of a point is a gerbe.** The quotient stack of an action of `E` on the terminal
object is a gerbe over the terminal pseudofunctor. -/
theorem isRelativeGerbe_terminal_lift_unit [AddModObj E (𝟙_ C)] :
    (Stack.terminal.lift (Stack.quotient J (actionGroupoid E (𝟙_ C)))).IsRelativeGerbe J :=
  have (U : Cᵒᵖ) : Nonempty ((actionGroupoid E (𝟙_ C)).X.obj U) := ⟨toUnit (unop U)⟩
  have (U : Cᵒᵖ) : Subsingleton ((actionGroupoid E (𝟙_ C)).X.obj U) :=
    inferInstanceAs (Subsingleton (unop U ⟶ 𝟙_ C))
  Stack.quotient.isRelativeGerbe_terminal_lift J (actionGroupoid E (𝟙_ C))

end TauCeti.CategoryTheory.AddModObj.actionGroupoid

end
