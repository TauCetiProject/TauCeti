/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Precomp
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Equivalence
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Gerbe
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.LocalEquivalence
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
* The quotient of a point by `E` is a gerbe over the terminal stack.

It also says when an equivariant pair `(τ, f)` induces an equivalence `[X/E] ⟶ [X'/E']`
(`TauCeti.CategoryTheory.AddModObj.actionGroupoid.isEquivalence_map_hom_app_iff`). If `[X/E]` is a
stack, this holds exactly when the square of `τ ⊗ₘ f : E ⊗ X ⟶ E' ⊗ X'` over
`f ⊗ₘ f : X ⊗ X ⟶ X' ⊗ X'`, along `(e, x) ↦ (x, e +ᵥ x)`, is cartesian and the action morphism
`E' ⊗ X ⟶ X'`, `(g, x) ↦ g +ᵥ f x`, generates a covering sieve. For a vector bundle `E` acting on
a cone `X` this is a form of the equivalence criterion of Behrend and Fantechi for presentations of
cone stacks (*The intrinsic normal cone*, Proposition 1.7), with two changes. The cartesian
condition is asked of the whole square rather than only of the square of `e ↦ e +ᵥ 0` over
`g ↦ g +ᵥ 0`; for translation actions along homomorphisms these two cartesian conditions agree
(`actionGroupoid.isRestriction_hom_iff_isPullback_of_vadd_eq_add`). Their condition that the action
morphism is surjective is replaced by the condition that it generates a covering sieve.

## Main declarations

* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.isPrestack_toPseudofunctor`: the action groupoid
  is a prestack, and so is its restriction along `Over.map g`
  (`TauCeti.CategoryTheory.AddModObj.actionGroupoid.isPrestack_toPseudofunctor_precomp`).
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.isEquivalence_π_app`: the projection
  `X ⟶ [X/E]` is an equivalence if `E` is trivial.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.isEquivalence_terminal_lift_app_regular`: the
  quotient stack `[E/E]` of the translation action is terminal.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.isRelativeGerbe_terminal_lift`: the quotient
  stack of an action on a terminal object is a gerbe.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.isEquivalence_map_hom_app_iff`: if `[X/E]` is
  a stack, the morphism `[X/E] ⟶ [X'/E']` induced by an equivariant pair `(τ, f)` is an equivalence
  exactly when the square of `τ ⊗ₘ f` over `f ⊗ₘ f` is cartesian and the action morphism
  `E' ⊗ X ⟶ X'` generates a covering sieve.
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
theorem isEquivalence_terminal_lift_app_regular (T : C) :
    ((Stack.terminal.lift (Stack.quotient J (actionGroupoid E E))).app
      (.mk (op T))).toFunctor.IsEquivalence :=
  Stack.quotient.isEquivalence_terminal_lift_app_of_nonempty J (G := actionGroupoid E E)
    (fun U (x y : unop U ⟶ E) ↦ by
      -- the arrow from `x` to `y` is `(y - x, x)`
      -- the action of `E` on itself is addition, by definition of `AddModObj.regular`
      have hvadd (e e' : unop U ⟶ E) : e +ᵥ e' = e + e' := rfl
      refine ⟨lift (y + -x) x, ⟨lift_snd _ _, ?_⟩, fun (r : unop U ⟶ E ⊗ E)
        ⟨(hs : r ≫ snd E E = x), (ht : r ≫ δ[E,E] = y)⟩ ↦ ?_⟩
      · -- the target of an arrow `r` is `r ≫ δ[E,E]`
        change lift (y + -x) x ≫ δ[E,E] = y
        rw [comp_vadd_eq_fst_vadd_snd, lift_fst, lift_snd, hvadd, neg_add_cancel_right]
      · rw [comp_vadd_eq_fst_vadd_snd, hs, hvadd] at ht
        subst ht
        rw [add_neg_cancel_right, ← hs, lift_comp_fst_snd])
    T ⟨(0 : T ⟶ E)⟩

variable {X} in
/-- **The quotient of a point is a gerbe.** The quotient stack of an action of `E` on a terminal
object is a gerbe over the terminal pseudofunctor. -/
theorem isRelativeGerbe_terminal_lift (hX : IsTerminal X) :
    (Stack.terminal.lift (Stack.quotient J (actionGroupoid E X))).IsRelativeGerbe J :=
  have (U : Cᵒᵖ) : Nonempty ((actionGroupoid E X).X.obj U) := ⟨hX.from (unop U)⟩
  have (U : Cᵒᵖ) : Subsingleton ((actionGroupoid E X).X.obj U) := ⟨fun _ _ ↦ hX.hom_ext _ _⟩
  Stack.quotient.isRelativeGerbe_terminal_lift J (actionGroupoid E X)

section Precomp

variable {B : Type u} [Category.{v} B] (J : GrothendieckTopology B) [J.Subcanonical] {X Y : B}
  (g : Y ⟶ X) [CartesianMonoidalCategory (Over X)] (E C : Over X) [AddGrpObj E] [AddModObj E C]

/-- The restriction along `Over.map g` of the action groupoid of `E` on `C` is a prestack for every
subcanonical topology: its presheaf of arrows is the restriction of the representable sheaf of
`E ⊗ C`. -/
instance isPrestack_toPseudofunctor_precomp :
    (GroupoidObject.toPseudofunctor.{w'} ((actionGroupoid E C).precomp (Over.map g))).IsPrestack
      (J.over Y) :=
  GroupoidObject.isPrestack_toPseudofunctor_precomp _ (J.over X)
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

end Precomp

section Equivalence

variable {E X} {E' X' : C} [AddGrpObj E'] [AddModObj E' X'] (τ : E ⟶ E') [IsAddMonHom τ]
  (f : X ⟶ X') (h : δ[E,X] ≫ f = (τ ⊗ₘ f) ≫ δ[E',X'])

/-- **The equivalence criterion for quotients by additive actions.** If `[X/E]` is a stack, then
the morphism `[X/E] ⟶ [X'/E']` induced by `(τ, f)` is an equivalence on every fibre if and only if
the square of `τ ⊗ₘ f` over `f ⊗ₘ f`, along `(e, x) ↦ (x, e +ᵥ x)`, is cartesian and the action
morphism `E' ⊗ X ⟶ X'`, `(g, x) ↦ g +ᵥ f x`, generates a covering sieve of `X'`. This is a form of
Behrend and Fantechi, Proposition 1.7, with the cartesian condition on the whole square and with
surjectivity of the action morphism replaced by the condition that it generates a covering sieve. -/
theorem isEquivalence_map_hom_app_iff [(Stack.quotient J (actionGroupoid E X)).IsStack J] :
    (∀ T : C, ((Stack.quotient.map J (hom τ f h)).app (.mk (op T))).toFunctor.IsEquivalence) ↔
      IsPullback (τ ⊗ₘ f) (lift (snd E X) δ[E,X]) (lift (snd E' X') δ[E',X']) (f ⊗ₘ f) ∧
        Sieve.generate (Presieve.singleton (E' ◁ f ≫ δ[E',X'])) ∈ J X' :=
  (Stack.quotient.isEquivalence_map_app_iff J _).trans (isLocalEquivalence_hom_iff τ f h J)

end Equivalence

end TauCeti.CategoryTheory.AddModObj.actionGroupoid

end
