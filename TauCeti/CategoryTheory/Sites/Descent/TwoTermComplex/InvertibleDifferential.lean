/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Sites.Descent.TwoTermComplex.Picard

/-!
# The stack `h¹/h⁰` of a two-term complex with invertible differential

If the differential of a presheaf `K` of two-term complexes `d : E⁰ ⟶ E¹` of abelian groups is
bijective over every object, then between any two objects of the stack `h¹/h⁰(K) = [E¹/E⁰]` over the
same base there is exactly one morphism (`TauCeti.Stack.quotientGroupoidStack.homOfBijective`,
`TauCeti.Stack.quotientGroupoidStack.subsingleton_hom_of_injective`). As the stack has the zero
object over every base, its projection to the terminal pseudofunctor, that is, to the base, is an
equivalence on every fibre
(`TauCeti.Stack.quotientGroupoidStack.isEquivalence_terminal_lift_app`). In particular this holds
for an isomorphism of abelian sheaves
(`TauCeti.Stack.quotientGroupoidStack.isEquivalence_terminal_lift_app_ofHom`).

## References

* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §2.
-/

public section

noncomputable section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor MonoidalCategory TauCeti.TwoTermComplex

namespace TauCeti.Stack.quotientGroupoidStack

open Stackification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {K : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w}} {U : C} [HasPullbacks C] [(quotientGroupoid K).IsPrestack J]
  (A B : Obj.{v} J (quotientGroupoid K) U)

/-- If `d` is injective over every object, there is at most one morphism between two objects of
`h¹/h⁰(K)`. -/
lemma subsingleton_hom_of_injective (hd : ∀ U, Function.Injective (K.obj U).hom.hom) :
    Subsingleton (A ⟶ B) :=
  -- The differential of a label is determined by the sections of the two objects.
  ⟨fun φ ψ ↦ hom_ext fun T _ _ a b h ↦ hd (op T) (add_right_cancel
    ((d_localLabel_add φ a b h).trans (d_localLabel_add ψ a b h).symm))⟩

/-- If `d` is bijective over every object, there is a morphism between any two objects of
`h¹/h⁰(K)`, labelled by the preimages under `d` of the differences of their sections of `E¹`. -/
def homOfBijective (hd : ∀ U, Function.Bijective (K.obj U).hom.hom) : A ⟶ B :=
  homOfLabel (fun T i j a b _ ↦ (AddEquiv.ofBijective _ (hd (op T))).symm
      ((K.map b.op).right.hom (sec B j) - (K.map a.op).right.hom (sec A i)))
    (fun T i j a b _ ↦ (congrArg (· + _)
      ((AddEquiv.ofBijective _ (hd (op T))).apply_symm_apply _)).trans (sub_add_cancel _ _))
    (fun T i j a b _ T' g ↦ (hd (op T')).1 (by
      rw [← map_right_apply_hom]
      refine (congrArg _ ((AddEquiv.ofBijective _ (hd (op T))).apply_symm_apply _)).trans
        (Eq.trans ?_ ((AddEquiv.ofBijective _ (hd (op T'))).apply_symm_apply _).symm)
      rw [map_sub, map_right_map_right, map_right_map_right, ← op_comp, ← op_comp]))
    (fun T i i' j j' a a' b b' _ _ ha hb ↦ (hd (op T)).1 (by
      have h₁ := eq_sub_of_add_eq (d_transition_add A a a' ha)
      have h₂ := eq_sub_of_add_eq (d_transition_add B b b' hb)
      rw [map_add, map_add, h₁, h₂]
      refine (congrArg (_ + ·) ((AddEquiv.ofBijective _ (hd (op T))).apply_symm_apply _)).trans
        (Eq.trans ?_ (congrArg (· + _)
          ((AddEquiv.ofBijective _ (hd (op T))).apply_symm_apply _)).symm)
      abel))

variable (J) in
/-- **A two-term complex with invertible differential has contractible quotient stack.** If `d` is
bijective over every object, then the projection of `h¹/h⁰(K)` to the terminal pseudofunctor is an
equivalence on every fibre. -/
theorem isEquivalence_terminal_lift_app (hd : ∀ U, Function.Bijective (K.obj U).hom.hom)
    (X : LocallyDiscrete Cᵒᵖ) :
    ((terminal.lift (quotientGroupoidStack K J)).app X).toFunctor.IsEquivalence where
  faithful := ⟨fun {A B} _ _ _ ↦
    (subsingleton_hom_of_injective (U := X.as.unop) A B fun U ↦ (hd U).1).elim _ _⟩
  full := ⟨fun {A B} _ ↦ ⟨homOfBijective (U := X.as.unop) A B hd, Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun _ ↦ ⟨𝟙_ (Obj.{v} J (quotientGroupoid K) X.as.unop),
    ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩

/-- **The quotient stack `[Q/P]` of an isomorphism `d : P ⟶ Q` of abelian sheaves is the base**: its
projection to the terminal pseudofunctor is an equivalence on every fibre. -/
theorem isEquivalence_terminal_lift_app_ofHom {P Q : Sheaf J AddCommGrpCat.{w}} (d : P ⟶ Q)
    [IsIso d] (X : LocallyDiscrete Cᵒᵖ) :
    ((terminal.lift (quotientGroupoidStack (ofHom d.hom) J)).app X).toFunctor.IsEquivalence :=
  isEquivalence_terminal_lift_app J (fun U ↦
    have : IsIso d.hom := inferInstanceAs (IsIso ((sheafToPresheaf J _).map d))
    (ConcreteCategory.isIso_iff_bijective (d.hom.app U)).1 inferInstance) X

end TauCeti.Stack.quotientGroupoidStack
