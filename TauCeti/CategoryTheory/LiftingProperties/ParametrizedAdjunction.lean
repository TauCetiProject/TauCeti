/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Lifting tests for pullback-hom corners on a generated class

For a bifunctor with a right adjoint in each variable, the relative lifting test in one
variable can be transferred to the other. Thus it suffices to check a family of generators.
The proof uses Joël Riou's `ParametrizedAdjunction.hasLiftingProperty_iff` twice, once in
each variable, with only the pushouts and pullbacks needed for these tests.
-/

public section

namespace CategoryTheory.ParametrizedAdjunction

variable {C₁ : Type*} {C₂ : Type*} {C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  {B : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}

/-- Suppose the pullback-hom against `p` of each generator in `T` lifts against all of `S`.
Then the same holds for every `f` lifting on the left against every map lifting on the right
against `T`. It suffices to test one corner for each generator. For each test map in `S` we
only require a pullback-hom against `p` and pushout products with `f` and the generators. -/
lemma rlp_pullbackObjObjπ_of_llp_rlp (adj : B ⊣₂ G) (adj' : B.flip ⊣₂ H)
    {T : MorphismProperty C₂} {S : MorphismProperty C₁} {E F : C₃} {p : E ⟶ F}
    (hT : ∀ ⦃X Y⦄ (i : X ⟶ Y), T i → ∃ R : H.PullbackObjObj i p, S.rlp R.π)
    {A A' : C₂} {f : A ⟶ A'} (hf : T.rlp.llp f) (R : H.PullbackObjObj f p)
    (corners : ∀ ⦃K L⦄ (j : K ⟶ L), S j →
      Nonempty (G.PullbackObjObj j p) ∧ Nonempty (B.PushoutObjObj j f) ∧
        ∀ ⦃X Y⦄ (i : X ⟶ Y), T i → Nonempty (B.PushoutObjObj j i)) :
    S.rlp R.π := by
  intro K L j hj
  obtain ⟨⟨P⟩, ⟨Q⟩, hQ⟩ := corners j hj
  have he {X Y : C₂} {i : X ⟶ Y} (Q' : B.PushoutObjObj j i) (R' : H.PullbackObjObj i p) :
      HasLiftingProperty i P.π ↔ HasLiftingProperty j R'.π :=
    (adj.hasLiftingProperty_iff Q' P).symm.trans (adj'.hasLiftingProperty_iff Q'.flip R')
  refine (he Q R).1 (hf _ ?_)
  intro X Y i hi
  obtain ⟨Q'⟩ := hQ i hi
  obtain ⟨R', hR'⟩ := hT i hi
  exact (he Q' R').2 (hR' j hj)

end CategoryTheory.ParametrizedAdjunction
