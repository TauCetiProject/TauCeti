/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Projective objects as retracts of coproducts of a separator

Let `G` be a separator and `P` a projective object, and suppose that the coproduct of copies of
`G` indexed by the morphisms `G ⟶ P` exists. The canonical morphism from this coproduct to `P` is
an epimorphism, and it splits because `P` is projective, so `P` is a retract of the coproduct
(`CategoryTheory.IsSeparator.retractSigma`).
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.IsSeparator

variable {C : Type*} [Category* C]

/-- A projective object `P` is a retract of the coproduct of copies of a separator `G` indexed by
the morphisms `G ⟶ P`, provided this coproduct exists: the canonical morphism from it to `P` is an
epimorphism, and it splits because `P` is projective.

The epimorphism argument is the forward direction of Mathlib's `CategoryTheory.isSeparator_iff_epi`,
which assumes coproducts for every object; here only the coproduct indexed by `G ⟶ P` is used. -/
noncomputable def retractSigma {G : C} (hG : IsSeparator G) (P : C) [Projective P]
    [HasCoproduct fun _ : G ⟶ P ↦ G] : Retract P (∐ fun _ : G ⟶ P ↦ G) :=
  have : Epi (Sigma.desc fun f : G ⟶ P ↦ f) :=
    ⟨fun u v huv ↦ hG.def _ _ fun f ↦ by simpa using Sigma.ι _ f ≫= huv⟩
  ⟨Projective.factorThru (𝟙 P) (Sigma.desc fun f ↦ f), Sigma.desc fun f ↦ f,
    Projective.factorThru_comp _ _⟩

/-- The retraction of `CategoryTheory.IsSeparator.retractSigma` is the canonical morphism, which
is the morphism `f` on the copy of `G` indexed by `f`. -/
@[simp]
lemma retractSigma_r {G : C} (hG : IsSeparator G) (P : C) [Projective P]
    [HasCoproduct fun _ : G ⟶ P ↦ G] :
    (hG.retractSigma P).r = Sigma.desc fun f ↦ f :=
  (rfl)

end CategoryTheory.IsSeparator
