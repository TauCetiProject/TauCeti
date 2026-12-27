/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Base change of pushouts in adhesive categories

In an adhesive category, pushouts along monomorphisms are stable under base change. Mathlib's
`CategoryTheory.Adhesive.van_kampen'` states this for a given commutative cube. Here we start from
the base changes of a morphism `Y ⟶ K` to the corners of a pushout square with corner `K`, and
construct the remaining edge of the cube
(`CategoryTheory.Adhesive.exists_isPushout_of_isPullback`).
-/

public section

namespace CategoryTheory.Adhesive

variable {C : Type*} [Category* C] [Adhesive C]

/-- **Base change of a pushout along a monomorphism.** Let `sq` be a pushout square with corner `K`
in an adhesive category, along a monomorphism `g : A ⟶ D`, and let `q : Y ⟶ K`. If `YB`, `YD` and
`YA` are the base changes of `Y` to the other three corners, where `YA` is formed from `YB`, then
there is a monomorphism `YA ⟶ YD` which is a base change of `g`, and `Y` is the pushout of `YB` and
`YD` along `YA`. -/
theorem exists_isPushout_of_isPullback {A B D K Y YA YB YD : C}
    {t : A ⟶ B} {g : A ⟶ D} {i : B ⟶ K} {b : D ⟶ K} (sq : IsPushout t g i b) [Mono g]
    {q : Y ⟶ K} {i' : YB ⟶ Y} {qB : YB ⟶ B} {b' : YD ⟶ Y} {qD : YD ⟶ D}
    {t' : YA ⟶ YB} {qA : YA ⟶ A}
    (pB : IsPullback i' qB q i) (pD : IsPullback b' qD q b) (pA : IsPullback t' qA qB t) :
    ∃ g' : YA ⟶ YD, Mono g' ∧ IsPullback g' qA qD g ∧ IsPushout t' g' i' b' := by
  have h : IsPullback (t' ≫ i') qA q (g ≫ b) := sq.w ▸ pA.paste_horiz pB
  have pg := h.of_right' pD
  exact ⟨_, (MorphismProperty.monomorphisms C).of_isPullback pg.flip (.infer_property g),
    pg, (van_kampen' sq _ _ _ _ _ _ _ _ pA pg ⟨pB.w⟩ ⟨pD.w⟩ ⟨by simp⟩).2 ⟨pB, pD⟩⟩

end CategoryTheory.Adhesive
