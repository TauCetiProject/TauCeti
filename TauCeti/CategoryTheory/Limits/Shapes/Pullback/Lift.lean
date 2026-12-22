/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Lifts into a pullback

If a map `r : W ⟶ pullback f₁ f₂` has components `u` and `v`, and a map `l : P ⟶ W` satisfies
`l ≫ r = pullback.lift b₁ b₂ hb`, then `l ≫ u = b₁` and `l ≫ v = b₂`
(`CategoryTheory.Limits.comp_eq_of_comp_eq_pullback_lift`). This extracts both components of a
lifting problem into a pullback in one step.

For a pullback square, `CategoryTheory.IsPullback.isIso_pullbackLift` shows that the canonical
lift from its vertex to the chosen pullback is an isomorphism.
-/

public section

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C]

attribute [local instance] hasPullback_symmetry in
/-- Equality on a pullback is symmetric in the two factors. -/
theorem pullback.fst_comp_eq_snd_comp_symm
    {X Y Z W : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    [HasPullback f g] {p : X ⟶ W} {q : Y ⟶ W}
    (h : pullback.fst f g ≫ p = pullback.snd f g ≫ q) :
    pullback.fst g f ≫ q = pullback.snd g f ≫ p := by
  have := congrArg ((pullbackSymmetry g f).hom ≫ ·) h
  simpa [Category.assoc] using this.symm

/-- A map `l` whose composite with a map `r` into a pullback is `pullback.lift b₁ b₂ hb` has
composites `b₁` and `b₂` with the components `u` and `v` of `r`. -/
theorem comp_eq_of_comp_eq_pullback_lift {P W Y₁ Y₂ Z : C} {f₁ : Y₁ ⟶ Z} {f₂ : Y₂ ⟶ Z}
    [HasPullback f₁ f₂] {r : W ⟶ pullback f₁ f₂} {u : W ⟶ Y₁} {v : W ⟶ Y₂}
    (hu : r ≫ pullback.fst _ _ = u) (hv : r ≫ pullback.snd _ _ = v) {l : P ⟶ W} {b₁ : P ⟶ Y₁}
    {b₂ : P ⟶ Y₂} {hb : b₁ ≫ f₁ = b₂ ≫ f₂} (h : l ≫ r = pullback.lift b₁ b₂ hb) :
    l ≫ u = b₁ ∧ l ≫ v = b₂ :=
  ⟨by rw [← hu, ← Category.assoc, h, pullback.lift_fst],
    by rw [← hv, ← Category.assoc, h, pullback.lift_snd]⟩

/-- The comparison from a pullback square to the chosen pullback is an isomorphism. -/
theorem _root_.CategoryTheory.IsPullback.isIso_pullbackLift {P X Y Z : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [HasPullback f g]
    (h : IsPullback fst snd f g) : IsIso (pullback.lift fst snd h.w) := by
  have hh : h.isoPullback.hom = pullback.lift fst snd h.w := by
    apply pullback.hom_ext <;> simp
  rw [← hh]
  infer_instance

end CategoryTheory.Limits
