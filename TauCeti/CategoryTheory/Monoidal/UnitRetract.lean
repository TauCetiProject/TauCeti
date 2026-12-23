/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Retracts of the tensor unit

Let `I` be a retract of the unit of a monoidal category, with morphisms `i : I ⟶ 𝟙_ C` and
`p : 𝟙_ C ⟶ I` such that `i ≫ p = 𝟙 I`. Then `I ◁ i` and `I ◁ p` are inverse to each other. So `I`
is idempotent: `I ⊗ I` is isomorphic to `I`. No braiding is needed.

## Main results

* `CategoryTheory.MonoidalCategory.isIso_whiskerLeft_of_comp_eq_id`: `I ◁ p` is an isomorphism.
-/

public section

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- If `p : 𝟙_ C ⟶ I` is a retraction of a morphism `i : I ⟶ 𝟙_ C`, then `I ◁ p` is an isomorphism.
Its inverse is `I ◁ i`. -/
theorem isIso_whiskerLeft_of_comp_eq_id {I : C} {i : I ⟶ 𝟙_ C} {p : 𝟙_ C ⟶ I} (hp : i ≫ p = 𝟙 I) :
    IsIso (I ◁ p) := by
  refine ⟨I ◁ i, ?_, by rw [← whiskerLeft_comp, hp, whiskerLeft_id]⟩
  -- The morphism `i ▷ 𝟙_ C` is a split monomorphism, and it carries `I ◁ (p ≫ i)` to `p ≫ i`.
  have : Mono (i ▷ 𝟙_ C) :=
    mono_of_mono_fac (show i ▷ 𝟙_ C ≫ p ▷ 𝟙_ C = 𝟙 _ by
      rw [← comp_whiskerRight, hp, id_whiskerRight])
  rw [← cancel_mono (i ▷ 𝟙_ C), ← whiskerLeft_comp, whisker_exchange]
  simp [unitors_equal, unitors_inv_equal, reassoc_of% hp]

end CategoryTheory.MonoidalCategory
