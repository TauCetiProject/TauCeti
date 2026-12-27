/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.EpiMono
import TauCeti.CategoryTheory.Monoidal.Scalar

/-!
# Retracts of the tensor unit

Let `I` be a retract of the unit of a monoidal category, with morphisms `i : I ⟶ 𝟙_ C` and
`p : 𝟙_ C ⟶ I` such that `i ≫ p = 𝟙 I`. Then `I ◁ i` and `I ◁ p` are inverse to each other. So `I`
is idempotent: `I ⊗ I` is isomorphic to `I`. No braiding is needed.

## Main results

* `TauCeti.isIso_whiskerLeft_of_comp_eq_id`: `I ◁ p` is an isomorphism.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- If `p : 𝟙_ C ⟶ I` is a retraction of a morphism `i : I ⟶ 𝟙_ C`, then `I ◁ p` is an isomorphism.
Its inverse is `I ◁ i`. -/
theorem isIso_whiskerLeft_of_comp_eq_id {I : C} {i : I ⟶ 𝟙_ C} {p : 𝟙_ C ⟶ I} (hp : i ≫ p = 𝟙 I) :
    IsIso (I ◁ p) := by
  let s : SplitMono i := ⟨p, hp⟩
  refine ⟨I ◁ i, ?_, (s.map (tensorLeft I)).id⟩
  -- After composing with the monomorphism `(ρ_ I).hom ≫ i`, the scalar `p ≫ i` moves past it.
  have : Mono i := s.mono
  rw [← cancel_mono ((ρ_ I).hom ≫ i), ← whiskerLeft_comp, whiskerLeft_scalar_comp]
  simp [reassoc_of% hp]

end TauCeti
