/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory

/-!
# Based functors

Supplements to Mathlib's `BasedFunctor` API.

## Main declarations

* `CategoryTheory.BasedFunctor.toFunctor_injective`: a based functor is determined by its
  underlying functor.
-/

public section

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory.BasedFunctor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : BasedCategory.{v₂, u₂} 𝒮}
  {𝒴 : BasedCategory.{v₃, u₃} 𝒮}

/-- A based functor is determined by its underlying functor. -/
lemma toFunctor_injective : Function.Injective (toFunctor (𝒳 := 𝒳) (𝒴 := 𝒴)) := by
  rintro ⟨F, _⟩ ⟨G, _⟩ (rfl : F = G)
  rfl

end CategoryTheory.BasedFunctor
