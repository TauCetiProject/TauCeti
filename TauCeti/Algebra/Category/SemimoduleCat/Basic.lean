/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Semi

/-!
# Composition and addition of morphisms of semimodules

Composition in `SemimoduleCat R` is additive in each morphism. The category is not `Preadditive`,
because morphisms need not have additive inverses, so the lemmas
`CategoryTheory.Preadditive.add_comp` and `CategoryTheory.Preadditive.comp_add` do not apply.
-/

public section

open CategoryTheory

namespace SemimoduleCat

variable {R : Type*} [Semiring R] {M N P : SemimoduleCat R}

/-- Composition in `SemimoduleCat` is additive in the left morphism. -/
@[simp]
theorem add_comp (f g : M ⟶ N) (h : N ⟶ P) : (f + g) ≫ h = f ≫ h + g ≫ h := by
  ext x
  simp

/-- Composition in `SemimoduleCat` is additive in the right morphism. -/
@[simp]
theorem comp_add (f : M ⟶ N) (g h : N ⟶ P) : f ≫ (g + h) = f ≫ g + f ≫ h := by
  ext x
  simp

end SemimoduleCat
