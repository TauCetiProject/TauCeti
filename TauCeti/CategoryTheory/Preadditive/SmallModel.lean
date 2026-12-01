/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# The preadditive structure on a small model

The equivalence from a small model to its preadditive source transports the preadditive
structure and is additive. Enable both instances with `open scoped SmallModel`.
-/

public section

universe v u s

namespace CategoryTheory.SmallModel

variable (C : Type u) [Category.{v} C] [Preadditive C] [EssentiallySmall.{s} C]

/-- The small model inherits its preadditive structure along the equivalence to `C`. -/
noncomputable scoped instance preadditive : Preadditive (SmallModel.{s} C) :=
  Preadditive.ofFullyFaithful (equivSmallModel.{s} C).fullyFaithfulInverse

/-- The equivalence from the small model to `C` is additive for the transported structure. -/
scoped instance : (equivSmallModel.{s} C).symm.functor.Additive :=
  (equivSmallModel.{s} C).symm.fullyFaithfulFunctor.additive_ofFullyFaithful

end CategoryTheory.SmallModel
