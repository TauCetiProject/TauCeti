/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The preadditive structure on a small model

The equivalence from a small model to its preadditive source transports the preadditive
structure and finite biproducts and is additive. Enable these instances with
`open scoped SmallModel`.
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

/-- The equivalence from `C` to its small model is additive for the transported structure. -/
scoped instance : (equivSmallModel.{s} C).functor.Additive :=
  inferInstanceAs (equivSmallModel.{s} C).symm.inverse.Additive

/-- The small model inherits finite biproducts along the equivalence to `C`. -/
scoped instance hasFiniteBiproducts [Limits.HasFiniteBiproducts C] :
    Limits.HasFiniteBiproducts (SmallModel.{s} C) := by
  have : Limits.HasFiniteCoproducts (SmallModel.{s} C) :=
    ⟨fun _ ↦ Adjunction.hasColimitsOfShape_of_equivalence (equivSmallModel.{s} C).inverse⟩
  exact Limits.HasFiniteBiproducts.of_hasFiniteCoproducts

end CategoryTheory.SmallModel
