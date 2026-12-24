/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Tensoring modules on the right preserves colimits

In a braided monoidal category, the braiding is a natural isomorphism
`tensorLeft X ≅ tensorRight X` (`BraidedCategory.tensorLeftIsoTensorRight`), so tensoring on the
right with `X` preserves the colimits that tensoring on the left with `X` preserves. For modules
over a commutative ring `R`, tensoring on the left is a left adjoint (`ModuleCat` is monoidal
closed), so tensoring on either side preserves all colimits. Mathlib records the left-hand
statement as an instance through the closed structure; this file records the right-hand one, which
is among the standing hypotheses of relative tensor products of bimodules
(`TauCeti.CategoryTheory.Monoidal.Bimod`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.MonoidalCategory

universe w w' v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- In a braided monoidal category, tensoring on the right with `X` preserves the colimits that
tensoring on the left with `X` preserves. -/
theorem preservesColimitsOfSize_tensorRight_of_braided (X : C)
    [PreservesColimitsOfSize.{w, w'} (tensorLeft X)] :
    PreservesColimitsOfSize.{w, w'} (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

end CategoryTheory.MonoidalCategory

namespace ModuleCat

universe w w' u

variable {R : Type u} [CommRing R]

/-- Tensoring modules on the right preserves all colimits. -/
instance preservesColimitsOfSize_tensorRight (X : ModuleCat.{u} R) :
    PreservesColimitsOfSize.{w, w'} (tensorRight X) :=
  preservesColimitsOfSize_tensorRight_of_braided.{w, w'} X

end ModuleCat
