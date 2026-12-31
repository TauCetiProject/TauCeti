/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import TauCeti.CategoryTheory.Limits.Shapes.Products.Fan

/-!
# Products in a category of objects over a base

Let `c` be a limit fan over a family `X i` of objects of `Over B`. This file describes the object
underlying the product `c.pt` when one factor is split off, and for the empty family.

* `CategoryTheory.Over.isPullback_proj_lift_left`: the object underlying a product is the fibre
  product over `B` of one factor and of a product of the others.
* `CategoryTheory.Over.isIso_hom_of_isLimit_fan_of_isEmpty`: the product of the empty family is `B`.
-/

public section

namespace CategoryTheory.Over

open Limits

variable {C : Type*} [Category* C] {B : C} {ι : Type*} {X : ι → Over B} {c : Fan X}

/-- **Splitting off a factor of a product over `B`.** The object underlying a product of objects
`X i` over `B` is the fibre product over `B` of the factor `X i₀` and of a product `c'` of the other
factors. -/
theorem isPullback_proj_lift_left (hc : IsLimit c) (i₀ : ι)
    {c' : Fan fun i : {i // i ≠ i₀} ↦ X i} (hc' : IsLimit c') :
    IsPullback (c.proj i₀).left (Fan.IsLimit.lift hc' fun i ↦ c.proj i).left (X i₀).hom
      c'.pt.hom := by
  classical exact isPullback_of_binaryFan_isLimit _ (Fan.IsLimit.splitAt hc i₀ hc')

/-- The product of the empty family of objects over `B` is `B`. -/
theorem isIso_hom_of_isLimit_fan_of_isEmpty [IsEmpty ι] (hc : IsLimit c) : IsIso c.pt.hom := by
  let e := (isLimitEquivIsTerminalOfIsEmpty _ c hc).uniqueUpToIso mkIdTerminal
  have he : e.hom.left = c.pt.hom := by simpa using Over.w e.hom
  exact he ▸ inferInstance

end CategoryTheory.Over
