/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.GroupWithZero.Action.Pi
public import Mathlib.GroupTheory.GroupAction.Hom

/-!
# Equivariant inclusions into products

For distributive actions of a monoid `M` on additive monoids `N j`, the inclusion
`Pi.single i : N i → ∀ j, N j` of a factor into the product, with `M` acting coordinatewise, is an
equivariant additive map. This is the counterpart for distributive actions of Mathlib's
`LinearMap.single` and `Pi.evalMulActionHom`.

## Main definitions

* `Pi.singleDistribMulActionHom`: `Pi.single i` as an equivariant additive map
  `N i →+[M] ∀ j, N j`.
-/

public section

namespace Pi

variable (M : Type*) {ι : Type*} [DecidableEq ι] (N : ι → Type*) [Monoid M]
  [∀ i, AddMonoid (N i)] [∀ i, DistribMulAction M (N i)]

/-- **The inclusion of a factor into a product, as an equivariant map.** For distributive actions
of `M` on the `N j`, `Pi.single i : N i → ∀ j, N j` as an `M`-equivariant additive map. -/
@[expose] def singleDistribMulActionHom (i : ι) : N i →+[M] ∀ j, N j :=
  { AddMonoidHom.single N i with map_smul' := Pi.single_smul i }

/-- `Pi.singleDistribMulActionHom M N i` sends `x` to `Pi.single i x`. -/
@[simp]
theorem singleDistribMulActionHom_apply (i : ι) (x : N i) :
    singleDistribMulActionHom M N i x = Pi.single i x :=
  rfl

end Pi
