/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FixedSubmodule
public import TauCeti.GroupTheory.FixedSubgroup

/-!
# Fixed submodules in multiplicative notation

A linear endomorphism `f` of a module `M` is also an endomorphism of the group `Multiplicative M`.
The fixed vectors of `f` form the submodule `LinearMap.fixedSubmodule f` of `M`, and the fixed
points of the endomorphism of the group form the subgroup `TauCeti.fixedSubgroup` of
`Multiplicative M`. This file identifies the two. The characters of a torus are written
multiplicatively in its group algebra and additively in a root datum, and the identification
translates between the two notations for the characters fixed by an automorphism.

## Main definitions

* `LinearMap.fixedSubgroupEquivFixedSubmodule`: the isomorphism of groups from the fixed subgroup to
  the fixed submodule.
-/

public section

open TauCeti

namespace LinearMap

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] (f : M →ₗ[R] M)

/-- The fixed points of a linear endomorphism, as a subgroup of `Multiplicative M` and as a
submodule of `M`. -/
def fixedSubgroupEquivFixedSubmodule :
    fixedSubgroup f.toAddMonoidHom.toMultiplicative ≃* Multiplicative f.fixedSubmodule where
  toFun x := .ofAdd ⟨(x : Multiplicative M).toAdd,
    mem_fixedSubmodule_iff.mpr (congrArg Multiplicative.toAdd x.property)⟩
  invFun y := ⟨.ofAdd (y.toAdd : M),
    congrArg Multiplicative.ofAdd (mem_fixedSubmodule_iff.mp y.toAdd.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The isomorphism to the fixed submodule does not change the underlying vector. -/
@[simp]
theorem coe_toAdd_fixedSubgroupEquivFixedSubmodule
    (x : fixedSubgroup f.toAddMonoidHom.toMultiplicative) :
    ((f.fixedSubgroupEquivFixedSubmodule x).toAdd : M) = (x : Multiplicative M).toAdd :=
  (rfl)

/-- The isomorphism from the fixed submodule does not change the underlying vector. -/
@[simp]
theorem coe_fixedSubgroupEquivFixedSubmodule_symm (y : Multiplicative f.fixedSubmodule) :
    (f.fixedSubgroupEquivFixedSubmodule.symm y : Multiplicative M) = .ofAdd (y.toAdd : M) :=
  (rfl)

end LinearMap
