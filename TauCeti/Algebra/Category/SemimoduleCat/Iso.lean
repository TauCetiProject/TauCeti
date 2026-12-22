/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Semi

/-!
# Inverses of isomorphisms of semimodules

An isomorphism in `SemimoduleCat R` whose forward map is a given linear equivalence has the
inverse of that equivalence as its inverse map. This reads the inverse of an isomorphism off a
computation of its forward map, through `CategoryTheory.Iso.toLinearEquivₛ`.
-/

public section

open CategoryTheory

namespace SemimoduleCat

variable {R : Type*} [Semiring R] {M N : SemimoduleCat R}

/-- If the forward map of an isomorphism of semimodules is the linear equivalence `f`, then its
inverse map is `f.symm`. -/
theorem inv_hom_eq_symm_toLinearMap (e : M ≅ N) {f : M ≃ₗ[R] N}
    (h : e.hom.hom = f.toLinearMap) : e.inv.hom = f.symm.toLinearMap := by
  obtain rfl : e.toLinearEquivₛ = f := LinearEquiv.toLinearMap_injective h
  rfl

end SemimoduleCat
