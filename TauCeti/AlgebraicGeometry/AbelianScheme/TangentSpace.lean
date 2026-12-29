/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace

/-!
# The tangent space at zero of an abelian scheme over a field

Let `A` be an abelian scheme over `Spec K` for a field `K`. The tangent space at zero of the abelian
variety `A.toAbelianVariety` has dimension over `K` the relative dimension of `A` at the point of
`Spec K`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.finrank_tangentSpace_toAbelianVariety`: the dimension
  of the tangent space at zero.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

variable {K : Type u} [Field K] (A : AbelianScheme (Spec (.of K)))

/-- The tangent space at zero of an abelian scheme over a field has dimension the relative
dimension. -/
@[simp]
theorem finrank_tangentSpace_toAbelianVariety :
    Module.finrank K A.toAbelianVariety.TangentSpace =
      A.relativeDimension (IsLocalRing.closedPoint K) := by
  have h := A.toAbelianVariety.relativeDimension_ofAbelianVariety (IsLocalRing.closedPoint K)
  rw [ofAbelianVariety_toAbelianVariety, ← AbelianVariety.finrank_tangentSpace_eq_dim] at h
  exact_mod_cast h.symm

end TauCeti.AlgebraicGeometry.AbelianScheme
