/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace

/-!
# The relative dimension of an abelian scheme over a field and its tangent space

Let `A` be an abelian scheme over `Spec K` for a field `K`. The base has one point, so `A` is
smooth of relative dimension `g`, its relative dimension there, and the tangent space at zero of the
abelian variety `A` has dimension `g` over `K`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.smoothOfRelativeDimension_closedPoint`: `A` is smooth of
  relative dimension `g`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.finrank_tangentSpace_toAbelianVariety`: the tangent space
  at zero has dimension `g`.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

variable {K : Type u} [Field K] (A : AbelianScheme (Spec (.of K)))

/-- An abelian scheme over a field `K` is smooth over `Spec K` of relative dimension its relative
dimension at the point of `Spec K`. -/
instance smoothOfRelativeDimension_closedPoint :
    SmoothOfRelativeDimension (A.relativeDimension (IsLocalRing.closedPoint K)) A.toOver.hom := by
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  exact (A.smoothOfRelativeDimension_iff _).mpr fun s ↦
    congrArg A.relativeDimension (Subsingleton.elim s (IsLocalRing.closedPoint K))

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
