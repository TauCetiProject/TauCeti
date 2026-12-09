/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.AlgebraicGeometry.GroupScheme.Tangent.Ramification

/-!
# Ramification of multiplication on an abelian variety

When an integer vanishes in the ground field, multiplication by that integer kills each
infinitesimal point at the identity. In positive dimension such a point can differ from the
constant identity point, so multiplication is not formally unramified.

## References

* [Stacks Project, Tag 0BFH](https://stacks.math.columbia.edu/tag/0BFH).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K]

/-- Multiplication by an integer that vanishes in the ground field is not formally unramified
on a positive-dimensional abelian variety. In particular it is not étale. -/
theorem not_formallyUnramified_mulBy_of_intCast_eq_zero
    (A : AbelianVariety K) (hA : 0 < A.dim) {n : ℤ} (hn : (n : K) = 0) :
    ¬ FormallyUnramified (Hom.toSchemeHom (A.mulBy n)) := by
  have hd : 0 < Module.finrank K A.TangentSpace := Nat.pos_of_ne_zero fun hzero ↦
    (ne_of_gt hA) (by simpa only [hzero, Nat.cast_zero] using (finrank_tangentSpace_eq_dim A).symm)
  let forgetEnd : (A ⟶ A) →* (A.toOver ⟶ A.toOver) :=
    { toFun := Hom.toOverHom
      map_one' := Hom.toOverHom_one
      map_mul' := Hom.toOverHom_mul }
  have hmap : Hom.toOverHom (𝟙 A ^ n) = Hom.toOverHom (𝟙 A) ^ n :=
    map_zpow forgetEnd (𝟙 A) n
  rw [mulBy_eq_zpow, Hom.toSchemeHom, hmap, Hom.toOverHom_id]
  exact GroupScheme.not_formallyUnramified_zpow_of_intCast_eq_zero A.toOver hd hn

end TauCeti.AlgebraicGeometry.AbelianVariety
