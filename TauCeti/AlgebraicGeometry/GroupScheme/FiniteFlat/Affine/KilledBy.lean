/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Affine
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints

/-!
# Group schemes killed by `n` over an affine base

A finite locally free commutative group scheme over `Spec R` is killed by `n` as soon as the `n`-th
convolution power of the identity of its coordinate Hopf algebra is trivial. This applies the
criterion for the spectrum of a commutative bialgebra,
`TauCeti.AlgebraicGeometry.Spec.pow_eq_one_of_toConv_id_pow_eq_one`, and reduces being killed by `n`
to an identity in the coordinate Hopf algebra. Deligne's theorem on the rank
(`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.pow_eq_one_of_finrank`) and the theorem that a
finite locally free commutative group scheme with trivial relative Frobenius is killed by `p`
(`FiniteFlatCommGroupScheme.pow_eq_one_of_relativeFrobeniusGrpHom_eq_zero`) are proved in this way.

## Main results

* `FiniteFlatCommGroupScheme.pow_eq_one_of_toConv_id_coordinateHopfAlgebra_pow_eq_one`: the
  criterion for a finite locally free commutative group scheme over an affine base.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite WithConv
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

/-- A finite locally free commutative group scheme over an affine base is killed by `n` if the
identity of its coordinate Hopf algebra is killed by `n` for convolution. -/
theorem pow_eq_one_of_toConv_id_coordinateHopfAlgebra_pow_eq_one {R : CommRingCat.{u}}
    (G : FiniteFlatCommGroupScheme (Spec R)) {n : ℕ}
    (hn : toConv (AlgHom.id R (FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra R
      ((toAffine R).obj G))) ^ n = 1) {X : Over (Spec R)} (x : X ⟶ G.toOver) : x ^ n = 1 := by
  let A := Grp.mk G.toOver
  let G' := (toAffine R).obj G
  let H := FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra R G'
  -- `A` is the Hopf spectrum of its coordinate Hopf algebra `H`.
  let e : (hopfSpec (CommRingCat.of R)).obj (op H.obj) ≅ A :=
    FiniteLocallyFreeCommAffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraGrpIso R G'
  -- The Hopf spectrum is the group object on `(Spec H).asOver (Spec R)` by
  -- `hopfSpec_obj_eq_asOver`, which holds by `rfl`; rewriting along it is blocked by the
  -- dependent group-object instance, so the criterion for `Spec H` is applied up to unfolding.
  have h1 : (x ≫ e.inv.hom.hom) ^ n = 1 :=
    Spec.pow_eq_one_of_toConv_id_pow_eq_one (H := H) hn _
  have hx : x = (x ≫ e.inv.hom.hom) ≫ e.hom.hom.hom := by
    rw [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  rw [hx, ← MonObj.pow_comp, h1, MonObj.one_comp]

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
