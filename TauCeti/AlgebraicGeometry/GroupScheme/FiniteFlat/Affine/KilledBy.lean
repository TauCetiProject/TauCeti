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

Let `H` be a commutative bialgebra over `R`. If the `n`-th convolution power of the identity of `H`
is trivial, then the monoid scheme `Spec H` is killed by `n`: the identity of `H` corresponds to the
universal point of `Spec H`. For a finite locally free commutative group scheme over `Spec R`, this
reduces being killed by `n` to an identity in the coordinate Hopf algebra. Deligne's theorem on the
rank (`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.pow_eq_one_of_finrank`) and the theorem
that a group scheme with trivial Frobenius is killed by `p`
(`FiniteFlatCommGroupScheme.pow_eq_one_of_relativeFrobeniusGrpHom_eq_zero`) are proved in this way.

## Main results

* `TauCeti.AlgebraicGeometry.Spec.pow_eq_one_of_toConv_id_pow_eq_one`: the criterion for the
  spectrum of a commutative bialgebra.
* `FiniteFlatCommGroupScheme.pow_eq_one_of_toConv_id_coordinateHopfAlgebra_pow_eq_one`: the
  criterion for a finite locally free commutative group scheme over an affine base.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite WithConv
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace TauCeti.AlgebraicGeometry

/-- If the identity of a commutative bialgebra `H` over `R` is killed by `n` for convolution,
then so is every point of its spectrum: for every scheme `X` over `Spec R` and every
`x : X ⟶ Spec H` over `Spec R`, the `n`-th power of `x` in the monoid of `X`-valued points is the
unit. -/
theorem Spec.pow_eq_one_of_toConv_id_pow_eq_one {R H : Type u} [CommRing R] [CommRing H]
    [Bialgebra R H] {n : ℕ} (hn : toConv (AlgHom.id R H) ^ n = 1)
    {X : Over (Spec (CommRingCat.of R))}
    (x : X ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) : x ^ n = 1 := by
  -- It suffices to treat the universal point, the identity of `Spec H`.
  suffices hid : (𝟙 ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)))) ^ n = 1 by
    rw [← Category.comp_id x, ← MonObj.comp_pow, hid, MonObj.comp_one]
  have h : AlgebraicGeometry.Spec.mapMulEquiv (toConv (AlgHom.id R H)) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    rw [CommHopfAlgCat.mapMulEquiv_left, Over.id_left]
    -- `CommRingCat.ofHom (AlgHom.id R H)` is the identity of `CommRingCat.of H`, and the
    -- underlying scheme of `(Spec H).asOver _` is `Spec H`.
    exact Spec.map_id _
  rw [← h, ← map_pow, hn, map_one]

namespace FiniteFlatCommGroupScheme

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

end FiniteFlatCommGroupScheme

end TauCeti.AlgebraicGeometry
