/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction

/-!
# The Weil restriction of a closed subgroup

Let `B` be a finite projective algebra over a commutative ring `K`, and let `G` be an affine group
over `B` with coordinate Hopf algebra `H`. A closed subgroup `T` of `G`, given by a Hopf ideal `I`
of `H`, defines a closed subgroup `Res_{B/K} T` of `Res_{B/K} G`. This file defines its Hopf ideal
and identifies the quotient by this ideal with the coordinate Hopf algebra of `Res_{B/K} T`.

## Main definitions

* `TauCeti.HopfIdeal.weilRestriction`: the Hopf ideal of `Res_{B/K} T` in `Res_{B/K} G`.
* `CommHopfAlgCat.quotientWeilRestrictionIso`: the quotient by this ideal is the Weil
  restriction of the quotient.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.i.
-/

public section

open CategoryTheory

universe u v w

namespace TauCeti

variable (K : Type u) {B : Type w} [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B]

/-- The coordinate map of `Res_{B/K} T → Res_{B/K} G`, for a closed subgroup `T` of `G`, is
surjective. -/
theorem _root_.CommHopfAlgCat.mapBialgHom_mkQuotient_surjective {H : _root_.CommHopfAlgCat.{v} B}
    (I : HopfIdeal B H) : Function.Surjective
      (Algebra.WeilRestriction.mapBialgHom K B (CommHopfAlgCat.mkQuotient H I).hom) :=
  fun x ↦ (Algebra.WeilRestriction.map_surjective (A := K)
    (φ := (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom)
    (CommHopfAlgCat.mkQuotient_surjective H I) x).imp fun y hy ↦
      (Algebra.WeilRestriction.mapBialgHom_apply _ y).trans hy

/-- **The Weil restriction of a closed subgroup**: the Hopf ideal of `Res_{B/K} T` in
`Res_{B/K} G`, for the closed subgroup `T` of `G` cut out by `I`. -/
noncomputable def HopfIdeal.weilRestriction {H : _root_.CommHopfAlgCat.{v} B}
    (I : HopfIdeal B H) : HopfIdeal K (Algebra.WeilRestriction K B H) :=
  .kerOfSurjective _ (CommHopfAlgCat.mapBialgHom_mkQuotient_surjective K I)

/-- The ideal of `Res_{B/K} T` is the kernel of the restriction of functions from `Res_{B/K} G` to
`Res_{B/K} T`. -/
theorem HopfIdeal.weilRestriction_eq_kerOfSurjective {H : _root_.CommHopfAlgCat.{v} B}
    (I : HopfIdeal B H) (h : Function.Surjective
      (Algebra.WeilRestriction.mapBialgHom K B (CommHopfAlgCat.mkQuotient H I).hom)) :
    I.weilRestriction K = .kerOfSurjective _ h :=
  (rfl)

/-- A function on `Res_{B/K} G` lies in the ideal of `Res_{B/K} T` exactly when its restriction to
`Res_{B/K} T` vanishes. -/
@[simp]
theorem HopfIdeal.mem_weilRestriction {H : _root_.CommHopfAlgCat.{v} B} {I : HopfIdeal B H}
    {x : Algebra.WeilRestriction K B H} : x ∈ I.weilRestriction K ↔
      Algebra.WeilRestriction.mapBialgHom K B (CommHopfAlgCat.mkQuotient H I).hom x = 0 := by
  rw [weilRestriction, HopfIdeal.mem_kerOfSurjective]

end TauCeti

namespace CommHopfAlgCat

open TauCeti

variable (K : Type u) {B : Type w} [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B] (H : CommHopfAlgCat.{v} B) (I : HopfIdeal B H)

/-- **The quotient by the ideal of `Res_{B/K} T` is the coordinate Hopf algebra of `Res_{B/K} T`.**
-/
noncomputable def quotientWeilRestrictionIso :
    quotient (.of K (Algebra.WeilRestriction K B H)) (I.weilRestriction K) ≅
      .of K (Algebra.WeilRestriction K B (quotient H I)) :=
  Hom.quotientKerOfSurjectiveIso
    (ofHom
      (TauCeti.Algebra.WeilRestriction.mapBialgHom K B (mkQuotient H I).hom))
    (CommHopfAlgCat.mapBialgHom_mkQuotient_surjective K I)

/-- The identification of the quotient with the coordinate Hopf algebra of `Res_{B/K} T` is
compatible with the maps from the coordinate Hopf algebra of `Res_{B/K} G`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_quotientWeilRestrictionIso_hom :
    mkQuotient (.of K (Algebra.WeilRestriction K B H)) (I.weilRestriction K) ≫
        (quotientWeilRestrictionIso K H I).hom =
      ofHom
        (TauCeti.Algebra.WeilRestriction.mapBialgHom K B (mkQuotient H I).hom) :=
  Hom.mkQuotient_comp_quotientKerOfSurjectiveIso_hom _ _

/-- The inverse of the identification is compatible with the maps from the coordinate Hopf algebra
of `Res_{B/K} G`. -/
@[reassoc]
theorem mapBialgHom_mkQuotient_comp_quotientWeilRestrictionIso_inv :
    ofHom
        (TauCeti.Algebra.WeilRestriction.mapBialgHom K B (mkQuotient H I).hom) ≫
        (quotientWeilRestrictionIso K H I).inv =
      mkQuotient (.of K (Algebra.WeilRestriction K B H)) (I.weilRestriction K) :=
  Hom.comp_quotientKerOfSurjectiveIso_inv _ _

end CommHopfAlgCat
