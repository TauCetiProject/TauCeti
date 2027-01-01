/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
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

## Main results

* `TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_weilRestriction`: the ideal of `Res_{B/K} T` after an
  extension of `K`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.i.
-/

public section

open CategoryTheory

universe u v w x

namespace TauCeti

variable (K : Type u) {B : Type w} [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B]

/-- **The Weil restriction of a closed subgroup**: the Hopf ideal of `Res_{B/K} T` in
`Res_{B/K} G`, for the closed subgroup `T` of `G` cut out by `I`. -/
noncomputable def HopfIdeal.weilRestriction {H : _root_.CommHopfAlgCat.{v} B}
    (I : HopfIdeal B H) : HopfIdeal K (Algebra.WeilRestriction K B H) :=
  .kerOfSurjective _
    (Algebra.WeilRestriction.mapBialgHom_surjective (CommHopfAlgCat.mkQuotient_surjective H I))

/-- The ideal of `Res_{B/K} T` is the kernel of the restriction of functions from `Res_{B/K} G` to
`Res_{B/K} T`. -/
theorem HopfIdeal.weilRestriction_eq_kerOfSurjective {H : _root_.CommHopfAlgCat.{v} B}
    (I : HopfIdeal B H) :
    I.weilRestriction K =
      .kerOfSurjective (Algebra.WeilRestriction.mapBialgHom K B (CommHopfAlgCat.mkQuotient H I).hom)
        (Algebra.WeilRestriction.mapBialgHom_surjective
          (CommHopfAlgCat.mkQuotient_surjective H I)) :=
  (rfl)

/-- A function on `Res_{B/K} G` lies in the ideal of `Res_{B/K} T` exactly when its restriction to
`Res_{B/K} T` vanishes. -/
@[simp]
theorem HopfIdeal.mem_weilRestriction {H : _root_.CommHopfAlgCat.{v} B} {I : HopfIdeal B H}
    {x : Algebra.WeilRestriction K B H} : x ∈ I.weilRestriction K ↔
      Algebra.WeilRestriction.mapBialgHom K B (CommHopfAlgCat.mkQuotient H I).hom x = 0 := by
  rw [weilRestriction, HopfIdeal.mem_kerOfSurjective]

/-- Over a commutative `K`-algebra `Ω`, the ideal of `Res_{B/K} T` is the kernel of the restriction
of functions from `Res_{B/K} G` to `Res_{B/K} T`. -/
theorem CommHopfAlgCat.baseChangeHopfIdeal_weilRestriction {H : _root_.CommHopfAlgCat.{v} B}
    (I : HopfIdeal B H) (Ω : Type x) [CommRing Ω] [Algebra K Ω] :
    baseChangeHopfIdeal (K := Ω) (H := .of K (Algebra.WeilRestriction K B H))
        (I.weilRestriction K) =
      .kerOfSurjective (baseChangeMap (K := Ω) (_root_.CommHopfAlgCat.ofHom
        (Algebra.WeilRestriction.mapBialgHom K B (CommHopfAlgCat.mkQuotient H I).hom))).hom
        (baseChangeMap_surjective _ (Algebra.WeilRestriction.mapBialgHom_surjective
          (CommHopfAlgCat.mkQuotient_surjective H I))) := by
  rw [HopfIdeal.weilRestriction_eq_kerOfSurjective K I, baseChangeHopfIdeal_kerOfSurjective]
  ext x
  rw [HopfIdeal.mem_kerOfSurjective, hom_baseChangeMap]
  exact HopfIdeal.mem_kerOfSurjective _ _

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
    (TauCeti.Algebra.WeilRestriction.mapBialgHom_surjective (mkQuotient_surjective H I))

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
@[reassoc (attr := simp)]
theorem mapBialgHom_mkQuotient_comp_quotientWeilRestrictionIso_inv :
    ofHom
        (TauCeti.Algebra.WeilRestriction.mapBialgHom K B (mkQuotient H I).hom) ≫
        (quotientWeilRestrictionIso K H I).inv =
      mkQuotient (.of K (Algebra.WeilRestriction K B H)) (I.weilRestriction K) :=
  Hom.comp_quotientKerOfSurjectiveIso_inv _ _

end CommHopfAlgCat
