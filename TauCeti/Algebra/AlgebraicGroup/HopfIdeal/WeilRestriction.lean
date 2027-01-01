/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints

/-!
# The Weil restriction of a closed subgroup

Let `B` be a finite projective algebra over a commutative ring `K`, and let `G` be an affine group
over `B` with coordinate Hopf algebra `H`. A closed subgroup `T` of `G`, given by a Hopf ideal `I`
of `H`, defines a closed subgroup `Res_{B/K} T` of `Res_{B/K} G`. This file defines its Hopf ideal
and identifies the quotient by this ideal with the coordinate Hopf algebra of `Res_{B/K} T`. A point
of `Res_{B/K} G` with values in a `K`-algebra `R` is a point of `G` with values in `B ⊗[K] R`, and
it lies in `Res_{B/K} T` exactly when this point of `G` lies in `T`.

The characters of `Res_{L/K} T`, for a finite separable field extension `L/K`, are described in
`TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.WeilRestriction`.

## Main definitions

* `TauCeti.HopfIdeal.weilRestriction`: the Hopf ideal of `Res_{B/K} T` in `Res_{B/K} G`.
* `TauCeti.CommHopfAlgCat.quotientWeilRestrictionIso`: the quotient by this ideal is the Weil
  restriction of the quotient.

## Main results

* `TauCeti.HopfIdeal.mem_quotientPointsSubgroup_weilRestriction_iff`: the points of `Res_{B/K} T`.
* `TauCeti.HopfIdeal.weilRestriction_kerOfSurjective`: the ideal of `Res_{B/K} T` for a closed
  subgroup `T` given by a surjective coordinate map.
* `TauCeti.HopfIdeal.weilRestriction_mono`: the Weil restriction preserves inclusions of closed
  subgroups.
* `TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_weilRestriction`: the ideal of `Res_{B/K} T` after an
  extension of `K`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.i.
-/

public section

open CategoryTheory
open scoped TensorProduct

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

/-- **The Weil restriction preserves inclusions of closed subgroups**: if `T'` is contained in `T`,
then `Res_{B/K} T'` is contained in `Res_{B/K} T`. -/
theorem HopfIdeal.weilRestriction_mono {H : _root_.CommHopfAlgCat.{v} B} {I J : HopfIdeal B H}
    (h : I ≤ J) : I.weilRestriction K ≤ J.weilRestriction K := by
  intro x hx
  have hJ := CommHopfAlgCat.mkQuotient_comp_quotientMap I J (𝟙 H) (map_le_iff.mpr h)
  rw [Category.id_comp] at hJ
  rw [mem_weilRestriction] at hx ⊢
  rw [← hJ, _root_.CommHopfAlgCat.hom_comp, Algebra.WeilRestriction.mapBialgHom_comp,
    BialgHom.comp_apply, hx, map_zero]

/-- If a closed subgroup `T` of `G` is given by a surjective coordinate map `π`, then the closed
subgroup `Res_{B/K} T` of `Res_{B/K} G` is given by the Weil restriction of `π`. -/
theorem HopfIdeal.weilRestriction_kerOfSurjective {H : _root_.CommHopfAlgCat.{v} B} {A : Type x}
    [CommRing A] [HopfAlgebra B A] (π : H →ₐc[B] A) (hπ : Function.Surjective π) :
    (kerOfSurjective π hπ).weilRestriction K =
      .kerOfSurjective (Algebra.WeilRestriction.mapBialgHom K B π)
        (Algebra.WeilRestriction.mapBialgHom_surjective hπ) := by
  have h : (kerLiftBialgEquiv π hπ).toBialgHom.comp
      (CommHopfAlgCat.mkQuotient H (kerOfSurjective π hπ)).hom = π := by
    rw [CommHopfAlgCat.hom_mkQuotient, kerLiftBialgEquiv_toBialgHom,
      kerLiftBialgHom_comp_mkBialgHom]
  have h' (x : Algebra.WeilRestriction K B H) : Algebra.WeilRestriction.mapBialgHom K B π x =
      Algebra.WeilRestriction.mapBialgEquiv K B (kerLiftBialgEquiv π hπ)
        (Algebra.WeilRestriction.mapBialgHom K B
          (CommHopfAlgCat.mkQuotient H (kerOfSurjective π hπ)).hom x) := by
    rw [← BialgEquiv.coe_toBialgHom, Algebra.WeilRestriction.mapBialgEquiv_toBialgHom,
      ← BialgHom.comp_apply, ← Algebra.WeilRestriction.mapBialgHom_comp, h]
  ext x
  rw [mem_weilRestriction, mem_kerOfSurjective, h']
  exact EmbeddingLike.map_eq_zero_iff.symm

/-- **The points of the Weil restriction of a closed subgroup.** A point of `Res_{B/K} G` with
values in `R` lies in `Res_{B/K} T` exactly when the corresponding point of `G` with values in
`B ⊗[K] R` lies in `T`. -/
theorem HopfIdeal.mem_quotientPointsSubgroup_weilRestriction_iff {H : _root_.CommHopfAlgCat.{v} B}
    (I : HopfIdeal B H) {R : Type x} [CommRing R] [Algebra K R]
    (g : WithConv (Algebra.WeilRestriction K B H →ₐ[K] R)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of K (Algebra.WeilRestriction K B H))
        (I.weilRestriction K) (.of K R) ↔
      Algebra.WeilRestriction.pointsMulEquiv K B H R g ∈
        CommHopfAlgCat.quotientPointsSubgroup H I (.of B (B ⊗[K] R)) := by
  have hI : kerOfSurjective (CommHopfAlgCat.mkQuotient H I).hom
      (CommHopfAlgCat.mkQuotient_surjective H I) = I := by
    simp only [CommHopfAlgCat.hom_mkQuotient, kerOfSurjective_mkBialgHom]
  conv_rhs => rw [← hI]
  rw [weilRestriction_eq_kerOfSurjective, quotientPointsSubgroup_kerOfSurjective_eq_range,
    quotientPointsSubgroup_kerOfSurjective_eq_range, MonoidHom.mem_range, MonoidHom.mem_range,
    (Algebra.WeilRestriction.pointsMulEquiv K B (CommHopfAlgCat.quotient H I) R).surjective.exists]
  refine exists_congr fun q ↦ ?_
  rw [← Algebra.WeilRestriction.pointsMulEquiv_mapDomain_mapBialgHom, EmbeddingLike.apply_eq_iff_eq]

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

namespace CommHopfAlgCat

open _root_.CommHopfAlgCat

variable (H : _root_.CommHopfAlgCat.{v} B) (I : HopfIdeal B H)

/-- **The quotient by the ideal of `Res_{B/K} T` is the coordinate Hopf algebra of `Res_{B/K} T`.**
-/
noncomputable def quotientWeilRestrictionIso :
    quotient (.of K (Algebra.WeilRestriction K B H)) (I.weilRestriction K) ≅
      .of K (Algebra.WeilRestriction K B (quotient H I)) :=
  Hom.quotientKerOfSurjectiveIso
    (ofHom (Algebra.WeilRestriction.mapBialgHom K B (mkQuotient H I).hom))
    (Algebra.WeilRestriction.mapBialgHom_surjective (mkQuotient_surjective H I))

/-- The identification of the quotient with the coordinate Hopf algebra of `Res_{B/K} T` is
compatible with the maps from the coordinate Hopf algebra of `Res_{B/K} G`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_quotientWeilRestrictionIso_hom :
    mkQuotient (.of K (Algebra.WeilRestriction K B H)) (I.weilRestriction K) ≫
        (quotientWeilRestrictionIso K H I).hom =
      ofHom (Algebra.WeilRestriction.mapBialgHom K B (mkQuotient H I).hom) :=
  Hom.mkQuotient_comp_quotientKerOfSurjectiveIso_hom _ _

/-- The inverse of the identification is compatible with the maps from the coordinate Hopf algebra
of `Res_{B/K} G`. -/
-- not a `simp` lemma, since `simp` rewrites `(mkQuotient H I).hom` on the left-hand side
@[reassoc]
theorem mapBialgHom_mkQuotient_comp_quotientWeilRestrictionIso_inv :
    ofHom (Algebra.WeilRestriction.mapBialgHom K B (mkQuotient H I).hom) ≫
        (quotientWeilRestrictionIso K H I).inv =
      mkQuotient (.of K (Algebra.WeilRestriction K B H)) (I.weilRestriction K) :=
  Hom.comp_quotientKerOfSurjectiveIso_inv _ _

end CommHopfAlgCat

end TauCeti
