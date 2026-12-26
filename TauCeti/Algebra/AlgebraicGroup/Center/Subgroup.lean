/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.Coalgebra.Cocommutative

/-!
# The centre of a closed subgroup

Let `H` be a commutative Hopf algebra over a commutative ring `R`, the coordinate ring of an
affine group `G`, and let `I` be a Hopf ideal, cutting out the closed subgroup `N` with coordinate
ring `H ⧸ I`. When `H ⧸ I` is projective as an `R`-module, the centre `Z(N)` of `N` is a closed
subgroup of `N` (`TauCeti.CommHopfAlgCat.centerDefiningIdeal`). This file views it as a closed
subgroup of the ambient group `G`: `TauCeti.HopfIdeal.center` is its defining ideal in `H`.

The points of `Z(N)` in `G` are the universally central points of `N`
(`TauCeti.HopfIdeal.mem_quotientPointsSubgroup_center_iff`). The main result is that the centre
of a normal closed subgroup is normal in the ambient group (`TauCeti.HopfIdeal.IsNormal.center`):
conjugation by a point of `G` is an automorphism of the points of `N` over every value algebra,
natural in the value algebra, so it preserves universal centrality. No hypothesis on the base
ring is needed beyond projectivity of `H ⧸ I`, so over a field the statement holds for every
normal closed subgroup, reduced or not.

## Main declarations

* `TauCeti.HopfIdeal.center`: the Hopf ideal of the centre of a closed subgroup, in the ambient
  coordinate ring.
* `TauCeti.HopfIdeal.le_center`: the centre of a closed subgroup lies in that subgroup.
* `TauCeti.HopfIdeal.map_mkQuotient_center`: restricting the ambient centre to the subgroup gives
  the intrinsic centre.
* `TauCeti.HopfIdeal.center_le_iff`: the centre is the largest closed subgroup of the subgroup
  that is central in it.
* `TauCeti.HopfIdeal.center_eq_augmentation_iff`: the ambient centre is trivial exactly when
  the intrinsic one is.
* `TauCeti.HopfIdeal.isCocomm_center`: the centre of a closed subgroup is commutative.
* `TauCeti.HopfIdeal.mem_quotientPointsSubgroup_center_iff`: its points are the universally
  central points of the subgroup.
* `TauCeti.HopfIdeal.IsNormal.center`: the centre of a normal closed subgroup is normal.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.k, for the centre of an algebraic group.
* B. Conrad, *Reductive group schemes*, §2.2, for centres over a base ring.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.HopfIdeal

universe u v w

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]

/-- The Hopf ideal cutting out the centre `Z(N)` of the closed subgroup `N` cut out by `I`,
viewed as a closed subgroup of the ambient group. The coordinate ring `H ⧸ I` of `N` is assumed
projective over the base ring, the hypothesis under which the centre of an affine group is a
closed subgroup (`TauCeti.CommHopfAlgCat.centerDefiningIdeal`). -/
noncomputable def center (I : HopfIdeal R H) [Module.Projective R (H ⧸ I.toIdeal)] :
    HopfIdeal R H :=
  (CommHopfAlgCat.centerDefiningIdeal
    (_root_.CommHopfAlgCat.of R (H ⧸ I.toIdeal))).comapOfSurjective
      (Bialgebra.Quotient.mkBialgHom I.toIdeal) (Bialgebra.Quotient.mkBialgHom_surjective _)

variable (I : HopfIdeal R H) [Module.Projective R (H ⧸ I.toIdeal)]

/-- The ambient centre of `N` is the pullback of the intrinsic one along the restriction map
to `N`. -/
theorem center_eq_comapOfSurjective :
    I.center =
      (CommHopfAlgCat.centerDefiningIdeal
        (_root_.CommHopfAlgCat.of R (H ⧸ I.toIdeal))).comapOfSurjective
          (Bialgebra.Quotient.mkBialgHom I.toIdeal) (Bialgebra.Quotient.mkBialgHom_surjective _) :=
  (rfl)

/-- A function vanishes on the centre of `N` exactly when its restriction to `N` vanishes on
the centre of `N`. -/
@[simp]
theorem mem_center (x : H) :
    x ∈ I.center ↔
      Ideal.Quotient.mk I.toIdeal x ∈
        CommHopfAlgCat.centerDefiningIdeal (_root_.CommHopfAlgCat.of R (H ⧸ I.toIdeal)) := by
  rw [center, mem_comapOfSurjective, Bialgebra.Quotient.mkBialgHom_apply]

/-- The centre of a closed subgroup is contained in that subgroup. The inequality is reversed on
defining ideals. -/
theorem le_center : I ≤ I.center := fun x hx ↦ by
  rw [mem_center, Ideal.Quotient.eq_zero_iff_mem.mpr (mem_toIdeal.mpr hx)]
  exact zero_mem _

/-- Restricting the ambient centre of `N` to `N` gives the intrinsic centre of `N`. -/
@[simp]
theorem map_mkQuotient_center :
    I.center.map (Bialgebra.Quotient.mkBialgHom I.toIdeal) =
      CommHopfAlgCat.centerDefiningIdeal (_root_.CommHopfAlgCat.of R (H ⧸ I.toIdeal)) :=
  map_comapOfSurjective _ _ (Bialgebra.Quotient.mkBialgHom_surjective _)

/-- **The centre of a closed subgroup is its largest central closed subgroup.** A closed subgroup
of the ambient group, cut out by `J`, lies in the centre `Z(N)` of the closed subgroup `N` cut out
by `I` exactly when it lies in `N` and is central in `N`. The inequalities are reversed on
defining ideals. -/
theorem center_le_iff {J : HopfIdeal R H} :
    I.center ≤ J ↔ I ≤ J ∧ (J.map (Bialgebra.Quotient.mkBialgHom I.toIdeal)).IsCentral := by
  rw [← CommHopfAlgCat.centerDefiningIdeal_le_iff (_root_.CommHopfAlgCat.of R (H ⧸ I.toIdeal))]
  refine ⟨fun h ↦ ⟨I.le_center.trans h, ?_⟩, fun ⟨hIJ, h⟩ ↦ ?_⟩
  · rw [← I.map_mkQuotient_center]
    exact map_mono _ h
  · rw [← comapOfSurjective_map_mkBialgHom hIJ]
    exact comapOfSurjective_mono _ _ h

/-- The ambient centre of `N` is trivial exactly when the intrinsic centre of `N` is trivial. -/
@[simp]
theorem center_eq_augmentation_iff :
    I.center = augmentation R H ↔
      CommHopfAlgCat.centerDefiningIdeal (_root_.CommHopfAlgCat.of R (H ⧸ I.toIdeal)) =
        augmentation R (H ⧸ I.toIdeal) := by
  rw [center, ← comapOfSurjective_augmentation (Bialgebra.Quotient.mkBialgHom I.toIdeal)
    (Bialgebra.Quotient.mkBialgHom_surjective _), comapOfSurjective_eq_comapOfSurjective_iff]

/-- The centre of a closed subgroup is commutative: its coordinate Hopf algebra is
cocommutative. -/
instance isCocomm_center : Coalgebra.IsCocomm R (H ⧸ I.center.toIdeal) :=
  let N := _root_.CommHopfAlgCat.of R (H ⧸ I.toIdeal)
  let e := (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H) I).quotientIsoOfSurjective
    (CommHopfAlgCat.mkQuotient_surjective _ _) (CommHopfAlgCat.centerDefiningIdeal N)
  let _ := (CommHopfAlgCat.isCentral_centerDefiningIdeal N).isCocomm_quotient
  TauCeti.Coalgebra.IsCocomm.of_surjective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).2

/-- **The points of the centre of a closed subgroup.** A point of the ambient group lies in the
centre `Z(N)` of the closed subgroup `N` cut out by `I` exactly when it is the image of a
universally central point of `N`. -/
theorem mem_quotientPointsSubgroup_center_iff (A : CommAlgCat.{w} R) (g : WithConv (H →ₐ[R] A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I.center A ↔
      ∃ n : WithConv ((H ⧸ I.toIdeal) →ₐ[R] A), HopfAlgebra.IsCentralPoint n ∧
        BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) n = g := by
  have key (n : WithConv ((H ⧸ I.toIdeal) →ₐ[R] A)) :
      BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) n ∈
          CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I.center A ↔
        HopfAlgebra.IsCentralPoint n := by
    rw [center_eq_comapOfSurjective,
      BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff]
    exact CommHopfAlgCat.mem_centerPointsSubgroup_iff
      (_root_.CommHopfAlgCat.of R (H ⧸ I.toIdeal)) A n
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ I.le_center A hg
    exact ⟨n, (key n).mp hg, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact (key n).mpr hn

variable {I}

/-- **The centre of a normal closed subgroup is normal.** If the closed subgroup `N` cut out by
`I` is normal in the ambient group `G` and its coordinate ring is projective over the base ring,
then the centre `Z(N)` is normal in `G`. -/
theorem IsNormal.center (hI : I.IsNormal) : I.center.IsNormal := by
  refine (CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal
    (_root_.CommHopfAlgCat.of R H) _).mpr fun A ↦ ⟨fun z hz g ↦ ?_⟩
  obtain ⟨n, hn, rfl⟩ := (I.mem_quotientPointsSubgroup_center_iff A z).mp hz
  refine (I.mem_quotientPointsSubgroup_center_iff A _).mpr
    ⟨hI.conjPoints A g n, ?_, hI.mapDomain_conjPoints g n⟩
  -- Conjugation by `g` is an automorphism of the points of `N` over every value algebra, so it
  -- carries the points commuting with `n` onto the points commuting with its conjugate.
  rw [HopfAlgebra.isCentralPoint_def]
  intro B _ _ φ h
  rw [hI.mapValue_conjPoints]
  have hc := (hn.commute_mapValue φ ((hI.conjPoints B (AlgHom.mapValue φ g))⁻¹ h)).map
    (hI.conjPoints B (AlgHom.mapValue φ g))
  rwa [MulAut.apply_inv_self] at hc

end TauCeti.HopfIdeal
