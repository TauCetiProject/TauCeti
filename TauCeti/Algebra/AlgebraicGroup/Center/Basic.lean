/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Basic

/-!
# The center of an affine group scheme

Let `H` be a commutative Hopf algebra over a commutative ring `k` that is projective as a
`k`-module. This file constructs the center of `Spec H` as a closed subgroup scheme over `Spec k`.
The center is the centralizer of the identity homomorphism of the group, so its Hopf ideal is the
case `π = BialgHom.id k H` of `BialgHom.centralizerHopfIdeal`. A point kills this ideal exactly when
it commutes universally with every point of the group. Its quotient therefore represents the center.

Projectivity of `H` is the hypothesis of `BialgHom.centralizerHopfIdeal` under which this ideal cuts
out the center. It holds over a field, for the coordinate algebras `k[M]` of diagonalizable groups,
and for every base change of a group whose coordinate algebra is free over `ℤ`. The public universal
property characterizes the resulting Hopf ideal as the smallest central Hopf ideal, so the
represented closed subgroup is canonical; its compatibility with base change is in
`TauCeti.Algebra.AlgebraicGroup.Center.BaseChange`.

## Main declarations

* `TauCeti.CommHopfAlgCat.centerDefiningIdeal`: the Hopf ideal cutting out the center.
* `TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra`: the coordinate Hopf algebra of the center.
* `TauCeti.CommHopfAlgCat.centerGroupScheme`: the center as a closed affine group scheme.
* `TauCeti.CommHopfAlgCat.mem_centerPointsSubgroup_iff`: its points are exactly the universally
  central points.
* `TauCeti.CommHopfAlgCat.centerPointsSubgroup_le_center`: its points are central in the group of
  points, for every algebra of coefficients. In particular they form a normal subgroup.
* `CommHopfAlgCat.centerDefiningIdeal_eq_centralizerHopfIdeal`: the center is the centralizer of
  the identity homomorphism.
* `TauCeti.CommHopfAlgCat.mem_centerDefiningIdeal_iff`: the center ideal consists of the elements
  at which every universally central algebra-valued point vanishes.
* `TauCeti.CommHopfAlgCat.centerDefiningIdeal_eq_augmentation_iff_forall_isCentralPoint_eq_one`:
  the center is trivial exactly when every universally central algebra-valued point is the
  identity.
* `TauCeti.CommHopfAlgCat.centerDefiningIdeal_le_iff`: the center contains every central closed
  subgroup scheme.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.k and §2.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 2.
* B. Conrad, *Reductive group schemes*, §2.2, for representability of centralizers over a
  base ring.
-/

public section

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

open CategoryTheory WithConv

namespace TauCeti.CommHopfAlgCat

universe u v w

variable {k : Type u} [CommRing k]

/-- The Hopf ideal cutting out the center of an affine group scheme over a commutative ring `k`
whose coordinate algebra is a projective `k`-module.

It is the ideal of the centralizer of the identity homomorphism of the group. Its quotient
represents the universally central points of the group functor (`mem_centerPointsSubgroup_iff`), and
`centerDefiningIdeal_le_iff` characterizes it as the smallest central Hopf ideal. -/
noncomputable def centerDefiningIdeal (H : _root_.CommHopfAlgCat.{v} k) [Module.Projective k H] :
    HopfIdeal k H :=
  BialgHom.centralizerHopfIdeal (BialgHom.id k H)

/-- The center is the centralizer of the identity homomorphism, so the results on centralizers apply
to it. -/
theorem _root_.CommHopfAlgCat.centerDefiningIdeal_eq_centralizerHopfIdeal
    (H : _root_.CommHopfAlgCat.{v} k) [Module.Projective k H] :
    centerDefiningIdeal H = BialgHom.centralizerHopfIdeal (BialgHom.id k H) :=
  (rfl)

/-- The coordinate Hopf algebra of the center of an affine group. -/
noncomputable abbrev centerCoordinateHopfAlgebra (H : _root_.CommHopfAlgCat.{v} k)
    [Module.Projective k H] : _root_.CommHopfAlgCat.{v} k :=
  quotient H (centerDefiningIdeal H)

/-- The subgroup of algebra-valued points cut out by the center ideal. -/
noncomputable abbrev centerPointsSubgroup (H : _root_.CommHopfAlgCat.{v} k) [Module.Projective k H]
    (A : CommAlgCat.{w} k) : Subgroup (HopfAlgebra.points (R := k) (H := H) A) :=
  quotientPointsSubgroup H (centerDefiningIdeal H) A

/-- Membership in the represented center is universal centrality in the functor of points. -/
@[simp↓]
theorem mem_centerPointsSubgroup_iff (H : _root_.CommHopfAlgCat.{v} k) [Module.Projective k H]
    (A : CommAlgCat.{w} k) (g : HopfAlgebra.points (R := k) (H := H) A) :
    g ∈ centerPointsSubgroup H A ↔ HopfAlgebra.IsCentralPoint g := by
  rw [mem_quotientPointsSubgroup_iff_toIdeal_le_ker, AlgHom.toRingHom_eq_coe,
    H.centerDefiningIdeal_eq_centralizerHopfIdeal,
    BialgHom.centralizerHopfIdeal_le_ker_iff_commute_of_injective _ g (AlgHom.id k _)
      Function.injective_id, HopfAlgebra.isCentralPoint_iff_commute_includeRight]
  simp only [AlgHom.id_comp, BialgHom.mapDomain_id, MonoidHom.id_apply]

/-- An element lies in the center ideal exactly when every universally central algebra-valued
point vanishes at it. -/
theorem mem_centerDefiningIdeal_iff (H : _root_.CommHopfAlgCat.{v} k) [Module.Projective k H]
    {x : H} :
    x ∈ centerDefiningIdeal H ↔
      ∀ (A : CommAlgCat.{v} k) (g : HopfAlgebra.points (R := k) (H := H) A),
        HopfAlgebra.IsCentralPoint g → g.ofConv x = 0 := by
  constructor
  · intro hx A g hg
    exact (mem_quotientPointsSubgroup_iff H (centerDefiningIdeal H) A g).1
      ((mem_centerPointsSubgroup_iff H A g).2 hg) x hx
  · intro h
    -- The image of the identity point of the quotient is the universal point of the center.
    let A : CommAlgCat.{v} k := CommAlgCat.of k (centerCoordinateHopfAlgebra H)
    let q := toConv (AlgHom.id k (centerCoordinateHopfAlgebra H))
    have hz := h A _ ((mem_centerPointsSubgroup_iff H A _).1
      (quotientPointsHom_mem_quotientPointsSubgroup H (centerDefiningIdeal H) A q))
    rw [quotientPointsHom_apply_apply, ofConv_toConv, AlgHom.id_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
    exact HopfIdeal.mem_toIdeal.mp hz

/-- The Hopf ideal defining the center is central. -/
theorem isCentral_centerDefiningIdeal (H : _root_.CommHopfAlgCat.{v} k) [Module.Projective k H] :
    (centerDefiningIdeal H).IsCentral := by
  rw [isCentral_iff_forall_isCentralPoint]
  exact fun A g hg ↦ (mem_centerPointsSubgroup_iff H A g).1 hg

/-- **The center ideal is the smallest central Hopf ideal.** Equivalently, every central closed
subgroup scheme of `Spec H` factors through the center. -/
@[simp]
theorem centerDefiningIdeal_le_iff (H : _root_.CommHopfAlgCat.{v} k) [Module.Projective k H]
    (I : HopfIdeal k H) : centerDefiningIdeal H ≤ I ↔ I.IsCentral := by
  constructor
  · intro h
    exact (isCentral_centerDefiningIdeal H).mono h
  · intro hI
    exact ((centerDefiningIdeal H).le_iff_forall_quotientPointsSubgroup_le I).mpr fun A g hg ↦
      (mem_centerPointsSubgroup_iff H A g).2
        (isCentralPoint_of_mem_quotientPointsSubgroup H I hI A hg)

/-- The center is the whole group exactly when the coordinate Hopf algebra is cocommutative. -/
@[simp]
theorem centerDefiningIdeal_eq_bot_iff_isCocomm (H : _root_.CommHopfAlgCat.{v} k)
    [Module.Projective k H] :
    centerDefiningIdeal H = ⊥ ↔ _root_.Coalgebra.IsCocomm k H := by
  constructor
  · intro h
    rw [← HopfIdeal.isCentral_bot_iff_isCocomm]
    rw [← h]
    exact isCentral_centerDefiningIdeal H
  · intro h
    apply le_antisymm
    · rw [centerDefiningIdeal_le_iff, HopfIdeal.isCentral_bot_iff_isCocomm]
      exact h
    · exact bot_le

/-- Triviality of the represented center can be tested on all algebra-valued points. -/
theorem centerDefiningIdeal_eq_augmentation_iff_forall_isCentralPoint_eq_one
    (H : _root_.CommHopfAlgCat.{v} k) [Module.Projective k H] :
    centerDefiningIdeal H = HopfIdeal.augmentation k H ↔
      ∀ (A : CommAlgCat.{v} k)
        (g : HopfAlgebra.points (R := k) (H := H) A),
        HopfAlgebra.IsCentralPoint g → g = 1 := by
  constructor
  · intro h A g hg
    apply eq_one_of_mem_quotientPointsSubgroup_augmentation H A
    rw [← h, mem_centerPointsSubgroup_iff]
    exact hg
  · intro h
    apply le_antisymm
    · exact HopfIdeal.le_augmentation k H (centerDefiningIdeal H)
    intro x hx
    rw [mem_centerDefiningIdeal_iff]
    intro A g hg
    rw [h A g hg]
    simp [AlgHom.convOne_apply, (HopfIdeal.mem_augmentation k H).mp hx]

/-- The represented center agrees with the center previously defined directly on the functor of
points. -/
theorem centerPointsSubgroup_eq_center (H : _root_.CommHopfAlgCat.{v} k) [Module.Projective k H]
    (A : CommAlgCat.{w} k) :
    centerPointsSubgroup H A = HopfAlgebra.center k H A := by
  ext g
  rw [mem_centerPointsSubgroup_iff, HopfAlgebra.mem_center]

/-- The points of the represented center with values in `A` are central in the group of points with
values in `A`. The converse can fail, because central points need not be universally central. -/
theorem centerPointsSubgroup_le_center (H : _root_.CommHopfAlgCat.{v} k) [Module.Projective k H]
    (A : CommAlgCat.{w} k) :
    centerPointsSubgroup H A ≤ Subgroup.center (HopfAlgebra.points (R := k) (H := H) A) :=
  (centerPointsSubgroup_eq_center H A).trans_le HopfAlgebra.center_le_center

/-- The points of the represented center form a normal subgroup of the points of the group. -/
instance normal_centerPointsSubgroup (H : _root_.CommHopfAlgCat.{v} k) [Module.Projective k H]
    (A : CommAlgCat.{w} k) : (centerPointsSubgroup H A).Normal :=
  Subgroup.normal_of_le_center (centerPointsSubgroup_le_center H A)

/-- The form of `normal_centerPointsSubgroup` for points written as `WithConv (H →ₐ[k] A)`, where
instance search does not find the general one. -/
instance normal_centerPointsSubgroup_withConv (H : _root_.CommHopfAlgCat.{v} k)
    [Module.Projective k H] (A : Type w) [CommRing A] [Algebra k A] :
    (centerPointsSubgroup H (CommAlgCat.of k A) : Subgroup (WithConv (H →ₐ[k] A))).Normal :=
  normal_centerPointsSubgroup H (CommAlgCat.of k A)

section Scheme

open AlgebraicGeometry

/-- The center of an affine group scheme, represented by the quotient by its center ideal. -/
noncomputable abbrev centerGroupScheme (H : _root_.CommHopfAlgCat.{u} k) [Module.Projective k H] :
    Grp (Over (Spec (CommRingCat.of k))) :=
  quotientSpec H (centerDefiningIdeal H)

/-- The canonical inclusion of the center into the ambient affine group scheme. -/
noncomputable abbrev centerGroupSchemeι (H : _root_.CommHopfAlgCat.{u} k) [Module.Projective k H] :
    centerGroupScheme H ⟶
      (AlgebraicGeometry.hopfSpec (CommRingCat.of k)).obj (Opposite.op H) :=
  quotientSpecι H (centerDefiningIdeal H)

/-- A central closed subgroup scheme cut out by `I` includes canonically into the center. -/
noncomputable def centralSubgroupToCenter (H : _root_.CommHopfAlgCat.{u} k) [Module.Projective k H]
    (I : HopfIdeal k H) (hI : I.IsCentral) :
    quotientSpec H I ⟶ centerGroupScheme H :=
  quotientSpecMapOfLe H ((centerDefiningIdeal_le_iff H I).2 hI)

/-- Including a central subgroup through the center and then into the ambient group recovers its
original closed-subgroup inclusion. -/
@[simp]
theorem centralSubgroupToCenter_comp_centerGroupSchemeι
    (H : _root_.CommHopfAlgCat.{u} k) [Module.Projective k H] (I : HopfIdeal k H)
    (hI : I.IsCentral) :
    centralSubgroupToCenter H I hI ≫ centerGroupSchemeι H = quotientSpecι H I :=
  quotientSpecMapOfLe_comp_quotientSpecι H ((centerDefiningIdeal_le_iff H I).2 hI)

/-- The inclusion of a central closed subgroup into the center is a closed immersion. -/
instance isClosedImmersion_centralSubgroupToCenter (H : _root_.CommHopfAlgCat.{u} k)
    [Module.Projective k H] (I : HopfIdeal k H) (hI : I.IsCentral) :
    IsClosedImmersion (centralSubgroupToCenter H I hI).hom.hom.left :=
  by
    rw [centralSubgroupToCenter]
    infer_instance

end Scheme

end TauCeti.CommHopfAlgCat
