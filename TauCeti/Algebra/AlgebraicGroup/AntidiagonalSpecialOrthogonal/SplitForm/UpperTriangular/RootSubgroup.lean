/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.RootSubgroup.Even
public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.UpperTriangular.Even

/-!
# Positive root subgroups in the upper triangular subgroup of `ker(det) ⊆ O(q_l)`

Let `q_l` be the standard split form on `Rˡ` over a commutative ring `R`, with no assumption on `2`,
and `B` the upper triangular subgroup of `ker(det) ⊆ O(q_l)`
(`TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular.groupScheme`). A root index `α`
(`TauCeti.AntidiagonalSpecialOrthogonal.SplitFormRootIndex`) with row index `α.i` and column index
`α.j` is positive for `B` when `α.i < α.j`. This file shows that the root subgroup
`x_α : 𝔾ₐ → ker(det) ⊆ O(q_l)` then factors through `B`, as a closed immersion over every `R`, and
that for `l = 2n ≥ 2` the inclusion of `B` into `SO(q_{2n})` carries it to the root subgroup of
`SO(q_{2n})`.

## Main declarations

* `TauCeti.AntidiagonalSpecialOrthogonal.isUpperTriangular_splitFormRootMatrix`: the root matrix
  `x_α(a)` is upper triangular when `α.i < α.j`.

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular`:

* `rootSubgroupCoordinateMap` and `rootSubgroup`: the coordinate morphism and the closed immersion
  `𝔾ₐ → B` of a positive root.
* `rootSubgroup_comp_inclusion`: composed with the inclusion of `B` it is the root subgroup of
  `ker(det) ⊆ O(q_l)`.
* `rootSubgroup_comp_evenInclusion`: for `l = 2n ≥ 2`, composed with the inclusion of `B` into
  `SO(q_{2n})` it is the root subgroup of `SO(q_{2n})`.
* `pointsMulEquiv_rootSubgroupCoordinateMap`: on points it is `a ↦ x_α(a)`.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), §26.3, for the root subgroups of the
  orthogonal groups in the antidiagonal model.

The construction follows the section on positive roots of
`TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.RootSubgroup`.
-/

public section

open AlgebraicGeometry CategoryTheory Matrix WithConv
open TauCeti.QuadraticForm (splitForm)

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u w

/-- **The root matrix of a positive root is upper triangular**: `x_α(a)` is upper triangular when
the row index of `α` is smaller than its column index. -/
theorem isUpperTriangular_splitFormRootMatrix {l : ℕ} (α : SplitFormRootIndex l) (h : α.i < α.j)
    {A : Type w} [CommRing A] (a : A) : (splitFormRootMatrix α a).IsUpperTriangular := by
  cases α with
  | long r =>
    rw [splitFormRootMatrix_long]
    exact isUpperTriangular_rootMatrix r
      (by rwa [SplitFormRootIndex.i_long, SplitFormRootIndex.j_long] at h) a
  | short s =>
    rw [splitFormRootMatrix_short, splitFormShortRootMatrix_def]
    rw [SplitFormRootIndex.i_short, SplitFormRootIndex.j_short] at h
    have hm : s.m < s.i.rev := by
      rw [← s.rev_m]
      exact Fin.rev_lt_rev.mpr h
    exact ((blockTriangular_one.add (blockTriangular_single h.le _)).sub
      (blockTriangular_single hm.le _)).sub (blockTriangular_single (h.trans hm).le _)

namespace SplitFormUpperTriangular

variable (R : Type u) [CommRing R] {l : ℕ} (α : SplitFormRootIndex l)

/-- For a positive root, restricting functions from `GL_l` to `ker(det) ⊆ O(q_l)` and then to the
root subgroup kills the defining Hopf ideal of the upper triangular subgroup. -/
theorem definingHopfIdeal_toIdeal_le_ker_splitFormRootSubgroupCoordinateMap (h : α.i < α.j) :
    (definingHopfIdeal R l).toIdeal ≤
      RingHom.ker (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R l)
          (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l)) ≫
        splitFormRootSubgroupCoordinateMap α R).hom.toAlgHom.toRingHom := by
  rw [← GeneralLinear.pointToGeneralLinear_mem_hopfIdealPointsSubgroup_iff_toIdeal_le_ker,
    hopfIdealPointsSubgroup_definingHopfIdeal,
    pointToGeneralLinear_mkQuotient_comp_splitFormRootSubgroupCoordinateMap,
    pointsSubgroup_eq_inf R]
  exact ⟨splitFormRootHom_mem_detKernelPointsSubgroup α R _,
    UpperTriangularGroup.mem_iff.mpr (by
      rw [coe_splitFormRootHom]
      exact isUpperTriangular_splitFormRootMatrix α h _)⟩

/-- **The coordinate morphism `O(B) → O(𝔾ₐ)` of a positive root subgroup**, where `B` is the upper
triangular subgroup of `ker(det) ⊆ O(q_l)`. Its direction is opposite to the represented
group-scheme morphism. -/
noncomputable def rootSubgroupCoordinateMap (h : α.i < α.j) :
    coordinateHopfAlgebra R l ⟶ AdditiveGroup.coordinateHopfAlgebra R :=
  CommHopfAlgCat.liftQuotient (definingHopfIdeal R l)
    (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R l)
      (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l)) ≫
        splitFormRootSubgroupCoordinateMap α R)
    (definingHopfIdeal_toIdeal_le_ker_splitFormRootSubgroupCoordinateMap R α h)

/-- Restricting from `ker(det) ⊆ O(q_l)` to the upper triangular subgroup and then to a positive
root subgroup is restriction to that root subgroup. -/
@[reassoc (attr := simp)]
theorem coordinateMap_comp_rootSubgroupCoordinateMap (h : α.i < α.j) :
    coordinateMap R l ≫ rootSubgroupCoordinateMap R α h =
      splitFormRootSubgroupCoordinateMap α R := by
  rw [coordinateMap_def]
  exact CommHopfAlgCat.quotientMapOfLe_comp_liftQuotient_eq _ _ _ _ _ rfl

/-- The coordinate morphism of a positive root subgroup of the upper triangular subgroup is
surjective. -/
theorem rootSubgroupCoordinateMap_surjective (h : α.i < α.j) :
    Function.Surjective (rootSubgroupCoordinateMap R α h).hom := by
  have hs := splitFormRootSubgroupCoordinateMap_surjective α R
  rw [← coordinateMap_comp_rootSubgroupCoordinateMap R α h, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.coe_comp] at hs
  exact hs.of_comp

/-- **The positive root subgroup** `x_α : 𝔾ₐ → B`, where `B` is the upper triangular subgroup of
`ker(det) ⊆ O(q_l)`. -/
noncomputable def rootSubgroup (h : α.i < α.j) :
    AdditiveGroup.groupScheme R ⟶ groupScheme R l :=
  eqToHom (AdditiveGroup.groupScheme_def R) ≫
    (hopfSpec (CommRingCat.of R)).map (rootSubgroupCoordinateMap R α h).op

/-- A positive root subgroup is relative spectrum applied to its coordinate morphism. -/
theorem rootSubgroup_def (h : α.i < α.j) :
    rootSubgroup R α h =
      eqToHom (AdditiveGroup.groupScheme_def R) ≫
        (hopfSpec (CommRingCat.of R)).map (rootSubgroupCoordinateMap R α h).op :=
  (rfl)

/-- **A positive root subgroup of `ker(det) ⊆ O(q_l)` factors through the upper triangular
subgroup.** -/
@[reassoc (attr := simp)]
theorem rootSubgroup_comp_inclusion (h : α.i < α.j) :
    rootSubgroup R α h ≫ inclusion R l = splitFormRootSubgroup α R := by
  rw [rootSubgroup_def, inclusion_def, CommHopfAlgCat.quotientSpecMapOfLe_def,
    splitFormRootSubgroup_def, Category.assoc, ← Functor.map_comp, ← op_comp, ← coordinateMap_def,
    coordinateMap_comp_rootSubgroupCoordinateMap]

/-- A positive root subgroup is a closed subgroup scheme of the upper triangular subgroup. -/
instance isClosedImmersion_rootSubgroup (h : α.i < α.j) :
    IsClosedImmersion (rootSubgroup R α h).hom.hom.left := by
  rw [rootSubgroup_def]
  exact (CommHopfAlgCat.isClosedImmersion_eqToHom_comp_hopfSpec_map_iff
    (AdditiveGroup.groupScheme_def R) _).mpr (rootSubgroupCoordinateMap_surjective R α h)

/-- **A positive root subgroup of the upper triangular subgroup on points**: the point attached to
a point `f` of `𝔾ₐ` has matrix `x_α(a)`, where `a` is the additive parameter of `f`. -/
@[simp]
theorem pointsMulEquiv_rootSubgroupCoordinateMap {A : Type w} [CommRing A] [Algebra R A]
    (h : α.i < α.j)
    (f : HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R)
      (CommAlgCat.of R A)) :
    (pointsMulEquiv R l (A := A)
        (toConv (f.ofConv.comp (rootSubgroupCoordinateMap R α h).hom)) : GL (Fin l) A) =
      splitFormRootHom α A (AdditiveGroup.gaPointsMulEquiv f) := by
  -- The point of `GL_l` factors through the upper triangular subgroup and through `ker(det)`.
  have hB := CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
    (definingHopfIdeal R l) (rootSubgroupCoordinateMap R α h) _
    (CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _) (CommAlgCat.of R A) f
  have hdet := CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
    (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l))
    (splitFormRootSubgroupCoordinateMap α R) _ rfl (CommAlgCat.of R A) f
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply (rootSubgroupCoordinateMap R α h)] at hB
  rw [← pointsMulEquiv_coe, ← hB, hdet, mapPointsFunctor_splitFormRootSubgroupCoordinateMap_app,
    QuadraticOrthogonal.detKernelPointsMulEquiv_coe,
    detKernelPointsMulEquiv_splitFormRootSubgroupPoints, coe_splitFormRootPoints]

section Even

variable {n : ℕ} [NeZero n] (α : SplitFormRootIndex (2 * n))

/-- Restricting from `SO(q_{2n})` to the upper triangular subgroup and then to a positive root
subgroup is restriction to that root subgroup. -/
@[reassoc (attr := simp)]
theorem evenCoordinateMap_comp_rootSubgroupCoordinateMap (h : α.i < α.j) :
    evenCoordinateMap R n ≫ rootSubgroupCoordinateMap R α h =
      splitEvenRootSubgroupCoordinateMap α R := by
  refine CommHopfAlgCat.mkQuotient_hom_ext ?_
  rw [mkQuotient_comp_evenCoordinateMap_assoc, coordinateMap_comp_rootSubgroupCoordinateMap,
    mkQuotient_comp_splitEvenRootSubgroupCoordinateMap]

/-- **A positive root subgroup of `SO(q_{2n})` factors through the upper triangular subgroup.** -/
@[reassoc (attr := simp)]
theorem rootSubgroup_comp_evenInclusion (h : α.i < α.j) :
    rootSubgroup R α h ≫ evenInclusion R n = splitEvenRootSubgroup α R := by
  rw [rootSubgroup_def, evenInclusion_def, splitEvenRootSubgroup_def, Category.assoc,
    ← Functor.map_comp, ← op_comp, evenCoordinateMap_comp_rootSubgroupCoordinateMap]

end Even

end SplitFormUpperTriangular

end TauCeti.AntidiagonalSpecialOrthogonal
