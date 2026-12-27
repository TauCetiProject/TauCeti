/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.RankOne.Normalizer
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.WeylPoint
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Connected
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.UpperTriangular.Connected
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.UpperTriangular.Opposite
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Overgroup

/-!
# Closed subgroups of `SL₂` containing the diagonal torus

Let `T` be the diagonal torus of `SL₂` over a field `k`. This file classifies the closed subgroup
schemes of `SL₂` that contain `T`.

* For an arbitrary one, the reduced subgroup is one of the five in the next item.
* The reduced ones are `T`, its normalizer `N(T)`, the upper-triangular subgroup `B`, the
  lower-triangular subgroup `w B w⁻¹`, and `SL₂`. All five are smooth, so over every field, perfect
  or not, a reduced closed subgroup containing `T` is smooth.
* The smooth connected ones are `T`, `B`, `w B w⁻¹` and `SL₂`. The normalizer is the only one of
  the five that is not connected.
* In characteristic zero every closed subgroup containing `T` is one of the five, by Cartier's
  theorem.

Reduced closed subgroups are determined by their points over an algebraic closure, so the
classification follows from that of the subgroups of the abstract group `SL₂(K)` containing the
diagonal matrices, `Matrix.SpecialLinearGroup.diagonalTorus_two_le_iff`, once the points of the five
subgroup schemes are known and these are shown to be reduced.

Containment of closed subgroups is the reversed inequality of their Hopf ideals: a subgroup
contains `T` when its ideal is at most `diagonalTorusDefiningIdeal 1 k`, and `⊥` cuts out `SL₂`.

## Main declarations

* `TauCeti.SpecialLinear.le_diagonalTorusDefiningIdeal_one_iff_radical`: the reduced subgroups of
  the closed subgroups of `SL₂` containing `T`.
* `TauCeti.SpecialLinear.isReduced_and_le_diagonalTorusDefiningIdeal_one_iff`: the reduced closed
  subgroups of `SL₂` containing `T`.
* `TauCeti.SpecialLinear.smoothCommHopfAlgProperty_quotient_of_le_diagonalTorusDefiningIdeal_one`:
  they are smooth.
* `TauCeti.SpecialLinear.
    smoothCommHopfAlgProperty_and_connectedSpace_and_le_diagonalTorusDefiningIdeal_one_iff`:
  the smooth connected closed subgroups of `SL₂` containing `T`.
* `TauCeti.SpecialLinear.le_diagonalTorusDefiningIdeal_one_iff_of_charZero`: in characteristic
  zero, all closed subgroups of `SL₂` containing `T`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Lemma VI.11.2, p. 237, which uses the classification of the connected subgroups.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
* The passage from geometric points to Hopf ideals follows
  `TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.Parabolic`.
-/

public section

open CategoryTheory WithConv Matrix
open scoped MatrixGroups

namespace TauCeti.SpecialLinear

universe u

variable {k : Type u} [Field k]

/-- The group of geometric points of a closed subgroup of `SL₂`, as a group of matrices. -/
private noncomputable def geometricPoints (I : HopfIdeal k (coordinateHopfAlgebra k 2)) :
    Subgroup SL(2, AlgebraicClosure k) :=
  (CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k 2) I
    (CommAlgCat.of k (AlgebraicClosure k))).map
      (pointsMulEquiv (R := k) (A := AlgebraicClosure k) 2).toMonoidHom

/-- A matrix is a geometric point of a closed subgroup exactly when the corresponding point of
`SL₂` is. -/
private theorem mem_geometricPoints_iff {I : HopfIdeal k (coordinateHopfAlgebra k 2)}
    {g : SL(2, AlgebraicClosure k)} :
    g ∈ geometricPoints I ↔ (pointsMulEquiv (R := k) (A := AlgebraicClosure k) 2).symm g ∈
      CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k 2) I
        (CommAlgCat.of k (AlgebraicClosure k)) :=
  Subgroup.mem_map_equiv

/-- A reduced closed subgroup is contained in another closed subgroup exactly when its geometric
points are. -/
private theorem geometricPoints_le_iff {I J : HopfIdeal k (coordinateHopfAlgebra k 2)}
    [IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) J)] :
    geometricPoints J ≤ geometricPoints I ↔ I ≤ J := by
  rw [geometricPoints, geometricPoints,
    Subgroup.map_le_map_iff_of_injective
      (pointsMulEquiv (R := k) (A := AlgebraicClosure k) 2).injective]
  exact ⟨HopfIdeal.le_of_quotientPointsSubgroup_le,
    fun h ↦ CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ h _⟩

/-- The geometric points of the diagonal torus are the diagonal matrices. -/
private theorem geometricPoints_diagonalTorus :
    geometricPoints (diagonalTorusDefiningIdeal 1 k) =
      SpecialLinearGroup.diagonalTorus (AlgebraicClosure k) 2 :=
  map_quotientPointsSubgroup_diagonalTorusDefiningIdeal 1 k (AlgebraicClosure k)

/-- The geometric points of the normalizer of the diagonal torus are the monomial matrices. -/
private theorem geometricPoints_normalizer :
    geometricPoints (diagonalTorusDefiningIdeal 1 k).normalizer =
      (monomialGL (AlgebraicClosure k) 2).comap SpecialLinearGroup.toGL := by
  ext g
  rw [mem_geometricPoints_iff,
    mem_quotientPointsSubgroup_normalizer_diagonalTorusDefiningIdeal_one_iff.{u, u},
    MulEquiv.apply_symm_apply, Subgroup.mem_comap, SpecialLinearGroup.toGL_mem_monomialGL_two_iff]
  have hdet := SpecialLinearGroup.fin_two_mul_sub_mul_eq_one g
  grind

/-- The geometric points of `B` are the upper-triangular matrices. -/
private theorem geometricPoints_borel :
    geometricPoints (Borel.definingHopfIdeal k) = SL2Borel (AlgebraicClosure k) := by
  ext g
  rw [mem_geometricPoints_iff, Borel.mem_definingPointsSubgroup_iff, MulEquiv.apply_symm_apply]

/-- The geometric points of `w B w⁻¹` are the conjugates of the upper-triangular matrices by
`ModularGroup.S`. -/
private theorem geometricPoints_conjugate_borel :
    geometricPoints ((Borel.definingHopfIdeal k).conjugate (weylPoint k)) =
      (SL2Borel (AlgebraicClosure k)).map (MulAut.conj
        ((ModularGroup.S : SL(2, ℤ)) : SL(2, AlgebraicClosure k))).toMonoidHom := by
  ext g
  rw [mem_geometricPoints_iff, UpperTriangular.mem_quotientPointsSubgroup_conjugate_weylPoint_iff,
    MulEquiv.apply_symm_apply, SL2Borel.mem_map_conj_modularGroup_S_iff]

/-- Every matrix is a geometric point of `SL₂`. -/
private theorem geometricPoints_bot :
    geometricPoints (⊥ : HopfIdeal k (coordinateHopfAlgebra k 2)) = ⊤ := by
  rw [geometricPoints, CommHopfAlgCat.quotientPointsSubgroup_bot,
    Subgroup.map_top_of_surjective _ (MulEquiv.surjective _)]

/-- The matrix classification, read on geometric points: a closed subgroup contains the diagonal
torus exactly when its geometric points are those of one of the five subgroups. No reducedness is
needed, since only the torus has to be determined by its points. -/
private theorem le_diagonalTorusDefiningIdeal_iff_geometricPoints
    (I : HopfIdeal k (coordinateHopfAlgebra k 2)) :
    I ≤ diagonalTorusDefiningIdeal 1 k ↔
      geometricPoints I = geometricPoints (diagonalTorusDefiningIdeal 1 k) ∨
      geometricPoints I = geometricPoints (diagonalTorusDefiningIdeal 1 k).normalizer ∨
      geometricPoints I = geometricPoints (Borel.definingHopfIdeal k) ∨
      geometricPoints I = geometricPoints ((Borel.definingHopfIdeal k).conjugate (weylPoint k)) ∨
      geometricPoints I = geometricPoints ⊥ := by
  rw [← geometricPoints_le_iff, geometricPoints_diagonalTorus, geometricPoints_normalizer,
    geometricPoints_borel, geometricPoints_conjugate_borel, geometricPoints_bot]
  exact SpecialLinearGroup.diagonalTorus_two_le_iff IsAlgClosed.isSquare

/-- The five subgroups of the classification are reduced and contain the diagonal torus. -/
private theorem isReduced_and_le_of_eq_or {I : HopfIdeal k (coordinateHopfAlgebra k 2)}
    (h : I = diagonalTorusDefiningIdeal 1 k ∨ I = (diagonalTorusDefiningIdeal 1 k).normalizer ∨
      I = Borel.definingHopfIdeal k ∨ I = (Borel.definingHopfIdeal k).conjugate (weylPoint k) ∨
      I = ⊥) :
    IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) I) ∧
      I ≤ diagonalTorusDefiningIdeal 1 k := by
  refine ⟨?_, (le_diagonalTorusDefiningIdeal_iff_geometricPoints I).mpr <|
    h.imp (congrArg _) <| .imp (congrArg _) <| .imp (congrArg _) <| .imp (congrArg _) (congrArg _)⟩
  rcases h with rfl | rfl | rfl | rfl | rfl
  · infer_instance
  · exact isReduced_of_smoothCommHopfAlgProperty
      (smoothCommHopfAlgProperty_quotient_normalizer_diagonalTorusDefiningIdeal_one k)
  · exact isReduced_of_smoothCommHopfAlgProperty
      (UpperTriangular.smoothCommHopfAlgProperty_coordinateHopfAlgebra k 2)
  · exact isReduced_of_smoothCommHopfAlgProperty
      (UpperTriangular.smoothCommHopfAlgProperty_quotient_conjugate_weylPoint k)
  · exact (CommHopfAlgCat.isReduced_quotient_bot_iff _).mpr inferInstance

/-- **The reduced subgroup of a closed subgroup of `SL₂` containing the diagonal torus.** Over every
field, a closed subgroup scheme of `SL₂`, reduced or not, contains the diagonal torus `T` exactly
when the radical of its ideal cuts out `T`, the normalizer of `T`, the upper-triangular subgroup,
the lower-triangular subgroup, or `SL₂`. -/
theorem le_diagonalTorusDefiningIdeal_one_iff_radical
    (I : HopfIdeal k (coordinateHopfAlgebra k 2)) :
    I ≤ diagonalTorusDefiningIdeal 1 k ↔
      I.toIdeal.radical = (diagonalTorusDefiningIdeal 1 k).toIdeal ∨
        I.toIdeal.radical = (diagonalTorusDefiningIdeal 1 k).normalizer.toIdeal ∨
        I.toIdeal.radical = (Borel.definingHopfIdeal k).toIdeal ∨
        I.toIdeal.radical = ((Borel.definingHopfIdeal k).conjugate (weylPoint k)).toIdeal ∨
        I.toIdeal.radical = (⊥ : HopfIdeal k (coordinateHopfAlgebra k 2)).toIdeal := by
  have hrad {J : HopfIdeal k (coordinateHopfAlgebra k 2)}
      (hJ : IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) J))
      (h : geometricPoints I = geometricPoints J) : I.toIdeal.radical = J.toIdeal := by
    refine le_antisymm (((Ideal.isRadical_iff_quotient_reduced _).mpr hJ).radical_le_iff.mpr
      (HopfIdeal.toIdeal_le_toIdeal.mpr (geometricPoints_le_iff.mp h.ge))) ?_
    exact HopfIdeal.toIdeal_le_radical_of_quotientPointsSubgroup_le (K := AlgebraicClosure k)
      ((Subgroup.map_le_map_iff_of_injective
        (pointsMulEquiv (R := k) (A := AlgebraicClosure k) 2).injective).mp h.le)
  constructor
  · intro h
    exact ((le_diagonalTorusDefiningIdeal_iff_geometricPoints I).mp h).imp
      (hrad (isReduced_and_le_of_eq_or (.inl rfl)).1) <|
      .imp (hrad (isReduced_and_le_of_eq_or (.inr (.inl rfl))).1) <|
      .imp (hrad (isReduced_and_le_of_eq_or (.inr (.inr (.inl rfl)))).1) <|
      .imp (hrad (isReduced_and_le_of_eq_or (.inr (.inr (.inr (.inl rfl))))).1)
        (hrad (isReduced_and_le_of_eq_or (.inr (.inr (.inr (.inr rfl))))).1)
  · have hle {J : HopfIdeal k (coordinateHopfAlgebra k 2)}
        (hJ : J ≤ diagonalTorusDefiningIdeal 1 k) (h : I.toIdeal.radical = J.toIdeal) :
        I ≤ diagonalTorusDefiningIdeal 1 k :=
      le_trans (HopfIdeal.toIdeal_le_toIdeal.mp (Ideal.le_radical.trans h.le)) hJ
    rintro (h | h | h | h | h)
    · exact hle (isReduced_and_le_of_eq_or (.inl rfl)).2 h
    · exact hle (isReduced_and_le_of_eq_or (.inr (.inl rfl))).2 h
    · exact hle (isReduced_and_le_of_eq_or (.inr (.inr (.inl rfl)))).2 h
    · exact hle (isReduced_and_le_of_eq_or (.inr (.inr (.inr (.inl rfl))))).2 h
    · exact hle (isReduced_and_le_of_eq_or (.inr (.inr (.inr (.inr rfl))))).2 h

/-- **Reduced closed subgroups of `SL₂` containing the diagonal torus.** Over every field, a closed
subgroup scheme of `SL₂` is reduced and contains the diagonal torus `T` exactly when it is `T`, the
normalizer of `T`, the upper-triangular subgroup, the lower-triangular subgroup, or `SL₂`.
Containment of closed subgroups is the reversed inequality of their Hopf ideals, and the whole
group is cut out by `⊥`. -/
theorem isReduced_and_le_diagonalTorusDefiningIdeal_one_iff
    (I : HopfIdeal k (coordinateHopfAlgebra k 2)) :
    IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) I) ∧
        I ≤ diagonalTorusDefiningIdeal 1 k ↔
      I = diagonalTorusDefiningIdeal 1 k ∨ I = (diagonalTorusDefiningIdeal 1 k).normalizer ∨
        I = Borel.definingHopfIdeal k ∨ I = (Borel.definingHopfIdeal k).conjugate (weylPoint k) ∨
        I = ⊥ := by
  refine ⟨fun ⟨hred, hI⟩ ↦ ?_, isReduced_and_le_of_eq_or⟩
  have heq {J : HopfIdeal k (coordinateHopfAlgebra k 2)} (h : I.toIdeal.radical = J.toIdeal) :
      I = J := by
    rw [((Ideal.isRadical_iff_quotient_reduced _).mpr hred).radical] at h
    exact le_antisymm (HopfIdeal.toIdeal_le_toIdeal.mp h.le) (HopfIdeal.toIdeal_le_toIdeal.mp h.ge)
  exact ((le_diagonalTorusDefiningIdeal_one_iff_radical I).mp hI).imp heq <|
    .imp heq <| .imp heq <| .imp heq heq

/-- **Every reduced closed subgroup of `SL₂` containing the diagonal torus is smooth**, over every
field, perfect or not. -/
theorem smoothCommHopfAlgProperty_quotient_of_le_diagonalTorusDefiningIdeal_one
    {I : HopfIdeal k (coordinateHopfAlgebra k 2)} (hI : I ≤ diagonalTorusDefiningIdeal 1 k)
    [hred : IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) I)] :
    smoothCommHopfAlgProperty k (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) I) := by
  rcases (isReduced_and_le_diagonalTorusDefiningIdeal_one_iff I).mp ⟨hred, hI⟩ with
    rfl | rfl | rfl | rfl | rfl
  · exact (torusCommHopfAlgProperty_quotient_diagonalTorusDefiningIdeal 1 k).smooth
  · exact smoothCommHopfAlgProperty_quotient_normalizer_diagonalTorusDefiningIdeal_one k
  · exact UpperTriangular.smoothCommHopfAlgProperty_coordinateHopfAlgebra k 2
  · exact UpperTriangular.smoothCommHopfAlgProperty_quotient_conjugate_weylPoint k
  · exact (smoothCommHopfAlgProperty k).prop_of_iso (CommHopfAlgCat.quotientBotIso _).symm
      ((smoothCommHopfAlgProperty_iff _).mpr inferInstance)

/-- **Smooth connected closed subgroups of `SL₂` containing the diagonal torus.** Over every field,
a closed subgroup scheme of `SL₂` is smooth and connected and contains the diagonal torus `T`
exactly when it is `T`, one of the two Borel subgroups containing `T`, or `SL₂`. -/
theorem smoothCommHopfAlgProperty_and_connectedSpace_and_le_diagonalTorusDefiningIdeal_one_iff
    (I : HopfIdeal k (coordinateHopfAlgebra k 2)) :
    smoothCommHopfAlgProperty k (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) I) ∧
        ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) I)) ∧
        I ≤ diagonalTorusDefiningIdeal 1 k ↔
      I = diagonalTorusDefiningIdeal 1 k ∨ I = Borel.definingHopfIdeal k ∨
        I = (Borel.definingHopfIdeal k).conjugate (weylPoint k) ∨ I = ⊥ := by
  constructor
  · rintro ⟨hsmooth, hconn, hI⟩
    rcases (isReduced_and_le_diagonalTorusDefiningIdeal_one_iff I).mp
      ⟨isReduced_of_smoothCommHopfAlgProperty hsmooth, hI⟩ with h | rfl | h | h | h
    · exact .inl h
    · exact absurd hconn
        (not_connectedSpace_quotient_normalizer_diagonalTorusDefiningIdeal_one k)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · intro h
    obtain ⟨_, hI⟩ := (isReduced_and_le_diagonalTorusDefiningIdeal_one_iff I).mpr
      (h.imp_right .inr)
    refine ⟨smoothCommHopfAlgProperty_quotient_of_le_diagonalTorusDefiningIdeal_one hI, ?_, hI⟩
    rcases h with rfl | rfl | rfl | rfl
    · exact (torusCommHopfAlgProperty_quotient_diagonalTorusDefiningIdeal 1
        k).geometricallyConnected.connectedSpace
    · exact (UpperTriangular.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra
        2 k).connectedSpace
    · have h :=
        UpperTriangular.geometricallyConnectedCommHopfAlgProperty_quotient_conjugate_weylPoint k
      exact h.connectedSpace
    · exact ((geometricallyConnectedCommHopfAlgProperty k).prop_of_iso
        (CommHopfAlgCat.quotientBotIso _).symm
        (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k 2)).connectedSpace

/-- **In characteristic zero, the closed subgroups of `SL₂` containing the diagonal torus** `T` are
`T`, its normalizer, the two Borel subgroups containing `T`, and `SL₂`: by Cartier's theorem no
reducedness hypothesis is needed. In positive characteristic it is: the preimage of `T` under the
Frobenius endomorphism contains `T` and is none of the five. -/
theorem le_diagonalTorusDefiningIdeal_one_iff_of_charZero [CharZero k]
    (I : HopfIdeal k (coordinateHopfAlgebra k 2)) :
    I ≤ diagonalTorusDefiningIdeal 1 k ↔
      I = diagonalTorusDefiningIdeal 1 k ∨ I = (diagonalTorusDefiningIdeal 1 k).normalizer ∨
        I = Borel.definingHopfIdeal k ∨ I = (Borel.definingHopfIdeal k).conjugate (weylPoint k) ∨
        I = ⊥ := by
  have := HopfIdeal.isReduced_quotient_of_charZero I
  rw [← isReduced_and_le_diagonalTorusDefiningIdeal_one_iff, and_iff_right this]

end TauCeti.SpecialLinear
