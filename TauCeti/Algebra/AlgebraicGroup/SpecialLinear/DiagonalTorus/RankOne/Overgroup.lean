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
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Overgroup

/-!
# Closed subgroups of `SL₂` containing the diagonal torus

Let `T` be the diagonal torus of `SL₂` over a field `k`. This file classifies the closed subgroup
schemes of `SL₂` that contain `T`.

* The reduced ones are `T`, its normalizer `N(T)`, the upper-triangular subgroup `B`, the
  lower-triangular subgroup `w B w⁻¹`, and `SL₂`. All five are smooth, so over every field, perfect
  or not, a reduced closed subgroup containing `T` is smooth.
* The smooth connected ones are `T`, `B`, `w B w⁻¹` and `SL₂`. The normalizer is the only one of
  the five that is not connected.
* In characteristic zero every closed subgroup containing `T` is one of the five, by Cartier's
  theorem.

Reduced closed subgroups are determined by their points over an algebraic closure, so the
classification follows from that of the subgroups of the abstract group `SL₂(K)` containing the
diagonal matrices, `Matrix.SpecialLinearGroup.diagonalTorus_le_iff`, once the points of the five
subgroup schemes are known and these are shown to be reduced.

Containment of closed subgroups is the reversed inequality of their Hopf ideals: a subgroup
contains `T` when its ideal is at most `diagonalTorusDefiningIdeal 1 k`, and `⊥` cuts out `SL₂`.

## Main declarations

* `TauCeti.SpecialLinear.isReduced_and_le_diagonalTorusDefiningIdeal_one_iff`: the reduced closed
  subgroups of `SL₂` containing `T`.
* `TauCeti.SpecialLinear.smoothCommHopfAlgProperty_quotient_of_le_diagonalTorusDefiningIdeal_one`:
  they are smooth.
* `TauCeti.SpecialLinear.smooth_and_connectedSpace_and_le_diagonalTorusDefiningIdeal_one_iff`: the
  smooth connected closed subgroups of `SL₂` containing `T`.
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

/-- The lower-triangular subgroup `w B w⁻¹` of `SL₂` is smooth. -/
private theorem smooth_quotient_conjugate :
    smoothCommHopfAlgProperty k (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2)
      ((Borel.definingHopfIdeal k).conjugate (weylPoint k))) :=
  (smoothCommHopfAlgProperty k).prop_of_iso
    (_root_.CommHopfAlgCat.isoMk (HopfIdeal.quotientConjugationEquiv _ _ (weylPoint k) rfl)).symm
    (UpperTriangular.smoothCommHopfAlgProperty_coordinateHopfAlgebra k 2)

/-- The lower-triangular subgroup `w B w⁻¹` of `SL₂` is geometrically connected. -/
private theorem geometricallyConnected_quotient_conjugate :
    geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2)
      ((Borel.definingHopfIdeal k).conjugate (weylPoint k))) :=
  (geometricallyConnectedCommHopfAlgProperty k).prop_of_iso
    (_root_.CommHopfAlgCat.isoMk (HopfIdeal.quotientConjugationEquiv _ _ (weylPoint k) rfl)).symm
    (UpperTriangular.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra 2 k)

/-- `SL₂`, as a closed subgroup of itself, is smooth. -/
private theorem smooth_quotient_bot :
    smoothCommHopfAlgProperty k (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) ⊥) :=
  (smoothCommHopfAlgProperty k).prop_of_iso (CommHopfAlgCat.quotientBotIso _).symm
    ((smoothCommHopfAlgProperty_iff _).mpr inferInstance)

/-- `SL₂`, as a closed subgroup of itself, is geometrically connected. -/
private theorem geometricallyConnected_quotient_bot :
    geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) ⊥) :=
  (geometricallyConnectedCommHopfAlgProperty k).prop_of_iso (CommHopfAlgCat.quotientBotIso _).symm
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k 2)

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
  have hdet := g.det_coe
  rw [det_fin_two] at hdet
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

/-- The diagonal torus of `SL₂` is reduced. -/
private theorem isReduced_quotient_diagonalTorus :
    IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2)
      (diagonalTorusDefiningIdeal 1 k)) :=
  isReduced_of_smoothCommHopfAlgProperty
    (torusCommHopfAlgProperty_quotient_diagonalTorusDefiningIdeal 1 k).smooth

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
  have := isReduced_quotient_diagonalTorus (k := k)
  rw [← geometricPoints_le_iff, geometricPoints_diagonalTorus, geometricPoints_normalizer,
    geometricPoints_borel, geometricPoints_conjugate_borel, geometricPoints_bot]
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosure k))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  have : Nontrivial (AlgebraicClosure k)ˣ :=
    ⟨Units.mk0 a ha.1, 1, fun h ↦ ha.2 (by simpa using congrArg Units.val h)⟩
  exact SpecialLinearGroup.diagonalTorus_le_iff IsAlgClosed.isSquare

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
  have hT := isReduced_quotient_diagonalTorus (k := k)
  have hN := isReduced_of_smoothCommHopfAlgProperty
    (smoothCommHopfAlgProperty_normalizer_diagonalTorusDefiningIdeal_one k)
  have hB : IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2)
      (Borel.definingHopfIdeal k)) := isReduced_of_smoothCommHopfAlgProperty
    (UpperTriangular.smoothCommHopfAlgProperty_coordinateHopfAlgebra k 2)
  have hB' := isReduced_of_smoothCommHopfAlgProperty (smooth_quotient_conjugate (k := k))
  have hG := isReduced_of_smoothCommHopfAlgProperty (smooth_quotient_bot (k := k))
  have hinj {J : HopfIdeal k (coordinateHopfAlgebra k 2)}
      [IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) I)]
      [IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) J)]
      (h : geometricPoints I = geometricPoints J) : I = J :=
    le_antisymm (geometricPoints_le_iff.mp h.ge) (geometricPoints_le_iff.mp h.le)
  rw [le_diagonalTorusDefiningIdeal_iff_geometricPoints]
  constructor
  · rintro ⟨_, h⟩
    exact h.imp hinj (Or.imp hinj (Or.imp hinj (Or.imp hinj hinj)))
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨inferInstance, by simp⟩

/-- **Every reduced closed subgroup of `SL₂` containing the diagonal torus is smooth**, over every
field, perfect or not. -/
theorem smoothCommHopfAlgProperty_quotient_of_le_diagonalTorusDefiningIdeal_one
    {I : HopfIdeal k (coordinateHopfAlgebra k 2)} (hI : I ≤ diagonalTorusDefiningIdeal 1 k)
    [hred : IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) I)] :
    smoothCommHopfAlgProperty k (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) I) := by
  rcases (isReduced_and_le_diagonalTorusDefiningIdeal_one_iff I).mp ⟨hred, hI⟩ with
    rfl | rfl | rfl | rfl | rfl
  · exact (torusCommHopfAlgProperty_quotient_diagonalTorusDefiningIdeal 1 k).smooth
  · exact smoothCommHopfAlgProperty_normalizer_diagonalTorusDefiningIdeal_one k
  · exact UpperTriangular.smoothCommHopfAlgProperty_coordinateHopfAlgebra k 2
  · exact smooth_quotient_conjugate
  · exact smooth_quotient_bot

/-- **Smooth connected closed subgroups of `SL₂` containing the diagonal torus.** Over every field,
a closed subgroup scheme of `SL₂` is smooth and connected and contains the diagonal torus `T`
exactly when it is `T`, one of the two Borel subgroups containing `T`, or `SL₂`. -/
theorem smooth_and_connectedSpace_and_le_diagonalTorusDefiningIdeal_one_iff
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
    · exact geometricallyConnected_quotient_conjugate.connectedSpace
    · exact geometricallyConnected_quotient_bot.connectedSpace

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
  have := isReduced_of_smoothCommHopfAlgProperty (smoothCommHopfAlgProperty_of_charZero k
    (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) I))
  rw [← isReduced_and_le_diagonalTorusDefiningIdeal_one_iff, and_iff_right this]

end TauCeti.SpecialLinear
