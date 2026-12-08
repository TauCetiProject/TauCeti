/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.GroupTheory.DoubleCoset.Generation
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Parabolic subgroups of `SL₂`

Let `B` be the upper-triangular closed subgroup scheme of `SL₂`, cut out by
`SpecialLinear.Borel.definingHopfIdeal k`. The Weyl group of `SL₂` has a single simple
reflection, so the classification of parabolic subgroups has only two standard parabolics:
`B` itself and the whole group.

**Overgroups of `B`.** Over every field, a reduced closed subgroup scheme of `SL₂` containing `B`
is either `B` or `SL₂`. On points over an algebraic closure `K` this is the rank-one Bruhat
decomposition `SL₂(K) = B(K) ⊔ B(K) S B(K)`: a subgroup containing `B(K)` and one element outside
it contains the Weyl element `S`, and `B(K)` and `S` generate `SL₂(K)`. Point separation for
reduced quotients then recovers the defining Hopf ideal. Smooth subgroups are reduced in every
characteristic, and by Cartier's theorem in characteristic zero the reducedness hypothesis can be
dropped. In positive characteristic it cannot: the Frobenius preimage of `B` contains `B` and has
the same points, but it is neither `B` nor `SL₂`.

**Parabolic subgroups.** Over an algebraically closed field, a closed subgroup scheme of `SL₂` is
parabolic exactly when it is either the whole group or a Borel subgroup, and not both: the whole
group is not solvable. Since the Borel subgroups are the conjugates of `B`, every parabolic
subgroup of `SL₂` is conjugate to exactly one of `B` and `SL₂`.

## Main declarations

All declarations below are in the `TauCeti.SpecialLinear.Borel` namespace.

* `definingHopfIdeal_ne_bot`: `B` is a proper closed subgroup of `SL₂`.
* `eq_definingHopfIdeal_or_eq_bot_of_le`: a reduced closed subgroup containing `B` is `B` or `SL₂`.
* `isReduced_and_le_definingHopfIdeal_iff`: the reduced closed subgroups containing `B` are
  exactly `B` and `SL₂`.
* `eq_definingHopfIdeal_or_eq_bot_of_le_of_charZero`: the same in characteristic zero, without
  the reducedness hypothesis.
* `not_isBorelOverAlgClosed_bot`: `SL₂` is not a Borel subgroup of itself.
* `isParabolicOverAlgClosed_iff_eq_bot_or_isBorelOverAlgClosed`: the parabolic subgroups of `SL₂`
  are `SL₂` and its Borel subgroups.
* `isParabolicOverAlgClosed_iff_eq_bot_or_exists_eq_conjugate`: the parabolic subgroups of `SL₂`
  are `SL₂` and the conjugates of `B`.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §28.3 and §30.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 21.91.
-/

public section

open scoped MatrixGroups

namespace TauCeti.SpecialLinear.Borel

universe u

variable (R : Type u) [CommRing R] [Nontrivial R] in
/-- **The standard Borel subgroup of `SL₂` is proper.** The Weyl element
`!![0, -1; 1, 0]` is a rational point of `SL₂` outside the upper-triangular subgroup. -/
theorem definingHopfIdeal_ne_bot : definingHopfIdeal R ≠ ⊥ := by
  intro h
  let e := SpecialLinear.pointsMulEquiv (R := R) (A := R) 2
  have hS : e.symm ((ModularGroup.S : SL(2, ℤ)) : SL(2, R)) ∈
      CommHopfAlgCat.quotientPointsSubgroup (SpecialLinear.coordinateHopfAlgebra R 2)
        (definingHopfIdeal R) (CommAlgCat.of R R) := by
    rw [h, CommHopfAlgCat.quotientPointsSubgroup_bot]
    exact Subgroup.mem_top _
  rw [mem_definingPointsSubgroup_iff, MulEquiv.apply_symm_apply, SL2Borel.mem_iff] at hS
  simp [ModularGroup.coe_S] at hS

section Field

variable {k : Type u} [Field k]

/-- The quotient of `O(SL₂)` by the zero Hopf ideal is reduced: it is isomorphic to the smooth
coordinate algebra of `SL₂`. -/
private theorem isReduced_quotient_bot :
    IsReduced (CommHopfAlgCat.quotient (SpecialLinear.coordinateHopfAlgebra k 2) ⊥) := by
  have hsmooth := (smoothCommHopfAlgProperty k).prop_of_iso
    (CommHopfAlgCat.quotientBotIso (SpecialLinear.coordinateHopfAlgebra k 2)).symm
    ((smoothCommHopfAlgProperty_iff _).mpr inferInstance)
  let _ := (smoothCommHopfAlgProperty_iff _).mp hsmooth
  exact isReduced_of_smooth k _

/-- **Reduced closed overgroups of the standard Borel subgroup of `SL₂`.** Over a field, a
reduced closed subgroup scheme of `SL₂` containing the upper-triangular subgroup `B` is either
`B` or the whole group. Containment of closed subgroups is the reversed inequality of their
Hopf ideals, and the whole group is cut out by `⊥`. -/
theorem eq_definingHopfIdeal_or_eq_bot_of_le
    {I : HopfIdeal k (SpecialLinear.coordinateHopfAlgebra k 2)} (hIB : I ≤ definingHopfIdeal k)
    [IsReduced (CommHopfAlgCat.quotient (SpecialLinear.coordinateHopfAlgebra k 2) I)] :
    I = definingHopfIdeal k ∨ I = ⊥ := by
  let K := AlgebraicClosure k
  let H := SpecialLinear.coordinateHopfAlgebra k 2
  let e := SpecialLinear.pointsMulEquiv (R := k) (A := K) 2
  -- The image in `SL₂(K)` of the geometric points of the subgroup cut out by `I`.
  let P := (CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k K)).map e.toMonoidHom
  have hBP : SL2Borel K ≤ P := fun g hg ↦ Subgroup.mem_map_equiv.mpr
    (CommHopfAlgCat.quotientPointsSubgroup_le_of_le H hIB (CommAlgCat.of k K)
      ((mem_definingPointsSubgroup_iff k (e.symm g)).mpr (by rwa [MulEquiv.apply_symm_apply])))
  -- By the rank-one Bruhat decomposition, `P` is `B(K)` or `SL₂(K)`.
  rcases Subgroup.eq_or_eq_top_of_le_of_notMem_imp_mem_doubleCoset (SL2Borel K) P _
    SL2Borel.mem_doubleCoset_modularGroup_S_of_notMem hBP with hP | hP
  · refine Or.inl (le_antisymm hIB (HopfIdeal.le_of_quotientPointsSubgroup_le (K := K)
      fun q hq ↦ (mem_definingPointsSubgroup_iff k q).mpr ?_))
    rw [← hP]
    exact Subgroup.mem_map_of_mem e.toMonoidHom hq
  · have := isReduced_quotient_bot (k := k)
    refine Or.inr (le_bot_iff.mp (HopfIdeal.le_of_quotientPointsSubgroup_le (K := K)
      fun q _ ↦ ?_))
    obtain ⟨q', hq', hqq'⟩ := Subgroup.mem_map.mp (hP ▸ Subgroup.mem_top (e q) : e q ∈ P)
    rwa [e.injective hqq'] at hq'

/-- **The reduced closed overgroups of the standard Borel subgroup of `SL₂` are `B` and
`SL₂`.** Over a field, a closed subgroup scheme of `SL₂` is reduced and contains the
upper-triangular subgroup `B` exactly when it is `B` or the whole group. -/
theorem isReduced_and_le_definingHopfIdeal_iff
    (I : HopfIdeal k (SpecialLinear.coordinateHopfAlgebra k 2)) :
    (IsReduced (CommHopfAlgCat.quotient (SpecialLinear.coordinateHopfAlgebra k 2) I) ∧
        I ≤ definingHopfIdeal k) ↔
      I = definingHopfIdeal k ∨ I = ⊥ := by
  refine ⟨fun ⟨_, hIB⟩ ↦ eq_definingHopfIdeal_or_eq_bot_of_le hIB, ?_⟩
  rintro (rfl | rfl)
  · let _ := (smoothCommHopfAlgProperty_iff _).mp
      (SpecialLinear.UpperTriangular.smoothCommHopfAlgProperty_coordinateHopfAlgebra k 2)
    exact ⟨isReduced_of_smooth k _, le_rfl⟩
  · exact ⟨isReduced_quotient_bot, bot_le⟩

/-- **In characteristic zero, every closed overgroup of the standard Borel subgroup of `SL₂` is
`B` or `SL₂`.** By Cartier's theorem the quotient coordinate algebra is smooth, hence reduced, so
no reducedness hypothesis is needed. -/
theorem eq_definingHopfIdeal_or_eq_bot_of_le_of_charZero [CharZero k]
    {I : HopfIdeal k (SpecialLinear.coordinateHopfAlgebra k 2)} (hIB : I ≤ definingHopfIdeal k) :
    I = definingHopfIdeal k ∨ I = ⊥ := by
  let _ := (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k
    (CommHopfAlgCat.quotient (SpecialLinear.coordinateHopfAlgebra k 2) I))
  have := isReduced_of_smooth k
    (CommHopfAlgCat.quotient (SpecialLinear.coordinateHopfAlgebra k 2) I)
  exact eq_definingHopfIdeal_or_eq_bot_of_le hIB

end Field

section AlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **`SL₂` is not a Borel subgroup of itself**: over an algebraically closed field, every Borel
subgroup of `SL₂` is a conjugate of the proper subgroup `B`. -/
theorem not_isBorelOverAlgClosed_bot :
    ¬ HopfIdeal.IsBorelOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2)) ⊥ := by
  intro h
  obtain ⟨g, hg⟩ := (SpecialLinear.UpperTriangular.isBorelOverAlgClosed_iff_exists_eq_conjugate
    ⊥).mp h
  -- Every rational point lies in the whole group, so conjugation fixes `⊥`.
  have hbot := HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup
    (⊥ : HopfIdeal k (SpecialLinear.coordinateHopfAlgebra k 2)) (g := g⁻¹)
    (by rw [CommHopfAlgCat.quotientPointsSubgroup_bot]; exact Subgroup.mem_top _)
  apply definingHopfIdeal_ne_bot k
  rw [← HopfIdeal.conjugate_inv_conjugate (definingHopfIdeal k) g, ← hg, hbot]

/-- **The parabolic subgroups of `SL₂` are `SL₂` and its Borel subgroups.** Over an algebraically
closed field, a closed subgroup scheme of `SL₂` is parabolic exactly when it is the whole group or
a Borel subgroup. The two cases exclude each other by `not_isBorelOverAlgClosed_bot`. -/
theorem isParabolicOverAlgClosed_iff_eq_bot_or_isBorelOverAlgClosed
    (I : HopfIdeal k (SpecialLinear.coordinateHopfAlgebra k 2)) :
    HopfIdeal.IsParabolicOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2)) I ↔
      I = ⊥ ∨ HopfIdeal.IsBorelOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2)) I := by
  have hB := SpecialLinear.UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k 2
  refine ⟨fun hI ↦ ?_, ?_⟩
  · -- Conjugate `I` over `B`; the conjugate is a smooth overgroup of `B`, hence `B` or `SL₂`.
    obtain ⟨g, hg⟩ := hI.exists_conjugate_le hB
    let _ : Algebra.Smooth k (CommHopfAlgCat.quotient (SpecialLinear.coordinateHopfAlgebra k 2)
        (I.conjugate g)) :=
      (smoothCommHopfAlgProperty_iff _).mp (hI.conjugate g).smooth
    have := isReduced_of_smooth k
      (CommHopfAlgCat.quotient (SpecialLinear.coordinateHopfAlgebra k 2) (I.conjugate g))
    rcases eq_definingHopfIdeal_or_eq_bot_of_le hg with h | h
    · refine Or.inr ?_
      simpa only [← h, HopfIdeal.conjugate_inv_conjugate] using hB.conjugate g⁻¹
    · -- Every rational point lies in the whole group, so conjugation fixes `⊥`.
      have hbot := HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup
        (⊥ : HopfIdeal k (SpecialLinear.coordinateHopfAlgebra k 2)) (g := g⁻¹)
        (by rw [CommHopfAlgCat.quotientPointsSubgroup_bot]; exact Subgroup.mem_top _)
      refine Or.inl ?_
      rw [← HopfIdeal.conjugate_inv_conjugate I g, h, hbot]
  · rintro (rfl | hI)
    · exact (HopfIdeal.isParabolicOverAlgClosed_bot_iff _).mpr
        ⟨inferInstance, (smoothCommHopfAlgProperty_iff _).mpr inferInstance⟩
    · exact hI.isParabolicOverAlgClosed

/-- **Every parabolic subgroup of `SL₂` is `SL₂` or a conjugate of `B`.** Over an algebraically
closed field, a closed subgroup scheme of `SL₂` is parabolic exactly when it is the whole group or
the conjugate of the upper-triangular subgroup by a rational point. -/
theorem isParabolicOverAlgClosed_iff_eq_bot_or_exists_eq_conjugate
    (I : HopfIdeal k (SpecialLinear.coordinateHopfAlgebra k 2)) :
    HopfIdeal.IsParabolicOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2)) I ↔
      I = ⊥ ∨ ∃ g : WithConv (SpecialLinear.coordinateHopfAlgebra k 2 →ₐ[k] k),
        I = (definingHopfIdeal k).conjugate g := by
  rw [isParabolicOverAlgClosed_iff_eq_bot_or_isBorelOverAlgClosed,
    SpecialLinear.UpperTriangular.isBorelOverAlgClosed_iff_exists_eq_conjugate]

end AlgClosed

end TauCeti.SpecialLinear.Borel
