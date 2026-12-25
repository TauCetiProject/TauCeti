/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.AlmostConjugate
public import TauCeti.GroupTheory.QuotientGroup.ThirdIso

/-!
# Almost conjugacy of finite-index subgroups

For an infinite ambient group the finite sets to count are the cosets fixed by each element.
If a normal subgroup lies in both subgroups, passing to its quotient preserves those sets up to
equivalence. In particular a common normal subgroup of finite index reduces the comparison to
ordinary almost conjugacy in a finite group.
-/

public section

open MulAction QuotientGroup

variable {G : Type*} [Group G] {H K N : Subgroup G}

/-- The coset equivalence for the third isomorphism theorem intertwines left translation
with left translation by the image of the translating element. -/
@[to_additive /-- The coset equivalence for the third isomorphism theorem intertwines translation
with translation by the image of the translating element. -/]
theorem QuotientGroup.quotientEquivQuotientMapOfLE_smul [N.Normal] (h : N ≤ H)
    (g : G) (x : G ⧸ H) :
    quotientEquivQuotientMapOfLE h (g • x) =
      mk' N g • quotientEquivQuotientMapOfLE h x := by
  refine QuotientGroup.induction_on x fun y ↦ ?_
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, quotientEquivQuotientMapOfLE_mk,
    quotientEquivQuotientMapOfLE_mk]
  rfl

namespace Subgroup

/-- Two subgroups have finite index and every group element fixes equally many left cosets
of each. The finiteness conditions exclude spurious equalities of infinite counts in `Nat.card`. -/
structure AlmostConjugateOfFiniteIndex (H K : Subgroup G) : Prop where
  /-- The first coset space is finite. -/
  finiteIndex_left : H.FiniteIndex
  /-- The second coset space is finite. -/
  finiteIndex_right : K.FiniteIndex
  /-- Each element fixes the same number of cosets in both actions. -/
  natCard_fixedBy_eq (g : G) : Nat.card (fixedBy (G ⧸ H) g) = Nat.card (fixedBy (G ⧸ K) g)

/-- In a finite group the fixed-coset relation agrees with Gassmann equivalence. -/
theorem almostConjugateOfFiniteIndex_iff_almostConjugate [Finite G] :
    H.AlmostConjugateOfFiniteIndex K ↔ H.AlmostConjugate K := by
  rw [almostConjugate_iff_forall_natCard_fixedBy_eq]
  exact ⟨fun h ↦ h.natCard_fixedBy_eq, fun h ↦ ⟨inferInstance, inferInstance, h⟩⟩

/-- Quotienting by a normal subgroup contained in `H` preserves the number of fixed cosets
of `H`, without any finiteness assumption. -/
theorem natCard_fixedBy_map_mk' [N.Normal] (h : N ≤ H) (g : G) :
    Nat.card (fixedBy ((G ⧸ N) ⧸ H.map (mk' N)) (mk' N g)) =
      Nat.card (fixedBy (G ⧸ H) g) := by
  symm
  refine Nat.card_congr <| (quotientEquivQuotientMapOfLE h).subtypeEquiv fun x ↦ ?_
  rw [mem_fixedBy, mem_fixedBy, ← quotientEquivQuotientMapOfLE_smul, Equiv.apply_eq_iff_eq]

/-- Test almost conjugacy in any finite quotient by a normal subgroup contained in both
subgroups. Neither of the two subgroups being compared needs to be normal. -/
theorem almostConjugateOfFiniteIndex_iff_map [N.Normal] [N.FiniteIndex] (h : N ≤ H ⊓ K) :
    H.AlmostConjugateOfFiniteIndex K ↔
      (H.map (mk' N)).AlmostConjugate (K.map (mk' N)) := by
  obtain ⟨hH, hK⟩ := le_inf_iff.mp h
  rw [almostConjugate_iff_forall_natCard_fixedBy_eq, (mk'_surjective N).forall]
  simp only [natCard_fixedBy_map_mk' hH, natCard_fixedBy_map_mk' hK]
  exact ⟨fun e ↦ e.natCard_fixedBy_eq, fun e ↦ ⟨finiteIndex_of_le hH, finiteIndex_of_le hK, e⟩⟩

end Subgroup
