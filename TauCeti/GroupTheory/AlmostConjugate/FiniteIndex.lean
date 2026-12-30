/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.AlmostConjugate
public import TauCeti.GroupTheory.QuotientGroup.Index
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Almost conjugacy of finite-index subgroups

For an infinite ambient group the finite sets to count are the cosets fixed by each element.
If a normal subgroup lies in both subgroups, passing to its quotient preserves those sets up to
equivalence. In particular a common normal subgroup of finite index reduces the comparison to
ordinary almost conjugacy in a finite group.
-/

public section

open MulAction Pointwise QuotientGroup

variable {G : Type*} [Group G] {H K N : Subgroup G}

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

private theorem index_eq_of_natCard_fixedBy_one_eq
    (h : Nat.card (fixedBy (G ⧸ H) (1 : G)) = Nat.card (fixedBy (G ⧸ K) (1 : G))) :
    H.index = K.index := by
  simpa only [index_eq_card, fixedBy_one_eq_univ, Nat.card_univ] using h

/-- If `H` has finite index, almost conjugacy with `K` is equivalent to equality of
`Nat.card` of the fixed cosets for each group element. At the identity this gives equality
of indices, so `K` also has finite index. -/
theorem almostConjugateOfFiniteIndex_iff_forall_natCard_fixedBy_eq [H.FiniteIndex] :
    H.AlmostConjugateOfFiniteIndex K ↔
      ∀ g : G, Nat.card (fixedBy (G ⧸ H) g) = Nat.card (fixedBy (G ⧸ K) g) := by
  refine ⟨fun h ↦ h.natCard_fixedBy_eq, fun h ↦ ⟨inferInstance, ?_, h⟩⟩
  rw [finiteIndex_iff, ← index_eq_of_natCard_fixedBy_one_eq (h 1)]
  exact index_ne_zero

namespace AlmostConjugateOfFiniteIndex

/-- Every finite-index subgroup is almost conjugate to itself. -/
@[refl, simp]
theorem refl (H : Subgroup G) [H.FiniteIndex] : H.AlmostConjugateOfFiniteIndex H :=
  ⟨inferInstance, inferInstance, fun _ ↦ rfl⟩

/-- Almost conjugacy of finite-index subgroups is symmetric. -/
@[symm]
theorem symm (h : H.AlmostConjugateOfFiniteIndex K) : K.AlmostConjugateOfFiniteIndex H :=
  ⟨h.finiteIndex_right, h.finiteIndex_left, fun g ↦ (h.natCard_fixedBy_eq g).symm⟩

/-- Swapping the subgroups preserves almost conjugacy of finite-index subgroups. -/
theorem comm : H.AlmostConjugateOfFiniteIndex K ↔ K.AlmostConjugateOfFiniteIndex H :=
  ⟨symm, symm⟩

/-- Almost conjugacy of finite-index subgroups is transitive. -/
@[trans]
theorem trans {L : Subgroup G} (h : H.AlmostConjugateOfFiniteIndex K)
    (h' : K.AlmostConjugateOfFiniteIndex L) : H.AlmostConjugateOfFiniteIndex L :=
  ⟨h.finiteIndex_left, h'.finiteIndex_right,
    fun g ↦ (h.natCard_fixedBy_eq g).trans (h'.natCard_fixedBy_eq g)⟩

/-- Chain almost conjugacies of finite-index subgroups in `calc` proofs. -/
instance : Trans (AlmostConjugateOfFiniteIndex (G := G)) AlmostConjugateOfFiniteIndex
    AlmostConjugateOfFiniteIndex where
  trans := AlmostConjugateOfFiniteIndex.trans

/-- The identity fixes every coset, so almost-conjugate subgroups have equal index. -/
theorem index_eq (h : H.AlmostConjugateOfFiniteIndex K) : H.index = K.index :=
  index_eq_of_natCard_fixedBy_one_eq (h.natCard_fixedBy_eq 1)

end AlmostConjugateOfFiniteIndex

/-- In a finite group the fixed-coset relation agrees with Gassmann equivalence. -/
theorem almostConjugateOfFiniteIndex_iff_almostConjugate [Finite G] :
    H.AlmostConjugateOfFiniteIndex K ↔ H.AlmostConjugate K := by
  rw [almostConjugateOfFiniteIndex_iff_forall_natCard_fixedBy_eq,
    almostConjugate_iff_forall_natCard_fixedBy_eq]

/-- Almost conjugacy of finite-index subgroups descends to and lifts from the quotient
by any normal subgroup contained in both subgroups, even when the quotient is infinite. -/
theorem almostConjugateOfFiniteIndex_iff_map [N.Normal] (h : N ≤ H ⊓ K) :
    H.AlmostConjugateOfFiniteIndex K ↔
      (H.map (mk' N)).AlmostConjugateOfFiniteIndex (K.map (mk' N)) := by
  obtain ⟨hH, hK⟩ := le_inf_iff.mp h
  have fiH := finiteIndex_map_mk'_iff_of_le hH
  have fiK := finiteIndex_map_mk'_iff_of_le hK
  constructor
  · intro e
    refine ⟨fiH.mpr e.finiteIndex_left, fiK.mpr e.finiteIndex_right, ?_⟩
    rw [(mk'_surjective N).forall]
    intro g
    rw [natCard_fixedBy_map_mk' hH, natCard_fixedBy_map_mk' hK, e.natCard_fixedBy_eq]
  · intro e
    refine ⟨fiH.mp e.finiteIndex_left, fiK.mp e.finiteIndex_right, fun g ↦ ?_⟩
    simpa only [natCard_fixedBy_map_mk' hH, natCard_fixedBy_map_mk' hK] using
      e.natCard_fixedBy_eq (mk' N g)

/-- A finite quotient by a normal subgroup contained in both subgroups tests almost
conjugacy by the ordinary Gassmann relation in the quotient. -/
theorem almostConjugateOfFiniteIndex_iff_almostConjugate_map [N.Normal] [N.FiniteIndex]
    (h : N ≤ H ⊓ K) :
    H.AlmostConjugateOfFiniteIndex K ↔
      (H.map (mk' N)).AlmostConjugate (K.map (mk' N)) :=
  (almostConjugateOfFiniteIndex_iff_map h).trans almostConjugateOfFiniteIndex_iff_almostConjugate

/-- A finite-index subgroup is almost conjugate to each of its conjugates.
The quotient by its normal core reduces this to conjugacy in a finite group. -/
@[simp]
theorem almostConjugateOfFiniteIndex_conj_smul (g : G) (H : Subgroup G) [H.FiniteIndex] :
    H.AlmostConjugateOfFiniteIndex (MulAut.conj g • H) := by
  have h : H.normalCore ≤ MulAut.conj g • H := by
    rw [← Normal.conj_smul_eq_self g H.normalCore]
    exact pointwise_smul_le_pointwise_smul_iff.mpr H.normalCore_le
  rw [almostConjugateOfFiniteIndex_iff_almostConjugate_map (le_inf H.normalCore_le h),
    ← TauCeti.map_conj_eq_conj_smul, ← MulEquiv.toMonoidHom_eq_coe, map_map_conj,
    MulEquiv.toMonoidHom_eq_coe, TauCeti.map_conj_eq_conj_smul]
  exact almostConjugate_conj_smul _ _

end Subgroup
