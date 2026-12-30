/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.Coset.Card

/-!
# Covering a subgroup by a smaller one and a conjugate

Let `V ≤ U` be subgroups of a group `G` and `g ∈ G`. The cosets of `V ∩ gVg⁻¹` in `V` map
bijectively onto those of `U ∩ gUg⁻¹` in `U` when

`U ⊆ V (gUg⁻¹)` and `V ∩ gUg⁻¹ ≤ gVg⁻¹`.

These are the conditions under which the Hecke operators `[VgV]` and `[UgU]` agree on functions of
level `U` (`TauCeti.heckeOperator_comp_map_of_le`). This file shows that they compose along a chain
`W ≤ V ≤ U`, and that when `V` has finite index in `U` and they hold for `g`, the second of them for
`g⁻¹` implies the first for `g⁻¹`.

## Main results

* `Subgroup.subset_mul_of_relIndex_eq`: if `J ≤ K` and `[K : L ∩ K] = [J : L ∩ J]` is finite, then
  `K ⊆ J L`. This is the converse of `Subgroup.relIndex_eq_relIndex_of_subset_mul`.
* `Subgroup.subset_mul_conjAct_inv_smul`: the covering condition for `g⁻¹` from the conditions for
  `g` and the intersection condition for `g⁻¹`.
* `Subgroup.subset_mul_conjAct_smul_trans`, `Subgroup.inf_conjAct_smul_le_trans`: the two conditions
  compose along `W ≤ V ≤ U`.
-/

public section

open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G]

/-- **A subgroup meeting every coset.** If `J ≤ K` and `[K : L ∩ K] = [J : L ∩ J]` is finite, then
`K ⊆ J L`. -/
@[to_additive /-- If `J ≤ K` and `[K : L ∩ K] = [J : L ∩ J]` is finite, then `K ⊆ J + L`. -/]
theorem subset_mul_of_relIndex_eq {J K L : Subgroup G} [L.IsFiniteRelIndex K] (hJK : J ≤ K)
    (h : L.relIndex K = L.relIndex J) : (K : Set G) ⊆ (J : Set G) * L := by
  -- the cosets of `L ∩ J` in `J` inject into the equally many cosets of `L ∩ K` in `K`
  have hsurj := ((quotientSubgroupOfEmbeddingOfLE L hJK).injective.bijective_of_nat_card_le
    h.le).surjective
  intro k hk
  obtain ⟨c, hc⟩ := hsurj (QuotientGroup.mk ⟨k, hk⟩)
  induction c using QuotientGroup.induction_on with | H j => ?_
  rw [quotientSubgroupOfEmbeddingOfLE_apply_mk, QuotientGroup.eq, mem_subgroupOf] at hc
  exact ⟨j, j.property, (j : G)⁻¹ * k, by simpa using hc, mul_inv_cancel_left _ _⟩

/-- If a subgroup is contained in `J L`, it is contained in `L J`. -/
private theorem subset_mul_swap {J K L : Subgroup G} (h : (K : Set G) ⊆ (J : Set G) * L) :
    (K : Set G) ⊆ (L : Set G) * J := by
  rw [← Set.inv_subset_inv, mul_inv_rev, inv_coe_set, inv_coe_set, inv_coe_set]
  exact h

/-- **The covering condition for `g⁻¹`.** Let `V ≤ U` be of finite index. If `U ⊆ V (gUg⁻¹)`,
`V ∩ gUg⁻¹ ≤ gVg⁻¹` and `V ∩ g⁻¹Ug ≤ g⁻¹Vg`, then `U ⊆ V (g⁻¹Ug)`. -/
theorem subset_mul_conjAct_inv_smul {V U : Subgroup G} [V.IsFiniteRelIndex U] (hle : V ≤ U) {g : G}
    (hcover : (U : Set G) ⊆ (V : Set G) * (ConjAct.toConjAct g • U : Subgroup G))
    (hinf : V ⊓ ConjAct.toConjAct g • U ≤ ConjAct.toConjAct g • V)
    (hinf' : V ⊓ ConjAct.toConjAct g⁻¹ • U ≤ ConjAct.toConjAct g⁻¹ • V) :
    (U : Set G) ⊆ (V : Set G) * (ConjAct.toConjAct g⁻¹ • U : Subgroup G) := by
  -- for `h = g, g⁻¹`, the subgroup `V` meets `U ∩ hUh⁻¹` in `V ∩ hVh⁻¹`
  have hmeet {h : G} (hh : V ⊓ ConjAct.toConjAct h • U ≤ ConjAct.toConjAct h • V) :
      V.relIndex (U ⊓ ConjAct.toConjAct h • U) =
        (V ⊓ ConjAct.toConjAct h • V).relIndex (U ⊓ ConjAct.toConjAct h • U) := by
    rw [← inf_relIndex_right V]
    congr 1
    exact le_antisymm (le_inf inf_le_left ((inf_le_inf_left V inf_le_right).trans hh))
      (le_inf inf_le_left (inf_le_inf hle (pointwise_smul_le_pointwise_smul_iff.mpr hle)))
  -- so `[U : V] = [U ∩ gUg⁻¹ : V ∩ gVg⁻¹] = [U ∩ g⁻¹Ug : V ∩ g⁻¹Vg]`, conjugating by `g⁻¹`
  have hindex : V.relIndex U = V.relIndex (U ⊓ ConjAct.toConjAct g⁻¹ • U) := by
    rw [relIndex_eq_relIndex_of_subset_mul inf_le_left
        (subset_mul_swap (subset_mul_inf_of_subset_mul hle hcover)), hmeet hinf, hmeet hinf',
      ← relIndex_pointwise_smul (ConjAct.toConjAct g⁻¹), conjAct_inv_smul_inf_conjAct_smul,
      conjAct_inv_smul_inf_conjAct_smul, inf_comm V, inf_comm U]
  exact (subset_mul_swap (subset_mul_of_relIndex_eq inf_le_left hindex)).trans
    (Set.mul_subset_mul_left (SetLike.coe_subset_coe.2 inf_le_right))

/-- The covering conditions `V ⊆ W (gVg⁻¹)` and `U ⊆ V (gUg⁻¹)` for `V ≤ U` compose to
`U ⊆ W (gUg⁻¹)`. -/
theorem subset_mul_conjAct_smul_trans {W V U : Subgroup G} (hVU : V ≤ U) {g : G}
    (hWV : (V : Set G) ⊆ (W : Set G) * (ConjAct.toConjAct g • V : Subgroup G))
    (hcover : (U : Set G) ⊆ (V : Set G) * (ConjAct.toConjAct g • U : Subgroup G)) :
    (U : Set G) ⊆ (W : Set G) * (ConjAct.toConjAct g • U : Subgroup G) := by
  have hg : (ConjAct.toConjAct g • V : Subgroup G) ≤ ConjAct.toConjAct g • U :=
    pointwise_smul_le_pointwise_smul_iff.mpr hVU
  refine hcover.trans ((Set.mul_subset_mul_right
    (hWV.trans (Set.mul_subset_mul_left (SetLike.coe_subset_coe.2 hg)))).trans ?_)
  rw [mul_assoc, coe_mul_coe]

/-- The intersection conditions `W ∩ gVg⁻¹ ≤ gWg⁻¹` and `V ∩ gUg⁻¹ ≤ gVg⁻¹` for `W ≤ V` compose to
`W ∩ gUg⁻¹ ≤ gWg⁻¹`. -/
theorem inf_conjAct_smul_le_trans {W V U : Subgroup G} (hWV : W ≤ V) {g : G}
    (hinf₁ : W ⊓ ConjAct.toConjAct g • V ≤ ConjAct.toConjAct g • W)
    (hinf₂ : V ⊓ ConjAct.toConjAct g • U ≤ ConjAct.toConjAct g • V) :
    W ⊓ ConjAct.toConjAct g • U ≤ ConjAct.toConjAct g • W :=
  (le_inf inf_le_left ((inf_le_inf_right _ hWV).trans hinf₂)).trans hinf₁

end Subgroup
