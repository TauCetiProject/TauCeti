/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Complement
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# The coset space of a subgroup inside the coset space of the group

For subgroups `H` and `K` of a group `G`, the inclusion of `H` induces a map
`H ⧸ K.subgroupOf H → G ⧸ K`, sending the coset of `h` to the coset of `h`
(`Subgroup.quotientSubgroupOfToQuotient`). It is injective
(`Subgroup.quotientSubgroupOfToQuotient_injective`). The subgroup `K` need not be contained in `H`.
Mathlib's `Subgroup.quotientSubgroupOfEmbeddingOfLE` and `Subgroup.quotientSubgroupOfMapOfLE`
compare the coset spaces of two subgroups, not of a subgroup and the group. When
`L ⧸ H.subgroupOf L` is finite, choosing one representative per coset yields a finite set of
right-coset representatives of `H` in `L` (`Subgroup.exists_finset_div_mem_of_finite`, and
additively `AddSubgroup.exists_finset_sub_mem_of_finite`).

For right cosets, that is orbits of the left multiplication action, `Subgroup.quotientMk_out_mul`
says that the coset `K (h * g)` depends on `h : H` only through its coset in the orbit space of
`K.subgroupOf H`.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- The map `H ⧸ K.subgroupOf H → G ⧸ K` induced by the inclusion of a subgroup `H` of `G`. -/
def quotientSubgroupOfToQuotient (K H : Subgroup G) (q : H ⧸ K.subgroupOf H) : G ⧸ K :=
  Quotient.map' (fun h : H ↦ (h : G)) (fun a b h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [mem_subgroupOf] using h) q

/-- The induced map sends the coset of `h` to the coset of `h`. -/
@[simp]
theorem quotientSubgroupOfToQuotient_apply_mk (K H : Subgroup G) (h : H) :
    quotientSubgroupOfToQuotient K H (h : H ⧸ K.subgroupOf H) = ((h : G) : G ⧸ K) :=
  (rfl)

/-- The induced map is compatible with the projections `H → H ⧸ K.subgroupOf H` and `G → G ⧸ K`. -/
theorem quotientSubgroupOfToQuotient_comp_mk (K H : Subgroup G) :
    quotientSubgroupOfToQuotient K H ∘ (QuotientGroup.mk : H → H ⧸ K.subgroupOf H) =
      (QuotientGroup.mk : G → G ⧸ K) ∘ Subtype.val :=
  funext (quotientSubgroupOfToQuotient_apply_mk K H)

/-- The map `H ⧸ K.subgroupOf H → G ⧸ K` is injective. -/
theorem quotientSubgroupOfToQuotient_injective (K H : Subgroup G) :
    Function.Injective (quotientSubgroupOfToQuotient K H) := by
  intro a b
  induction a using QuotientGroup.induction_on with | _ a
  induction b using QuotientGroup.induction_on with | _ b
  simp [QuotientGroup.eq, mem_subgroupOf]

/-- The right coset `K (h * g)` depends on `h : H` only through the right coset of `h` for
`K.subgroupOf H`: the chosen representative of that coset gives the same coset. -/
@[to_additive /-- The right coset `K + (h + g)` depends on `h : H` only through the right coset of
`h` for `K.addSubgroupOf H`: the chosen representative of that coset gives the same coset. -/]
theorem quotientMk_out_mul {K H : Subgroup G} (h : H) (g : G) :
    Quotient.mk (MulAction.orbitRel K G)
        ((Quotient.mk (MulAction.orbitRel (K.subgroupOf H) H) h).out * g) =
      Quotient.mk (MulAction.orbitRel K G) (h * g) := by
  obtain ⟨a, ha⟩ := TauCeti.MulAction.exists_smul_out_eq (G := K.subgroupOf H) (y := h) rfl
  refine (Quotient.sound
    (MulAction.mem_orbit_iff.2 ⟨⟨(a : H), mem_subgroupOf.1 a.property⟩, ?_⟩)).symm
  conv_rhs => rw [← ha]
  simp [Subgroup.smul_def, mul_assoc]

/-- When `L ⧸ H.subgroupOf L` is finite, there exists a finite set of representatives in `L` of
cardinality `Nat.card (L ⧸ H.subgroupOf L)` meeting every right coset of `H` in `L` in a unique
element. -/
@[to_additive /-- When `L ⧸ H.addSubgroupOf L` is finite, there exists a finite set of
representatives in `L` of cardinality `Nat.card (L ⧸ H.addSubgroupOf L)` meeting every right coset
of `H` in `L` in a unique element. -/]
theorem exists_finset_div_mem_of_finite (H L : Subgroup G) [Finite (L ⧸ H.subgroupOf L)] :
    ∃ t : Finset L,
      t.card = Nat.card (L ⧸ H.subgroupOf L) ∧
        ∀ x : L, ∃! y, y ∈ t ∧ (x : G) / (y : G) ∈ H := by
  classical
  have : (H.subgroupOf L).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨T, hT, -⟩ := (H.subgroupOf L).exists_isComplement_right 1
  have hTf : T.Finite := hT.finite_right
  refine ⟨hTf.toFinset, ?_, fun x ↦ ?_⟩
  · rw [← Set.ncard_eq_toFinset_card T hTf, hT.ncard_right, Subgroup.index_eq_card]
  · obtain ⟨⟨y, hyT⟩, hxy, huniq⟩ := Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mp hT x
    refine ⟨y, ⟨hTf.mem_toFinset.mpr hyT, ?_⟩, fun z ⟨hz, hxz⟩ ↦ ?_⟩
    · simpa [mem_subgroupOf, div_eq_mul_inv] using hxy
    · exact congrArg Subtype.val (huniq ⟨z, hTf.mem_toFinset.mp hz⟩ (by
        simpa [mem_subgroupOf, div_eq_mul_inv] using hxz))

end Subgroup
