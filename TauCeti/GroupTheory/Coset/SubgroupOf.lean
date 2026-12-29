/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# The coset space of a subgroup inside the coset space of the group

For subgroups `H` and `K` of a group `G`, the inclusion of `H` induces a map
`H ⧸ K.subgroupOf H → G ⧸ K`, sending the coset of `h` to the coset of `h`
(`Subgroup.quotientSubgroupOfToQuotient`). It is injective
(`Subgroup.quotientSubgroupOfToQuotient_injective`), it commutes with the actions of `H`
(`Subgroup.quotientSubgroupOfToQuotient_smul`), and it is surjective if `G = H K`
(`Subgroup.quotientSubgroupOfToQuotient_surjective`). The subgroup `K` need not be contained in `H`.
Mathlib's `Subgroup.quotientSubgroupOfEmbeddingOfLE` and `Subgroup.quotientSubgroupOfMapOfLE`
compare the coset spaces of two subgroups, not of a subgroup and the group.

For right cosets, that is orbits of the left multiplication action, `Subgroup.quotientMk_out_mul`
says that the coset `K (h * g)` depends on `h : H` only through its coset in the orbit space of
`K.subgroupOf H`.
-/

public section

open scoped Pointwise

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

/-- The map `H ⧸ K.subgroupOf H → G ⧸ K` commutes with the actions of `H`. -/
theorem quotientSubgroupOfToQuotient_smul (K H : Subgroup G) (h : H) (q : H ⧸ K.subgroupOf H) :
    quotientSubgroupOfToQuotient K H (h • q) = (h : G) • quotientSubgroupOfToQuotient K H q := by
  induction q using QuotientGroup.induction_on with | _ a
  rw [MulAction.Quotient.smul_coe, quotientSubgroupOfToQuotient_apply_mk,
    quotientSubgroupOfToQuotient_apply_mk, MulAction.Quotient.smul_coe, smul_eq_mul, smul_eq_mul,
    coe_mul]

/-- If `G = H K`, the map `H ⧸ K.subgroupOf H → G ⧸ K` is surjective. -/
theorem quotientSubgroupOfToQuotient_surjective {K H : Subgroup G}
    (h : (H : Set G) * (K : Set G) = Set.univ) :
    Function.Surjective (quotientSubgroupOfToQuotient K H) := fun q ↦ by
  induction q using QuotientGroup.induction_on with | _ g
  obtain ⟨a, b, rfl⟩ := exists_mul_eq_of_mul_eq_univ h g
  exact ⟨a, by simp⟩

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

end Subgroup
