/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Support
public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.Coset.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.Coset.Basic

/-!
# The coset space of a subgroup inside the coset space of the group

For subgroups `H` and `K` of a group `G`, the inclusion of `H` induces a map
`H ⧸ K.subgroupOf H → G ⧸ K`, sending the coset of `h` to the coset of `h`
(`Subgroup.quotientSubgroupOfToQuotient`). It is injective
(`Subgroup.quotientSubgroupOfToQuotient_injective`). The subgroup `K` need not be contained in `H`.
Mathlib's `Subgroup.quotientSubgroupOfEmbeddingOfLE` and `Subgroup.quotientSubgroupOfMapOfLE`
compare the coset spaces of two subgroups, not of a subgroup and the group.

For right cosets, that is orbits of the left multiplication action, `Subgroup.quotientMk_out_mul`
says that the coset `K (h * g)` depends on `h : H` only through its coset in the orbit space of
`K.subgroupOf H`.

If a right `K`-invariant function on `G` is supported on finitely many left cosets of `K`, then on
every translate `g H` it is supported on finitely many cosets of `K.subgroupOf H`
(`Subgroup.finite_support_apply_mul_out`).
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

/-- Let `f` be right `K`-invariant and supported on finitely many left cosets of `K`. For a subgroup
`H` and `g : G`, only finitely many cosets of `K.subgroupOf H` in `H` contribute to the sum of
`f (g * h)` over `h ∈ H ⧸ K.subgroupOf H`. -/
@[to_additive /-- Let `f` be right `K`-invariant and supported on finitely many left cosets of `K`.
For a subgroup `H` and `g : G`, only finitely many cosets of `K.addSubgroupOf H` in `H` contribute
to the sum of `f (g + h)` over `h ∈ H ⧸ K.addSubgroupOf H`. -/]
theorem finite_support_apply_mul_out {A : Type*} [Zero A] {K : Subgroup G}
    {f : G → A} (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hf_fin : (Function.support fun q : G ⧸ K ↦ f q.out).Finite) (H : Subgroup G) (g : G) :
    (Function.support fun h : H ⧸ K.subgroupOf H ↦ f (g * (h.out : G))).Finite := by
  refine ((QuotientGroup.finite_support_comp_inv_mul hf hf_fin g⁻¹).preimage
    (f := fun h : H ⧸ K.subgroupOf H ↦ ((h.out : G) : G ⧸ K)) fun _ _ _ _ h ↦
      QuotientGroup.eq_of_out_inv_mul_out_mem (QuotientGroup.eq.1 h)).subset fun h hh ↦ ?_
  have hout := QuotientGroup.apply_out_mk (H := K) (f := fun x ↦ f (g * x))
    (fun x k hk ↦ by rw [← mul_assoc, hf _ k hk]) (h.out : G)
  simpa only [Set.mem_preimage, Function.mem_support, inv_inv, hout] using hh

end Subgroup
