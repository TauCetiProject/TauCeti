/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Sylow

/-!
# Cosets fixed by a subgroup

Let `P ≤ H` be subgroups of a group `G` with `P` finite. The subgroup `P` acts on the cosets
`H/P` by left multiplication, and a coset `hP` is fixed exactly when `h` normalizes `P`
(`Subgroup.mem_fixedPoints_quotient_subgroupOf_iff_mem_normalizer`). This is the relative form of
Mathlib's `Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer`, the case `H = G`. So the fixed
cosets are exactly the image of the cosets of `P` in `N_H(P) = H ∩ N_G(P)`
(`Subgroup.range_quotientSubgroupOfEmbeddingOfLE_inf_normalizer`).
-/

public section

open MulAction

namespace Subgroup

variable {G : Type*} [Group G] {P H : Subgroup G} [Finite P]

/-- **The cosets fixed by `P`.** For `P ≤ H` with `P` finite, the coset `hP ∈ H/P` is fixed by
left multiplication by `P` exactly when `h` normalizes `P`. -/
theorem mem_fixedPoints_quotient_subgroupOf_iff_mem_normalizer (hPH : P ≤ H) (h : H) :
    (h : H ⧸ P.subgroupOf H) ∈ fixedPoints (P.subgroupOf H) (H ⧸ P.subgroupOf H) ↔
      (h : G) ∈ normalizer (P : Set G) := by
  have : Finite (P.subgroupOf H : Set H) := Finite.of_equiv _ (subgroupOfEquivOfLe hPH).symm.toEquiv
  rw [Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer, ← subgroupOf_normalizer_eq hPH,
    mem_subgroupOf]

/-- **The fixed cosets come from the normalizer.** For `P ≤ H` with `P` finite, the cosets in
`H/P` fixed by `P` are the images of the cosets in `N_H(P)/P`, where `N_H(P) = H ∩ N_G(P)`. -/
theorem range_quotientSubgroupOfEmbeddingOfLE_inf_normalizer (hPH : P ≤ H) :
    Set.range (quotientSubgroupOfEmbeddingOfLE P (inf_le_left : H ⊓ normalizer (P : Set G) ≤ H)) =
      fixedPoints (P.subgroupOf H) (H ⧸ P.subgroupOf H) := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H h =>
    rw [mem_fixedPoints_quotient_subgroupOf_iff_mem_normalizer hPH]
    refine ⟨fun ⟨n, hn⟩ => ?_, fun hh => ⟨(⟨h, h.property, hh⟩ : ↥(H ⊓ normalizer (P : Set G))),
      quotientSubgroupOfEmbeddingOfLE_apply_mk _ _ _⟩⟩
    induction n using QuotientGroup.induction_on with
    | H n =>
      rw [quotientSubgroupOfEmbeddingOfLE_apply_mk, QuotientGroup.eq, mem_subgroupOf] at hn
      have hn' : ((inclusion inf_le_left n : H) : G) ∈ normalizer (P : Set G) := n.property.2
      simpa using mul_mem hn' (le_normalizer hn)

end Subgroup
