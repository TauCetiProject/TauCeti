/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Index

/-!
# Relative indices of the translates of a subgroup under a group action

For a group `H` acting on `G` by automorphisms, Mathlib's `Subgroup.relIndex_pointwise_smul`
transports relative indices along the action. So the index `[L : h L]` is multiplicative in the
elements `h` that map the subgroup `L` into itself. For a finite subgroup `K` it gives
`[K : K ∩ h⁻¹ K] = [K : K ∩ h K]`: both are `#K / #(K ∩ h K)`. For conjugation by `g`, the
intersections `K ∩ g K g⁻¹` and `K ∩ g⁻¹ K g` have the same index in `K`. Finiteness of `K` is
needed: in the additive group `ℚ`, the subgroup `ℤ` and multiplication by `2` give
`[ℤ : ℤ ∩ 2⁻¹ ℤ] = 1` but `[ℤ : ℤ ∩ 2 ℤ] = 2`.

## Main results

* `Subgroup.relIndex_mul_smul_of_le`: `[L : h h' L] = [L : h L] [L : h' L]` if `h L ≤ L` and
  `h' L ≤ L`.
* `Subgroup.relIndex_inv_smul_eq_relIndex_smul`: for a finite subgroup `K`,
  `[K : K ∩ h⁻¹ K] = [K : K ∩ h K]`.
-/

public section

open scoped Pointwise

namespace Subgroup

/-- **Multiplicativity of the index.** If `h` and `h'` act on `G` by automorphisms that map the
subgroup `L` into itself, then `[L : h h' L] = [L : h L] [L : h' L]`. -/
theorem relIndex_mul_smul_of_le {G H : Type*} [Group G] [Group H] [MulDistribMulAction H G]
    {L : Subgroup G} {h h' : H} (hL : h • L ≤ L) (hL' : h' • L ≤ L) :
    ((h * h') • L).relIndex L = (h • L).relIndex L * (h' • L).relIndex L := by
  rw [mul_smul, ← relIndex_mul_relIndex _ _ _ (pointwise_smul_le_pointwise_smul_iff.2 hL') hL,
    relIndex_pointwise_smul, mul_comm]

/-- **Opposite conjugates of a finite subgroup have the same relative index.** For a finite
subgroup `K` and a group `H` acting by automorphisms, `[K : K ∩ h⁻¹ K] = [K : K ∩ h K]`; for
conjugation, `[K : K ∩ g⁻¹ K g] = [K : K ∩ g K g⁻¹]`. Both are `#K / #(K ∩ h K)`, since `h`
carries `K ∩ h⁻¹ K` onto `h K ∩ K` and `h K` has as many elements as `K`. -/
theorem relIndex_inv_smul_eq_relIndex_smul {G H : Type*} [Group G] [Group H]
    [MulDistribMulAction H G] (K : Subgroup G) [Finite K] (h : H) :
    (h⁻¹ • K).relIndex K = (h • K).relIndex K := by
  have hcard : Nat.card (h • K : Subgroup G) = Nat.card K :=
    (Nat.card_congr (equivSMul h K).toEquiv).symm
  have h₁ := relIndex_mul_card K (h • K)
  have h₂ := relIndex_mul_card (h • K) K
  rw [hcard, inf_comm, ← h₂] at h₁
  rw [← relIndex_pointwise_smul h, smul_inv_smul]
  have : Finite (h • K ⊓ K : Subgroup G) := Finite.of_injective _ (inclusion_injective inf_le_right)
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h₁

end Subgroup
