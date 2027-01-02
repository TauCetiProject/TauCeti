/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index

/-!
# Relative indices of conjugates of a subgroup

For a group `H` acting on `G` by automorphisms, Mathlib's `Subgroup.relIndex_pointwise_smul`
transports relative indices along the action. For a finite subgroup `K` this gives
`[K : K ∩ h⁻¹ K] = [K : K ∩ h K]`: both are `#K / #(K ∩ h K)`. For conjugation by `g`, the
intersections `K ∩ g K g⁻¹` and `K ∩ g⁻¹ K g` have the same index in `K`. Finiteness of `K` is
needed: in the additive group `ℚ`, the subgroup `ℤ` and multiplication by `2` give
`[ℤ : ℤ ∩ 2⁻¹ ℤ] = 1` but `[ℤ : ℤ ∩ 2 ℤ] = 2`.

An injective homomorphism preserves the indices `[K : K ∩ g H g⁻¹]`. So an automorphism that
preserves `K` and inverts `g` gives the equality of the two indices for an infinite `K` as well.

## Main results

* `Subgroup.relIndex_inv_smul_eq_relIndex_smul`: for a finite subgroup `K`,
  `[K : K ∩ h⁻¹ K] = [K : K ∩ h K]`.
* `Subgroup.relIndex_conjAct_smul_map_of_injective`: for an injective homomorphism `f`,
  `[f(K) : f(K) ∩ f(g) f(H) f(g)⁻¹] = [K : K ∩ g H g⁻¹]`.
-/

public section

open scoped Pointwise

namespace Subgroup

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

/-- **An injective homomorphism preserves the relative index of a conjugate**:
`[f(K) : f(K) ∩ f(g) f(H) f(g)⁻¹] = [K : K ∩ g H g⁻¹]`. -/
theorem relIndex_conjAct_smul_map_of_injective {G G' : Type*} [Group G] [Group G'] {f : G →* G'}
    (hf : Function.Injective f) (g : G) (H K : Subgroup G) :
    (ConjAct.toConjAct (f g) • H.map f).relIndex (K.map f) =
      (ConjAct.toConjAct g • H).relIndex K := by
  have h : ConjAct.toConjAct (f g) • H.map f = (ConjAct.toConjAct g • H).map f := by
    ext x
    simp [pointwise_smul_def, ConjAct.toConjAct_smul]
  rw [h, relIndex_map_map_of_injective _ _ hf]

end Subgroup
