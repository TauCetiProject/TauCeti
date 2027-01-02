/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group

/-!
# The join of three subgroups as a product set

When `H` normalizes `N`, Mathlib computes the carrier of the join `H ⊔ N` as the pointwise product
`H * N` (`Subgroup.coe_mul_of_left_le_normalizer_right`). This file treats three subgroups `A`, `H`
and `B` such that `H` normalizes `A` and `B`, but `A` and `B` need not normalize each other: as
soon as the products `B A` can be reordered into `A H B`, the product set `A H B` is a subgroup, so
it is the carrier of `A ⊔ H ⊔ B`. This is the shape of the rank-one product decompositions of
Bruhat and Tits, with `A` and `B` the filtration subgroups of opposite root subgroups and `H` a
subgroup of the torus.

## Main statements

* `Subgroup.coe_sup_sup_eq_mul_mul_of_le_normalizer`: if `H` normalizes `A` and `B` and
  `B A ⊆ A H B`, then the carrier of `A ⊔ H ⊔ B` is `A H B`.
-/

public section

open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G]

/-- Let `A`, `H` and `B` be subgroups such that `H` normalizes `A` and `B`, and the products `B A`
lie in `A H B`. Then the carrier of the join `A ⊔ H ⊔ B` is the product set `A H B`. -/
@[to_additive /-- Let `A`, `H` and `B` be additive subgroups such that `H` normalizes `A` and `B`,
and the sums `B + A` lie in `A + H + B`. Then the carrier of the join `A ⊔ H ⊔ B` is the sum set
`A + H + B`. -/]
theorem coe_sup_sup_eq_mul_mul_of_le_normalizer {A H B : Subgroup G}
    (hA : H ≤ normalizer (A : Set G)) (hB : H ≤ normalizer (B : Set G))
    (hBA : (B : Set G) * A ⊆ (A : Set G) * H * B) :
    ((A ⊔ H ⊔ B : Subgroup G) : Set G) = (A : Set G) * H * B := by
  have conjA {h a : G} (hh : h ∈ H) (ha : a ∈ A) : h * a * h⁻¹ ∈ A :=
    (mem_normalizer_iff.mp (hA hh) a).mp ha
  have conjB {h b : G} (hh : h ∈ H) (hb : b ∈ B) : h * b * h⁻¹ ∈ B :=
    (mem_normalizer_iff.mp (hB hh) b).mp hb
  have swap {b a : G} (hb : b ∈ B) (ha : a ∈ A) :
      ∃ a' ∈ A, ∃ h ∈ H, ∃ b' ∈ B, b * a = a' * h * b' := by
    obtain ⟨_, ⟨a', ha', h, hh, rfl⟩, b', hb', hab⟩ := hBA ⟨b, hb, a, ha, rfl⟩
    exact ⟨a', ha', h, hh, b', hb', hab.symm⟩
  -- The product set is a subgroup.
  let S : Subgroup G :=
    { carrier := (A : Set G) * H * B
      one_mem' := ⟨1, ⟨1, one_mem _, 1, one_mem _, mul_one 1⟩, 1, one_mem _, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨_, ⟨a₁, ha₁, h₁, hh₁, rfl⟩, b₁, hb₁, rfl⟩
          ⟨_, ⟨a₂, ha₂, h₂, hh₂, rfl⟩, b₂, hb₂, rfl⟩
        obtain ⟨a, ha, h, hh, b, hb, hab⟩ := swap hb₁ ha₂
        refine ⟨_, ⟨a₁ * (h₁ * a * h₁⁻¹), mul_mem ha₁ (conjA hh₁ ha), h₁ * h * h₂,
          mul_mem (mul_mem hh₁ hh) hh₂, rfl⟩, h₂⁻¹ * b * h₂⁻¹⁻¹ * b₂,
          mul_mem (conjB (inv_mem hh₂) hb) hb₂, ?_⟩
        rw [show a₁ * h₁ * b₁ * (a₂ * h₂ * b₂) = a₁ * h₁ * (b₁ * a₂) * h₂ * b₂ by group, hab]
        group
      inv_mem' := by
        rintro _ ⟨_, ⟨a, ha, h, hh, rfl⟩, b, hb, rfl⟩
        obtain ⟨a', ha', h', hh', b', hb', hab⟩ :=
          swap (inv_mem hb) (conjA (inv_mem hh) (inv_mem ha))
        refine ⟨_, ⟨a', ha', h' * h⁻¹, mul_mem hh' (inv_mem hh), rfl⟩, h * b' * h⁻¹,
          conjB hh hb', ?_⟩
        rw [show (a * h * b)⁻¹ = b⁻¹ * (h⁻¹ * a⁻¹ * h⁻¹⁻¹) * h⁻¹ by group, hab]
        group }
  refine subset_antisymm (?_ : _ ≤ S) ?_
  · refine sup_le (sup_le (fun a ha ↦ ?_) fun h hh ↦ ?_) fun b hb ↦ ?_
    · exact ⟨a, ⟨a, ha, 1, one_mem _, mul_one a⟩, 1, one_mem _, mul_one a⟩
    · exact ⟨h, ⟨1, one_mem _, h, hh, one_mul h⟩, 1, one_mem _, mul_one h⟩
    · exact ⟨1, ⟨1, one_mem _, 1, one_mem _, mul_one 1⟩, b, hb, one_mul b⟩
  · rintro _ ⟨_, ⟨a, ha, h, hh, rfl⟩, b, hb, rfl⟩
    exact mul_mem (mul_mem (mem_sup_left (mem_sup_left ha)) (mem_sup_left (mem_sup_right hh)))
      (mem_sup_right hb)

end Subgroup
