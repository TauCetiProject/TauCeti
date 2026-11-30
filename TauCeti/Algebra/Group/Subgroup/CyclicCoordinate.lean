/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# Adjoining a cyclic subgroup at one coordinate

If a group maps to a product, adjoining an element whose image is supported at one coordinate
relaxes just that coordinate's subgroup condition, provided the element normalizes the condition
there. The map to the product need not be surjective: the element already lifts all the powers
used to correct the exceptional coordinate.
-/

public section

namespace Subgroup

/-- Adjoining `z` to the inverse image of a product of subgroups changes only the subgroup at
`i`, if `z` reduces to the identity away from `i` and normalizes the local subgroup at `i`. -/
theorem comap_pi_sup_zpowers {G I : Type*} [Group G] [DecidableEq I]
    {A : I → Type*} [∀ j, Group (A j)] (H : ∀ j, Subgroup (A j))
    (ρ : G →* ∀ j, A j) (i : I) (z : G)
    (haway : ∀ j ≠ i, ρ z j = 1) (hn : ρ z i ∈ normalizer (H i : Set (A i))) :
    ((pi Set.univ H).comap ρ) ⊔ zpowers z =
      (pi Set.univ (Function.update H i (H i ⊔ zpowers (ρ z i)))).comap ρ := by
  refine le_antisymm (sup_le ?_ (zpowers_le.mpr ?_)) ?_
  · apply comap_mono
    rw [le_pi_iff]
    intro j _ x hx
    have hj := ((mem_pi Set.univ).mp hx) j (Set.mem_univ j)
    rcases eq_or_ne j i with rfl | hji
    · simpa only [mem_comap, Pi.evalMonoidHom_apply, Function.update_self] using
        (mem_sup_left hj : x j ∈ H j ⊔ zpowers (ρ z j))
    · simpa only [mem_comap, Pi.evalMonoidHom_apply, Function.update_of_ne hji] using hj
  · rw [mem_comap, mem_pi]
    intro j _
    rcases eq_or_ne j i with rfl | hji
    · rw [Function.update_self]
      exact mem_sup_right (mem_zpowers _)
    · simp [Function.update_of_ne hji, haway j hji]
  intro g hg
  rw [mem_comap, mem_pi] at hg
  have hi := hg i (Set.mem_univ i)
  rw [Function.update_self] at hi
  obtain ⟨a, ha, b, ⟨k, rfl⟩, hab⟩ :=
    (mem_sup_of_right_le_normalizer_left (zpowers_le.mpr hn)).mp hi
  have hmul (j : I) : ρ (g * z ^ (-k)) j = ρ g j * (ρ z j) ^ (-k) := by
    simp
  have hfix : g * z ^ (-k) ∈ (pi Set.univ H).comap ρ := by
    rw [mem_comap, mem_pi]
    intro j _
    rw [hmul]
    rcases eq_or_ne j i with rfl | hji
    · simpa [← hab, mul_assoc, ← zpow_add] using ha
    · simpa only [haway j hji, one_zpow, mul_one] using
        (Function.update_of_ne hji _ H) ▸ hg j (Set.mem_univ j)
  have hproduct := mul_mem_sup hfix (mem_zpowers_iff.mpr ⟨k, rfl⟩ : z ^ k ∈ zpowers z)
  simpa [mul_assoc, ← zpow_add] using hproduct

end Subgroup
