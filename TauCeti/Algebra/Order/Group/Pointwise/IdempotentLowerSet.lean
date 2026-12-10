/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Group.ConvexSubgroup
public import TauCeti.Algebra.Order.Group.Pointwise.LowerSet

import TauCeti.Order.UpperLower

/-!
# Idempotent lower sets of a linearly ordered group and convex subgroups

Let `G` be a linearly ordered commutative group. A lower set `Λ` of `G` is the initial segment of
a cut of `G`, and the pointwise product of lower sets is the left sum of cuts. For a convex
subgroup `H` of `G`, the cut `H⁺` has the initial segment `lowerClosure H` and the cut `H⁻` has
the initial segment `(upperClosure H).compl`, the elements below every element of `H`.

Each idempotent lower set `Λ` is one of these two: if `1 ∈ Λ`, then `Λ = H⁺` for
`H = {g | g ∈ Λ ∧ g⁻¹ ∈ Λ}`; if `1 ∉ Λ`, then `Λ = H⁻` for `H = {g | g ∉ Λ ∧ g⁻¹ ∉ Λ}`. The
converse needs square roots: `H⁺` is always idempotent, and `H⁻` is idempotent when each element
of `G` is a square. Without square roots the converse fails: in `ℤ ×ₗ ℚ` (written additively) the
cut `H⁻` of `H = {0} × ℚ` has the initial segment `{(m, q) | m ≤ -1}`, and the sum of this cut
with itself has the initial segment `{(m, q) | m ≤ -2}`.

The edge cases are included: the empty lower set is `H⁻` and the full lower set is `H⁺` for
`H = ⊤`.

## Main statements

* `LowerSet.exists_convexSubgroup_of_isIdempotentElem`: an idempotent lower set is `H⁺` or `H⁻`
  for a convex subgroup `H`.
* `LowerSet.isIdempotentElem_iff_exists_convexSubgroup`: if each element of `G` is a square, a
  lower set is idempotent if and only if it is `H⁺` or `H⁻` for a convex subgroup `H`.

## References

* F.-V. Kuhlmann, *A classification of Artin-Schreier defect extensions and a characterization
  of defectless fields*, Illinois J. Math. 54 (2010), 397-448; arXiv:1003.5639v1, Lemma 2.14 and
  Example 2.15.
-/

public section

open TauCeti

namespace LowerSet

variable {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] {Λ : LowerSet G}

/-- An idempotent lower set of a linearly ordered commutative group that contains `1` is the
lower closure of a convex subgroup, namely of `{g | g ∈ Λ ∧ g⁻¹ ∈ Λ}`. -/
theorem exists_convexSubgroup_eq_lowerClosure_of_isIdempotentElem (hΛ : IsIdempotentElem Λ)
    (h1 : (1 : G) ∈ Λ) : ∃ H : ConvexSubgroup G, Λ = lowerClosure (H : Set G) := by
  have hmul {a b : G} (ha : a ∈ Λ) (hb : b ∈ Λ) : a * b ∈ Λ := by
    rw [← hΛ.eq]
    exact mul_mem_mul ha hb
  -- `H` is built from its carrier, so membership in `H` is membership in the carrier.
  obtain ⟨H, hH⟩ : ∃ H : ConvexSubgroup G, ∀ x, x ∈ H ↔ x ∈ Λ ∧ x⁻¹ ∈ Λ :=
    ⟨{ carrier := {x | x ∈ Λ ∧ x⁻¹ ∈ Λ}
       mul_mem' := fun ha hb ↦ ⟨hmul ha.1 hb.1, by rw [mul_inv]; exact hmul ha.2 hb.2⟩
       one_mem' := ⟨h1, by rwa [inv_one]⟩
       inv_mem' := fun ha ↦ ⟨ha.2, by rw [inv_inv]; exact ha.1⟩
       ordConnected' := ⟨fun _ ha _ hb _ hx ↦
         ⟨Λ.lower hx.2 hb.1, Λ.lower (inv_le_inv_iff.2 hx.1) ha.2⟩⟩ }, fun _ ↦ Iff.rfl⟩
  refine ⟨H, le_antisymm (coe_subset_coe.1 fun x hx ↦ ?_) (lowerClosure_le.2 fun x hx ↦
    ((hH x).1 hx).1)⟩
  rcases le_total x 1 with h | h
  · exact mem_lowerClosure.2 ⟨1, one_mem H, h⟩
  · exact mem_lowerClosure.2 ⟨x, (hH x).2 ⟨hx, Λ.lower (inv_le_one'.2 h) h1⟩, le_rfl⟩

/-- An idempotent lower set of a linearly ordered commutative group that does not contain `1` is
the largest lower set disjoint from a convex subgroup, namely from `{g | g ∉ Λ ∧ g⁻¹ ∉ Λ}`. -/
theorem exists_convexSubgroup_eq_compl_upperClosure_of_isIdempotentElem
    (hΛ : IsIdempotentElem Λ) (h1 : (1 : G) ∉ Λ) :
    ∃ H : ConvexSubgroup G, Λ = (upperClosure (H : Set G)).compl := by
  -- `H` is built from its carrier, so membership in `H` is membership in the carrier.
  obtain ⟨H, hH⟩ : ∃ H : ConvexSubgroup G, ∀ x, x ∈ H ↔ x ∉ Λ ∧ x⁻¹ ∉ Λ :=
    ⟨{ carrier := {x | x ∉ Λ ∧ x⁻¹ ∉ Λ}
       mul_mem' := fun ha hb ↦ ⟨mul_notMem_of_isIdempotentElem hΛ ha.1 hb.1, by
         rw [mul_inv]; exact mul_notMem_of_isIdempotentElem hΛ ha.2 hb.2⟩
       one_mem' := ⟨h1, by rwa [inv_one]⟩
       inv_mem' := fun ha ↦ ⟨ha.2, by rw [inv_inv]; exact ha.1⟩
       ordConnected' := ⟨fun _ ha _ hb _ hx ↦
         ⟨fun h ↦ ha.1 (Λ.lower hx.1 h), fun h ↦ hb.2 (Λ.lower (inv_le_inv_iff.2 hx.2) h)⟩⟩ },
      fun _ ↦ Iff.rfl⟩
  refine ⟨H, LowerSet.ext (Set.ext fun x ↦ ?_)⟩
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_compl_upperClosure_iff_forall_lt]
  refine ⟨fun hx h hh ↦ lt_of_not_ge fun hhx ↦ ((hH h).1 hh).1 (Λ.lower hhx hx), fun hx ↦ ?_⟩
  by_contra hxΛ
  have hx1 : x < 1 := hx 1 (one_mem H)
  have hxinv : x⁻¹ ∉ Λ := fun h ↦ h1 (Λ.lower (one_lt_inv'.2 hx1).le h)
  exact (hx x ((hH x).2 ⟨hxΛ, hxinv⟩)).false

/-- **Kuhlmann, Lemma 2.14, one direction.** Every idempotent lower set of a linearly ordered
commutative group is `H⁺ = lowerClosure H` or `H⁻ = (upperClosure H).compl` for a convex
subgroup `H`. -/
theorem exists_convexSubgroup_of_isIdempotentElem (hΛ : IsIdempotentElem Λ) :
    ∃ H : ConvexSubgroup G, Λ = lowerClosure (H : Set G) ∨
      Λ = (upperClosure (H : Set G)).compl := by
  by_cases h1 : (1 : G) ∈ Λ
  · obtain ⟨H, hH⟩ := exists_convexSubgroup_eq_lowerClosure_of_isIdempotentElem hΛ h1
    exact ⟨H, Or.inl hH⟩
  · obtain ⟨H, hH⟩ := exists_convexSubgroup_eq_compl_upperClosure_of_isIdempotentElem hΛ h1
    exact ⟨H, Or.inr hH⟩

/-- **Kuhlmann, Lemma 2.14.** If each element of a linearly ordered commutative group `G` is a
square, for instance if `G` is divisible, then a lower set of `G` is idempotent if and only if it
is `H⁺ = lowerClosure H` or `H⁻ = (upperClosure H).compl` for a convex subgroup `H`. -/
theorem isIdempotentElem_iff_exists_convexSubgroup (hG : ∀ x : G, IsSquare x) :
    IsIdempotentElem Λ ↔
      ∃ H : ConvexSubgroup G, Λ = lowerClosure (H : Set G) ∨
        Λ = (upperClosure (H : Set G)).compl := by
  refine ⟨exists_convexSubgroup_of_isIdempotentElem, ?_⟩
  rintro ⟨H, rfl | rfl⟩
  · exact isIdempotentElem_lowerClosure H
  · exact isIdempotentElem_compl_upperClosure hG H

end LowerSet
