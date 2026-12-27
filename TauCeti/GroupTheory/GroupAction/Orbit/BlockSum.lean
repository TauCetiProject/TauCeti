/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.GroupTheory.GroupAction.Free

/-!
# Sums over orbits that vanish block by block

Let a group `Γ` act on a set `X`, and let `π` attach to each point `p` a block `π p ∋ p` of a
partition of `X` that `Γ` permutes: `π (z • p) = z • π q` for `p ∈ π q`. Let `F` be a function on
the orbits with values in a commutative monoid with unique division, such as `ℤ` or a field of
characteristic zero. If at every point `s` where `F` does not vanish the stabiliser of `s` is
trivial, the block of `s` meets the support of `F` in a finite set and the values `F ⟦p⟧` add up
to zero over `p ∈ π s`, then `F` has sum zero over the orbits
(`MulAction.finsum_orbits_eq_zero_of_free_of_blocks`).

Indeed, put two orbits in the same class when the blocks of their points are translates of each
other. The orbits in the class of the orbit of `s` are those that meet the block `π s`
(`MulAction.mem_image_block_iff`). Each of them where `F` is not zero meets `π s` in as many points
as the stabiliser of the block has elements, as the action is free there
(`MulAction.card_block_inter_orbit`). So that number times the sum of `F` over the class is the sum
over the block, which is zero (`Set.Finite.finsum_mem_image_eq_zero_of_fibers`).

## Main results

* `MulAction.card_block_inter_orbit`: the points of a block in the orbit of a point with trivial
  stabiliser are as many as the elements of the stabiliser of the block.
* `MulAction.mem_image_block_iff`: the orbit of `p` meets the block of `s` exactly when the block
  of `p` is a translate of it.
* `MulAction.finsum_orbits_eq_zero_of_free_of_blocks`: the vanishing of the sum over the orbits.

## Provenance

Adapted from `New.Variety.card_block_inter_orbit`, `New.Variety.mem_image_block_iff`,
`New.Variety.finsum_orbits_eq_zero_of_free_of_blocks` and
`New.Variety.finsum_orbits_eq_zero_of_blocks` (the same theorem with its hypotheses joined in one
conjunction) in `src/Lib/Shimura/TraceFormula/MarkedDefiniteSums.lean` of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC. The values
lie in any commutative monoid with unique division in place of `ℂ`, and
`New.Variety.mem_image_block_iff` is stated for an arbitrary point instead of the chosen point of
an orbit.
-/

public section

open Function Set Pointwise

namespace MulAction

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

/-- Let `Γ` permute the blocks `π p` of a partition of `X`. If the stabiliser of `p` is trivial,
the points of its block that lie in its orbit are as many as the elements of the stabiliser of
the block. -/
theorem card_block_inter_orbit {π : X → Set X} (h_block : ∀ p q : X, p ∈ π q ↔ π p = π q)
    (h_smul : ∀ (z : Γ) (p : X), π (z • p) = z • π p) {p : X} (hp : stabilizer Γ p = ⊥) :
    Nat.card {s ∈ π p | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} = Nat.card (stabilizer Γ (π p)) := by
  have h_image : (fun z : Γ ↦ z • p) '' stabilizer Γ (π p) =
      {s ∈ π p | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} := by
    refine subset_antisymm ?_ fun s ⟨hs, h_orbit⟩ ↦ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(h_block _ p).2 ((h_smul z p).trans hz), orbitRel.Quotient.quotient_smul_eq⟩
    · obtain ⟨z, rfl⟩ : s ∈ orbit Γ p := Quotient.exact h_orbit
      exact ⟨z, (h_smul z p).symm.trans ((h_block _ p).1 hs), rfl⟩
  rw [← h_image, Nat.card_image_of_injective (smul_left_injective_of_stabilizer_eq_bot hp),
    SetLike.coe_sort_coe]

/-- Let `Γ` permute the blocks `π p` of a partition of `X`. The orbit of `p` meets the block of `s`
if and only if the block of `p` is a translate of the block of `s`. -/
theorem mem_image_block_iff {π : X → Set X} (h_block : ∀ p q : X, p ∈ π q ↔ π p = π q)
    (h_smul : ∀ (z : Γ) (p : X), π (z • p) = z • π p) (p s : X) :
    (⟦p⟧ : orbitRel.Quotient Γ X) ∈ Quotient.mk (orbitRel Γ X) '' π s ↔ π p ∈ orbit Γ (π s) := by
  constructor
  · rintro ⟨q, hq, h_orbit⟩
    obtain ⟨z, rfl⟩ : q ∈ orbit Γ p := Quotient.exact h_orbit
    exact ⟨z⁻¹, by rw [← (h_block _ s).1 hq, h_smul]; exact inv_smul_smul z (π p)⟩
  · rintro ⟨z, hz⟩
    refine ⟨z⁻¹ • p, (h_block _ s).2 ?_, orbitRel.Quotient.quotient_smul_eq⟩
    rw [h_smul, ← hz, inv_smul_smul]

/-- **Sums over orbits that vanish block by block.** Let `Γ` permute the blocks `π p` of a
partition of `X`, and let `F` be a function on the orbits. Suppose that at every point where `F` is
not zero the stabiliser is trivial, and that the block of such a point has finite intersection with
the support of `F` and sum zero. Then the sum of `F` over the orbits is zero. -/
theorem finsum_orbits_eq_zero_of_free_of_blocks {A : Type*} [AddCommMonoid A] [HasUniqueDiv A]
    {F : orbitRel.Quotient Γ X → A} (π : X → Set X)
    (h_self : ∀ p : X, p ∈ π p) (h_equivariant : ∀ (z : Γ) {p q : X}, p ∈ π q → π (z • p) = z • π q)
    (h_free : ∀ s : X, F ⟦s⟧ ≠ 0 → stabilizer Γ s = ⊥)
    (h_finite : ∀ s : X, F ⟦s⟧ ≠ 0 → (π s ∩ {p : X | F ⟦p⟧ ≠ 0}).Finite)
    (h_sum : ∀ s : X, F ⟦s⟧ ≠ 0 → ∑ᶠ p ∈ π s, F ⟦p⟧ = 0) :
    ∑ᶠ c : orbitRel.Quotient Γ X, F c = 0 := by
  classical
  -- sort the orbits `c` into classes by the orbit of the block `π c.out`; each class sums to zero
  have h_block (p q : X) : p ∈ π q ↔ π p = π q :=
    ⟨fun h ↦ by simpa using h_equivariant 1 h, fun h ↦ by simpa only [← h] using h_self p⟩
  have h_smul (z : Γ) (p : X) : π (z • p) = z • π p := h_equivariant z (h_self p)
  obtain hF | hF := F.support.finite_or_infinite.symm
  · exact finsum_of_infinite_support hF
  rw [finsum_eq_sum F hF]
  refine Finset.sum_cancels_of_partition_cancels
    ((orbitRel Γ (Set X)).comap fun c ↦ π c.out) fun c _ ↦ ?_
  have hc_ne : F ⟦c.out⟧ ≠ 0 := by rwa [Quotient.out_eq, ← mem_support, ← hF.mem_toFinset]
  set T : Set X := π c.out ∩ {p : X | F ⟦p⟧ ≠ 0}
  -- the action is free on `T`, so all fibres of the map from `T` to the orbits have one size
  have h_card (p : X) (hp : p ∈ T) : Nat.card {s ∈ T | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} =
      Nat.card (stabilizer Γ (π c.out)) := by
    obtain ⟨hp_mem : p ∈ π c.out, hp_ne : F ⟦p⟧ ≠ 0⟩ := hp
    have h_fibre : {s ∈ T | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} =
        {s ∈ π c.out | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} :=
      Set.ext fun s ↦ and_congr_left fun hs ↦ and_iff_left (by rwa [mem_ofPred_eq, hs])
    rw [h_fibre, ← (h_block p c.out).1 hp_mem,
      card_block_inter_orbit h_block h_smul (h_free p hp_ne)]
  have h_sum_T : ∑ᶠ p ∈ T, F ⟦p⟧ = 0 :=
    (finsum_mem_inter_support (fun p ↦ F ⟦p⟧) (π c.out)).trans (h_sum c.out hc_ne)
  have h_sum_image : ∑ᶠ a ∈ Quotient.mk (orbitRel Γ X) '' T, F a = 0 :=
    (h_finite c.out hc_ne).finsum_mem_image_eq_zero_of_fibers _ h_card h_sum_T
  -- on the support of `F`, the image of `T` is the class of `c`
  have h_image (a : orbitRel.Quotient Γ X) (ha : F a ≠ 0) :
      a ∈ Quotient.mk (orbitRel Γ X) '' T ↔ π a.out ∈ orbit Γ (π c.out) := by
    rw [← mem_image_block_iff h_block h_smul a.out c.out, Quotient.out_eq]
    exact ⟨fun h ↦ image_mono inter_subset_left h,
      fun ⟨p, hp, h⟩ ↦ ⟨p, ⟨hp, by rwa [mem_ofPred_eq, h]⟩, h⟩⟩
  rw [← h_sum_image]
  refine (finsum_cond_eq_sum_of_cond_iff F fun {a} ha ↦ ?_).symm
  rw [Finset.mem_filter, hF.mem_toFinset, mem_support, and_iff_right ha]
  exact h_image a ha

end MulAction
