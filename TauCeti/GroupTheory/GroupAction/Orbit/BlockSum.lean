/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic

/-!
# Sums over orbits that vanish block by block

Let a group `Γ` act on a set `X`, and let `π` attach to each point `p` a block `π p ∋ p` of a
partition of `X` that `Γ` permutes: `π (z • p) = z • π q` for `p ∈ π q`. Let `F` be a function on
the orbits with values in a field of characteristic zero. If at every point `s` where `F` does not
vanish the stabiliser of `s` is trivial, the block of `s` meets the support of `F` in a finite set
and the values `F ⟦p⟧` add up to zero over `p ∈ π s`, then `F` has sum zero over the orbits
(`MulAction.finsum_orbits_eq_zero_of_free_of_blocks`).

Indeed the orbits are grouped by the `Γ`-orbit of their block. The orbits of a group meet the block
`π s` in its points `p` where `F` is not zero, and each of them in as many points as the stabiliser
of the block has elements, as the action is free there (`MulAction.card_block_inter_orbit`); so the
sum of `F` over the group is the sum over the block divided by that number
(`finsum_mem_image_eq_zero_of_fibers`).

## Main results

* `finsum_mem_image_eq_zero_of_fibers`: a sum over the image of a finite set, grouped by fibres.
* `MulAction.card_block_inter_orbit`: the points of a block in the orbit of a point with trivial
  stabiliser are as many as the elements of the stabiliser of the block.
* `MulAction.mem_image_block_iff`: an orbit meets a block exactly when the block of its chosen
  point is a translate of it.
* `MulAction.finsum_orbits_eq_zero_of_free_of_blocks`, `MulAction.finsum_orbits_eq_zero_of_blocks`:
  the vanishing of the sum over the orbits.

## Provenance

Adapted from `New.Variety.card_block_inter_orbit`, `New.Variety.mem_image_block_iff`,
`New.Variety.finsum_orbits_eq_zero_of_free_of_blocks` and
`New.Variety.finsum_orbits_eq_zero_of_blocks` in
`src/Lib/Shimura/TraceFormula/MarkedDefiniteSums.lean`, and from
`New.Variety.finsum_image_eq_zero_of_fibers` in `src/Lib/General/Combinatorics.lean`, of the
community repository `https://github.com/leanprover-community/riemann-hypothesis` at commit
`bc0e48a9c6` (Apache 2.0), which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026
Anthropic, PBC. The values lie in any field of characteristic zero in place of `ℂ`.
-/

public section

open Function Set Pointwise

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Sums over an image, grouped by fibres.** Let `S` be finite and `ψ` a map. If for `t ∈ S` the
value `F (ψ t)` divided by the size of the fibre of `ψ` in `S` through `t` is `G t / D`, and `G`
has sum zero over `S`, then `F` has sum zero over `ψ '' S`. -/
theorem finsum_mem_image_eq_zero_of_fibers {T C : Type*} {S : Set T} (hS : S.Finite) (ψ : T → C)
    {G : T → 𝕜} {F : C → 𝕜} {D : 𝕜} (h_sum : ∑ᶠ t ∈ S, G t = 0)
    (h_ratio : ∀ t ∈ S, F (ψ t) / Nat.card {s ∈ S | ψ s = ψ t} = G t / D) :
    ∑ᶠ c ∈ ψ '' S, F c = 0 := by
  classical
  lift S to Finset T using hS
  rw_mod_cast [finsum_mem_finset_eq_sum] at h_sum ⊢
  -- the fibre of `ψ` over `ψ t` contributes `F (ψ t)` to the sum of `G / D`
  have fibre (t : T) (ht : t ∈ S) : F (ψ t) = ∑ s ∈ S with ψ s = ψ t, G s / D := by
    have const : ∀ s ∈ {s ∈ S | ψ s = ψ t}, G s / D = F (ψ t) / {s ∈ S | ψ s = ψ t}.card := by
      simp +contextual [← h_ratio, ← Set.ncard_coe_finset]
    rw [Finset.sum_eq_card_nsmul const, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨t, by simp [ht]⟩))]
  rw [S.sum_image' (fun s ↦ G s / D) fibre, ← S.sum_div, h_sum, zero_div]

namespace MulAction

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

/-- Let `Γ` permute the blocks `π p` of a partition of `X`. If the stabiliser of `p` is trivial,
the points of its block that lie in its orbit are as many as the elements of the stabiliser of
the block. -/
theorem card_block_inter_orbit {π : X → Set X} (h_block : ∀ p q : X, p ∈ π q ↔ π p = π q)
    (h_smul : ∀ (z : Γ) (p : X), π (z • p) = z • π p) {p : X} (hp : stabilizer Γ p = ⊥) :
    Nat.card {s ∈ π p | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} = Nat.card (stabilizer Γ (π p)) := by
  have h_inj : Injective fun z : Γ ↦ z • p := fun a b (hab : a • p = b • p) ↦ by
    have h_mem : a⁻¹ * b ∈ stabilizer Γ p := by simp [mul_smul, ← hab]
    rwa [hp, Subgroup.mem_bot, inv_mul_eq_one] at h_mem
  have h_image : (fun z : Γ ↦ z • p) '' stabilizer Γ (π p) =
      {s ∈ π p | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} := by
    refine subset_antisymm ?_ fun s ⟨hs, h_orbit⟩ ↦ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(h_block _ p).2 ((h_smul z p).trans hz), orbitRel.Quotient.quotient_smul_eq⟩
    · obtain ⟨z, rfl⟩ : s ∈ orbit Γ p := Quotient.exact h_orbit
      exact ⟨z, (h_smul z p).symm.trans ((h_block _ p).1 hs), rfl⟩
  rw [← h_image, Nat.card_image_of_injective h_inj, SetLike.coe_sort_coe]

/-- Let `Γ` permute the blocks `π p` of a partition of `X`. An orbit `a` meets the block of `s` if
and only if the block of the chosen point of `a` is a translate of the block of `s`. -/
theorem mem_image_block_iff {π : X → Set X} (h_block : ∀ p q : X, p ∈ π q ↔ π p = π q)
    (h_smul : ∀ (z : Γ) (p : X), π (z • p) = z • π p) (s : X) (a : orbitRel.Quotient Γ X) :
    a ∈ Quotient.mk (orbitRel Γ X) '' π s ↔ π a.out ∈ orbit Γ (π s) := by
  rw [mem_orbit_symm]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : Γ, z • (⟦p⟧ : orbitRel.Quotient Γ X).out = p :=
      mem_orbit_symm.1 (Quotient.mk_out (s := orbitRel Γ X) p)
    exact ⟨z, by simpa only [← h_smul, hz] using (h_block p s).1 hp⟩
  · rintro ⟨z, hz⟩
    exact ⟨z • a.out, (h_block _ s).2 ((h_smul z _).trans hz), by simp⟩

/-- **Sums over orbits that vanish block by block.** Let `Γ` permute the blocks `π p` of a
partition of `X`, and let `F` be a function on the orbits. Suppose that at every point where `F` is
not zero the stabiliser is trivial, and that the block of such a point has finite intersection with
the support of `F` and sum zero. Then the sum of `F` over the orbits is zero. -/
theorem finsum_orbits_eq_zero_of_free_of_blocks {F : orbitRel.Quotient Γ X → 𝕜} (π : X → Set X)
    (h_self : ∀ p : X, p ∈ π p) (h_equivariant : ∀ (z : Γ) {p q : X}, p ∈ π q → π (z • p) = z • π q)
    (h_free : ∀ s : X, F ⟦s⟧ ≠ 0 → stabilizer Γ s = ⊥)
    (h_finite : ∀ s : X, F ⟦s⟧ ≠ 0 → (π s ∩ {p : X | F ⟦p⟧ ≠ 0}).Finite)
    (h_sum : ∀ s : X, F ⟦s⟧ ≠ 0 → ∑ᶠ p ∈ π s, F ⟦p⟧ = 0) :
    ∑ᶠ c : orbitRel.Quotient Γ X, F c = 0 := by
  classical
  -- group the orbits `c` by the orbit of the block `π c.out`; each group sums to zero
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
    finsum_mem_image_eq_zero_of_fibers (h_finite c.out hc_ne) _ h_sum_T
      fun p hp ↦ by rw [h_card p hp]
  -- on the support of `F`, the image of `T` is the group of `c`
  have h_image (a : orbitRel.Quotient Γ X) (ha : F a ≠ 0) :
      a ∈ Quotient.mk (orbitRel Γ X) '' T ↔ π a.out ∈ orbit Γ (π c.out) := by
    rw [← mem_image_block_iff h_block h_smul]
    exact ⟨fun h ↦ image_mono inter_subset_left h,
      fun ⟨p, hp, h⟩ ↦ ⟨p, ⟨hp, by rwa [mem_ofPred_eq, h]⟩, h⟩⟩
  rw [← h_sum_image]
  refine (finsum_cond_eq_sum_of_cond_iff F fun {a} ha ↦ ?_).symm
  rw [Finset.mem_filter, hF.mem_toFinset, mem_support, and_iff_right ha]
  exact h_image a ha

/-- The form of `MulAction.finsum_orbits_eq_zero_of_free_of_blocks` with one hypothesis
`h_cancel`: at a point where `F` is not zero the stabiliser is trivial, and `F` has finite support
and sum zero on the block. -/
theorem finsum_orbits_eq_zero_of_blocks {F : orbitRel.Quotient Γ X → 𝕜} (π : X → Set X)
    (h_self : ∀ p : X, p ∈ π p) (h_equivariant : ∀ (z : Γ) {p q : X}, p ∈ π q → π (z • p) = z • π q)
    (h_cancel : ∀ s : X, F ⟦s⟧ ≠ 0 → stabilizer Γ s = ⊥ ∧
      (π s ∩ {p : X | F ⟦p⟧ ≠ 0}).Finite ∧ ∑ᶠ p ∈ π s, F ⟦p⟧ = 0) :
    ∑ᶠ c : orbitRel.Quotient Γ X, F c = 0 :=
  finsum_orbits_eq_zero_of_free_of_blocks π h_self h_equivariant (fun s hs ↦ (h_cancel s hs).1)
    (fun s hs ↦ (h_cancel s hs).2.1) (fun s hs ↦ (h_cancel s hs).2.2)

end MulAction
