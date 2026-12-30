/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Finite subgroups

For a finite subgroup `H` of a group, such as any subgroup of a finite group,
`Subgroup.fintypeOfFinite H` is a `Fintype` structure on the elements of `H`, so that finite sums
and products can be indexed over `H`. Examples are the sum over a subgroup in the relative norm,
and the sums over a subgroup and its cosets in the transfer.

A homomorphism `f : G →* H` from a finite group with `f.range = K` and `Nat.card G ≤ Nat.card K`
is an isomorphism onto `K`. This is how a finite presentation is recognised as a concrete
group: an order bound on the presented group, compared with the order of the image of the
presentation map, upgrades that map to `MonoidHom.mulEquivOfRangeEq`.

The intersection `H ⊓ K` of two subgroups can be read as a subgroup of `K` or of `H`, and the
two readings have the same order (`Subgroup.card_subgroupOf_comm`).

If subgroups `H i` cover the nonidentity elements of a finite subgroup `K` without overlap, then
counting the pairs `(i, g)` with `g ∈ H i ⊓ K` gives `∑ i, |H i ⊓ K| = |K| + |ι| - 1`
(`Subgroup.sum_card_inf_add_one_eq`). This is the counting step of Accola's genus relation for a
group of automorphisms partitioned by subgroups.

## Main definitions

* `Subgroup.fintypeOfFinite`: the `Fintype` structure `Fintype.ofFinite` on the elements of a
  finite subgroup.
* `MonoidHom.mulEquivOfRangeEq`: a homomorphism from a finite group onto a subgroup `K` with at
  least as many elements, as an isomorphism with `K`.

## Main results

* `Subgroup.card_subgroupOf_eq_of_range_eq`: the order of a subgroup `H ≤ K`, read in `K`, is the
  number of parameters of an injective parametrization of `H`.
* `Subgroup.card_lt_card_of_ne_top`: a proper subgroup of a finite group has strictly smaller
  cardinality than the group.
* `Subgroup.exists_ne_one_of_natCard_ne_one`, `AddSubgroup.exists_ne_zero_of_natCard_ne_one`:
  a subgroup whose order is not `1`, such as one of prime order, has a nontrivial element.
* `Subgroup.sum_card_inf_add_one_eq`, `AddSubgroup.sum_card_inf_add_one_eq`: if every nonidentity
  element of `K` lies in exactly one `H i`, then `∑ i, |H i ⊓ K| + 1 = |K| + |ι|`.
* `Subgroup.map_eq_of_injective_of_le_of_card_eq`,
  `AddSubgroup.map_eq_of_injective_of_le_of_card_eq`: an injective homomorphism carrying `H` into
  a finite subgroup `K` of the same order carries `H` onto `K`.
* `MonoidHom.finite_range_comp`: a homomorphism which factors through a finite group has finite
  range.
* `MonoidHom.neZero_natCard_range_of_eq_one`: the order of the range of the trivial homomorphism is
  nonzero wherever `1 ≠ 0`.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

-- Not a global instance: Mathlib's `Subgroup.instFintypeSubtypeMemOfDecidablePred` asks for
-- decidable membership instead, and the two structures are not definitionally equal. Files about
-- finite subgroups, such as the subgroups of a finite group, install this one with
-- `attribute [local instance]`, so that their statements share one `Fintype` structure.
/-- The `Fintype` structure on a finite subgroup given by `Fintype.ofFinite`. -/
@[instance_reducible, expose]
noncomputable def fintypeOfFinite (H : Subgroup G) [Finite H] : Fintype H :=
  Fintype.ofFinite H

/-- The intersection `H ⊓ K`, read in `K` or in `H`, has the same order either way. -/
theorem card_subgroupOf_comm (H K : Subgroup G) :
    Nat.card (H.subgroupOf K) = Nat.card (K.subgroupOf H) := by
  rw [← card_subtype K, ← card_subtype H, subgroupOf_map_subtype, subgroupOf_map_subtype, inf_comm]

/-- If `H ≤ K` and `H` is the range of an injective map `f : ι → G`, then `H`, read in `K`, has as
many elements as `ι`. -/
theorem card_subgroupOf_eq_of_range_eq {ι : Type*} {H K : Subgroup G} (hHK : H ≤ K) {f : ι → G}
    (hf : f.Injective) (hrange : Set.range f = H) : Nat.card (H.subgroupOf K) = Nat.card ι := by
  rw [Nat.card_congr (subgroupOfEquivOfLe hHK).toEquiv, ← SetLike.coe_sort_coe, ← hrange,
    Nat.card_range_of_injective hf]

/-- A proper subgroup `H` of a finite group `G` has strictly smaller cardinality. -/
theorem card_lt_card_of_ne_top [Finite G] (H : Subgroup G)
    (hH : H ≠ ⊤) : Nat.card H < Nat.card G := by
  have hlt : Nat.card H < Nat.card (⊤ : Subgroup G) :=
    Subgroup.card_lt_of_lt hH.lt_top
  rwa [Subgroup.card_top] at hlt

/-- A subgroup whose order is not `1` has an element other than `1`: this covers subgroups of
prime order, and infinite subgroups, whose `Nat.card` is `0`. -/
@[to_additive exists_ne_zero_of_natCard_ne_one /-- An additive subgroup whose order is not `1` has
an element other than `0`: this covers additive subgroups of prime order, and infinite ones, whose
`Nat.card` is `0`. -/]
theorem exists_ne_one_of_natCard_ne_one {H : Subgroup G} (hH : Nat.card H ≠ 1) :
    ∃ x ∈ H, x ≠ 1 :=
  H.bot_or_exists_ne_one.resolve_left fun h ↦ hH (by simp [h])

open Finset in
/-- **Counting a partition of a finite subgroup.** If every nonidentity element of the finite
subgroup `K` lies in exactly one of the subgroups `H i`, then `∑ i, |H i ⊓ K| + 1 = |K| + |ι|`. -/
@[to_additive sum_card_inf_add_one_eq
  /-- **Counting a partition of a finite additive subgroup.** If every nonzero element of the
  finite additive subgroup `K` lies in exactly one of the additive subgroups `H i`, then
  `∑ i, |H i ⊓ K| + 1 = |K| + |ι|`. -/]
theorem sum_card_inf_add_one_eq {ι : Type*} [Fintype ι] (H : ι → Subgroup G) (K : Subgroup G)
    [Finite K] (hK : ∀ g ∈ K, g ≠ 1 → ∃! i, g ∈ H i) :
    ∑ i, Nat.card ↥(H i ⊓ K) + 1 = Nat.card K + Fintype.card ι := by
  classical
  have := Fintype.ofFinite K
  -- Count the pairs `(i, g)` with `g ∈ H i ⊓ K` in two ways: each nonidentity `g` once, and the
  -- identity `|ι|` times.
  have h1 (i : ι) : Nat.card ↥(H i ⊓ K) = #{g : K | (g : G) ∈ H i} := by
    -- `H i ⊓ K` is the image of `(H i).subgroupOf K`, whose membership is that of `H i`.
    rw [← subgroupOf_map_subtype, card_subtype]
    exact Nat.subtype_card _ fun g ↦ by rw [mem_filter_univ, mem_subgroupOf]
  have h2 (g : K) : #{i | (g : G) ∈ H i} + (if g = 1 then 1 else 0) =
      1 + if g = 1 then Fintype.card ι else 0 := by
    split_ifs with hg
    · simp [hg, add_comm]
    · rw [(Fintype.existsUnique_iff_card_one _).1 (hK g g.property (by simpa using hg))]
  have h3 : ∑ i, #{g : K | (g : G) ∈ H i} = ∑ g : K, #{i | (g : G) ∈ H i} :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun i (g : K) ↦ (g : G) ∈ H i
  have h4 := sum_congr rfl fun g (_ : g ∈ (univ : Finset K)) ↦ h2 g
  rw [sum_congr rfl fun i _ ↦ h1 i, h3]
  simpa [sum_add_distrib, Nat.card_eq_fintype_card] using h4

/-- An injective homomorphism `f` carrying a subgroup `H` into a finite subgroup `K` of the same
order carries `H` onto `K`. -/
@[to_additive /-- An injective homomorphism `f` carrying an additive subgroup `H` into a finite
additive subgroup `K` of the same order carries `H` onto `K`. -/]
theorem map_eq_of_injective_of_le_of_card_eq {G' : Type*} [Group G'] {f : G →* G'}
    (hf : Function.Injective f) {H : Subgroup G} {K : Subgroup G'} [Finite K] (hle : H.map f ≤ K)
    (hcard : Nat.card H = Nat.card K) : H.map f = K :=
  eq_of_le_of_card_ge hle (by rw [card_map_of_injective hf, hcard])

end Subgroup

namespace MonoidHom

variable {G H : Type*} [Group G] [Group H]

/-- A homomorphism from a finite group whose range is `K`, where `K` has at least as many elements
as the source, is an isomorphism onto `K`. -/
noncomputable def mulEquivOfRangeEq [Finite G] (f : G →* H) {K : Subgroup H} (hK : f.range = K)
    (hcard : Nat.card G ≤ Nat.card K) : G ≃* K :=
  MulEquiv.ofBijective ((MulEquiv.subgroupCongr hK).toMonoidHom.comp f.rangeRestrict) <|
    Function.Surjective.bijective_of_nat_card_le
      ((MulEquiv.subgroupCongr hK).surjective.comp f.rangeRestrict_surjective) hcard

/-- The isomorphism `MonoidHom.mulEquivOfRangeEq` is `f`, read in `K`. -/
@[simp]
theorem coe_mulEquivOfRangeEq_apply [Finite G] (f : G →* H) {K : Subgroup H} (hK : f.range = K)
    (hcard : Nat.card G ≤ Nat.card K) (g : G) : (f.mulEquivOfRangeEq hK hcard g : H) = f g := by
  simp only [mulEquivOfRangeEq, MulEquiv.ofBijective_apply, MonoidHom.coe_comp,
    MulEquiv.coe_toMonoidHom, Function.comp_apply, MulEquiv.subgroupCongr_apply, coe_rangeRestrict]

/-- A homomorphism which factors through a finite group has finite range. -/
theorem finite_range_comp {K : Type*} [Group K] [Finite H] (f : G →* H) (g : H →* K) :
    Finite (g.comp f).range := by
  rw [← SetLike.coe_sort_coe, coe_range, coe_comp]
  exact Finite.Set.subset (Set.range g) (Set.range_comp_subset_range f g)

/-- The range of the trivial homomorphism has order `1`, which is nonzero in every `R` with
`1 ≠ 0`. -/
theorem neZero_natCard_range_of_eq_one {R : Type*} [AddMonoidWithOne R] [NeZero (1 : R)]
    {f : G →* H} (hf : f = 1) : NeZero (Nat.card f.range : R) :=
  ⟨by simp [hf, range_one]⟩

end MonoidHom
