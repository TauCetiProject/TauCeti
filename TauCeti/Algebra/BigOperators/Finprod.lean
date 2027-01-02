/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Order.Filter.Cofinite

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# Regrouping finitely supported products

`Fintype.prod_sum_type` splits a product over `α ⊕ β` into the two partial products, but it needs
both index types to be finite.  This file records the `finprod` analogue, which only needs the two
restricted families to have finite multiplicative support. A family has finite multiplicative
support exactly when it is `1` cofinitely, and the product of `Pi.mulSingle j a` is `a`.
Regrouping by the fibers of an arbitrary map is also available, without finiteness assumptions
on the fibers, as is cancelling a finitely supported factor whose product is `1`.
A finitely supported telescoping product
`∏ᶠ i : ℕ, f i / f (i + 1)` equals `f 0`, and a family indexed by `S × ℕ` telescopes along each
ray `{i} × ℕ` to its starting values. Shifting the index of an alternating product over
`ℤ` by one inverts it, so multiplying each factor `f j` by `δ (j + 1) * δ j` does not change the
product; this is how changes of boundary bases cancel in Reidemeister torsion.
On pairwise disjoint sets, a product of indicators glues different functions on the pieces.
A sum weighted by a finitely supported family of scalars, such as the translates of a cutoff
function, is a finite sum over the support of the weights, and it cancels against its shift by
`r` when the weights change sign under that shift.
A sum over the image of a finite set whose fibres all have the same size vanishes when the sum over
the set does, in a commutative monoid with unique division.
A product over a finset is compared with the `finprod` of a finitely supported family whose
factors off the finset are all at least `1`, or all at most `1`. A `finsum` whose terms are fixed by
multiplication by an element is fixed by it. Over a ring with no zero divisors, a product of two
`finsum`s is the `finsum` over pairs of the products of their terms, and over a commutative semiring
a finite product of finitely supported `finsum`s expands into a `finsum` over families. Additive
maps applied to finitely supported sums and summed over a finset can be applied termwise first, and
a monoid homomorphism commutes with a product over a set with finitely many nontrivial factors. A
product over an open interval `(p, r)` with finitely many nontrivial factors splits at any
`q ∈ (p, r)`. Finally, left multiplication by a left-regular element commutes with `finsum` even
when the support is infinite.

## Main results

* `TauCeti.hasFiniteMulSupport_iff_eventually_eq_one`: a family has finite multiplicative support
  if and only if it is `1` cofinitely.
* `TauCeti.finprod_mulSingle` and `TauCeti.finsum_single`: `∏ᶠ i, Pi.mulSingle j a i = a`, and
  likewise for sums.
* `TauCeti.hasFiniteMulSupport_sum_type`: a family on `α ⊕ β` has finite multiplicative support as
  soon as its two restrictions do.
* `TauCeti.finprod_sum_type`: `∏ᶠ v : α ⊕ β, f v = (∏ᶠ a, f (.inl a)) * ∏ᶠ b, f (.inr b)`.
* `TauCeti.finprod_eq_prod_mul_finprod_compl`: a finitely supported product splits at a finset as
  the product over the finset times the product over its complement.
* `TauCeti.finprod_mem_mul_finprod_mem_compl` and `TauCeti.finsum_mem_add_finsum_mem_compl`: a
  finitely supported product splits into the products over a set and over its complement.
* `TauCeti.finprod_mem_le_finprod_mem_of_subset` and
  `TauCeti.finsum_mem_le_finsum_mem_of_subset`: a product over a set does not decrease when the set
  grows by factors at least `1`, if only finitely many factors on the larger set differ from `1`,
  and likewise for sums with nonnegative terms.
* `TauCeti.finprod_mem_union_le` and `TauCeti.finsum_mem_union_le`: a product over a union of two
  sets is at most the product of the two products if the common factors are at least `1` and only
  finitely many factors on each set differ from `1`, and likewise for sums with nonnegative common
  terms.
* `TauCeti.inter_nonempty_of_finprod_lt_mul` and `TauCeti.inter_nonempty_of_finsum_lt_add`: for a
  finitely supported family whose factors outside two sets are at least `1`, the sets meet if the
  product of the products over them exceeds the product over everything, and likewise for sums with
  nonnegative terms outside the sets.
* `TauCeti.exists_ne_one_of_finprod_ne_one`, `TauCeti.exists_ne_zero_of_finsum_ne_zero`: a
  product that is not `1` has a factor that is not `1`, and likewise for sums.
* `TauCeti.finprod_mem_eq_finprod_mem_preimage` and `TauCeti.finsum_mem_eq_finsum_mem_preimage`:
  reindex a product (sum) over a set `s` along an injection `g`, as the product (sum) over
  `g ⁻¹' s`, when the family is trivial on `s` outside the range of `g`;
  `TauCeti.finprod_comp_eq_of_injective` and `TauCeti.finsum_comp_eq_of_injective` are the case
  `s = univ`.
* `TauCeti.finprod_fiberwise`: regroup a finitely supported product by the fibers of a map.
* `TauCeti.map_finprod_mem'` and `TauCeti.map_finsum_mem'`: a (additive) monoid homomorphism
  commutes with a product (sum) over `s` with finitely many nontrivial factors (terms) in `s`;
  `TauCeti.map_finprod_mem` and `TauCeti.map_finsum_mem` are the special case of a finite `s`.
* `TauCeti.finprod_sigma`: a finitely supported product over `Σ i, κ i` is the iterated product
  over `i` and the fiber `κ i`.
* `TauCeti.finprod_mem_fiberwise`: regroup a product over a preimage `g ⁻¹' t` by the fibers of
  `g` over `t`.
* `TauCeti.finprod_mem_fiberwise_of_mapsTo`: regroup a product over a set `s` by the values of a
  map sending `s` to `t`.
* `TauCeti.finprod_mul_eq_right_of_finprod_eq_one`: multiplying by a finitely supported family
  with product `1` preserves a product, without any finiteness assumption on the other factor.
* `TauCeti.finprod_mem_Ioo_eq_mul` and `TauCeti.finsum_mem_Ioo_eq_add`: a product over an open
  interval splits at an interior point, when only finitely many factors differ from `1`.
* `Set.BijOn.exists_eqOn_and_finprod_mem_union_eq` and
  `Set.BijOn.exists_eqOn_and_finsum_mem_union_eq`: extend a function from a finite set to a disjoint
  one with prescribed values along a bijection, multiplying (adding) the products (sums).
* `TauCeti.finprod_comm`: the two iterated products of a family of two variables agree when the
  family has finite multiplicative support jointly in both variables.
* `TauCeti.finprod_mem_eq_prod_filter_of_mulSupport_subset`: a product over `s` of a family
  supported in a finset `t` is the product over the elements of `t` that lie in `s`.
* `TauCeti.finprod_mem_eq_prod_of_mulSupport_inter_finite` and
  `TauCeti.finsum_mem_eq_sum_of_support_inter_finite`: a product over `s` of a family that is
  trivial wherever `D` is trivial is the finite product over the points of `s` where `D` is not.
* `TauCeti.hasFiniteMulSupport_of_forall_eq_one` and
  `TauCeti.hasFiniteSupport_of_forall_eq_zero`: a sequence on `ℕ` whose values from `K` onwards
  are `1` (or `0`) has finite multiplicative (or additive) support.
* `TauCeti.finprod_eq_prod_range_of_forall_eq_one` and
  `TauCeti.finsum_eq_sum_range_of_forall_eq_zero`: a product over `ℕ` whose factors from `K`
  onwards are `1` equals the finite product over `Finset.range K`, and likewise for sums.
* `TauCeti.finprod_div_add_one` and `TauCeti.finsum_sub_add_one`: a finitely supported
  telescoping product `∏ᶠ i : ℕ, f i / f (i + 1)` is `f 0`, and likewise for sums.
  `TauCeti.finprod_div_add_one_prod` and `TauCeti.finsum_sub_add_one_prod` telescope a family
  indexed by `S × ℕ` along each ray `{i} × ℕ`.
* `TauCeti.finprod_zpow_negOnePow_add_one` and `TauCeti.finsum_negOnePow_smul_add_one`:
  `∏ᶠ j, f (j + 1) ^ (-1) ^ j` is the inverse of `∏ᶠ j, f j ^ (-1) ^ j`, and
  `∑ᶠ j, (-1) ^ j • f (j + 1)` is the negative of `∑ᶠ j, (-1) ^ j • f j`.
* `TauCeti.finprod_mul_mul_add_one_zpow_negOnePow`: multiplying each factor `f j` of
  `∏ᶠ j, f j ^ (-1) ^ j` by `δ (j + 1) * δ j`, for a finitely supported family `δ` of nonzero
  elements, does not change the product.
* `TauCeti.finprod_mulIndicator_of_mem` and `TauCeti.finsum_indicator_of_mem`: for pairwise
  disjoint sets `s k`, the product of the indicators of `f k` on `s k` glues the functions `f k`.
* `TauCeti.finsum_smul_eq_sum`: a sum weighted by a finitely supported family of scalars is a
  finite sum over the support of the weights.
* `TauCeti.finsum_smul_inv_smul`: translating the point of a sum weighted by the translates of a
  function translates the summation variable.
* `TauCeti.finsum_const`: the sum of a constant over any type is its `Nat.card` times the
  constant.
* `TauCeti.finsum_ite_mul_succ_eq`: the sum of `e (k + 1)` over the `k : ℕ` with
  `p * (k + 1) = n`, for positive `n`, is `e (n / p)` if `p ∣ n` and `0` otherwise.
* `TauCeti.inv_natCard_smul_finsum_const`: over a finite nonempty type, the sum of a constant
  weighted by the inverse cardinality is the constant.
* `TauCeti.finsum_smul_add_finsum_comp_add_right_smul_eq_zero`: a finitely supported weighted
  sum cancels against its shift by `r` when the weights change sign under that shift.
* `Finset.prod_le_finprod_of_one_le₀` and `Finset.finprod_le_prod_of_le_one₀`: a product over a
  finset is at most, respectively at least, the `finprod` when the factors off the finset are at
  least, respectively at most, `1`.
* `TauCeti.mul_finsum_of_forall` and `TauCeti.finsum_mul_of_forall`: a `finsum` whose terms are
  fixed by left, respectively right, multiplication by `c` is fixed by it, whatever the support.
* `TauCeti.finsum_mul_finsum`: `(∑ᶠ i, f i) * ∑ᶠ j, g j = ∑ᶠ p : ι × κ, f p.1 * g p.2` over a
  ring with no zero divisors, whatever the supports.
* `TauCeti.prod_finsum`: `∏ i ∈ s, ∑ᶠ x, f i x = ∑ᶠ x : ∀ i, X i, ∏ i ∈ s, f i (x i)` for finitely
  supported families `f i`, when `X i` has exactly one element for every `i` outside `s`.
* `TauCeti.sum_map_finsum_comm`: `∑ p ∈ s, φ p (∑ᶠ i, c p i) = ∑ᶠ i, ∑ p ∈ s, φ p (c p i)` for
  additive maps `φ p` and finitely supported families `c p`.
* `IsLeftRegular.mul_finsum`: left multiplication by a left-regular element commutes with
  `finsum`, whatever the support.
* `IsUnit.smul_finsum`: a unit acting through a distributive monoid action commutes with
  `finsum`, whatever the support.
* `Multiset.finsum_count_nsmul_eq_sum_map`: summing against the multiplicities of a multiset is
  summing over the multiset.
* `Multiset.finsum_count_eq_card`: the multiplicities of a multiset add up to its cardinality.
* `Set.Finite.finprod_mem_comp_eq_multiset_prod_map` and
  `Set.Finite.finsum_mem_comp_eq_multiset_sum_map`: a product or sum of `g (f x)` over a finite
  set `s` factors through the multiset `hs.toFinset.val.map f`.
* `Set.Finite.finsum_mem_insert_sdiff_singleton_add`: exchanging one element of a finite set
  changes its sum by the difference of the exchanged weights, expressed without subtraction.
* `Set.Finite.finprod_mem_image_eq_of_card_fiber_pow` and
  `Set.Finite.finsum_mem_image_eq_of_card_fiber_nsmul`: if `F (ψ t)` is `H t` raised to, or
  multiplied by, the size of the fibre of `ψ` through `t` in a finite set `s`, then `F` has the same
  product or sum over `ψ '' s` as `H` over `s`, with values in a commutative monoid with unique
  roots or unique division.
* `Set.Finite.finsum_mem_image_eq_zero_of_fibers`: if the fibres of `ψ` in a finite set `S` all
  have the same number of elements and `F ∘ ψ` has sum zero over `S`, then `F` has sum zero over
  `ψ '' S`, with values in a commutative monoid with unique division.
* `Set.exists_finprod_mem_comp_eq_multiset_prod_map` and
  `Set.exists_finsum_mem_comp_eq_multiset_sum_map`: for any set `s`, `∏ᶠ x ∈ s, g (f x)` (or
  `∑ᶠ x ∈ s, g (f x)`) equals `(m.map g).prod` (or `(m.map g).sum`) for some multiset `m`.
* `Set.finprod_mem_const` and `Set.finsum_mem_const`: the product of a constant `c` over any set
  `s` is `c ^ s.ncard`, and the sum is `s.ncard • c`.
* `Set.Infinite.finprod_mem_ringHom_apply_eq_one`: the product of `σ x` over an infinite set of
  ring homomorphisms `σ` out of a division ring is the junk value `1`.
* `List.Nodup.prod_map_eq_finprod` and `List.Nodup.sum_map_eq_finsum`: the product over a list
  without repetitions which contains the multiplicative support is the `finprod`.
-/

public section

namespace TauCeti

open Function Set

variable {α β M : Type*} {f : α ⊕ β → M}

section One

variable [One M]

@[to_additive]
theorem mulSupport_sum_type (f : α ⊕ β → M) :
    mulSupport f =
      Sum.inl '' mulSupport (f ∘ Sum.inl) ∪ Sum.inr '' mulSupport (f ∘ Sum.inr) := by
  ext x
  cases x <;> simp [Sum.inl_injective.mem_set_image, Sum.inr_injective.mem_set_image]

/-- Finite multiplicative support on both summands implies finite multiplicative support on their
disjoint union. -/
@[to_additive]
theorem hasFiniteMulSupport_sum_type (hl : HasFiniteMulSupport (f ∘ Sum.inl))
    (hr : HasFiniteMulSupport (f ∘ Sum.inr)) : HasFiniteMulSupport f := by
  rw [HasFiniteMulSupport, mulSupport_sum_type]
  exact (Set.Finite.image _ hl).union (Set.Finite.image _ hr)

/-- A family has finite multiplicative support if and only if it is `1` cofinitely. -/
@[to_additive /-- A family has finite support if and only if it is `0` cofinitely. -/]
theorem hasFiniteMulSupport_iff_eventually_eq_one {g : α → M} :
    HasFiniteMulSupport g ↔ ∀ᶠ a in Filter.cofinite, g a = 1 :=
  Filter.eventually_cofinite.symm

end One

variable [CommMonoid M]

/-- The finitary product of a family supported at one index is its value there. -/
@[to_additive (attr := simp)
/-- The finitary sum of a family supported at one index is its value there. -/]
theorem finprod_mulSingle [DecidableEq α] (j : α) (a : M) : ∏ᶠ i, Pi.mulSingle j a i = a :=
  (finprod_eq_single _ j fun _ hi ↦ by simp [hi]).trans (by simp)

/-- A product over a disjoint union of index types splits as the product of the two partial
products, provided both partial families have finite multiplicative support. -/
@[to_additive]
theorem finprod_sum_type (f : α ⊕ β → M) (hl : HasFiniteMulSupport (f ∘ Sum.inl))
    (hr : HasFiniteMulSupport (f ∘ Sum.inr)) :
    ∏ᶠ v : α ⊕ β, f v = (∏ᶠ a : α, f (Sum.inl a)) * ∏ᶠ b : β, f (Sum.inr b) := by
  have hfl : (range (Sum.inl : α → α ⊕ β) ∩ mulSupport f).Finite :=
    (Set.Finite.image Sum.inl hl).subset (by rintro _ ⟨⟨a, rfl⟩, hx⟩; exact ⟨a, hx, rfl⟩)
  have hfr : (range (Sum.inr : β → α ⊕ β) ∩ mulSupport f).Finite :=
    (Set.Finite.image Sum.inr hr).subset (by rintro _ ⟨⟨b, rfl⟩, hx⟩; exact ⟨b, hx, rfl⟩)
  rw [← finprod_mem_univ, ← range_inl_union_range_inr,
    finprod_mem_union' isCompl_range_inl_range_inr.disjoint hfl hfr,
    finprod_mem_range Sum.inl_injective, finprod_mem_range Sum.inr_injective]

/-- A finitely supported product splits at a finset `T` as the product over `T` times the
product over the complement of `T`. -/
@[to_additive /-- A finitely supported sum splits at a finset `T` as the sum over `T` plus the
sum over the complement of `T`. -/]
theorem finprod_eq_prod_mul_finprod_compl {ι : Type*} {f : ι → M} (hf : HasFiniteMulSupport f)
    (T : Finset ι) :
    ∏ᶠ i, f i = (∏ i : T, f i.val) * ∏ᶠ i : {i // i ∉ T}, f i.val := by
  classical
  rw [← finprod_comp_equiv (Equiv.sumCompl fun i ↦ i ∈ T),
    finprod_sum_type (fun j ↦ f (Equiv.sumCompl (fun i ↦ i ∈ T) j)) (Set.toFinite _)
      (hf.preimage Subtype.val_injective.injOn), finprod_eq_prod_of_fintype]
  simp

/-- A finitely supported product splits at a set `s` as the product over `s` times the product over
the complement of `s`. See `finprod_eq_prod_mul_finprod_compl` for a finset. -/
@[to_additive /-- A finitely supported sum splits at a set `s` as the sum over `s` plus the sum over
the complement of `s`. See `finsum_eq_sum_add_finsum_compl` for a finset. -/]
theorem finprod_mem_mul_finprod_mem_compl {f : α → M} (hf : HasFiniteMulSupport f) (s : Set α) :
    (∏ᶠ a ∈ s, f a) * ∏ᶠ a ∈ sᶜ, f a = ∏ᶠ a, f a := by
  rw [compl_eq_univ_sdiff, finprod_mem_mul_sdiff' (subset_univ s) (hf.inter_of_right _),
    finprod_mem_univ]

section Ordered

variable [Preorder M] [IsOrderedMonoid M] {g : α → M} {s t : Set α}

/-- Enlarging a set by elements whose factors are at least `1` does not decrease the product over
it, if only finitely many factors on the larger set differ from `1`. -/
@[to_additive /-- Enlarging a set by elements whose terms are nonnegative does not decrease the sum
over it, if only finitely many terms on the larger set are nonzero. -/]
theorem finprod_mem_le_finprod_mem_of_subset (hst : s ⊆ t) (ht : (t ∩ mulSupport g).Finite)
    (hg : ∀ a ∈ t \ s, 1 ≤ g a) : ∏ᶠ a ∈ s, g a ≤ ∏ᶠ a ∈ t, g a := by
  rw [← finprod_mem_mul_sdiff' hst ht]
  exact le_mul_of_one_le_right' (one_le_finprod' fun a ↦ one_le_finprod' (hg a))

/-- The product over a union of two sets is at most the product of the products over the sets if
the factors on the intersection are at least `1` and only finitely many factors on each set differ
from `1`. -/
@[to_additive /-- The sum over a union of two sets is at most the sum of the sums over the sets if
the terms on the intersection are nonnegative and only finitely many terms on each set are
nonzero. -/]
theorem finprod_mem_union_le (hs : (s ∩ mulSupport g).Finite) (ht : (t ∩ mulSupport g).Finite)
    (hg : ∀ a ∈ s ∩ t, 1 ≤ g a) :
    ∏ᶠ a ∈ s ∪ t, g a ≤ (∏ᶠ a ∈ s, g a) * ∏ᶠ a ∈ t, g a := by
  rw [← finprod_mem_union_inter' hs ht]
  exact le_mul_of_one_le_right' (one_le_finprod' fun a ↦ one_le_finprod' (hg a))

/-- A pigeonhole principle for finitely supported products: if the products over `s` and `t`
multiply to more than the product over everything, and the factors outside `s ∪ t` are at least
`1`, then `s` and `t` have a common element. -/
@[to_additive /-- A pigeonhole principle for finitely supported sums: if the sums over `s` and `t`
add up to more than the sum over everything, and the terms outside `s ∪ t` are nonnegative, then
`s` and `t` have a common element. -/]
theorem inter_nonempty_of_finprod_lt_mul (hf : HasFiniteMulSupport g) (hg : ∀ a ∉ s ∪ t, 1 ≤ g a)
    (h : ∏ᶠ a, g a < (∏ᶠ a ∈ s, g a) * ∏ᶠ a ∈ t, g a) : (s ∩ t).Nonempty := by
  by_contra hst
  rw [← finprod_mem_union' (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hst))
    (hf.inter_of_right _) (hf.inter_of_right _),
    ← finprod_mem_mul_finprod_mem_compl hf (s ∪ t)] at h
  exact h.not_ge (le_mul_of_one_le_right' (one_le_finprod' fun a ↦ one_le_finprod' (hg a)))

end Ordered

/-- If a product is not `1`, then one of its factors is not `1`. This is the case `s = univ` of
`exists_ne_one_of_finprod_mem_ne_one`. -/
@[to_additive /-- If a sum is not `0`, then one of its terms is not `0`. This is the case
`s = univ` of `exists_ne_zero_of_finsum_mem_ne_zero`. -/]
theorem exists_ne_one_of_finprod_ne_one {f : α → M} (h : ∏ᶠ a, f a ≠ 1) : ∃ a, f a ≠ 1 := by
  obtain ⟨a, -, ha⟩ := exists_ne_one_of_finprod_mem_ne_one (s := univ) (f := f)
    (by rwa [finprod_mem_univ])
  exact ⟨a, ha⟩

/-- Reindex a product over a set `s` along an injection `g` when every factor in `s` outside the
range of `g` is `1`: it is the product over the preimage of `s`. -/
@[to_additive /-- Reindex a sum over a set `s` along an injection `g` when every term in `s` outside
the range of `g` is `0`: it is the sum over the preimage of `s`. -/]
theorem finprod_mem_eq_finprod_mem_preimage {g : α → β} (hg : Function.Injective g) (s : Set β)
    (F : β → M) (hF : ∀ x ∈ s, x ∉ Set.range g → F x = 1) :
    ∏ᶠ x ∈ s, F x = ∏ᶠ y ∈ g ⁻¹' s, F (g y) := by
  rw [← finprod_mem_image hg.injOn]
  refine finprod_mem_inter_mulSupport_eq' _ _ _ fun x hx ↦ ⟨fun hxs ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ : x ∈ Set.range g := by_contra fun h ↦ hx (hF x hxs h)
    exact ⟨y, hxs, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

/-- Reindex a product along an injection when every factor outside its range is `1`. This is the
case `s = univ` of `TauCeti.finprod_mem_eq_finprod_mem_preimage`. -/
@[to_additive /-- Reindex a sum along an injection when every term outside its range is `0`. This
is the case `s = univ` of `TauCeti.finsum_mem_eq_finsum_mem_preimage`. -/]
theorem finprod_comp_eq_of_injective {g : α → β} (hg : Function.Injective g) (F : β → M)
    (hF : ∀ x ∉ Set.range g, F x = 1) : (∏ᶠ y, F (g y)) = ∏ᶠ x, F x := by
  rw [← finprod_mem_univ (f := F), finprod_mem_eq_finprod_mem_preimage hg _ F fun x _ ↦ hF x,
    preimage_univ, finprod_mem_univ]

/-- Regroup a finitely supported product by the fibers of an arbitrary map. Neither the index
sets nor the fibers need be finite. -/
@[to_additive /-- Regroup a finitely supported sum by the fibers of an arbitrary map. Neither the
index sets nor the fibers need be finite. -/]
theorem finprod_fiberwise {α β M : Type*} [CommMonoid M] (g : α → β) (f : α → M)
    (hf : (mulSupport f).Finite) :
    (∏ᶠ b, ∏ᶠ a : {a // g a = b}, f a) = ∏ᶠ a, f a := by
  classical
  have hb (b : β) : (∏ᶠ a : {a // g a = b}, f a) =
      ∏ a ∈ hf.toFinset with g a = b, f a := by
    exact (finprod_set_coe_eq_finprod_mem (f := f) {a | g a = b}).trans
      (finprod_mem_eq_prod_filter f {a | g a = b} hf)
  calc
    _ = ∏ᶠ b, ∏ a ∈ hf.toFinset with g a = b, f a := finprod_congr hb
    _ = ∏ a ∈ hf.toFinset, f a := finprod_prod_filter g hf.toFinset f
    _ = ∏ᶠ a, f a := (finprod_eq_prod f hf).symm

/-- A finitely supported product over a sigma type is the product, over the first coordinate, of
the products over the fibers. Neither the base nor the fibers need be finite. -/
@[to_additive /-- A finitely supported sum over a sigma type is the sum, over the first
coordinate, of the sums over the fibers. Neither the base nor the fibers need be finite. -/]
theorem finprod_sigma {ι M : Type*} [CommMonoid M] {κ : ι → Type*} (f : (Σ i, κ i) → M)
    (hf : (mulSupport f).Finite) : ∏ᶠ x, f x = ∏ᶠ i, ∏ᶠ k : κ i, f ⟨i, k⟩ := by
  rw [← finprod_fiberwise Sigma.fst f hf]
  exact finprod_congr fun i ↦
    (finprod_comp_equiv (Equiv.sigmaSubtype i).symm (f := fun x ↦ f x.val)).symm

/-- Regroup a product over a preimage `g ⁻¹' t` by the fibers of `g` over the points of `t`, when
only finitely many factors over `t` differ from `1`. -/
@[to_additive /-- Regroup a sum over a preimage `g ⁻¹' t` by the fibers of `g` over the points of
`t`, when only finitely many terms over `t` are nonzero. -/]
theorem finprod_mem_fiberwise {α β M : Type*} [CommMonoid M] (g : α → β) (t : Set β) (f : α → M)
    (hf : (g ⁻¹' t ∩ mulSupport f).Finite) :
    ∏ᶠ b ∈ t, ∏ᶠ a ∈ g ⁻¹' {b}, f a = ∏ᶠ a ∈ g ⁻¹' t, f a := by
  classical
  rw [finprod_mem_def (s := g ⁻¹' t), ← finprod_fiberwise g _ (by rwa [mulSupport_mulIndicator]),
    finprod_mem_def]
  refine finprod_congr fun b ↦ ?_
  rw [finprod_subtype_eq_finprod_cond]
  by_cases hb : b ∈ t
  · rw [mulIndicator_of_mem hb]
    refine finprod_congr fun a ↦ finprod_congr fun ha ↦ (mulIndicator_of_mem ?_ f).symm
    simp_all
  · rw [mulIndicator_of_notMem hb, eq_comm]
    refine finprod_eq_one_of_forall_eq_one fun a ↦ ?_
    rw [finprod_eq_if]
    split_ifs with ha
    · exact mulIndicator_of_notMem (by simp_all) f
    · rfl

/-- Regroup a product over a set `s` by the values in `t` of a map `g` that sends `s` to `t`, when
only finitely many factors over `s` differ from `1`. -/
@[to_additive /-- Regroup a sum over a set `s` by the values in `t` of a map `g` that sends `s` to
`t`, when only finitely many terms over `s` are nonzero. -/]
theorem finprod_mem_fiberwise_of_mapsTo {α β M : Type*} [CommMonoid M] {g : α → β} {s : Set α}
    {t : Set β} (h : MapsTo g s t) {f : α → M} (hf : (s ∩ mulSupport f).Finite) :
    ∏ᶠ b ∈ t, ∏ᶠ a ∈ s ∩ g ⁻¹' {b}, f a = ∏ᶠ a ∈ s, f a := by
  have h' := finprod_mem_fiberwise g t (s.mulIndicator f) (by
    rw [mulSupport_mulIndicator]
    exact hf.subset inter_subset_right)
  simp only [finprod_mem_def, mulIndicator_mulIndicator,
    inter_eq_right.mpr h.subset_preimage] at h' ⊢
  simp only [← h', inter_comm]

/-- Multiplying a family by a finitely supported family whose product is `1` does not change its
product. The other family need not have finite multiplicative support: if it does not, neither
does the product family, and both products are `1`. -/
@[to_additive /-- Adding a finitely supported family whose sum is `0` to a family does not change
its sum. The other family need not have finite support: if it does not, neither does the sum
family, and both sums are `0`. -/]
theorem finprod_mul_eq_right_of_finprod_eq_one {ι : Type*} {f g : ι → M}
    (hf : HasFiniteMulSupport f) (hf1 : ∏ᶠ i, f i = 1) : ∏ᶠ i, f i * g i = ∏ᶠ i, g i := by
  by_cases hg : HasFiniteMulSupport g
  · rw [finprod_mul_distrib hf hg, hf1, one_mul]
  · have hfg : ¬HasFiniteMulSupport fun i ↦ f i * g i := fun hfg ↦ hg <|
      (hfg.union hf).subset fun i hi ↦ by
        by_contra h
        simp only [Set.mem_union, mem_mulSupport, not_or, not_not] at h
        exact hi (by simpa [h.2] using h.1)
    rw [finprod_of_infinite_mulSupport hfg, finprod_of_infinite_mulSupport hg]

/-- The two iterated products of a family of two variables agree when the family has finite
multiplicative support jointly in both variables. This is the `finprod` analogue of
`Finset.prod_comm`. -/
@[to_additive /-- The two iterated sums of a family of two variables agree when the family has
finite support jointly in both variables. This is the `finsum` analogue of `Finset.sum_comm`. -/]
theorem finprod_comm {ι κ : Type*} {f : ι → κ → M} (hf : HasFiniteMulSupport (uncurry f)) :
    ∏ᶠ i, ∏ᶠ k, f i k = ∏ᶠ k, ∏ᶠ i, f i k := by
  have hf' : HasFiniteMulSupport fun x : κ × ι ↦ f x.2 x.1 :=
    Set.Finite.preimage (Equiv.prodComm κ ι).injective.injOn hf
  calc
    ∏ᶠ i, ∏ᶠ k, f i k = ∏ᶠ x : ι × κ, f x.1 x.2 := (finprod_curry (uncurry f) hf).symm
    _ = ∏ᶠ x : κ × ι, f x.2 x.1 :=
      (finprod_comp_equiv (Equiv.prodComm κ ι) (f := fun x : ι × κ ↦ f x.1 x.2)).symm
    _ = ∏ᶠ k, ∏ᶠ i, f i k := finprod_curry _ hf'

/-- A monoid homomorphism commutes with a product over `s` when only finitely many factors
indexed by `s` are nontrivial. This is the `MonoidHomClass` analogue of
`MonoidHom.map_finprod_mem'`. -/
@[to_additive /-- An additive monoid homomorphism commutes with a sum over `s` when only finitely
many terms indexed by `s` are nonzero. This is the `AddMonoidHomClass` analogue of
`AddMonoidHom.map_finsum_mem'`. -/]
theorem map_finprod_mem' {ι N G : Type*} [CommMonoid N] [FunLike G M N] [MonoidHomClass G M N]
    (g : G) {f : ι → M} {s : Set ι} (h₀ : (s ∩ mulSupport f).Finite) :
    g (∏ᶠ i ∈ s, f i) = ∏ᶠ i ∈ s, g (f i) :=
  (g : M →* N).map_finprod_mem' h₀

/-- A monoid homomorphism commutes with a product over a finite set. This is the
`MonoidHomClass` analogue of `MonoidHom.map_finprod_mem`. -/
@[to_additive /-- An additive monoid homomorphism commutes with a sum over a finite set. This is
the `AddMonoidHomClass` analogue of `AddMonoidHom.map_finsum_mem`. -/]
theorem map_finprod_mem {ι N G : Type*} [CommMonoid N] [FunLike G M N] [MonoidHomClass G M N]
    (g : G) (f : ι → M) {s : Set ι} (hs : s.Finite) :
    g (∏ᶠ i ∈ s, f i) = ∏ᶠ i ∈ s, g (f i) :=
  map_finprod_mem' g (hs.inter_of_left _)

/-- A product over `s` of a family supported in a finset `t` is the product over the elements of
`t` that lie in `s`. -/
@[to_additive /-- A sum over `s` of a family supported in a finset `t` is the sum over the
elements of `t` that lie in `s`. -/]
theorem finprod_mem_eq_prod_filter_of_mulSupport_subset (f : α → M) (s : Set α)
    [DecidablePred (· ∈ s)] {t : Finset α} (ht : mulSupport f ⊆ t) :
    ∏ᶠ i ∈ s, f i = ∏ i ∈ t with i ∈ s, f i :=
  finprod_mem_eq_prod_of_inter_mulSupport_eq _ <| by
    ext x
    simp only [mem_inter_iff, Finset.coe_filter, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨⟨ht h.2, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩

/-- A product over `s` of a family `g` that is `1` wherever `D` is `1` is the product over the
finitely many points of `s` where `D` is not `1`. -/
@[to_additive /-- A sum over `s` of a family `g` that is `0` wherever `D` is `0` is the sum over
the finitely many points of `s` where `D` is not `0`. -/]
theorem finprod_mem_eq_prod_of_mulSupport_inter_finite {N : Type*} [One N] {D : α → N}
    {g : α → M} {s : Set α} (hg : ∀ x ∈ s, D x = 1 → g x = 1)
    (hfin : (mulSupport D ∩ s).Finite) : ∏ᶠ x ∈ s, g x = ∏ x ∈ hfin.toFinset, g x := by
  refine finprod_mem_eq_prod_of_subset _ (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [Finite.coe_toFinset]
    exact ⟨fun h ↦ hx.2 (hg x hx.1 h), hx.1⟩
  · rw [Finite.coe_toFinset] at hx
    exact hx.2

/-- A sequence on `ℕ` whose values from `K` onwards are `1` has finite multiplicative support. -/
@[to_additive /-- A sequence on `ℕ` whose values from `K` onwards are `0` has finite support. -/]
theorem hasFiniteMulSupport_of_forall_eq_one {M : Type*} [One M] {f : ℕ → M} (K : ℕ)
    (hf : ∀ i : ℕ, K ≤ i → f i = 1) : HasFiniteMulSupport f :=
  (Finset.finite_toSet (Finset.range K)).subset fun i hi ↦ by
    simpa only [Finset.mem_coe, Finset.mem_range] using lt_of_not_ge fun hle ↦ hi (hf i hle)

/-- A product over `ℕ` whose factors from `K` onwards are `1` equals the finite product over
`Finset.range K`. -/
@[to_additive /-- A sum over `ℕ` whose terms from `K`
onwards are `0` equals the finite sum over `Finset.range K`. -/]
theorem finprod_eq_prod_range_of_forall_eq_one {f : ℕ → M} {K : ℕ}
    (hf : ∀ i, K ≤ i → f i = 1) : ∏ᶠ i, f i = ∏ i ∈ Finset.range K, f i :=
  finprod_eq_prod_of_mulSupport_subset f fun i hi ↦
    Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun hle ↦ hi (hf i hle)))

/-- A finitely supported telescoping product over `ℕ` equals `f 0`: the factors
`f i / f (i + 1)` multiply to `f 0`. This is the `finprod` analogue of `Finset.prod_range_div'`. -/
@[to_additive finsum_sub_add_one /-- A finitely supported telescoping sum over `ℕ` equals
`f 0`: the terms `f i - f (i + 1)` add up to `f 0`. This is the `finsum` analogue of
`Finset.sum_range_sub'`. -/]
theorem finprod_div_add_one {G : Type*} [CommGroup G] {f : ℕ → G} (hf : HasFiniteMulSupport f) :
    ∏ᶠ i, f i / f (i + 1) = f 0 := by
  obtain ⟨N, hN⟩ := hf.bddAbove
  have hf₁ {i : ℕ} (hi : N < i) : f i = 1 := notMem_mulSupport.1 fun h ↦ (hN h).not_gt hi
  rw [finprod_eq_prod_of_mulSupport_subset (s := Finset.range (N + 1)) _ fun i hi ↦ ?_,
    Finset.prod_range_div', hf₁ (Nat.lt_succ_self N), div_one]
  exact Finset.mem_range.2 (lt_of_not_ge fun h ↦ hi <| by
    simp [hf₁ (show N < i by omega), hf₁ (show N < i + 1 by omega)])

/-- A finitely supported family indexed by `S × ℕ` telescopes along each ray `{i} × ℕ`: the factors
`f (i, k) / f (i, k + 1)` multiply to the product of the starting values `f (i, 0)`. -/
@[to_additive finsum_sub_add_one_prod /-- A finitely supported family indexed by `S × ℕ`
telescopes along each ray `{i} × ℕ`: the terms `f (i, k) - f (i, k + 1)` add up to the sum of the
starting values `f (i, 0)`. -/]
theorem finprod_div_add_one_prod {S G : Type*} [CommGroup G] {f : S × ℕ → G}
    (hf : HasFiniteMulSupport f) :
    ∏ᶠ ik, f ik / f (ik.1, ik.2 + 1) = ∏ᶠ i, f (i, 0) := by
  have hf' : HasFiniteMulSupport fun ik : S × ℕ ↦ f (ik.1, ik.2 + 1) :=
    hf.preimage (f := fun ik : S × ℕ ↦ (ik.1, ik.2 + 1)) fun a _ b _ h ↦ by
      simpa [Prod.ext_iff] using h
  rw [finprod_curry _ ((hf.union hf').subset (mulSupport_div _ _))]
  exact finprod_congr fun i ↦ finprod_div_add_one (hf.preimage (Prod.mk_right_injective i).injOn)

/-- Shifting the index of an alternating product over `ℤ` by one inverts it: the factor `f (j + 1)`
enters `∏ᶠ j, f (j + 1) ^ (-1) ^ j` with the exponent opposite to its exponent `(-1) ^ (j + 1)` in
`∏ᶠ j, f j ^ (-1) ^ j`. No finiteness assumption is needed. -/
@[to_additive finsum_negOnePow_smul_add_one /-- Shifting the index of an alternating sum over `ℤ`
by one negates it: the summand `f (j + 1)` enters `∑ᶠ j, (-1) ^ j • f (j + 1)` with the sign
opposite to its sign `(-1) ^ (j + 1)` in `∑ᶠ j, (-1) ^ j • f j`. No finiteness assumption is
needed. -/]
theorem finprod_zpow_negOnePow_add_one {G : Type*} [DivisionCommMonoid G] (f : ℤ → G) :
    ∏ᶠ j : ℤ, f (j + 1) ^ (j.negOnePow : ℤ) = (∏ᶠ j : ℤ, f j ^ (j.negOnePow : ℤ))⁻¹ := by
  rw [← finprod_inv_distrib,
    ← finprod_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun j ↦ (f j ^ (j.negOnePow : ℤ))⁻¹)]
  refine finprod_congr fun j ↦ ?_
  simp [Int.negOnePow_succ, zpow_neg]

/-- Multiplying each factor `f j` of an alternating product over `ℤ` by `δ (j + 1) * δ j`, for a
finitely supported family `δ` of nonzero elements, does not change the product: by
`TauCeti.finprod_zpow_negOnePow_add_one` the factors `δ (j + 1)` contribute the inverse of the
contribution of the factors `δ j`. No finiteness assumption on `f` is needed. -/
theorem finprod_mul_mul_add_one_zpow_negOnePow {G : Type*} [CommGroupWithZero G] (f : ℤ → G)
    {δ : ℤ → G} (hδ : HasFiniteMulSupport δ) (hδ₀ : ∀ j, δ j ≠ 0) :
    ∏ᶠ j : ℤ, (f j * (δ (j + 1) * δ j)) ^ (j.negOnePow : ℤ) =
      ∏ᶠ j : ℤ, f j ^ (j.negOnePow : ℤ) := by
  have h₀ : HasFiniteMulSupport fun j : ℤ ↦ δ j ^ (j.negOnePow : ℤ) :=
    hδ.subset <| mulSupport_subset_iff'.2 fun j hj ↦ by rw [notMem_mulSupport.1 hj, one_zpow]
  have h₁ : HasFiniteMulSupport fun j : ℤ ↦ δ (j + 1) ^ (j.negOnePow : ℤ) :=
    (hδ.preimage (add_left_injective 1).injOn).subset <| mulSupport_subset_iff'.2 fun j hj ↦ by
      rw [notMem_mulSupport.1 hj, one_zpow]
  refine (finprod_congr fun j ↦ by rw [mul_zpow, mul_comm, mul_zpow]).trans
    (finprod_mul_eq_right_of_finprod_eq_one ((h₁.union h₀).subset (mulSupport_mul _ _)) ?_)
  rw [finprod_mul_distrib h₁ h₀, finprod_zpow_negOnePow_add_one,
    inv_mul_cancel₀ (finprod_ne_zero fun j ↦ zpow_ne_zero _ (hδ₀ j))]

section Indicator

/-- If the sets `s k` are pairwise disjoint, then at a point of `s j` the product of the
multiplicative indicators of `f k` on `s k` is `f j`: the product glues the functions `f k` on the
pieces. Compare `tprod_mulIndicator_of_mem_union_disjoint`, which glues a single function. -/
@[to_additive /-- If the sets `s k` are pairwise disjoint, then at a point of `s j` the sum of the
indicators of `f k` on `s k` is `f j`: the sum glues the functions `f k` on the pieces. Compare
`tsum_indicator_of_mem_union_disjoint`, which glues a single function. -/]
theorem finprod_mulIndicator_of_mem {ι : Type*} {s : ι → Set α} (hs : Pairwise (Disjoint on s))
    (f : ι → α → M) {j : ι} {x : α} (hx : x ∈ s j) :
    ∏ᶠ k, (s k).mulIndicator (f k) x = f j x := by
  rw [finprod_eq_single _ j fun k hk ↦
    mulIndicator_of_notMem (fun hxk ↦ (hs hk).ne_of_mem hxk hx rfl) _, mulIndicator_of_mem hx]

end Indicator

section WeightedSum

/-- A sum weighted by a finitely supported family of scalars is the finite sum over the support
of the weights. -/
theorem finsum_smul_eq_sum {ι R V : Type*} [Zero R] [AddCommMonoid V] [SMulWithZero R V]
    {w : ι → R} (hw : HasFiniteSupport w) (v : ι → V) :
    ∑ᶠ i, w i • v i = ∑ i ∈ hw.toFinset, w i • v i :=
  finsum_eq_sum_of_support_subset _ fun i hi ↦ hw.mem_toFinset.2 fun h ↦ hi (by simp [h])

/-- Translating the point `x` of a sum over a group weighted by `g ↦ c (g • x)` by `a⁻¹`
translates the summation variable by `a`. -/
theorem finsum_smul_inv_smul {G X R V : Type*} [Group G] [MulAction G X] [AddCommMonoid V]
    [SMul R V] (c : X → R) (a : G) (x : X) (v : G → V) :
    ∑ᶠ g : G, c (g • a⁻¹ • x) • v g = ∑ᶠ g : G, c (g • x) • v (g * a) := by
  rw [← finsum_comp_equiv (Equiv.mulRight a)]
  simp [mul_smul]

/-- A sum weighted by a finitely supported family of scalars `b` cancels against its shift by `r`
when the weights `w` change sign under that shift: `∑ᶠ p, b p • w p + ∑ᶠ p, b (p + r) • w p = 0`.
-/
theorem finsum_smul_add_finsum_comp_add_right_smul_eq_zero {ι R A : Type*} [AddGroup ι]
    [Semiring R] [AddCommGroup A] [Module R A] {b : ι → R} (hb : HasFiniteSupport b) {r : ι}
    {w : ι → A} (hw : ∀ p, w (p + r) = -w p) :
    ∑ᶠ p, b p • w p + ∑ᶠ p, b (p + r) • w p = 0 := by
  have hfin : ∀ u : ι → A, HasFiniteSupport fun p ↦ b p • u p := fun u ↦
    hb.subset fun p hp h0 ↦ hp (by simp [h0])
  rw [← finsum_comp_equiv (Equiv.subRight r) (f := fun p ↦ b (p + r) • w p)]
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [← finsum_add_distrib (hfin _) (hfin _)]
  refine finsum_eq_zero_of_forall_eq_zero fun q ↦ ?_
  have hq := hw (q - r)
  rw [sub_add_cancel] at hq
  rw [← smul_add, hq, neg_add_cancel, smul_zero]

/-- The sum of a constant `c` over any type `α` is `Nat.card α • c`. No finiteness is needed:
for infinite `α` both sides are `0`. -/
theorem finsum_const {α V : Type*} [AddCommMonoid V] (c : V) :
    ∑ᶠ _ : α, c = Nat.card α • c := by
  rcases finite_or_infinite α with hα | hα
  · have := Fintype.ofFinite α
    simp [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  · rw [Nat.card_eq_zero_of_infinite, zero_smul]
    by_cases hc : c = 0
    · simp [hc]
    · exact finsum_of_infinite_support (by rwa [support_const hc, infinite_univ_iff])

/-- Among the multiples `p * (k + 1)`, `k : ℕ`, of `p`, a given `n > 0` occurs once if
`p ∣ n`, for `k + 1 = n / p`, and not at all otherwise: so the sum of `e (k + 1)` over the `k`
with `p * (k + 1) = n` is `e (n / p)` if `p ∣ n`, and `0` otherwise. -/
theorem finsum_ite_mul_succ_eq {V : Type*} [AddCommMonoid V] {p n : ℕ} (hn : 0 < n)
    (e : ℕ → V) :
    (∑ᶠ k : ℕ, if p * (k + 1) = n then e (k + 1) else 0) = if p ∣ n then e (n / p) else 0 := by
  split_ifs with hdvd
  · obtain ⟨j, rfl⟩ := hdvd
    have hp : 0 < p := Nat.pos_of_mul_pos_right hn
    have hj : 0 < j := Nat.pos_of_mul_pos_left hn
    rw [Nat.mul_div_cancel_left j hp]
    refine (finsum_eq_single _ (j - 1) fun k hk ↦ ite_eq_right ?_).trans ?_
    · rw [Nat.mul_left_cancel_iff hp]
      omega
    · rw [Nat.sub_add_cancel hj, ite_eq_left rfl]
  · exact finsum_eq_zero_of_forall_eq_zero fun k ↦ ite_eq_right fun h ↦ hdvd ⟨k + 1, h.symm⟩

/-- Averaging a constant: over a finite nonempty type `α`, the sum of the constant `c`, weighted
by `(Nat.card α)⁻¹` in a division semiring of characteristic zero, is `c`. -/
theorem inv_natCard_smul_finsum_const {α R V : Type*} [Finite α] [Nonempty α] [DivisionSemiring R]
    [CharZero R] [AddCommMonoid V] [Module R V] (c : V) :
    (Nat.card α : R)⁻¹ • ∑ᶠ _ : α, c = c := by
  rw [finsum_const, ← Nat.cast_smul_eq_nsmul R]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne') c

end WeightedSum

section FixedByMul

variable {ι R : Type*} [NonUnitalNonAssocSemiring R] {f : ι → R} {c : R}

/-- A `finsum` whose terms are all fixed by left multiplication by `c` is fixed by it, without any
finiteness assumption on the support. -/
theorem mul_finsum_of_forall (h : ∀ i, c * f i = f i) : c * ∑ᶠ i, f i = ∑ᶠ i, f i :=
  finsum_induction (fun x => c * x = x) (mul_zero c) (fun x y hx hy => by rw [mul_add, hx, hy]) h

/-- A `finsum` whose terms are all fixed by right multiplication by `c` is fixed by it, without
any finiteness assumption on the support. -/
theorem finsum_mul_of_forall (h : ∀ i, f i * c = f i) : (∑ᶠ i, f i) * c = ∑ᶠ i, f i :=
  finsum_induction (fun x => x * c = x) (zero_mul c) (fun x y hx hy => by rw [add_mul, hx, hy]) h

end FixedByMul

section ProdMul

variable {ι κ R : Type*} [NonUnitalNonAssocSemiring R] [NoZeroDivisors R]

/-- Over a ring with no zero divisors, the product of two `finsum`s is the `finsum` of the
products over the product of the index types, without any finiteness assumption on the supports:
when one factor has infinite support and the other is nonzero somewhere, so does the double sum,
and both sides are `0`. -/
theorem finsum_mul_finsum (f : ι → R) (g : κ → R) :
    (∑ᶠ i, f i) * ∑ᶠ j, g j = ∑ᶠ p : ι × κ, f p.1 * g p.2 := by
  by_cases h : (support fun p : ι × κ => f p.1 * g p.2).Finite
  · rw [finsum_curry _ h, finsum_mul]
    exact finsum_congr fun i => by rw [mul_finsum]
  have hfg : (support fun p : ι × κ => f p.1 * g p.2) = support f ×ˢ support g := by
    ext; simp
  rw [finsum_of_infinite_support h]
  rcases Set.infinite_prod.mp (hfg ▸ h : (support f ×ˢ support g).Infinite) with
    ⟨hf, -⟩ | ⟨hg, -⟩
  · rw [finsum_of_infinite_support hf, zero_mul]
  · rw [finsum_of_infinite_support hg, mul_zero]

/-- **Expanding a product of sums.** A product over `i ∈ s` of finitely supported sums over `X i` is
the sum over the families `x : ∀ i, X i` of the products of the terms `f i (x i)`. The index type
may be infinite, provided that `X i` has exactly one element for every `i` outside `s`. This is the
`finsum` analogue of `Finset.prod_univ_sum`. -/
theorem prod_finsum {ι R : Type*} [CommSemiring R] {X : ι → Type*} (s : Finset ι)
    (hX : ∀ i ∉ s, Nonempty (Unique (X i))) (f : ∀ i, X i → R)
    (hf : ∀ i ∈ s, HasFiniteSupport (f i)) :
    ∏ i ∈ s, ∑ᶠ x, f i x = ∑ᶠ x : ∀ i, X i, ∏ i ∈ s, f i (x i) := by
  classical
  have : ∀ i : {i // i ∉ s}, Unique (X i) := fun i ↦ (hX i i.property).some
  let e : (∀ i, X i) ≃ ∀ i : s, X i :=
    (Equiv.piEquivPiSubtypeProd (· ∈ s) X).trans (Equiv.prodUnique _ _)
  let t (i : s) : Finset (X i) := (hf i i.property).toFinset
  have ht (i : s) : ∑ᶠ x, f i x = ∑ x ∈ t i, f i x :=
    finsum_eq_sum_of_support_subset _ (hf i i.property).coe_toFinset.ge
  calc ∏ i ∈ s, ∑ᶠ x, f i x
      = ∑ x ∈ Fintype.piFinset t, ∏ i : s, f i (x i) := by
        rw [← Finset.prod_coe_sort s fun i ↦ ∑ᶠ x, f i x, Finset.prod_congr rfl fun i _ ↦ ht i,
          Finset.prod_univ_sum]
    _ = ∑ᶠ x : ∀ i : s, X i, ∏ i : s, f i (x i) := by
        refine (finsum_eq_sum_of_support_subset _ fun x hx ↦ ?_).symm
        refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i ↦ ?_)
        exact (hf i i.property).mem_toFinset.mpr fun h ↦
          hx (Finset.prod_eq_zero (Finset.mem_univ i) h)
    _ = ∑ᶠ x : ∀ i, X i, ∏ i ∈ s, f i (x i) := by
        rw [← finsum_comp_equiv e]
        exact finsum_congr fun x ↦ Finset.prod_coe_sort s fun i ↦ f i (x i)

end ProdMul

section MapFinsum

/-- Additive maps applied to finitely supported sums and summed over a finset can be applied to
each term first: `∑ p ∈ s, φ p (∑ᶠ i, c p i) = ∑ᶠ i, ∑ p ∈ s, φ p (c p i)`. -/
theorem sum_map_finsum_comm {κ ι M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (s : Finset κ)
    (φ : κ → M →+ N) {c : κ → ι → M} (hc : ∀ p ∈ s, HasFiniteSupport (c p)) :
    ∑ p ∈ s, φ p (∑ᶠ i, c p i) = ∑ᶠ i, ∑ p ∈ s, φ p (c p i) :=
  (Finset.sum_congr rfl fun p hp => (φ p).map_finsum (hc p hp)).trans
    (sum_finsum_comm _ _ fun p hp => (hc p hp).fun_comp (map_zero (φ p)))

end MapFinsum

section Interval

/-- A product over an open interval `(p, r)` splits at a point `q` of it into the products over
`(p, q)` and `(q, r)` and the factor at `q`, when only finitely many factors on `(p, r)` differ
from `1`. -/
@[to_additive /-- A sum over an open interval `(p, r)` splits at a point `q` of it into the sums
over `(p, q)` and `(q, r)` and the term at `q`, when only finitely many terms on `(p, r)` are
nonzero. -/]
theorem finprod_mem_Ioo_eq_mul {ι : Type*} [LinearOrder ι] {f : ι → M} {p q r : ι} (hpq : p < q)
    (hqr : q < r) (hf : (Set.Ioo p r ∩ Function.mulSupport f).Finite) :
    ∏ᶠ t ∈ Set.Ioo p r, f t = (∏ᶠ t ∈ Set.Ioo p q, f t) * (f q * ∏ᶠ t ∈ Set.Ioo q r, f t) := by
  have h₁ : (Set.Ioo p q ∩ Function.mulSupport f).Finite :=
    hf.subset (Set.inter_subset_inter_left _ (Set.Ioo_subset_Ioo_right hqr.le))
  have h₂ : (Set.Ioo q r ∩ Function.mulSupport f).Finite :=
    hf.subset (Set.inter_subset_inter_left _ (Set.Ioo_subset_Ioo_left hpq.le))
  rw [← Set.Ioo_union_Ico_eq_Ioo hpq hqr.le, ← Set.insert_left_Ioo hqr,
    finprod_mem_union' (Set.disjoint_left.2 fun t ht ht' ↦ ?_) h₁
      ((h₂.insert q).subset fun t ⟨ht, htf⟩ ↦ ht.imp id fun ht ↦ ⟨ht, htf⟩),
    finprod_mem_insert' _ (by simp) h₂]
  rcases ht' with rfl | ht'
  exacts [lt_irrefl _ ht.2, lt_asymm ht.2 ht'.1]

end Interval

-- Adapted from B. Braams, lean-COMB, COMB/Hypergeometric/Zeilberger.lean, and lean-DLMF,
-- DLMFMathlib/Algebra/BigOperators/CreativeTelescoping.lean.
/-- If finitely many finitely supported functions `f j : ℤ → M` satisfy
`∑ⱼ cⱼ • f j k = g (k + 1) - g k` for every `k ∈ ℤ`, with `g` of finite support, then their sums
over `ℤ` satisfy `∑ⱼ cⱼ • ∑ₖ f j k = 0`. -/
theorem sum_smul_finsum_eq_zero_of_telescoping {ι R M : Type*} [AddCommGroup M] [DistribSMul R M]
    {s : Finset ι} {c : ι → R} {f : ι → ℤ → M} {g : ℤ → M}
    (h : ∀ k, ∑ j ∈ s, c j • f j k = g (k + 1) - g k)
    (hf : ∀ j ∈ s, (f j).HasFiniteSupport) (hg : g.HasFiniteSupport) :
    ∑ j ∈ s, c j • ∑ᶠ k, f j k = 0 := by
  calc ∑ j ∈ s, c j • ∑ᶠ k, f j k
      = ∑ᶠ k, ∑ j ∈ s, c j • f j k :=
        sum_map_finsum_comm s (fun j ↦ DistribSMul.toAddMonoidHom M (c j)) hf
    _ = ∑ᶠ k, (g (k + 1) - g k) := finsum_congr h
    _ = 0 := by
        rw [finsum_sub_distrib (hg.fun_comp_of_injective (add_left_injective 1)) hg, sub_eq_zero]
        exact finsum_comp_equiv (Equiv.addRight 1)

end TauCeti

namespace Finset

open Function

section OrderedWithZero

variable {ι M₀ : Type*} [CommMonoidWithZero M₀] [PartialOrder M₀] [ZeroLEOneClass M₀]
  [PosMulMono M₀] {f : ι → M₀}

/-- A product over a finset is at most the `finprod` of a finitely supported family whose factors
off the finset are at least `1`. This is the `finprod` analogue of
`Finset.prod_le_prod_of_subset_of_one_le₀`. -/
theorem prod_le_finprod_of_one_le₀ (s : Finset ι) (hf : HasFiniteMulSupport f)
    (hf₀ : ∀ i ∈ s, 0 ≤ f i) (hf₁ : ∀ i ∉ s, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ᶠ i, f i := by
  classical
  rw [finprod_eq_finsetProd_of_mulSupport_subset f (s := s ∪ hf.toFinset)
    fun i hi ↦ mem_union_right s (hf.mem_toFinset.mpr hi)]
  exact prod_le_prod_of_subset_of_one_le₀ subset_union_left hf₀
    fun i _ hi ↦ hf₁ i hi

omit [ZeroLEOneClass M₀] in
/-- The `finprod` of a finitely supported nonnegative family whose factors off a finset are at
most `1` is at most the product over that finset. This is the `finprod` analogue of
`Finset.prod_le_prod_of_subset_of_le_one₀`. -/
theorem finprod_le_prod_of_le_one₀ (s : Finset ι) (hf : HasFiniteMulSupport f)
    (hf₀ : ∀ i, 0 ≤ f i) (hf₁ : ∀ i ∉ s, f i ≤ 1) : ∏ᶠ i, f i ≤ ∏ i ∈ s, f i := by
  classical
  rw [finprod_eq_finsetProd_of_mulSupport_subset f (s := s ∪ hf.toFinset)
    fun i hi ↦ mem_union_right s (hf.mem_toFinset.mpr hi)]
  by_cases hsub : hf.toFinset ⊆ s
  · rw [union_eq_left.mpr hsub]
  · obtain ⟨i, -, his⟩ := not_subset.mp hsub
    have : ZeroLEOneClass M₀ := ⟨(hf₀ i).trans (hf₁ i his)⟩
    exact prod_le_prod_of_subset_of_le_one₀ subset_union_left (fun i _ ↦ hf₀ i)
      fun i _ hi ↦ hf₁ i hi

end OrderedWithZero

end Finset

/-- Multiplication on the left by a left-regular element commutes with `finsum`, without any
finiteness assumption on the support. This generalizes `mul_finsum`, which assumes that the ring
has no zero divisors. -/
theorem IsLeftRegular.mul_finsum {ι R : Type*} [NonUnitalNonAssocSemiring R] {r : R}
    (hr : IsLeftRegular r) (f : ι → R) : r * ∑ᶠ i, f i = ∑ᶠ i, r * f i :=
  (AddMonoidHom.mulLeft r).map_finsum_of_injective hr f

/-- A unit acting through a distributive monoid action commutes with `finsum`, without any
finiteness assumption on the support: the action of a unit is an additive automorphism. Compare
`smul_finsum'`, which assumes a finite support. -/
theorem IsUnit.smul_finsum {ι N A : Type*} [Monoid N] [AddCommMonoid A] [DistribMulAction N A]
    {a : N} (ha : IsUnit a) (f : ι → A) : a • ∑ᶠ i, f i = ∑ᶠ i, a • f i := by
  obtain ⟨u, rfl⟩ := ha
  simpa only [DistribMulAction.toAddEquiv_apply, Units.smul_def] using
    (DistribMulAction.toAddEquiv A u).map_finsum f

/-- Summing `f` against the multiplicities of the elements of a multiset, with `finsum` over the
whole type, gives the sum of `f` over the multiset. This is the `finsum` form of
`Finset.sum_multiset_map_count`. -/
theorem Multiset.finsum_count_nsmul_eq_sum_map {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s : Multiset α) (f : α → M) : ∑ᶠ a, s.count a • f a = (s.map f).sum := by
  rw [finsum_eq_sum_of_support_subset _ (s := s.toFinset) fun a ha ↦ ?_,
    Finset.sum_multiset_map_count]
  rw [Function.mem_support] at ha
  exact Finset.mem_coe.2 <| Multiset.mem_toFinset.2 <|
    Multiset.count_ne_zero.1 fun h ↦ ha (by simp [h])

/-- The multiplicities of the elements of a multiset, summed with `finsum` over the whole type,
add up to its cardinality. This is the `finsum` form of `Multiset.toFinset_sum_count_eq`. -/
@[simp]
theorem Multiset.finsum_count_eq_card {α R : Type*} [DecidableEq α] [AddCommMonoidWithOne R]
    (s : Multiset α) : ∑ᶠ a, (s.count a : R) = Multiset.card s := by
  simp_rw [← nsmul_one, Multiset.finsum_count_nsmul_eq_sum_map, Multiset.map_const',
    Multiset.sum_replicate]

namespace Set.Finite

/-- Exchanging `f ∈ B` for `e ∉ B` preserves the sum after adding back the removed weight
on the left and the inserted weight on the right. No cancellation is needed. -/
theorem finsum_mem_insert_sdiff_singleton_add {α R : Type*} [AddCommMonoid R]
    {B : Set α} {w : α → R} {e f : α} (hB : B.Finite) (he : e ∉ B) (hf : f ∈ B) :
    (∑ᶠ x ∈ insert e (B \ {f}), w x) + w f = (∑ᶠ x ∈ B, w x) + w e := by
  rw [finsum_mem_insert _ (notMem_subset sdiff_subset he) (hB.subset sdiff_subset),
    ← finsum_mem_add_sdiff (singleton_subset_iff.2 hf) hB, finsum_mem_singleton]
  ac_rfl

/-- Taking the product of `g (f x)` over a finite set `s` factors through the multiset
`hs.toFinset.val.map f` of values of `f` on `s`. -/
@[to_additive /-- Summing `g (f x)` over a finite set `s` factors through the multiset
`hs.toFinset.val.map f` of values of `f` on `s`. -/]
theorem finprod_mem_comp_eq_multiset_prod_map {α β M : Type*} [CommMonoid M] {s : Set α}
    (hs : s.Finite) (f : α → β) (g : β → M) :
    ∏ᶠ x ∈ s, g (f x) = ((hs.toFinset.val.map f).map g).prod := by
  rw [finprod_mem_eq_finite_toFinset_prod _ hs, Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

/-- **Regrouping a product over an image.** Let `s` be finite. If, for every `t ∈ s`, the value
`F (ψ t)` is `H t` raised to the number of elements of the fibre `{u ∈ s | ψ u = ψ t}`, then `F`
has the same product over `ψ '' s` as `H` has over `s`. The fibres may have different sizes, and the
values lie in a commutative monoid with unique roots.

Adapted from `New.Variety.finsum_image_eq_zero_of_fibers` in
`grh/src/Lib/General/Combinatorics.lean` of [grh-lean](https://github.com/lsernau/grh-lean) at
revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). -/
@[to_additive /-- **Regrouping a sum over an image.** Let `s` be finite. If, for every `t ∈ s`, the
value `F (ψ t)` is `H t` multiplied by the number of elements of the fibre `{u ∈ s | ψ u = ψ t}`,
then `F` has the same sum over `ψ '' s` as `H` has over `s`. The fibres may have different sizes,
and the values lie in a commutative monoid with unique division.

Adapted from `New.Variety.finsum_image_eq_zero_of_fibers` in
`grh/src/Lib/General/Combinatorics.lean` of [grh-lean](https://github.com/lsernau/grh-lean) at
revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). -/]
theorem finprod_mem_image_eq_of_card_fiber_pow {α β M : Type*} [CommMonoid M] [HasUniqueRoots M]
    {s : Set α} (hs : s.Finite) (ψ : α → β) {H : α → M} {F : β → M}
    (hF : ∀ t ∈ s, H t ^ Nat.card {u ∈ s | ψ u = ψ t} = F (ψ t)) :
    ∏ᶠ c ∈ ψ '' s, F c = ∏ᶠ t ∈ s, H t := by
  classical
  lift s to Finset α using hs
  rw [← Finset.coe_image, finprod_mem_coe_finset, finprod_mem_coe_finset]
  refine Finset.prod_image' H fun t ht ↦ ?_
  have hcard : Nat.card {u ∈ (s : Set α) | ψ u = ψ t} = (s.filter fun u ↦ ψ u = ψ t).card := by
    rw [← ncard_coe_finset, Finset.coe_filter, Nat.card_coe_set_eq]
    simp only [Finset.mem_coe]
  have hne : (s.filter fun u ↦ ψ u = ψ t).card ≠ 0 :=
    Finset.card_ne_zero.2 ⟨t, Finset.mem_filter.2 ⟨ht, rfl⟩⟩
  -- `H` is constant on the fibre, since its size cancels
  have hconst : ∀ u ∈ s.filter (fun u ↦ ψ u = ψ t), H u = H t := fun u hu ↦ by
    obtain ⟨hus, hut⟩ := Finset.mem_filter.1 hu
    apply pow_left_injective hne
    beta_reduce
    rw [← hcard, hF t ht, ← hut, hF u hus]
  rw [Finset.prod_eq_pow_card hconst, ← hcard, hF t ht]

/-- **Sums over an image, grouped by fibres.** Let `S` be finite and let the fibres of `ψ` in `S`
all have `n` elements. If `F ∘ ψ` has sum zero over `S`, then `F` has sum zero over `ψ '' S`: the
first sum is `n` times the second, and `n ≠ 0` cancels in a monoid with unique division.

Adapted from `New.Variety.finsum_image_eq_zero_of_fibers` in `src/Lib/General/Combinatorics.lean` of
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC. The source
takes values in `ℂ` and weights `F ∘ ψ` by the sizes of the fibres; here the fibres have equal sizes
and the values lie in any commutative monoid with unique division. -/
theorem finsum_mem_image_eq_zero_of_fibers {T C A : Type*} [AddCommMonoid A] [HasUniqueDiv A]
    {S : Set T} (hS : S.Finite) (ψ : T → C) {F : C → A} {n : ℕ}
    (h_card : ∀ t ∈ S, Nat.card {s ∈ S | ψ s = ψ t} = n) (h_sum : ∑ᶠ t ∈ S, F (ψ t) = 0) :
    ∑ᶠ c ∈ ψ '' S, F c = 0 := by
  obtain rfl | ⟨t, ht⟩ := S.eq_empty_or_nonempty
  · rw [image_empty, finsum_mem_empty]
  have hn : n ≠ 0 := by
    have : Finite {s ∈ S | ψ s = ψ t} := (hS.subset (sep_subset S _)).to_subtype
    exact h_card t ht ▸ Nat.card_ne_zero.2 ⟨⟨⟨t, ht, rfl⟩⟩, this⟩
  apply nsmul_right_injective hn
  beta_reduce
  rw [smul_zero, ← h_sum, ← hS.finsum_mem_image_eq_of_card_fiber_nsmul ψ
    (F := fun c ↦ n • F c) fun t ht ↦ by rw [h_card t ht]]
  exact smul_finsum_mem (hS.image ψ)

end Set.Finite

namespace Set

/-- For any set `s : Set α`, `f : α → β`, and `g : β → M`, there exists a multiset `m : Multiset β`
such that `∏ᶠ x ∈ s, g (f x) = (m.map g).prod`. -/
@[to_additive /-- For any set `s : Set α`, `f : α → β`, and `g : β → M`, there exists a multiset
`m : Multiset β` such that `∑ᶠ x ∈ s, g (f x) = (m.map g).sum`. -/]
theorem exists_finprod_mem_comp_eq_multiset_prod_map {α β M : Type*} [CommMonoid M]
    (s : Set α) (f : α → β) (g : β → M) :
    ∃ m : Multiset β, ∏ᶠ x ∈ s, g (f x) = (m.map g).prod := by
  by_cases ht : (s ∩ Function.mulSupport fun x ↦ g (f x)).Finite
  · exact ⟨ht.toFinset.val.map f, by
      rw [← finprod_mem_inter_mulSupport, ht.finprod_mem_comp_eq_multiset_prod_map]⟩
  · exact ⟨0, by rw [finprod_mem_eq_one_of_infinite ht, Multiset.map_zero, Multiset.prod_zero]⟩

/-- The product of a constant `c` over a set `s` is `c ^ s.ncard`. For infinite `s` both sides are
`1`, since `s.ncard = 0`. -/
@[to_additive (attr := simp) /-- The sum of a constant `c` over a set `s` is `s.ncard • c`. For
infinite `s` both sides are `0`, since `s.ncard = 0`. -/]
theorem finprod_mem_const {α M : Type*} [CommMonoid M] (s : Set α) (c : M) :
    ∏ᶠ _ ∈ s, c = c ^ s.ncard := by
  by_cases hs : s.Finite
  · rw [finprod_mem_eq_finite_toFinset_prod _ hs, Finset.prod_const, ncard_eq_toFinset_card _ hs]
  rw [Infinite.ncard hs, pow_zero]
  by_cases hc : c = 1
  · simp [hc]
  exact finprod_mem_eq_one_of_infinite <| by simpa [Function.mulSupport_const hc] using hs

/-- **Extending a function to a further piece, with its product.** Let `r` be a bijection from `s`
onto a finite set `t` disjoint from a finite set `u`. Given a function `f` and factors `g i` for
`i ∈ s`, some function `f'` agrees with `f` on `u`, takes the value `g i` at `r i` for `i ∈ s`, and
has over `u ∪ t` the product of `f` over `u` times the product of `g` over `s`. -/
@[to_additive /-- **Extending a function to a further piece, with its sum.** Let `r` be a bijection
from `s` onto a finite set `t` disjoint from a finite set `u`. Given a function `f` and terms `g i`
for `i ∈ s`, some function `f'` agrees with `f` on `u`, takes the value `g i` at `r i` for `i ∈ s`,
and has over `u ∪ t` the sum of `f` over `u` plus the sum of `g` over `s`. -/]
theorem BijOn.exists_eqOn_and_finprod_mem_union_eq {ι α M : Type*} [CommMonoid M] {s : Set ι}
    {t u : Set α} {r : ι → α} (hr : BijOn r s t) (hut : Disjoint u t) (hu : u.Finite)
    (ht : t.Finite) (f : α → M) (g : ι → M) :
    ∃ f' : α → M, EqOn f' f u ∧ (∀ i ∈ s, f' (r i) = g i) ∧
      ∏ᶠ x ∈ u ∪ t, f' x = (∏ᶠ x ∈ u, f x) * ∏ᶠ i ∈ s, g i := by
  classical
  let f' : α → M := fun x ↦ if h : ∃ i ∈ s, r i = x then g h.choose else f x
  have hu' : EqOn f' f u := fun x hx ↦ dite_eq_right fun ⟨_, hi, hix⟩ ↦
    disjoint_left.1 hut hx (hix ▸ hr.mapsTo hi)
  have hs (i : ι) (hi : i ∈ s) : f' (r i) = g i := by
    have h : ∃ j ∈ s, r j = r i := ⟨i, hi, rfl⟩
    exact (dite_eq_left h).trans
      (congrArg g (hr.injOn h.choose_spec.1 hi h.choose_spec.2))
  refine ⟨f', hu', hs, ?_⟩
  rw [finprod_mem_union hut hu ht, finprod_mem_congr rfl hu',
    ← finprod_mem_eq_of_bijOn r hr fun i hi ↦ (hs i hi).symm]

end Set

namespace Set.Infinite

/-- The product of `σ x` over an infinite set of ring homomorphisms `σ` out of a division ring is
the junk value `1`: for `x ≠ 1` every factor differs from `1`. -/
theorem finprod_mem_ringHom_apply_eq_one {K R : Type*} [DivisionRing K] [CommSemiring R]
    [Nontrivial R] {S : Set (K →+* R)} (hS : S.Infinite) (x : K) : ∏ᶠ σ ∈ S, σ x = 1 := by
  rcases eq_or_ne x 1 with rfl | hx
  · simp
  refine finprod_mem_eq_one_of_infinite fun h ↦ hS (h.subset fun σ hσ ↦ ⟨hσ, ?_⟩)
  rwa [Function.mem_mulSupport, map_ne_one_iff σ σ.injective]

end Set.Infinite

/-- The product over a list without repetitions which contains every index at which the factor is
not `1` is the product `∏ᶠ` over all indices. -/
@[to_additive /-- The sum over a list without repetitions which contains every index at which the
summand is not `0` is the sum `∑ᶠ` over all indices. -/]
theorem List.Nodup.prod_map_eq_finprod {ι M : Type*} [CommMonoid M] {l : List ι} (hl : l.Nodup)
    {f : ι → M} (hl' : ∀ i ∈ Function.mulSupport f, i ∈ l) : (l.map f).prod = ∏ᶠ i, f i := by
  classical
  rw [← List.prod_toFinset f hl]
  exact (finprod_eq_prod_of_mulSupport_subset f fun i hi ↦ by simpa using hl' i hi).symm
