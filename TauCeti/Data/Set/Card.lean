/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
import TauCeti.Data.Nat.Set
import TauCeti.Data.Set.Function
import TauCeti.Data.Set.Pairwise
import TauCeti.Data.Set.Prod
import TauCeti.Logic.Function.Fiber
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Nat

/-!
# Cardinalities of images, complements, coverings, preimages, fibres, products and doubled sets

Two maps on a common index type that identify the same pairs of indices of a set `I` take equally
many values on `I` (`Set.encard_image_eq_encard_image_of_eq_iff`): both images are injective
projections of the image of `I` under the pair of maps.

For `n > 0`, every natural number `j` is the quotient `i / n` of exactly the `n` natural numbers
`n * j, …, n * j + n - 1`. Hence for `n > 0` the preimage of a finite set `S ⊆ ℕ` under
`i ↦ i / n` has `n` times as many elements as `S`. This is the counting fact behind sequences that
repeat each term `n` times, such as the singular values of a block sum of `n` copies of one map.

The range of a family has at most as many elements as its index type (`Set.encard_range_le`).

A pair `(m, n)` in `ℕ∞` is the pair of cardinalities of a set and of its complement exactly when
`m + n = ENat.card α` (`Set.exists_encard_eq_and_encard_compl_eq_iff`).

Adding a fresh element to a set removes one element from its complement
(`Set.encard_compl_insert_add_one`, `Set.ncard_compl_insert_add_one`), and removing two distinct
elements of a finite set lowers its `Set.ncard` by two (`Set.ncard_sdiff_pair_add_two`); without
assuming that they lie in the set, each lowers it by one or zero according to membership
(`Set.ncard_eq_ncard_sdiff_pair_add`). A set containing the only point outside the range of an
injective map has one more element than its preimage
(`Function.Injective.encard_eq_encard_preimage_add_one`,
`Function.Injective.ncard_eq_ncard_preimage_add_one`). In particular, a set of naturals containing
`0` has one more element, in `ℕ∞`, than the set of indices whose successor lies in it
(`Set.encard_preimage_succ_add_one`).

A subset of a partial order with finitely many elements in every `[c, ∞)` is determined by the
numbers of its elements in these sets (`Set.eq_of_forall_encard_inter_Ici_eq`).

The points of the range of a map `φ` into a sigma type that lie in the fibre over `i` are counted
by the arguments that `φ` maps into that fibre, provided `φ` is injective on those arguments
(`Set.ncard_preimage_sigmaMk_range`),
and the fibre of `Sigma.fst` over `x` has `encard` equal to `ENat.card (Y x)`
(`Set.encard_setOf_sigma_fst_eq`). For a map injective on `s`, the fibre of `s` over `y` has
one element when `y` is a value of the map on `s` and none otherwise
(`Set.InjOn.encard_inter_preimage_singleton`). When the fibre is covered by pairwise disjoint
subsets of `s` on each of which the map is injective and takes the value `y`, it has as many
elements as there are subsets (`Set.encard_inter_preimage_singleton_eq_of_cover`). In particular,
a set covered by pairwise disjoint nonempty subsets with at most one element each has as many
elements as there are subsets (`Set.encard_eq_of_pairwiseDisjoint_subsingleton_cover`).

A subset of a linear order has at least `k + 1` elements exactly when it has at least `k` elements
above one of its own (`Set.natCast_add_one_le_encard_iff_exists_mem`).

A property read off the same function on both copies of `ι` in `ι ⊕ ι` holds on twice as many
indices as on `ι` (`Set.ncard_setOf_sumElim`). A property of the first coordinate of `α × β` holds
on `Nat.card β` times as many pairs as elements of `α` (`Set.ncard_setOf_fst`). In preimage form,
the preimage of `s : Set α` under `Prod.fst` has `Nat.card β * s.ncard` elements
(`Set.ncard_preimage_fst`). Pairing a function with a constant second coordinate does not
change the number of values it takes (`Set.ncard_image_prodMk_const`).

Reading a set of indices of `Fin (n + 1)` through `k.succAbove` counts its elements other than
`k` (`Set.ncard_preimage_succAbove`).

For an injective map `f` from a finite type into a linear order, the number of indices whose value
lies below `f a` determines `a` (`Set.injective_ncard_setOf_lt`): it is the rank of `f a` among
the values of `f`. Each `j < Nat.card ι` is the rank of exactly one index
(`Set.encard_setOf_ncard_setOf_lt_eq`). For a strictly monotone map on `Fin n`, the rank of `f k`
is `k` (`Set.ncard_setOf_lt_of_strictMono`). The elements of `Fin n` whose value satisfies a
predicate on `ℕ` are counted by the natural numbers below `n` that satisfy it
(`Fin.ncard_setOf_val`), a count that `decide` can evaluate on `Finset.range n`.

The same count works for a set `s`, provided only finitely many of its points lie below each one.
For `f` injective on `s`, the number of points of `s` below `f a` determines `a ∈ s`
(`Set.InjOn.injOn_ncard_sep_lt`), and every natural number `n` strictly below `s.encard` is such
a count (`Set.exists_mem_ncard_sep_lt_eq`). When `s` is partitioned into a finite prefix `a` and
a strictly increasing tail `z : ℕ → ι` above `a`, the rank of `z n` is `a.ncard + n`
(`Set.ncard_sep_lt_eq_ncard_add`). This lists `s` in increasing order of `f`, as a sequence
indexed by `ℕ`, such as the zeros of an analytic function ordered by modulus.

A set contained in a finset `F` is finite, with at most `#F` elements
(`Set.finite_and_ncard_le_of_subset_finset`), and the number of its elements is the sum over `F` of
the indicator of membership (`Set.ncard_eq_sum_ite_of_subset`). A set covered by finitely many
finite sets `C i` is finite, with at most `∑ i, |C i|` elements
(`Set.finite_and_ncard_le_sum_of_subset_biUnion`).
Over a finite index type, the triples `(i, a, b)` with `a ∈ A i` and `b ∈ B i` are counted
fibrewise by `∑ i, |A i| * |B i|`
(`Set.ncard_setOf_and_and_mem_and_mem`); this is the count behind the coefficients of a composite
of two counting matrices. Cast into a semiring, the count is `∑ i, a i * b i` for coefficients
`a i` equal to `|A i|` when `P i` holds and `0` otherwise, and `b i` likewise for `B i` and `Q i`
(`Set.natCast_ncard_setOf_and_and_mem_and_mem`). The same fibrewise regrouping sums weights
`g i y * k i z` over the triples into `∑ i, a i * b i`, for `a i` the sum of `g i` over `A i` when
`P i` holds and `0` otherwise, and `b i` likewise (`Set.finsum_mem_setOf_and_and_mem_and_mem`);
this is the coefficient of a composite of two matrices whose entries are weighted counts, such as
signed counts.
A sum of signs `±1` over a finite set, read in a ring of characteristic two, is the number of
elements of the set (`Set.intCast_finsum_mem_eq_ncard_of_eq_one_or_eq_neg_one`): modulo two, a
signed count is a count. Over `ℤ` it is the number of signs `1` minus the number of signs `-1`
(`Set.finsum_mem_eq_ncard_sub_ncard`). The points of a set whose image is the image of another set
are counted along that correspondence (`Set.ncard_sep_eq`), and those of a set whose image is split
into the images of two sets along that splitting (`Set.ncard_sep_eq_add`).

A set of naturals with at most `n` elements up to `2n`, for arbitrarily large `n`, leaves at least
`n + 1` numbers up to `2n` outside it for each such `n`, so its complement is infinite
(`Set.infinite_compl_of_ncard_inter_Iic_le`). Constructions of simple sets obtain
coinfiniteness from this counting invariant.

If a set has finitely many points up to each `t`, their number is nondecreasing in `t`
(`Set.monotone_ncard_inter_Iic`). A point `t` of the set adds one to the number of points strictly
before `t` (`Set.Finite.ncard_inter_Iic_of_mem`).

The statement `Set.ncard_preimage_div` needs no hypotheses: `Set.ncard` is `0` on infinite sets,
and `i / 0 = 0` makes the preimage under division by zero either `∅` or all of `ℕ`, so both
sides are `0` when `S` is infinite or `n = 0`.

A map whose fibres are the pairs `{x, σ x}`, for a map `σ` without fixed points, doubles
cardinalities: the preimage of a set `B` in its range has twice as many elements as `B`
(`Set.ncard_preimage_eq_two_mul_ncard`). The quotient of a group by a central subgroup of order
two is such a map. A set containing exactly one of `a` and `c a` for every `a`, where `c` is an
involution of a type, contains half of its elements
(`Function.Involutive.natCard_eq_two_mul_natCard`).

The natural numbers strictly below `m : ℕ∞` have extended cardinality `m`
(`Set.encard_setOf_natCast_lt`).

The fibre of the first pullback projection has the same `Set.ncard` as the original fibre
(`Function.Pullback.ncard_preimage_fst_singleton`). An equivalence onto the preimage of a subset
transfers `Set.ncard` of fibres over that subset (`Equiv.ncard_fiber_eq_of_preimage`). These
identities transfer sheet counts from local models; `Set.ncard` is zero on infinite fibres.

For finite sets, equality and inequality of `Set.encard` are equivalent to equality and
inequality of `Set.ncard` (`Set.encard_eq_encard_iff_ncard_eq_ncard`,
`Set.encard_le_encard_iff_ncard_le_ncard`).

A set of lists built from an optional empty list `[]` and disjoint `List.cons a` images over a
finite set `T` has cardinality `(if P then 1 else 0) + ∑ a ∈ hT.toFinset, (S a).ncard`
(`Set.ncard_nil_union_biUnion_cons`).

The preimage of a finite set `S` with finite fibres is counted fibrewise as
`∑ y ∈ hS.toFinset, (f ⁻¹' {y}).ncard` (`Set.ncard_preimage_eq_sum_ncard_preimage_singleton`), and
so are the points of a set `s` over `S`
(`Set.ncard_inter_preimage_eq_sum_ncard_inter_preimage_singleton`). When
the points of a set `s` over each point of a set `t` number `k`, those over `t` number
`k * #t` (`Set.ncard_inter_preimage_eq_mul_ncard`).

The `Set.encard` of a union of pairwise disjoint sets indexed by a finset is the sum of their
`Set.encard`s (`Finset.set_encard_biUnion`), the equality case of Mathlib's
`Finset.set_encard_biUnion_le`. Applied to the partition of a type into the fibres of a map to a
finite type, it counts the type fibrewise in `ℕ∞` (`ENat.card_eq_sum_encard_fiberwise`), the
extended analogue of Mathlib's `Finset.card_eq_sum_card_fiberwise`; this needs no finiteness of
the source, since both sides are `⊤` when it is infinite. The degree sum of a graph is of this
form: the darts of a graph are partitioned by their sources, and the marks of a marked curve by the
components carrying them.

When each of finitely many sets `T a` lies in a finset `s` and has `k` elements, the pairs of an
element `b ∈ s` and an index `a` with `b ∉ T a` number `(#s - k) * Nat.card α`
(`Finset.sum_natCard_notMem_of_subset`): each index misses exactly `#s - k` elements of `s`. For
sets in a finite type `β` this gives `(card β - k)` times the number of indices
(`Set.sum_natCard_notMem`). Kelly's lemma on graph reconstruction counts copies of a graph that
avoid a vertex this way, and its edge version counts copies that avoid an edge.

A union of at most `a` sets indexed by a finset, each with at most `b` elements, has at most
`a * b` elements (`Finset.set_encard_biUnion_le_mul`).

For a list of pairwise disjoint finite sets, the `Set.ncard` of the union is the sum of the
`Set.ncard`s of the sets (`List.set_ncard_biUnion`).

An infimum of `Set.encard` over sets satisfying a predicate is at most `k : ℕ` exactly when a
`Finset` of cardinality at most `k` satisfies the predicate (`Set.iInf_encard_le_natCast_iff`).
-/

public section

namespace Function.Injective

open Set

variable {α β : Type*} {f : α → β} {t : β} {D : Set β}

/-- If the range of an injective map `f` omits only the point `t`, then a set that contains `t` has
one more element than its preimage under `f`. -/
theorem encard_eq_encard_preimage_add_one (hf : f.Injective) (hrange : range f = {t}ᶜ)
    (ht : t ∈ D) : D.encard = (f ⁻¹' D).encard + 1 := by
  rw [← hf.encard_image, image_preimage_eq_inter_range, hrange, ← sdiff_eq,
    encard_sdiff_singleton_add_one ht]

/-- If the range of an injective map `f` omits only the point `t`, then a set that contains `t` has
one more element than its preimage under `f`, if that preimage is finite. -/
theorem ncard_eq_ncard_preimage_add_one (hf : f.Injective) (hrange : range f = {t}ᶜ)
    (ht : t ∈ D) (hfin : (f ⁻¹' D).Finite) : D.ncard = (f ⁻¹' D).ncard + 1 := by
  rw [ncard_def, hf.encard_eq_encard_preimage_add_one hrange ht, ← hfin.cast_ncard_eq]
  exact_mod_cast ENat.toNat_natCast (_ + 1)

end Function.Injective

namespace Set

/-- A set with at least `n` elements contains a finset of exactly `n` elements. -/
theorem exists_finset_subset_card_eq_of_le_encard {α : Type*} {s : Set α} {n : ℕ}
    (h : n ≤ s.encard) : ∃ t : Finset α, ↑t ⊆ s ∧ t.card = n := by
  obtain ⟨u, hus, hu⟩ := exists_subset_encard_eq h
  obtain ⟨t, rfl⟩ := (finite_of_encard_eq_coe hu).exists_finset_coe
  rw [encard_coe_eq_coe_finsetCard] at hu
  exact ⟨t, hus, by exact_mod_cast hu⟩

/-- Two maps that identify the same pairs of indices in `I` take equally many values on `I`. -/
theorem encard_image_eq_encard_image_of_eq_iff {ι α β : Type*} {f : ι → α} {g : ι → β}
    {I : Set ι} (h : ∀ i ∈ I, ∀ j ∈ I, f i = f j ↔ g i = g j) :
    (f '' I).encard = (g '' I).encard := by
  -- Both images are injective projections of the image of `I` under `i ↦ (f i, g i)`.
  have hf : InjOn Prod.fst ((fun i ↦ (f i, g i)) '' I) := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
    exact Prod.ext hij ((h i hi j hj).1 hij)
  have hg : InjOn Prod.snd ((fun i ↦ (f i, g i)) '' I) := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
    exact Prod.ext ((h i hi j hj).2 hij) hij
  have hf' := hf.encard_image
  have hg' := hg.encard_image
  rw [image_image] at hf' hg'
  exact hf'.trans hg'.symm

/-- The range of a family has at most as many elements as its index type. -/
theorem encard_range_le {ι α : Type*} (f : ι → α) : (range f).encard ≤ ENat.card ι := by
  simpa [image_univ] using encard_image_le f univ

/-- Adding a fresh element to a set removes one element from its complement. -/
theorem encard_compl_insert_add_one {α : Type*} {s : Set α} {x : α} (hx : x ∉ s) :
    (insert x s)ᶜ.encard + 1 = sᶜ.encard := by
  rw [← encard_sdiff_singleton_add_one (mem_compl hx), insert_eq, compl_union, sdiff_eq,
    inter_comm]

/-- Adding a fresh element to a set with finite complement removes one element from the complement:
the `Set.ncard` form of `Set.encard_compl_insert_add_one`. -/
theorem ncard_compl_insert_add_one {α : Type*} {s : Set α} {x : α} (hx : x ∉ s)
    (hs : sᶜ.Finite := by toFinite_tac) : (insert x s)ᶜ.ncard + 1 = sᶜ.ncard := by
  rw [← ncard_sdiff_singleton_add_one (mem_compl hx) hs, insert_eq, compl_union, sdiff_eq,
    inter_comm]

/-- **Cardinalities of a set and of its complement.** A pair `(m, n)` of extended natural numbers
is the pair of cardinalities of some set and of its complement exactly when `m + n` is the
cardinality of the type. -/
theorem exists_encard_eq_and_encard_compl_eq_iff {α : Type*} {m n : ℕ∞} :
    (∃ s : Set α, s.encard = m ∧ sᶜ.encard = n) ↔ m + n = ENat.card α := by
  refine ⟨fun ⟨s, hs, hsc⟩ => hs ▸ hsc ▸ encard_add_encard_compl s, fun h => ?_⟩
  -- When `m` is finite, take a set of `m` elements; its complement then has `n` elements.
  have hfin : ∀ {m n : ℕ∞}, m ≠ ⊤ → m + n = ENat.card α →
      ∃ s : Set α, s.encard = m ∧ sᶜ.encard = n := by
    intro m n hm h
    obtain ⟨s, -, hs⟩ :=
      exists_subset_encard_eq (le_self_add.trans_eq (h.trans (encard_univ α).symm))
    refine ⟨s, hs, (ENat.addLECancellable_of_ne_top hm).inj_right.1 ?_⟩
    rw [h, ← hs, encard_add_encard_compl]
  rcases ne_or_eq m ⊤ with hm | rfl
  · exact hfin hm h
  rcases ne_or_eq n ⊤ with hn | rfl
  · obtain ⟨t, ht, htc⟩ := hfin hn ((add_comm n ⊤).trans h)
    exact ⟨tᶜ, htc, by rw [compl_compl, ht]⟩
  -- Both are infinite: split the image of an embedding of `ℕ` into even and odd places.
  have : _root_.Infinite α := ENat.card_eq_top.1 (by simpa using h.symm)
  let f := _root_.Infinite.natEmbedding α
  have hinj (k : ℕ) : Function.Injective fun i : ℕ => f (2 * i + k) :=
    f.injective.comp fun i j hij => by simpa using hij
  refine ⟨range fun i => f (2 * i + 0), ?_, top_le_iff.1 ?_⟩
  · rw [(hinj 0).encard_range, ENat.card_eq_top_of_infinite]
  · rw [← ENat.card_eq_top_of_infinite (α := ℕ), ← (hinj 1).encard_range]
    refine encard_le_encard ?_
    rintro _ ⟨i, rfl⟩ ⟨j, hij⟩
    have := f.injective hij
    omega

/-- Removing two distinct elements of a finite set lowers its cardinality by two. -/
theorem ncard_sdiff_pair_add_two {α : Type*} {s : Set α} {x y : α} (hxy : x ≠ y) (hx : x ∈ s)
    (hy : y ∈ s) (hs : s.Finite := by toFinite_tac) : (s \ {x, y}).ncard + 2 = s.ncard := by
  have h := ncard_sdiff_add_ncard_of_subset (insert_subset hx (singleton_subset_iff.mpr hy)) hs
  rwa [ncard_pair hxy] at h

/-- Splitting two distinct points `x` and `y` off a finite set: each of them contributes one to the
cardinality when it lies in the set and nothing otherwise. -/
theorem ncard_eq_ncard_sdiff_pair_add {α : Type*} {s : Set α} {x y : α} [Decidable (x ∈ s)]
    [Decidable (y ∈ s)] (hxy : x ≠ y) (hs : s.Finite := by toFinite_tac) :
    s.ncard = (s \ {x, y}).ncard + (if x ∈ s then 1 else 0) + (if y ∈ s then 1 else 0) := by
  rw [← ncard_inter_add_ncard_sdiff_eq_ncard s {x, y} hs, add_comm, add_assoc]
  congr 1
  split_ifs <;> simp [*, inter_insert_of_mem, inter_insert_of_notMem]

/-- A set of natural numbers containing `0` has one more element than the set of indices `n` with
`n + 1 ∈ s`; both sides are `⊤` when `s` is infinite. -/
theorem encard_preimage_succ_add_one {s : Set ℕ} (hs : 0 ∈ s) :
    (Nat.succ ⁻¹' s).encard + 1 = s.encard := by
  have hrange : range Nat.succ = {0}ᶜ := by rw [← Nat.compl_range_succ, compl_compl]
  exact (Nat.succ_injective.encard_eq_encard_preimage_add_one hrange hs).symm

/-- The points of the range of a map into a sigma type lying over the index `i` are counted by the
arguments mapped over `i`, provided the map is injective on those arguments. -/
theorem ncard_preimage_sigmaMk_range {κ α : Type*} {Y : κ → Type*}
    {φ : α → Σ i, Y i} {i : κ} (hφ : InjOn φ {a | (φ a).1 = i}) :
    (Sigma.mk i ⁻¹' range φ).ncard = {a | (φ a).1 = i}.ncard := by
  have himage : range φ ∩ range (Sigma.mk i) = φ '' {a | (φ a).1 = i} := by
    rw [range_sigmaMk]
    ext z
    constructor
    · rintro ⟨⟨a, rfl⟩, hi⟩
      exact ⟨a, hi, rfl⟩
    · rintro ⟨a, hi, rfl⟩
      exact ⟨⟨a, rfl⟩, hi⟩
  rw [← preimage_inter_range, ncard_preimage_of_injective_subset_range sigma_mk_injective
    inter_subset_right, himage, hφ.ncard_image]

/-- A set contained in a finset `F` is finite, with at most `#F` elements. -/
theorem finite_and_ncard_le_of_subset_finset {α : Type*} {S : Set α} {F : Finset α}
    (hS : S ⊆ F) : S.Finite ∧ S.ncard ≤ F.card :=
  ⟨F.finite_toSet.subset hS, (ncard_le_ncard hS F.finite_toSet).trans (ncard_coe_finset F).le⟩

/-- A set covered by the sets `C i`, `i ∈ t`, each finite with at most `b i` elements, is finite
with at most `∑ i ∈ t, b i` elements. The sets `C i` may overlap. -/
theorem finite_and_ncard_le_sum_of_subset_biUnion {ι α : Type*} {S : Set α} {t : Finset ι}
    {C : ι → Set α} {b : ι → ℕ} (hS : S ⊆ ⋃ i ∈ t, C i)
    (hC : ∀ i ∈ t, (C i).Finite ∧ (C i).ncard ≤ b i) : S.Finite ∧ S.ncard ≤ ∑ i ∈ t, b i := by
  have hfin : (⋃ i ∈ t, C i).Finite := t.finite_toSet.biUnion fun i hi => (hC i hi).1
  exact ⟨hfin.subset hS, (ncard_le_ncard hS hfin).trans <|
    (t.set_ncard_biUnion_le C).trans (Finset.sum_le_sum fun i hi => (hC i hi).2)⟩

/-- Over a finite index type, the triples `(i, a, b)` with `P i`, `Q i`, `a ∈ A i` and `b ∈ B i`
form a finite set when `A i` is finite whenever `P i` holds and `B i` is finite whenever `Q i`
holds. -/
theorem finite_setOf_and_and_mem_and_mem {ι α β : Type*} [Finite ι] {P Q : ι → Prop}
    {A : ι → Set α} {B : ι → Set β} (hA : ∀ i, P i → (A i).Finite)
    (hB : ∀ i, Q i → (B i).Finite) :
    {x : ι × α × β | P x.1 ∧ Q x.1 ∧ x.2.1 ∈ A x.1 ∧ x.2.2 ∈ B x.1}.Finite :=
  ((toFinite {i | P i ∧ Q i}).biUnion fun i hi ↦
    ((hA i hi.1).prod (hB i hi.2)).image (Prod.mk i)).subset
    fun x hx ↦ mem_biUnion ⟨hx.1, hx.2.1⟩ ⟨x.2, ⟨hx.2.2.1, hx.2.2.2⟩, rfl⟩

/-- **Counting triples fibrewise.** Over a finite index type, the triples `(i, a, b)` with `P i`,
`Q i`, `a ∈ A i` and `b ∈ B i`, when finitely many, are counted by summing `|A i| * |B i|` over
the indices with `P i` and `Q i`. This is the count behind the coefficients of a composite of two
linear maps given by counting matrices. -/
theorem ncard_setOf_and_and_mem_and_mem {ι α β : Type*} [Fintype ι] {P Q : ι → Prop}
    [DecidablePred P] [DecidablePred Q] {A : ι → Set α} {B : ι → Set β}
    (hfin : {x : ι × α × β | P x.1 ∧ Q x.1 ∧ x.2.1 ∈ A x.1 ∧ x.2.2 ∈ B x.1}.Finite) :
    {x : ι × α × β | P x.1 ∧ Q x.1 ∧ x.2.1 ∈ A x.1 ∧ x.2.2 ∈ B x.1}.ncard =
      ∑ i with P i ∧ Q i, (A i).ncard * (B i).ncard := by
  classical
  -- Sort the triples by their index `i`; the fibre over `i` is a copy of `A i ×ˢ B i`.
  rw [ncard_eq_toFinset_card _ hfin,
    Finset.card_eq_sum_card_fiberwise fun x _ ↦ Finset.mem_univ x.1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ncard_coe_finset, Finset.coe_filter,
    ← ncard_preimage_of_injective_subset_range (Prod.mk_right_injective i) ?_]
  swap
  · rintro ⟨_, z⟩ ⟨-, rfl⟩
    exact ⟨z, rfl⟩
  split_ifs with hi
  · rw [← ncard_prod]
    congr 1
    ext
    simp [hi]
  · convert ncard_empty (α × β)
    refine eq_empty_of_forall_notMem fun z hz ↦ hi ?_
    simp only [mem_preimage, Finite.mem_toFinset, mem_ofPred_eq] at hz
    exact ⟨hz.1.1, hz.1.2.1⟩

/-- **Counting triples fibrewise, against coefficients.** Let `a i` be `|A i|` when `P i` holds and
`0` otherwise, and `b i` be `|B i|` when `Q i` holds and `0` otherwise, both read in a semiring `R`.
Over a finite index type, the triples `(i, a, b)` with `P i`, `Q i`, `a ∈ A i` and `b ∈ B i`, when
finitely many, are counted in `R` by `∑ i, a i * b i`. This is the coefficient of a composite of two
linear maps whose matrices count the elements of `A i` and of `B i`. -/
theorem natCast_ncard_setOf_and_and_mem_and_mem {ι α β R : Type*} [Fintype ι]
    [NonAssocSemiring R] {P Q : ι → Prop} {A : ι → Set α} {B : ι → Set β} {a b : ι → R}
    (ha : ∀ i, P i → a i = (A i).ncard) (ha₀ : ∀ i, ¬P i → a i = 0)
    (hb : ∀ i, Q i → b i = (B i).ncard) (hb₀ : ∀ i, ¬Q i → b i = 0)
    (hfin : {x : ι × α × β | P x.1 ∧ Q x.1 ∧ x.2.1 ∈ A x.1 ∧ x.2.2 ∈ B x.1}.Finite) :
    ({x : ι × α × β | P x.1 ∧ Q x.1 ∧ x.2.1 ∈ A x.1 ∧ x.2.2 ∈ B x.1}.ncard : R) =
      ∑ i, a i * b i := by
  classical
  rw [ncard_setOf_and_and_mem_and_mem hfin, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hP : P i
  · by_cases hQ : Q i
    · rw [ite_eq_left ⟨hP, hQ⟩, Nat.cast_mul, ha i hP, hb i hQ]
    · rw [ite_eq_right fun h ↦ hQ h.2, hb₀ i hQ, mul_zero]
  · rw [ite_eq_right fun h ↦ hP h.1, ha₀ i hP, zero_mul]

/-- **Summing over triples fibrewise.** Let `a i` be the sum of `g i` over `A i` when `P i` holds
and `0` otherwise, and `b i` the sum of `k i` over `B i` when `Q i` holds and `0` otherwise. Over a
finite index type, when `A i` is finite whenever `P i` holds and `B i` is finite whenever `Q i`
holds, the weights `g i y * k i z` of the triples `(i, y, z)` with `P i`, `Q i`, `y ∈ A i` and
`z ∈ B i` sum to `∑ i, a i * b i`. This is the coefficient of a composite of two linear maps whose
matrices are weighted counts of the elements of `A i` and of `B i`. -/
theorem finsum_mem_setOf_and_and_mem_and_mem {ι α β R : Type*} [Fintype ι]
    [NonUnitalNonAssocSemiring R] {P Q : ι → Prop} {A : ι → Set α} {B : ι → Set β}
    {g : ι → α → R} {k : ι → β → R} {a b : ι → R}
    (hA : ∀ i, P i → (A i).Finite) (hB : ∀ i, Q i → (B i).Finite)
    (ha : ∀ i, P i → a i = ∑ᶠ y ∈ A i, g i y) (ha₀ : ∀ i, ¬P i → a i = 0)
    (hb : ∀ i, Q i → b i = ∑ᶠ z ∈ B i, k i z) (hb₀ : ∀ i, ¬Q i → b i = 0) :
    ∑ᶠ x ∈ {x : ι × α × β | P x.1 ∧ Q x.1 ∧ x.2.1 ∈ A x.1 ∧ x.2.2 ∈ B x.1},
        g x.1 x.2.1 * k x.1 x.2.2 =
      ∑ i, a i * b i := by
  classical
  -- Sort the triples by their index `i`; the fibre over `i` is a copy of `A i ×ˢ B i`.
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_and_and_mem_and_mem hA hB),
    ← Finset.sum_fiberwise _ Prod.fst]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : P i ∧ Q i
  · rw [ha i hi.1, hb i hi.2, finsum_mem_eq_finite_toFinset_sum _ (hA i hi.1),
      finsum_mem_eq_finite_toFinset_sum _ (hB i hi.2), Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_nbij' (fun x ↦ x.2) (Prod.mk i) (fun x hx ↦ ?_) (fun z hz ↦ ?_)
      (fun x hx ↦ ?_) (fun _ _ ↦ rfl) fun x hx ↦ ?_
    · rw [Finset.mem_filter, Finite.mem_toFinset] at hx
      obtain ⟨⟨-, -, hy, hz⟩, rfl⟩ := hx
      exact Finset.mem_product.2 ⟨(hA _ hi.1).mem_toFinset.2 hy, (hB _ hi.2).mem_toFinset.2 hz⟩
    · rw [Finset.mem_product, Finite.mem_toFinset, Finite.mem_toFinset] at hz
      exact Finset.mem_filter.2 ⟨Finite.mem_toFinset _ |>.2 ⟨hi.1, hi.2, hz⟩, rfl⟩
    · exact Prod.ext (Finset.mem_filter.1 hx).2.symm rfl
    · rw [(Finset.mem_filter.1 hx).2]
  · -- Off the indices with `P i` and `Q i`, the fibre is empty and `a i * b i` vanishes.
    rw [Finset.sum_eq_zero fun x hx ↦ (hi ?_).elim]
    · rcases not_and_or.1 hi with hP | hQ
      · rw [ha₀ i hP, zero_mul]
      · rw [hb₀ i hQ, mul_zero]
    · obtain ⟨hmem, rfl⟩ := Finset.mem_filter.1 hx
      rw [Finite.mem_toFinset] at hmem
      exact ⟨hmem.1, hmem.2.1⟩

/-- **A signed count reduces to the number of elements in characteristic two.** If `w` takes the
values `±1` on a finite set `s`, then the integer sum of `w` over `s`, read in a ring `R` of
characteristic two such as `ZMod 2`, is the number of elements of `s`. -/
theorem intCast_finsum_mem_eq_ncard_of_eq_one_or_eq_neg_one {α R : Type*}
    [AddCommGroupWithOne R] [CharP R 2] {s : Set α} (hs : s.Finite) {w : α → ℤ}
    (hw : ∀ x ∈ s, w x = 1 ∨ w x = -1) :
    ((∑ᶠ x ∈ s, w x : ℤ) : R) = s.ncard := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Int.cast_sum, ncard_eq_toFinset_card _ hs,
    Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rcases hw x (hs.mem_toFinset.1 hx) with h | h
  · rw [h, Int.cast_one, Nat.cast_one]
  · rw [h, Int.cast_neg, Int.cast_one, CharTwo.neg_one_eq_one, Nat.cast_one]

/-- **A signed count is the difference of the numbers of positive and negative signs.** If `w`
takes the values `±1` on a finite set `s`, then its sum over `s` is the number of points with
`w = 1` minus the number of points with `w = -1`. -/
theorem finsum_mem_eq_ncard_sub_ncard {α : Type*} {s : Set α} (hs : s.Finite)
    {w : α → ℤ} (hw : ∀ x ∈ s, w x = 1 ∨ w x = -1) :
    ∑ᶠ x ∈ s, w x = ({x ∈ s | w x = 1}.ncard : ℤ) - {x ∈ s | w x = -1}.ncard := by
  classical
  have h₁ : {x ∈ s | w x = 1} = ↑(hs.toFinset.filter fun x ↦ w x = 1) := by ext; simp
  have h₂ : {x ∈ s | w x = -1} = ↑(hs.toFinset.filter fun x ↦ w x = -1) := by ext; simp
  rw [h₁, h₂, ncard_coe_finset, ncard_coe_finset, finsum_mem_eq_finite_toFinset_sum _ hs,
    Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rcases hw x (hs.mem_toFinset.1 hx) with h | h <;> simp [h]

/-- **Counting the points of a set along an image.** Let `ι` be injective and the image under `ι`
of a set `B` be the image of a set `s` under a map `R`, injective on `s`. If a predicate `P` on the
points of `B` agrees with `Ps` on the corresponding points of `s`, then the points of `B` satisfying
`P` are as many as the points of `s` satisfying `Ps`. -/
theorem ncard_sep_eq {Y α γ : Type*} {ι : Y → γ} (hι : Function.Injective ι) {B : Set Y}
    {R : α → γ} {s : Set α} (hR : InjOn R s) (hB : ι '' B = R '' s) {P : Y → Prop}
    {Ps : α → Prop} (hPs : ∀ y ∈ B, ∀ c ∈ s, ι y = R c → (P y ↔ Ps c)) :
    {y ∈ B | P y}.ncard = {c ∈ s | Ps c}.ncard := by
  have himage : ι '' {y ∈ B | P y} = R '' {c ∈ s | Ps c} := by
    ext m
    constructor
    · rintro ⟨y, ⟨hyB, hyP⟩, rfl⟩
      obtain ⟨c, hc, hcy⟩ : ι y ∈ R '' s := hB ▸ mem_image_of_mem ι hyB
      exact ⟨c, ⟨hc, (hPs y hyB c hc hcy.symm).1 hyP⟩, hcy⟩
    · rintro ⟨c, ⟨hc, hcP⟩, rfl⟩
      obtain ⟨y, hyB, hy⟩ : R c ∈ ι '' B := hB ▸ mem_image_of_mem R hc
      exact ⟨y, ⟨hyB, (hPs y hyB c hc hy).2 hcP⟩, hy⟩
  rw [← ncard_image_of_injective _ hι, himage, (hR.mono (sep_subset _ _)).ncard_image]

/-- **Counting the points of a set split into two images.** Let `ι` be injective and the image
under `ι` of a set `B` be the disjoint union of the images of finite sets `s` and `t` under maps
`R` and `R'`, injective on them. If on the points of `B` coming from `s` a predicate `P` agrees
with `Ps`, and on those coming from `t` with `Pt`, then the points of `B` satisfying `P` are as
many as the points of `s` satisfying `Ps` and of `t` satisfying `Pt` together. -/
theorem ncard_sep_eq_add {Y α β γ : Type*} {ι : Y → γ} (hι : Function.Injective ι) {B : Set Y}
    {R : α → γ} {R' : β → γ} {s : Set α} {t : Set β} (hs : s.Finite) (ht : t.Finite)
    (hR : InjOn R s) (hR' : InjOn R' t) (hdisj : Disjoint (R '' s) (R' '' t))
    (hB : ι '' B = R '' s ∪ R' '' t) {P : Y → Prop} {Ps : α → Prop} {Pt : β → Prop}
    (hPs : ∀ y ∈ B, ∀ c ∈ s, ι y = R c → (P y ↔ Ps c))
    (hPt : ∀ y ∈ B, ∀ c ∈ t, ι y = R' c → (P y ↔ Pt c)) :
    {y ∈ B | P y}.ncard = {c ∈ s | Ps c}.ncard + {c ∈ t | Pt c}.ncard := by
  have himage : ι '' {y ∈ B | P y} = R '' {c ∈ s | Ps c} ∪ R' '' {c ∈ t | Pt c} := by
    ext m
    constructor
    · rintro ⟨y, ⟨hyB, hyP⟩, rfl⟩
      rcases (hB ▸ mem_image_of_mem ι hyB : ι y ∈ R '' s ∪ R' '' t) with ⟨c, hc, hcy⟩ | ⟨c, hc, hcy⟩
      · exact .inl ⟨c, ⟨hc, (hPs y hyB c hc hcy.symm).1 hyP⟩, hcy⟩
      · exact .inr ⟨c, ⟨hc, (hPt y hyB c hc hcy.symm).1 hyP⟩, hcy⟩
    · rintro (⟨c, ⟨hc, hcP⟩, rfl⟩ | ⟨c, ⟨hc, hcP⟩, rfl⟩)
      · obtain ⟨y, hyB, hy⟩ : R c ∈ ι '' B := hB ▸ .inl (mem_image_of_mem R hc)
        exact ⟨y, ⟨hyB, (hPs y hyB c hc hy).2 hcP⟩, hy⟩
      · obtain ⟨y, hyB, hy⟩ : R' c ∈ ι '' B := hB ▸ .inr (mem_image_of_mem R' hc)
        exact ⟨y, ⟨hyB, (hPt y hyB c hc hy).2 hcP⟩, hy⟩
  rw [← ncard_image_of_injective _ hι, himage,
    ncard_union_eq (hdisj.mono (image_mono (sep_subset _ _)) (image_mono (sep_subset _ _)))
      ((hs.subset (sep_subset _ _)).image _) ((ht.subset (sep_subset _ _)).image _),
    (hR.mono (sep_subset _ _)).ncard_image, (hR'.mono (sep_subset _ _)).ncard_image]

/-- If `t` belongs to `A`, the number of points of `A` up to `t` is one more than the number of
points of `A` strictly before `t`, if the latter are finitely many. -/
theorem Finite.ncard_inter_Iic_of_mem {α : Type*} [PartialOrder α] {A : Set α} {t : α}
    (hA : (A ∩ Iio t).Finite) (ht : t ∈ A) : (A ∩ Iic t).ncard = (A ∩ Iio t).ncard + 1 := by
  rw [← insert_Iio, inter_insert_of_mem ht, ncard_insert_of_notMem (by simp) hA]

/-- If `A` has finitely many points up to each `t`, their number is nondecreasing in `t`. -/
theorem monotone_ncard_inter_Iic {α : Type*} [Preorder α] {A : Set α}
    (hA : ∀ t, (A ∩ Iic t).Finite) : Monotone fun t ↦ (A ∩ Iic t).ncard := fun _ t hst ↦
  ncard_le_ncard (inter_subset_inter_right A (Iic_subset_Iic.2 hst)) (hA t)

/-- **The counting invariant gives coinfiniteness.** A set of naturals with at most `n` elements
up to `2 * n`, for arbitrarily large `n`, has an infinite complement. -/
theorem infinite_compl_of_ncard_inter_Iic_le {A : Set ℕ}
    (hA : ∀ N, ∃ n ≥ N, (A ∩ Set.Iic (2 * n)).ncard ≤ n) : Aᶜ.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => ?_
  obtain ⟨n, hn, hAn⟩ := hA (N + 1)
  -- every number above `N` lies in `A`, which overfills the interval `[0, 2n]`
  have hsub : (Finset.Icc (N + 1) (2 * n) : Set ℕ) ⊆ A ∩ Set.Iic (2 * n) := by
    intro x hx
    rw [Finset.coe_Icc, Set.mem_Icc] at hx
    refine ⟨by_contra fun hxA => ?_, hx.2⟩
    have := hN hxA
    omega
  have := (Set.ncard_le_ncard hsub ((Set.finite_Iic _).inter_of_right _)).trans hAn
  rw [Set.ncard_coe_finset, Nat.card_Icc] at this
  omega

/-- The preimage of a set `S ⊆ ℕ` under `i ↦ i / n` has `n` times as many elements as `S`. Both
sides are `0` when `S` is infinite or `n = 0`. -/
theorem ncard_preimage_div (S : Set ℕ) (n : ℕ) : ((· / n) ⁻¹' S).ncard = S.ncard * n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · -- Division by zero is constantly zero, so the preimage is `∅` or all of `ℕ`.
    by_cases h0 : 0 ∈ S
    · simp [Set.preimage, Nat.div_zero, h0]
    · simp [Set.preimage, Nat.div_zero, h0]
  have h : (· / n) ⁻¹' S = (fun p : ℕ × Fin n ↦ n * p.1 + p.2) '' (S ×ˢ univ) := by
    ext i
    simp only [mem_preimage, mem_image, mem_prod, mem_univ, and_true, Prod.exists]
    refine ⟨fun hi ↦ ⟨i / n, ⟨i % n, Nat.mod_lt _ hn⟩, hi, Nat.div_add_mod i n⟩, ?_⟩
    rintro ⟨j, b, hj, rfl⟩
    rwa [Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, add_zero]
  rw [h, ncard_image_of_injective _ fun p q hpq ↦ ?_, ncard_prod, ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  have hp := p.2.isLt
  have hq := q.2.isLt
  have h₁ : p.1 = q.1 := by
    simpa [Nat.mul_add_div hn, Nat.div_eq_of_lt hp, Nat.div_eq_of_lt hq] using
      congrArg (· / n) hpq
  exact Prod.ext h₁ (Fin.ext (by simpa [h₁] using hpq))

/-- **A two-to-one map doubles cardinalities.** Let the fibres of `f : α → β` be the pairs
`{x, σ x}`, for a map `σ` without fixed points. Then the preimage of a set `B` in the range of
`f` has twice as many elements as `B`. -/
theorem ncard_preimage_eq_two_mul_ncard {α β : Type*} {f : α → β} {σ : α → α} {B : Set β}
    (hf : ∀ x y, f x = f y ↔ x = y ∨ x = σ y) (hσ : ∀ x, σ x ≠ x) (hB : B ⊆ range f) :
    (f ⁻¹' B).ncard = 2 * B.ncard := by
  obtain hfin | hinf := B.finite_or_infinite
  · obtain ⟨T, hbij, hd, hT⟩ := exists_bijOn_disjoint_image_union_image_eq_preimage hf hσ hB
    have hTfin : T.Finite := hbij.finite_iff_finite.mpr hfin
    rw [← hT, ncard_union_eq hd hTfin (hTfin.image σ),
      ncard_image_of_injective _ (Function.involutive_of_forall_apply_eq_iff hf hσ).injective,
      hbij.ncard_eq, two_mul]
  · rw [hinf.ncard, (hinf.preimage hB).ncard]

/-- **A set of representatives of an involution without fixed points contains half of the
elements.** If `c` is an involution of `α` and `s` contains exactly one of `a` and `c a` for every
`a`, then `α` has twice as many elements as `s`. Both sides vanish when `α` is infinite. -/
theorem _root_.Function.Involutive.natCard_eq_two_mul_natCard {α : Type*} {c : α → α}
    (hc : Function.Involutive c) {s : Set α} (hs : ∀ a, c a ∈ s ↔ a ∉ s) :
    Nat.card α = 2 * Nat.card s := by
  classical
  -- the complement of `s` is in bijection with `s` through `c`
  let e : (sᶜ : Set α) ≃ s :=
    { toFun a := ⟨c a, (hs _).mpr a.property⟩
      invFun a := ⟨c a, fun h ↦ (hs _).mp h a.property⟩
      left_inv a := Subtype.ext (hc a)
      right_inv a := Subtype.ext (hc a) }
  rw [Nat.card_congr ((Equiv.sumCompl (· ∈ s)).symm.trans (Equiv.sumCongr (.refl _) e)),
    ← Nat.card_congr (Equiv.boolProdEquivSum s), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- If `a ∈ s` has a smaller value under `f` than `b`, and only finitely many points of `s` have
value below `f b`, then fewer points of `s` have value below `f a` than below `f b`. -/
theorem ncard_sep_lt_lt_ncard_sep_lt {ι α : Type*} [Preorder α] {f : ι → α} {s : Set ι}
    {a b : ι} (ha : a ∈ s) (hab : f a < f b) (hb : {i ∈ s | f i < f b}.Finite) :
    {i ∈ s | f i < f a}.ncard < {i ∈ s | f i < f b}.ncard :=
  ncard_lt_ncard ⟨fun _ hi ↦ ⟨hi.1, hi.2.trans hab⟩,
    fun hsub ↦ lt_irrefl (f a) (hsub ⟨ha, hab⟩).2⟩ hb

/-- For a map `f` into a linear order that is injective on `s`, if only finitely many points of `s`
have value below each point of `s`, then the number of points of `s` whose value lies below `f a`
determines `a ∈ s`. -/
theorem InjOn.injOn_ncard_sep_lt {ι α : Type*} [LinearOrder α] {f : ι → α} {s : Set ι}
    (hf : InjOn f s) (hfin : ∀ a ∈ s, {i ∈ s | f i < f a}.Finite) :
    InjOn (fun a ↦ {i ∈ s | f i < f a}.ncard) s := by
  intro a ha b hb h
  by_contra hne
  rcases lt_or_gt_of_ne (hf.ne ha hb hne) with hlt | hlt
  · exact (ncard_sep_lt_lt_ncard_sep_lt ha hlt (hfin b hb)).ne h
  · exact (ncard_sep_lt_lt_ncard_sep_lt hb hlt (hfin a ha)).ne h.symm

/-- For a map `f` into a linear order that is injective on `s`, if only finitely many points of `s`
have value below each point of `s`, then every natural number `n` strictly below `s.encard` is the
number of points of `s` whose value lies below `f a`, for some `a ∈ s`. Together with
`Set.InjOn.injOn_ncard_sep_lt`, this lists `s` in increasing order of `f`. -/
theorem exists_mem_ncard_sep_lt_eq {ι α : Type*} [LinearOrder α] {f : ι → α}
    {s : Set ι} (hf : InjOn f s) (hfin : ∀ a ∈ s, {i ∈ s | f i < f a}.Finite)
    {n : ℕ} (hn : (n : ℕ∞) < s.encard) : ∃ a ∈ s, {i ∈ s | f i < f a}.ncard = n := by
  set r : ι → ℕ := fun a ↦ {i ∈ s | f i < f a}.ncard
  have hrinj : InjOn r s := hf.injOn_ncard_sep_lt hfin
  -- Some `b ∈ s` has rank at least `n`, since `s.encard = (r '' s).encard > n`.
  have hge : ∃ b ∈ s, n ≤ r b := by
    by_contra! hlt
    have hsub : r '' s ⊆ Iio n := by
      rintro _ ⟨b, hb, rfl⟩
      exact hlt b hb
    have hcard : s.encard ≤ (n : ℕ∞) := by
      rw [← hrinj.encard_image]
      exact (encard_le_encard hsub).trans_eq
        (by rw [← (finite_Iio n).cast_ncard_eq, ncard_Iio_nat])
    exact hcard.not_gt hn
  obtain ⟨b, hb, hnb⟩ := hge
  rcases hnb.eq_or_lt with h | h
  · exact ⟨b, hb, h.symm⟩
  -- The `r b` points of `s` below `b` take distinct values of `r`, all below `r b`; so each value
  -- below `r b`, in particular `n`, is taken.
  have hsub : r '' {i ∈ s | f i < f b} ⊆ Iio (r b) := by
    rintro _ ⟨i, hi, rfl⟩
    exact ncard_sep_lt_lt_ncard_sep_lt hi.1 hi.2 (hfin b hb)
  have heq : r '' {i ∈ s | f i < f b} = Iio (r b) :=
    eq_of_subset_of_ncard_le hsub
      (by rw [ncard_Iio_nat]; exact (hrinj.mono (sep_subset s _)).ncard_image.ge) (finite_Iio _)
  obtain ⟨a, ha, hra⟩ := heq.symm.subset (mem_Iio.mpr h)
  exact ⟨a, ha.1, hra⟩

/-- For a set `s` partitioned into a finite prefix `a ⊆ s` and a strictly `f`-increasing tail
`z : ℕ → ι` lying above `a`, the number of points of `s` whose value under `f` lies below
`f (z n)` is `a.ncard + n`. -/
theorem ncard_sep_lt_eq_ncard_add {ι α : Type*} [Preorder α] {f : ι → α}
    {s a : Set ι} (ha_fin : a.Finite) (ha_sub : a ⊆ s)
    {z : ℕ → ι} (hz_mem : ∀ m, z m ∈ s) (hz_strict : StrictMono (f ∘ z))
    (ha_lt : ∀ x ∈ a, f x < f (z 0)) (hexh : ∀ x ∈ s, x ∈ a ∨ ∃ m, x = z m)
    (n : ℕ) :
    {x ∈ s | f x < f (z n)}.ncard = a.ncard + n := by
  have ha_lt_all : ∀ x ∈ a, ∀ m, f x < f (z m) := fun x hx m ↦
    lt_of_lt_of_le (ha_lt x hx) (hz_strict.monotone (Nat.zero_le m))
  have hsep : {x ∈ s | f x < f (z n)} = a ∪ z '' (Finset.range n : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨hxs, hxlt⟩
      rcases hexh x hxs with hxa | ⟨m, rfl⟩
      · exact .inl hxa
      · refine .inr ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
        by_contra! hnm
        exact (hz_strict.monotone hnm).not_gt hxlt
    · rintro (hxa | ⟨m, hm, rfl⟩)
      · exact ⟨ha_sub hxa, ha_lt_all x hxa n⟩
      · exact ⟨hz_mem m, hz_strict (Finset.mem_range.mp (Finset.mem_coe.mp hm))⟩
  have hdisj : Disjoint a (z '' (Finset.range n : Set ℕ)) :=
    disjoint_left.mpr fun x hxa ⟨m, _, hxm⟩ ↦
      lt_irrefl (f x) (hxm ▸ ha_lt_all x hxa m)
  rw [hsep, ncard_union_eq hdisj ha_fin ((Finset.range n).finite_toSet.image z),
    ncard_image_of_injective _ hz_strict.injective.of_comp, ncard_coe_finset, Finset.card_range]

/-- For an injective map `f` from a finite type into a linear order, the number of indices whose
value lies below `f a` determines `a`. -/
theorem injective_ncard_setOf_lt {ι α : Type*} [Finite ι] [LinearOrder α] {f : ι → α}
    (hf : Function.Injective f) : Function.Injective fun a ↦ {i | f i < f a}.ncard := by
  simpa [injOn_univ] using hf.injOn.injOn_ncard_sep_lt (s := univ) fun _ _ ↦ toFinite _

/-- For an injective map `f` from a finite type into a linear order, every `j < Nat.card ι` is the
number of indices whose value lies below `f k` for exactly one index `k`, and no larger `j` is. -/
theorem encard_setOf_ncard_setOf_lt_eq {ι α : Type*} [Finite ι] [LinearOrder α] {f : ι → α}
    (hf : Function.Injective f) (j : ℕ) :
    {k | {i | f i < f k}.ncard = j}.encard = if j < Nat.card ι then 1 else 0 := by
  have hlt (k : ι) : {i | f i < f k}.ncard < Nat.card ι :=
    ncard_lt_card fun h ↦ lt_irrefl (f k) (h ▸ mem_univ k : k ∈ {i | f i < f k})
  -- The rank map is a bijection onto `Fin (Nat.card ι)`.
  have hR : Function.Bijective fun k ↦ (⟨{i | f i < f k}.ncard, hlt k⟩ : Fin (Nat.card ι)) :=
    Function.Injective.bijective_of_nat_card_le
      (fun k k' h ↦ injective_ncard_setOf_lt hf (congrArg Fin.val h)) (by simp)
  split_ifs with hj
  · obtain ⟨k, hk⟩ := hR.2 ⟨j, hj⟩
    rw [encard_eq_one]
    refine ⟨k, Set.ext fun k' ↦ ⟨fun h ↦ hR.1 (Fin.ext (h.trans (congrArg Fin.val hk).symm)), ?_⟩⟩
    rintro rfl
    exact congrArg Fin.val hk
  · rw [encard_eq_zero, eq_empty_iff_forall_notMem]
    rintro k rfl
    exact hj (hlt k)

/-- For a strictly monotone map `f` on `Fin n`, exactly `k` indices have value below `f k`. -/
theorem ncard_setOf_lt_of_strictMono {n : ℕ} {α : Type*} [Preorder α] {f : Fin n → α}
    (hf : StrictMono f) (k : Fin n) : {i | f i < f k}.ncard = k := by
  simp_rw [hf.lt_iff_lt]
  rw [show {i : Fin n | i < k} = ↑(Finset.Iio k) by ext; simp, ncard_coe_finset, Fin.card_Iio]

/-- The elements of `Fin n` whose value satisfies a predicate `p` on `ℕ` are as many as the
natural numbers below `n` that satisfy `p`. -/
theorem _root_.Fin.ncard_setOf_val (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    {i : Fin n | p i}.ncard = ((Finset.range n).filter p).card := by
  rw [← ncard_coe_finset, ← ncard_preimage_of_injective_subset_range Fin.val_injective
    fun j hj ↦ ⟨⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩, rfl⟩]
  exact congrArg Set.ncard (Set.ext fun i ↦ by simp)

/-- A property of the doubled index set `ι ⊕ ι`, read off the same function on both copies of `ι`,
holds on twice as many indices as on `ι`. Both sides are `0` when the set on `ι` is infinite. -/
theorem ncard_setOf_sumElim {ι β : Type*} (f : ι → β) (P : β → Prop) :
    {j : ι ⊕ ι | P (Sum.elim f f j)}.ncard = 2 * {i | P (f i)}.ncard := by
  rw [two_mul, ← ncard_sumEquiv_symm_apply]
  congr 1
  ext (i | i) <;> simp

/-- A property of the first coordinate of `α × β` holds on `Nat.card β` times as many pairs as
elements of `α`. Both sides are `0` when `β` or the set on `α` is infinite. -/
theorem ncard_setOf_fst {α β : Type*} (P : α → Prop) :
    {p : α × β | P p.1}.ncard = Nat.card β * {a | P a}.ncard := by
  rw [show {p : α × β | P p.1} = {a | P a} ×ˢ (univ : Set β) by ext; simp, ncard_prod,
    ncard_univ, mul_comm]

/-- The preimage of `s : Set α` under `Prod.fst : α × β → α` has `Nat.card β` times as many
elements as `s`. Both sides are `0` when `β` or `s` is infinite. -/
theorem ncard_preimage_fst {α β : Type*} (s : Set α) :
    (Prod.fst ⁻¹' s : Set (α × β)).ncard = Nat.card β * s.ncard :=
  ncard_setOf_fst (· ∈ s)

/-- Pairing `f` with a constant second coordinate `c` does not change the number of values it
takes on `A`. -/
@[simp]
theorem ncard_image_prodMk_const {ι α β : Type*} (A : Set ι) (f : ι → α) (c : β) :
    ((fun s ↦ (f s, c)) '' A).ncard = (f '' A).ncard := by
  rw [← image_image (fun x ↦ (x, c)) f]
  exact ncard_image_of_injective _ fun x y h ↦ congrArg Prod.fst h

/-- Reading a set of indices of `Fin (n + 1)` through `k.succAbove` counts its elements other
than `k`. -/
theorem ncard_preimage_succAbove {n : ℕ} (k : Fin (n + 1)) (s : Set (Fin (n + 1))) :
    (k.succAbove ⁻¹' s).ncard = (s \ {k}).ncard := by
  rw [← ncard_image_of_injective _ Fin.succAbove_right_injective, image_preimage_eq_inter_range,
    Fin.range_succAbove, ← sdiff_eq]

/-- The natural numbers strictly below `m : ℕ∞` have extended cardinality `m`. -/
@[simp]
theorem encard_setOf_natCast_lt (m : ℕ∞) : {k : ℕ | (k : ℕ∞) < m}.encard = m := by
  induction m using ENat.recTopCoe with
  | top => simp
  | coe n => simpa using Nat.encard_range n

/-- A subset of a linear order has at least `k + 1` elements exactly when it has at least `k`
elements above one of its own. -/
theorem natCast_add_one_le_encard_iff_exists_mem {α : Type*} [LinearOrder α] {A : Set α} {k : ℕ} :
    ((k + 1 : ℕ) : ℕ∞) ≤ A.encard ↔ ∃ t ∈ A, (k : ℕ∞) ≤ (A ∩ Ioi t).encard := by
  constructor
  · intro h
    obtain ⟨B, hBA, hB⟩ := exists_subset_encard_eq h
    have hfin : B.Finite := finite_of_encard_eq_coe hB
    have hne : B.Nonempty := by
      rw [← encard_pos, hB]
      exact_mod_cast k.succ_pos
    obtain ⟨t, ht, hmin⟩ := hfin.exists_minimalFor id B hne
    refine ⟨t, hBA ht, ?_⟩
    have hsub : B \ {t} ⊆ A ∩ Ioi t := fun s hs =>
      ⟨hBA hs.1, lt_of_le_of_ne ((le_total t s).elim id fun h => hmin hs.1 h) (Ne.symm hs.2)⟩
    refine le_trans ?_ (encard_le_encard hsub)
    rw [encard_sdiff_singleton_of_mem ht, hB]
    norm_cast
  · rintro ⟨t, ht, h⟩
    have hsub : insert t (A ∩ Ioi t) ⊆ A := insert_subset ht inter_subset_left
    refine le_trans ?_ (encard_le_encard hsub)
    rw [encard_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one]
    gcongr

/-- For finite sets, equality of `Set.encard` is equivalent to equality of `Set.ncard`. -/
theorem encard_eq_encard_iff_ncard_eq_ncard {α β : Type*} {s : Set α} {t : Set β}
    (hs : s.Finite) (ht : t.Finite) :
    s.encard = t.encard ↔ s.ncard = t.ncard := by
  rw [← hs.cast_ncard_eq, ← ht.cast_ncard_eq, Nat.cast_inj]

/-- For finite sets, inequality of `Set.encard` is equivalent to inequality of `Set.ncard`. -/
theorem encard_le_encard_iff_ncard_le_ncard {α β : Type*} {s : Set α} {t : Set β}
    (hs : s.Finite) (ht : t.Finite) :
    s.encard ≤ t.encard ↔ s.ncard ≤ t.ncard := by
  rw [← hs.cast_ncard_eq, ← ht.cast_ncard_eq, Nat.cast_le]

/-- A finite set has extended cardinality below a finite bound exactly when its natural
cardinality is below the corresponding natural bound. -/
theorem Finite.encard_lt_iff_ncard_lt_toNat {α : Type*} {s : Set α} (hs : s.Finite)
    {r : ℕ∞} (hr : r ≠ ⊤) : s.encard < r ↔ s.ncard < r.toNat := by
  rw [← Nat.cast_lt (α := ℕ∞), ENat.natCast_toNat hr, hs.cast_ncard_eq]

/-- Cardinality of the disjoint union of an optional empty list `[]` (present when `P` holds) and
cons-images `List.cons a '' S a` over `a ∈ T`. -/
theorem ncard_nil_union_biUnion_cons {α : Type*} (P : Prop) [Decidable P]
    {T : Set α} (hT : T.Finite) {S : α → Set (List α)} (hS : ∀ a ∈ T, (S a).Finite) :
    ({u : List α | u = [] ∧ P} ∪ ⋃ a ∈ T, List.cons a '' S a).ncard =
      (if P then 1 else 0) + ∑ a ∈ hT.toFinset, (S a).ncard := by
  have hdisj : Disjoint {u : List α | u = [] ∧ P} (⋃ a ∈ T, List.cons a '' S a) := by
    rw [disjoint_left]
    rintro _ ⟨rfl, -⟩ h
    simp at h
  have hpair : T.PairwiseDisjoint fun a => List.cons a '' S a := by
    intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨u, -, rfl⟩ ⟨v, -, h⟩
    exact hab (List.cons.inj h).1.symm
  rw [ncard_union_eq hdisj ((finite_singleton []).subset fun _ hu => hu.1)
    (hT.biUnion fun a ha => (hS a ha).image _),
    hT.ncard_biUnion (fun a ha => (hS a ha).image _) hpair]
  congr 1
  · split_ifs with h <;> simp [h]
  · simp only [ncard_image_of_injective _ List.cons_injective]
    rw [finsum_mem_eq_finite_toFinset_sum _ hT]

/-- The fibre of `Sigma.fst : (Σ y, Y y) → α` over `x` has `encard` equal to `ENat.card (Y x)`. -/
@[simp]
theorem encard_setOf_sigma_fst_eq {α : Type*} (Y : α → Type*) (x : α) :
    {p : Σ y : α, Y y | p.1 = x}.encard = ENat.card (Y x) := by
  rw [← preimage_singleton Sigma.fst x, ← range_sigmaMk,
    sigma_mk_injective.encard_range]

/-- For a map injective on `s`, the fibre of `s` over `y` has one element if `y` is a value of the
map on `s` and none otherwise. -/
@[simp]
theorem InjOn.encard_inter_preimage_singleton {α β : Type*} {f : α → β} {s : Set α}
    (hf : InjOn f s) (y : β) : (s ∩ f ⁻¹' {y}).encard = (f '' s).indicator 1 y := by
  rw [← (hf.mono inter_subset_left).encard_image, image_inter_preimage]
  by_cases hy : y ∈ f '' s <;> simp [hy]

/-- **Counting a fibre by a cover.** If the solutions of `f t = y` in `s` are covered by pairwise
disjoint sets `U x ⊆ s`, `x ∈ Z`, on each of which `f` is injective and takes the value `y`, then
there are as many solutions as points of `Z`. -/
theorem encard_inter_preimage_singleton_eq_of_cover {ι α β : Type*} {f : α → β} {s : Set α}
    {Z : Set ι} {U : ι → Set α} {y : β} (hUs : ∀ x ∈ Z, U x ⊆ s)
    (hinj : ∀ x ∈ Z, InjOn f (U x)) (hU : Z.PairwiseDisjoint U) (hy : ∀ x ∈ Z, y ∈ f '' U x)
    (hcov : ∀ t ∈ s, f t = y → ∃ x ∈ Z, t ∈ U x) : (s ∩ f ⁻¹' {y}).encard = Z.encard := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simpa [eq_empty_iff_forall_notMem] using hcov
  have : Nonempty α := (hy x₀ hx₀).nonempty
  choose! φ hφU hφy using hy
  have hbij : BijOn φ Z (s ∩ f ⁻¹' {y}) :=
    hU.bijOn (fun x hx ↦ ⟨hUs x hx (hφU x hx), hφy x hx⟩) hφU
      (fun x hx t ht htx ↦ hinj x hx htx (hφU x hx) (ht.2.trans (hφy x hx).symm))
      fun t ht ↦ hcov t ht.1 ht.2
  rw [← hbij.image_eq, hbij.injOn.encard_image]

/-- **Counting a set by a cover by singletons.** If `s` is covered by pairwise disjoint sets
`U x ⊆ s`, `x ∈ Z`, each with exactly one element, then `s` has as many elements as `Z`. -/
theorem encard_eq_of_pairwiseDisjoint_subsingleton_cover {ι α : Type*} {s : Set α} {Z : Set ι}
    {U : ι → Set α} (hUs : ∀ x ∈ Z, U x ⊆ s) (hsub : ∀ x ∈ Z, (U x).Subsingleton)
    (hU : Z.PairwiseDisjoint U) (hne : ∀ x ∈ Z, (U x).Nonempty)
    (hcov : ∀ t ∈ s, ∃ x ∈ Z, t ∈ U x) : s.encard = Z.encard := by
  simpa using encard_inter_preimage_singleton_eq_of_cover (f := fun _ : α ↦ ()) (y := ()) hUs
    (fun x hx ↦ (hsub x hx).injOn _) hU (fun x hx ↦ let ⟨t, ht⟩ := hne x hx; ⟨t, ht, rfl⟩)
    fun t ht _ ↦ hcov t ht

/-- The number of points of `s` over a finite set `S`, with finitely many over each point of `S`,
is the sum over `S` of the numbers of points of `s` over each point. -/
theorem ncard_inter_preimage_eq_sum_ncard_inter_preimage_singleton {α β : Type*} (f : α → β)
    (s : Set α) {S : Set β} (hS : S.Finite) (hf : ∀ y ∈ S, (s ∩ f ⁻¹' {y}).Finite) :
    (s ∩ f ⁻¹' S).ncard = ∑ y ∈ hS.toFinset, (s ∩ f ⁻¹' {y}).ncard := by
  have hpair : S.PairwiseDisjoint fun y ↦ s ∩ f ⁻¹' {y} := fun y _ z _ hyz ↦
    (Disjoint.preimage f (disjoint_singleton.2 hyz)).mono inter_subset_right inter_subset_right
  rw [← Set.biUnion_preimage_singleton f S, inter_iUnion₂, hS.ncard_biUnion hf hpair,
    finsum_mem_eq_finite_toFinset_sum _ hS]

/-- The cardinality of the preimage of a finite set `S` with finite fibres is the sum of the
cardinalities of the fibres over `S`. -/
theorem ncard_preimage_eq_sum_ncard_preimage_singleton {α β : Type*} (f : α → β)
    {S : Set β} (hS : S.Finite) (hf : ∀ y ∈ S, (f ⁻¹' {y}).Finite) :
    (f ⁻¹' S).ncard = ∑ y ∈ hS.toFinset, (f ⁻¹' {y}).ncard := by
  simpa only [univ_inter] using
    ncard_inter_preimage_eq_sum_ncard_inter_preimage_singleton f univ hS (by simpa using hf)

/-- If the points of `s` over each point of a set `t` number `k`, then the points of `s` over `t`
number `k * #t`. Both sides are zero when `t` is infinite. -/
theorem ncard_inter_preimage_eq_mul_ncard {α β : Type*} (f : α → β) (s : Set α) {t : Set β}
    {k : ℕ} (h : ∀ y ∈ t, (s ∩ f ⁻¹' {y}).ncard = k) :
    (s ∩ f ⁻¹' t).ncard = k * t.ncard := by
  rcases eq_or_ne k 0 with rfl | hk
  · -- A point of `s` over `t` would lie in a finite nonempty fibre, of `ncard` zero.
    rw [zero_mul]
    by_contra hne
    obtain ⟨x, hxs, hxt⟩ := nonempty_of_ncard_ne_zero hne
    have hfin := (finite_of_ncard_ne_zero hne).subset
      (inter_subset_inter_right s (preimage_mono (singleton_subset_iff.mpr hxt)))
    exact ((ncard_pos hfin).mpr ⟨x, hxs, rfl⟩).ne' (h _ hxt)
  have hne (y : β) (hy : y ∈ t) : (s ∩ f ⁻¹' {y}).ncard ≠ 0 := (h y hy).trans_ne hk
  by_cases ht : t.Finite
  swap
  · -- Every point of `t` has a point of `s` over it, so there are infinitely many of these.
    rw [Infinite.ncard ht, mul_zero]
    refine Infinite.ncard fun hfin ↦ ht ((hfin.image f).subset fun y hy ↦ ?_)
    obtain ⟨x, hxs, hxy⟩ := nonempty_of_ncard_ne_zero (hne y hy)
    rw [mem_preimage, mem_singleton_iff] at hxy
    exact ⟨x, ⟨hxs, mem_preimage.mpr (hxy ▸ hy)⟩, hxy⟩
  · rw [ncard_inter_preimage_eq_sum_ncard_inter_preimage_singleton f s ht
        fun y hy ↦ finite_of_ncard_ne_zero (hne y hy),
      Finset.sum_congr rfl fun y hy ↦ h y ((Finite.mem_toFinset ht).mp hy), Finset.sum_const,
      smul_eq_mul, ncard_eq_toFinset_card t ht, mul_comm]

/-- The number of elements of a set contained in a finset `t`, as a sum over `t`. -/
theorem ncard_eq_sum_ite_of_subset {α : Type*} {s : Set α} {t : Finset α} (hs : s ⊆ t)
    [DecidablePred (· ∈ s)] : s.ncard = ∑ a ∈ t, if a ∈ s then 1 else 0 := by
  rw [← Finset.card_filter, ← ncard_coe_finset]
  congr 1
  ext a
  simpa using @hs a

end Set

/-- The fibre of `Function.Pullback.fst` over `a` has the same `Set.ncard` as the fibre of `q`
over `f a`. Both sides are zero for infinite fibres. -/
@[simp]
theorem Function.Pullback.ncard_preimage_fst_singleton {A B C : Type*}
    {f : A → B} {q : C → B} (a : A) :
    ((Function.Pullback.fst : f.Pullback q → A) ⁻¹' {a}).ncard =
      (q ⁻¹' {f a}).ncard :=
  Set.ncard_congr' (Function.Pullback.fstPreimageEquiv a)

/-- An equivalence onto `p ⁻¹' U` commuting with projections preserves `Set.ncard` of the fibres
over `y ∈ U`. Both sides are zero for infinite fibres. -/
theorem Equiv.ncard_fiber_eq_of_preimage {A X Y : Type*} {p : X → Y} {q : A → Y}
    {U : Set Y} (k : A ≃ p ⁻¹' U) (hk : ∀ a, p (k a).val = q a) {y : Y} (hy : y ∈ U) :
    (q ⁻¹' {y}).ncard = (p ⁻¹' {y}).ncard :=
  Set.ncard_congr' (k.fiberEquivOfPreimage hk hy)

namespace Finset

/-- The `Set.encard` of a union of pairwise disjoint sets indexed by a finset is the sum of their
`Set.encard`s: the equality case of `Finset.set_encard_biUnion_le`. -/
theorem set_encard_biUnion {ι α : Type*} (t : Finset ι) {s : ι → Set α}
    (hs : (t : Set ι).PairwiseDisjoint s) : (⋃ i ∈ t, s i).encard = ∑ i ∈ t, (s i).encard := by
  rw [← set_biUnion_coe, t.finite_toSet.encard_biUnion hs, finsum_mem_coe_finset]

/-- A union of at most `a` sets indexed by a finset, each with at most `b` elements, has at most
`a * b` elements. -/
theorem set_encard_biUnion_le_mul {ι α : Type*} {t : Finset ι} {s : ι → Set α} {a b : ℕ}
    (ht : #t ≤ a) (hs : ∀ i ∈ t, (s i).encard ≤ b) : (⋃ i ∈ t, s i).encard ≤ (a * b : ℕ) :=
  (set_encard_biUnion_le t s).trans <| (sum_le_card_nsmul t _ _ hs).trans <| by
    rw [nsmul_eq_mul, Nat.cast_mul]
    exact mul_le_mul_left (Nat.cast_le.2 ht) _

/-- **Double counting.** When each of finitely many sets `T a` is contained in the finset `s` and
has `k` elements, the pairs of an element `b ∈ s` and an index `a` with `b ∉ T a` number
`(#s - k) * Nat.card α`: summing over the elements of `s` counts, for each index `a`, the
`#s - k` elements of `s` outside `T a`. -/
theorem sum_natCard_notMem_of_subset {α β : Type*} [Finite α] (s : Finset β)
    (T : α → Set β) (hTs : ∀ a, T a ⊆ s) {k : ℕ} (hT : ∀ a, (T a).ncard = k) :
    ∑ b ∈ s, Nat.card {a // b ∉ T a} = (#s - k) * Nat.card α := by
  classical
  have := Fintype.ofFinite α
  calc ∑ b ∈ s, Nat.card {a // b ∉ T a} = ∑ a, #{b ∈ s | b ∉ T a} := by
        simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
        exact sum_comm
    _ = ∑ _a : α, (#s - k) := by
        refine sum_congr rfl fun a _ => ?_
        rw [← hT a, filter_not, card_sdiff_of_subset (filter_subset _ _)]
        congr 1
        rw [← Set.ncard_coe_finset]
        congr 1
        ext b
        simpa using fun hb => hTs a hb
    _ = (#s - k) * Nat.card α := by
        simp [Nat.card_eq_fintype_card, mul_comm]

end Finset

namespace List

/-- The union of a list of pairwise disjoint finite sets has as many elements as the sum of their
`Set.ncard`s. -/
theorem set_ncard_biUnion {α : Type*} {l : List (Set α)} (hl : l.Pairwise _root_.Disjoint)
    (hfin : ∀ s ∈ l, s.Finite) : (⋃ s ∈ l, s).ncard = (l.map Set.ncard).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [pairwise_cons] at hl
    have hunion : ⋃ s ∈ a :: l, s = a ∪ ⋃ s ∈ l, s := by
      simp only [mem_cons, Set.iUnion_iUnion_eq_or_left]
    rw [hunion, Set.ncard_union_eq (Set.disjoint_iUnion₂_right.2 hl.1) (hfin a mem_cons_self)
      (l.finite_toSet.biUnion fun s hs ↦ hfin s (mem_cons_of_mem a hs)),
      ih hl.2 fun s hs ↦ hfin s (mem_cons_of_mem a hs), map_cons, sum_cons]

end List

/-- **Counting by fibres in `ℕ∞`.** For a map `f : α → β` to a finite type, the extended number of
elements of `α` is the sum over `b : β` of the extended numbers of elements of the fibres
`{a | f a = b}`. Unlike `Finset.card_eq_sum_card_fiberwise`, this needs no finiteness of `α`: both
sides are `⊤` when `α` is infinite. -/
theorem ENat.card_eq_sum_encard_fiberwise {α β : Type*} [Fintype β] (f : α → β) :
    ENat.card α = ∑ b, {a | f a = b}.encard := by
  rw [← Finset.set_encard_biUnion _ fun b _ b' _ hbb' =>
    Set.disjoint_left.2 fun a (ha : f a = b) (ha' : f a = b') => hbb' (ha.symm.trans ha')]
  simp [Set.iUnion_ofPred]

/-- Double counting: if each of finitely many sets `T i` in a finite type `β` has `k` elements,
then the pairs of a point `b` and an index `i` with `b ∉ T i` number `(card β - k)` times the
number of indices. -/
theorem Set.sum_natCard_notMem {ι β : Type*} [Finite ι] [Fintype β] (T : ι → Set β) {k : ℕ}
    (hT : ∀ i, (T i).ncard = k) :
    ∑ b, Nat.card {i // b ∉ T i} = (Fintype.card β - k) * Nat.card ι := by
  rw [← Finset.card_univ]
  exact Finset.sum_natCard_notMem_of_subset _ T (fun _ => by simp) hT

/-- A subset of a partial order with finitely many elements in every `[c, ∞)` is determined by the
numbers of its elements in these sets. -/
theorem Set.eq_of_forall_encard_inter_Ici_eq {α : Type*} [PartialOrder α] {S T : Set α}
    (hS : ∀ c, (S ∩ Set.Ici c).Finite)
    (h : ∀ c, (S ∩ Set.Ici c).encard = (T ∩ Set.Ici c).encard) : S = T := by
  have hT (c : α) : (T ∩ Set.Ici c).Finite :=
    Set.encard_ne_top_iff.mp ((h c).symm.trans_ne (Set.encard_ne_top_iff.mpr (hS c)))
  -- If `S` and `T` agree above `b`, then `b ∈ S` implies `b ∈ T`.
  have key {S T : Set α} {b : α} (hS : (S ∩ Set.Ici b).Finite)
      (h : (S ∩ Set.Ici b).encard = (T ∩ Set.Ici b).encard) (hb : ∀ c, b < c → (c ∈ S ↔ c ∈ T))
      (hbS : b ∈ S) : b ∈ T := by
    by_contra hbT
    have hsub : T ∩ Set.Ici b ⊆ S ∩ Set.Ici b := fun c hc ↦
      ⟨(hb c (hc.2.lt_of_ne fun hbc ↦ hbT (hbc ▸ hc.1))).mpr hc.1, hc.2⟩
    have hbT' : b ∈ T ∩ Set.Ici b := by
      rw [(hS.subset hsub).eq_of_subset_of_encard_le hsub h.le]
      exact ⟨hbS, Set.self_mem_Ici⟩
    exact hbT hbT'.1
  ext a
  by_contra ha
  -- Take a maximal `b ≥ a` which lies in only one of the two sets.
  have hfin : ({c | ¬ (c ∈ S ↔ c ∈ T)} ∩ Set.Ici a).Finite := by
    refine ((hS a).union (hT a)).subset fun c ⟨hc, hac⟩ ↦ ?_
    by_cases hcS : c ∈ S
    · exact .inl ⟨hcS, hac⟩
    · exact .inr ⟨by_contra fun hcT ↦ hc (iff_of_false hcS hcT), hac⟩
  obtain ⟨b, hb⟩ := hfin.exists_maximal ⟨a, ha, Set.self_mem_Ici⟩
  have hagree (c : α) (hbc : b < c) : c ∈ S ↔ c ∈ T :=
    by_contra fun hc ↦ hb.not_gt ⟨hc, hb.prop.2.trans hbc.le⟩ hbc
  exact hb.prop.1 ⟨key (hS b) (h b) hagree, key (hT b) (h b).symm fun c hc ↦ (hagree c hc).symm⟩

/-- An infimum of `Set.encard` over sets satisfying `P` is at most a natural number `k` if and
only if there is a `Finset` of cardinality at most `k` satisfying `P`. -/
theorem Set.iInf_encard_le_natCast_iff {α : Type*} {P : Set α → Prop} {k : ℕ} :
    (⨅ (S : Set α) (_ : P S), S.encard) ≤ k ↔ ∃ S : Finset α, S.card ≤ k ∧ P S := by
  constructor
  · intro h
    have hlt : (⨅ (S : Set α) (_ : P S), S.encard) < (k : ℕ∞) + 1 :=
      (ENat.lt_add_one_iff (ENat.natCast_ne_top k)).2 h
    simp only [iInf_lt_iff] at hlt
    obtain ⟨S, hS, hcard⟩ := hlt
    rw [ENat.lt_add_one_iff (ENat.natCast_ne_top k), Set.encard_le_coe_iff_finite_ncard_le] at hcard
    obtain ⟨hfin, hle⟩ := hcard
    refine ⟨hfin.toFinset, ?_, by simpa using hS⟩
    rwa [← Set.ncard_coe_finset, hfin.coe_toFinset]
  · rintro ⟨S, hcard, hS⟩
    exact (iInf₂_le (S : Set α) hS).trans (by simpa using hcard)
