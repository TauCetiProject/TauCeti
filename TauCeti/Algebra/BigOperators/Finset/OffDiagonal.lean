/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Even
import TauCeti.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Off-diagonal sums and products

Most results are stated for products in a commutative monoid and transferred to sums by
`to_additive`; the additive forms are described below. The final results concern quadratic sums in
semirings and commutative rings, and sums in rings whose terms are constant away from one or two
indices, or constant on and off the diagonal.

The off-diagonal sum of `f : α → α → M` over a finite set `s` is
`∑ i ∈ s, ∑ j ∈ s.erase i, f i j`: every ordered pair of distinct elements of `s` contributes
once. When `f` is symmetric the two members of each unordered pair contribute equal terms, so the
whole sum is even; this is `Finset.even_sum_sum_erase`, proved by induction on `s`. When every
transposed couple contributes the same total `c`, the off-diagonal sum is `#s.choose 2 • c`; this
is `Finset.sum_sum_erase_eq_choose_two_nsmul`, also proved by induction on `s`. In particular, when
`f` is antisymmetric the two contributions cancel, so the whole sum vanishes
(`Finset.sum_sum_erase_eq_zero`). If the diagonal terms vanish too, then so does the full double sum
(`Finset.sum_sum_eq_zero_of_diag`).
A function equal to `1` on the diagonal has the same product over the off-diagonal pairs of `s`
as over `s ×ˢ s` (`Finset.prod_offDiag_eq_prod_product`), since the two index sets differ only by
the diagonal. Each element of `s` is the first coordinate of `#s - 1` off-diagonal pairs, and
the second coordinate of as many; splitting `s ×ˢ s` into the diagonal and the off-diagonal pairs
expands the square of a sum.

## Main results

* `Finset.even_sum_sum_erase`: the off-diagonal sum of a symmetric function over a finite set is
  even.
* `Finset.sum_sum_erase_eq_zero`: the off-diagonal sum of an antisymmetric function over a finite
  set vanishes.
* `Finset.sum_sum_eq_zero_of_diag`: the full double sum of an antisymmetric function vanishing on
  the diagonal vanishes.
* `Finset.prod_prod_erase_eq_pow_choose_two`: if `f i j * f j i = c` for distinct `i, j ∈ s`,
  the off-diagonal product is `c ^ (#s.choose 2)` (`Finset.sum_sum_erase_eq_choose_two_nsmul`
  additively).
* `Finset.prod_offDiag_eq_prod_product`: a function equal to `1` on the diagonal has the same
  product over the off-diagonal pairs as over `s ×ˢ s` (`Finset.sum_offDiag_eq_sum_product`
  additively).
* `Finset.prod_offDiag_insert`: the product over the off-diagonal pairs of `insert a s`, for
  `a ∉ s`, is the product over those of `s` times `∏ b ∈ s, f (a, b) * f (b, a)`
  (`Finset.sum_offDiag_insert` additively).
* `Finset.prod_offDiag_fst`, `Finset.prod_offDiag_snd`: a function of one coordinate has product
  `(∏ i ∈ s, f i) ^ (#s - 1)` over the off-diagonal pairs (`Finset.sum_offDiag_fst`,
  `Finset.sum_offDiag_snd` additively).
* `Finset.sq_sum_eq_sum_sq_add_sum_offDiag`: the square of a sum is the sum of the squares plus
  the off-diagonal sum of the products.
* `Finset.sum_sum_erase_mul_sub`: the change of an off-diagonal quadratic sum when one
  coordinate changes.
* `Finset.sum_eq_add_mul_of_forall_ne`, `Finset.sum_eq_add_add_mul_of_forall_ne`: a sum whose
  terms are constant away from one, or two, prescribed indices.
* `Finset.sum_sum_eq_of_forall_ne`: a double sum whose diagonal and off-diagonal terms are each
  constant.
-/

public section

namespace Finset

/-- One step of an induction on off-diagonal products: for `i ∈ s` and `a ∉ s`, the product over
`(insert a s).erase i` is the factor at `a` times the product over `s.erase i`. -/
@[to_additive /-- One step of an induction on off-diagonal sums: for `i ∈ s` and `a ∉ s`, the sum
over `(insert a s).erase i` is the term at `a` plus the sum over `s.erase i`. -/]
private theorem prod_erase_insert_of_mem {α M : Type*} [DecidableEq α] [CommMonoid M]
    {s : Finset α} {a i : α} (ha : a ∉ s) (hi : i ∈ s) (f : α → M) :
    ∏ j ∈ (insert a s).erase i, f j = f a * ∏ j ∈ s.erase i, f j := by
  rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm,
    prod_insert fun h ↦ ha (mem_of_mem_erase h)]

/-- **The off-diagonal product of a symmetric function is a square.** The ordered pairs of
distinct elements of `s` come in transposed couples contributing equal factors, so `f` need only
be symmetric on `s`. -/
@[to_additive /-- **The off-diagonal sum of a symmetric function is even.** The ordered pairs of
distinct elements of `s` come in transposed couples contributing equal terms, so `f` need only be
symmetric on `s`. -/]
theorem isSquare_prod_prod_erase {α M : Type*} [DecidableEq α] [CommMonoid M] {f : α → α → M}
    (s : Finset α) (hf : ∀ i ∈ s, ∀ j ∈ s, f i j = f j i) :
    IsSquare (∏ i ∈ s, ∏ j ∈ s.erase i, f i j) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, erase_insert ha,
      prod_congr rfl fun i hi ↦ prod_erase_insert_of_mem ha hi (f i), prod_mul_distrib, ← mul_assoc]
    refine IsSquare.mul ?_ (ih fun i hi j hj ↦
      hf i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    rw [prod_congr rfl fun i hi ↦
      hf i (mem_insert_of_mem hi) a (mem_insert_self a s)]
    exact ⟨_, rfl⟩

/-- **The off-diagonal product of a function with constant transposed pairs.** If
`f i j * f j i = c` for all distinct `i, j ∈ s`, then the product of `f i j` over the ordered pairs
of distinct elements of `s` is `c ^ (#s.choose 2)`: each of the `#s.choose 2` unordered pairs
contributes one factor `c`. The case `c = 1` is `Finset.prod_prod_erase_eq_one`. -/
@[to_additive sum_sum_erase_eq_choose_two_nsmul
/-- **The off-diagonal sum of a function with constant transposed pairs.** If
`f i j + f j i = c` for all distinct `i, j ∈ s`, then the sum of `f i j` over the ordered pairs of
distinct elements of `s` is `#s.choose 2 • c`: each of the `#s.choose 2` unordered pairs
contributes one term `c`. The case `c = 0` is `Finset.sum_sum_erase_eq_zero`. -/]
theorem prod_prod_erase_eq_pow_choose_two {α M : Type*} [DecidableEq α] [CommMonoid M]
    {f : α → α → M} {c : M} (s : Finset α) (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j * f j i = c) :
    ∏ i ∈ s, ∏ j ∈ s.erase i, f i j = c ^ (#s).choose 2 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hpair : ∏ i ∈ s, f a i * f i a = c ^ #s :=
      prod_eq_pow_card fun i hi ↦ hf a (mem_insert_self a s) i (mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi ha).symm
    have ih' : ∏ i ∈ s, ∏ j ∈ s.erase i, f i j = c ^ (#s).choose 2 :=
      ih fun i hi j hj ↦ hf i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    calc ∏ i ∈ insert a s, ∏ j ∈ (insert a s).erase i, f i j
        = (∏ j ∈ s, f a j) * ∏ i ∈ s, (f i a * ∏ j ∈ s.erase i, f i j) := by
          rw [prod_insert ha, erase_insert ha,
            prod_congr rfl fun i hi ↦ prod_erase_insert_of_mem ha hi (f i)]
      _ = (∏ i ∈ s, f a i * f i a) * ∏ i ∈ s, ∏ j ∈ s.erase i, f i j := by
          simp only [prod_mul_distrib, mul_assoc]
      _ = c ^ (#s + (#s).choose 2) := by rw [hpair, ih', pow_add]
      _ = c ^ (#(insert a s)).choose 2 := by
          rw [card_insert_of_notMem ha, Nat.choose_succ_succ', Nat.choose_one_right]

/-- **The off-diagonal product of an antisymmetric function is trivial.** The ordered pairs of
distinct elements of `s` come in transposed couples contributing mutually inverse factors, so `f`
need only be antisymmetric off the diagonal of `s`. -/
@[to_additive /-- **The off-diagonal sum of an antisymmetric function vanishes.** The ordered
pairs of distinct elements of `s` come in transposed couples contributing opposite terms, so `f`
need only be antisymmetric off the diagonal of `s`. -/]
theorem prod_prod_erase_eq_one {α M : Type*} [DecidableEq α] [CommMonoid M] {f : α → α → M}
    (s : Finset α) (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j * f j i = 1) :
    ∏ i ∈ s, ∏ j ∈ s.erase i, f i j = 1 := by
  simpa using s.prod_prod_erase_eq_pow_choose_two hf

/-- **The double product of an antisymmetric function trivial on the diagonal is trivial.** The
diagonal factors are `1`, and the off-diagonal product is `1` by
`Finset.prod_prod_erase_eq_one`. -/
@[to_additive /-- **The double sum of an antisymmetric function vanishing on the diagonal
vanishes.** The diagonal terms are zero, and the off-diagonal sum vanishes by
`Finset.sum_sum_erase_eq_zero`. -/]
theorem prod_prod_eq_one_of_diag {α M : Type*} [CommMonoid M] {f : α → α → M} (s : Finset α)
    (hdiag : ∀ i ∈ s, f i i = 1) (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j * f j i = 1) :
    ∏ i ∈ s, ∏ j ∈ s, f i j = 1 := by
  classical
  rw [← s.prod_prod_erase_eq_one hf]
  exact prod_congr rfl fun i hi ↦ by rw [← mul_prod_erase s _ hi, hdiag i hi, one_mul]

/-- A function equal to `1` on the diagonal of `s` has the same product over the off-diagonal
pairs of `s` as over `s ×ˢ s`. -/
@[to_additive /-- A function vanishing on the diagonal of `s` has the same sum over the
off-diagonal pairs of `s` as over `s ×ˢ s`. -/]
theorem prod_offDiag_eq_prod_product {ι M : Type*} [CommMonoid M] (s : Finset ι)
    {f : ι × ι → M} (hf : ∀ a ∈ s, f (a, a) = 1) :
    ∏ p ∈ s.offDiag, f p = ∏ p ∈ s ×ˢ s, f p := by
  classical
  refine prod_subset_one_on_sdiff (fun p hp ↦ ?_) (fun p hp ↦ ?_) fun _ _ ↦ rfl
  · obtain ⟨h₁, h₂, -⟩ := mem_offDiag.1 hp
    exact mem_product.2 ⟨h₁, h₂⟩
  · rw [product_sdiff_offDiag, mem_diag] at hp
    obtain ⟨a, b⟩ := p
    obtain ⟨ha, rfl : a = b⟩ := hp
    exact hf a ha

/-- The product over the off-diagonal pairs of `insert a s`, for `a ∉ s`: the pairs of `s`
contribute as before, and each `b ∈ s` contributes the two new pairs `(a, b)` and `(b, a)`. -/
@[to_additive /-- The sum over the off-diagonal pairs of `insert a s`, for `a ∉ s`: the pairs of
`s` contribute as before, and each `b ∈ s` contributes the two new pairs `(a, b)` and
`(b, a)`. -/]
theorem prod_offDiag_insert {ι M : Type*} [DecidableEq ι] [CommMonoid M] {s : Finset ι} {a : ι}
    (ha : a ∉ s) (f : ι × ι → M) :
    ∏ p ∈ (insert a s).offDiag, f p = (∏ p ∈ s.offDiag, f p) * ∏ b ∈ s, f (a, b) * f (b, a) := by
  have h₁ : Disjoint (s.offDiag ∪ {a} ×ˢ s) (s ×ˢ {a}) := by
    refine disjoint_left.2 fun p hp hp' ↦ ?_
    obtain ⟨hp₁, hp₂⟩ := mem_product.1 hp'
    rw [mem_singleton] at hp₂
    rcases mem_union.1 hp with h | h
    · exact ha (hp₂ ▸ (mem_offDiag.1 h).2.1)
    · exact ha (mem_singleton.1 (mem_product.1 h).1 ▸ hp₁)
  have h₂ : Disjoint s.offDiag ({a} ×ˢ s) :=
    disjoint_left.2 fun p hp hp' ↦
      ha (mem_singleton.1 (mem_product.1 hp').1 ▸ (mem_offDiag.1 hp).1)
  rw [offDiag_insert ha, prod_union h₁, prod_union h₂, prod_product, prod_product_right,
    prod_singleton, prod_singleton, mul_assoc, ← prod_mul_distrib]

/-- The product over the off-diagonal pairs of `s` of a function of the first coordinate: each
element of `s` is the first coordinate of `#s - 1` such pairs. -/
@[to_additive /-- The sum over the off-diagonal pairs of `s` of a function of the first
coordinate: each element of `s` is the first coordinate of `#s - 1` such pairs. -/]
theorem prod_offDiag_fst {ι M : Type*} [CommMonoid M] (s : Finset ι) (f : ι → M) :
    ∏ p ∈ s.offDiag, f p.1 = (∏ i ∈ s, f i) ^ (#s - 1) := by
  classical
  rw [prod_finset_product s.offDiag s (fun i ↦ s.erase i) fun p ↦ by
    simp [mem_offDiag, and_comm, ne_comm], ← prod_pow]
  exact prod_congr rfl fun i hi ↦ (prod_const (f i)).trans (by rw [card_erase_of_mem hi])

/-- The product over the off-diagonal pairs of `s` of a function of the second coordinate: each
element of `s` is the second coordinate of `#s - 1` such pairs. -/
@[to_additive /-- The sum over the off-diagonal pairs of `s` of a function of the second
coordinate: each element of `s` is the second coordinate of `#s - 1` such pairs. -/]
theorem prod_offDiag_snd {ι M : Type*} [CommMonoid M] (s : Finset ι) (f : ι → M) :
    ∏ p ∈ s.offDiag, f p.2 = (∏ i ∈ s, f i) ^ (#s - 1) := by
  rw [← prod_offDiag_fst]
  exact prod_nbij' Prod.swap Prod.swap (fun p hp ↦ by simpa [ne_comm, and_left_comm] using hp)
    (fun p hp ↦ by simpa [ne_comm, and_left_comm] using hp) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    fun _ _ ↦ rfl

/-- Split a double product over a finite set into diagonal and off-diagonal factors. -/
@[to_additive /-- Split a double sum over a finite set into diagonal and off-diagonal terms. -/]
theorem prod_prod_eq_prod_diag_mul_prod_offDiag {ι M : Type*} [CommMonoid M]
    (s : Finset ι) (g : ι → ι → M) :
    ∏ i ∈ s, ∏ j ∈ s, g i j = (∏ i ∈ s, g i i) * ∏ p ∈ s.offDiag, g p.1 p.2 := by
  classical
  rw [← prod_product', ← diag_union_offDiag, prod_union (disjoint_diag_offDiag s), prod_diag]

/-- The square of a sum is the sum of the squares plus the sum over the off-diagonal pairs of
the products. -/
theorem sq_sum_eq_sum_sq_add_sum_offDiag {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 + ∑ p ∈ s.offDiag, f p.1 * f p.2 := by
  rw [sq, sum_mul_sum, sum_sum_eq_sum_diag_add_sum_offDiag]
  simp only [sq]

/-- The change of an off-diagonal quadratic sum when `b` and `b'` agree on `s` away from `i`.
Only the pairs `(i, k)` and `(k, i)` with `k ∈ s.erase i` contribute, without any symmetry
assumption on `β`.

Adapted from `sum_interaction_incident` in B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), file `MSSS/Lattice/MarkovField.lean`. -/
theorem sum_sum_erase_mul_sub {α R : Type*} [DecidableEq α] [CommRing R] (s : Finset α)
    {β : α → α → R} {i : α} (hi : i ∈ s) {b b' : α → R}
    (hb : ∀ j ∈ s, j ≠ i → b j = b' j) :
    ∑ j ∈ s, ∑ k ∈ s.erase j, β j k * b j * b k -
        ∑ j ∈ s, ∑ k ∈ s.erase j, β j k * b' j * b' k =
      (∑ k ∈ s.erase i, (β i k + β k i) * b' k) * (b i - b' i) := by
  simp only [← sum_sub_distrib]
  rw [← add_sum_erase s _ hi]
  have h (j : α) (hj : j ∈ s.erase i) :
      ∑ k ∈ s.erase j, (β j k * b j * b k - β j k * b' j * b' k) =
        β j i * b' j * (b i - b' i) := by
    have hj' := ne_of_mem_erase hj
    rw [sum_eq_single i (fun k hk hki ↦ by
      rw [hb j (mem_of_mem_erase hj) hj', hb k (mem_of_mem_erase hk) hki, sub_self])
      (fun hni ↦ (hni (mem_erase.2 ⟨hj'.symm, hi⟩)).elim), hb j (mem_of_mem_erase hj) hj']
    ring
  rw [sum_congr rfl h, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun k hk ↦ by rw [hb k (mem_of_mem_erase hk) (ne_of_mem_erase hk)]; ring

/-- A sum over `s` whose terms away from `a ∈ s` all equal `c` is the term at `a` plus
`(#s - 1) c`. This is the case `{a}` of `Finset.sum_eq_card_nsmul_add_sum_sub`. -/
theorem sum_eq_add_mul_of_forall_ne {ι R : Type*} [NonAssocRing R] {s : Finset ι} {a : ι}
    (ha : a ∈ s) {g : ι → R} {c : R} (h : ∀ x ∈ s, x ≠ a → g x = c) :
    ∑ x ∈ s, g x = g a + ((#s : R) - 1) * c := by
  rw [sum_eq_card_nsmul_add_sum_sub (singleton_subset_iff.2 ha) c
      fun x hx hxa ↦ h x hx (notMem_singleton.1 hxa),
    sum_singleton, nsmul_eq_mul, sub_mul, one_mul]
  abel

/-- A sum over `s` whose terms away from two distinct indices `a, b ∈ s` all equal `c` is the
sum of the terms at `a` and `b` plus `(#s - 2) c`. This is the case `{a, b}` of
`Finset.sum_eq_card_nsmul_add_sum_sub`. -/
theorem sum_eq_add_add_mul_of_forall_ne {ι R : Type*} [NonAssocRing R] {s : Finset ι} {a b : ι}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) {g : ι → R} {c : R}
    (h : ∀ x ∈ s, x ≠ a → x ≠ b → g x = c) :
    ∑ x ∈ s, g x = g a + g b + ((#s : R) - 2) * c := by
  classical
  rw [sum_eq_card_nsmul_add_sum_sub (insert_subset ha (singleton_subset_iff.2 hb)) c
      fun x hx hxab ↦ h x hx (by rintro rfl; simp at hxab) (by rintro rfl; simp at hxab),
    sum_pair hab, nsmul_eq_mul, sub_mul, two_mul]
  abel

/-- A double sum over `s` whose diagonal terms all equal `α` and whose off-diagonal terms all
equal `β` is `#s (α + (#s - 1) β)`. -/
theorem sum_sum_eq_of_forall_ne {ι R : Type*} [NonAssocRing R] {s : Finset ι} {f : ι → ι → R}
    {α β : R} (hd : ∀ i ∈ s, f i i = α) (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j = β) :
    ∑ i ∈ s, ∑ j ∈ s, f i j = #s * (α + ((#s : R) - 1) * β) := by
  rw [sum_congr rfl fun i hi ↦ (sum_eq_add_mul_of_forall_ne hi fun j hj hji ↦
      ho i hi j hj hji.symm).trans (by rw [hd i hi]), sum_const, nsmul_eq_mul]

end Finset
