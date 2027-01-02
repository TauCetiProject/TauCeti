/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Pi
import TauCeti.Algebra.Order.Group.Lattice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Int.Sum
import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Nat.Cast.Order.Basic
import TauCeti.Algebra.Order.BigOperators.Group.Multiset

/-!
# Order bounds for finset sums and products

In a lattice-ordered additive commutative group, a sum of `#s` terms, each bounded by `B` in
absolute value, is bounded by `#s • B` in absolute value. This is the crude estimate used when a
bound on each term of a finite average or a counting sum is summed over the index set. The sum
`|a₁| + ⋯ + |aₙ|` itself is the least upper bound of the signed sums `± a₁ ± ⋯ ± aₙ`. The order
need not be linear, so in general no single choice of signs attains it.

In a linearly ordered commutative monoid, a finite product of nonempty finite maxima is the
maximum, over all choices of one index from each family, of the corresponding products. This is
the order analogue of `Finset.prod_univ_sum`, which expands a product of sums as a sum over the
same choices. Additively, a sum of row maxima is bounded by `b` exactly when every choice of one
row per component has sum at most `b`.

If every term of one finite sum is disjoint from every term of another, the two sums are
disjoint. In particular, summing a disjoint sequence over disjoint finite blocks gives
disjoint block sums.

## Main results

* `Finset.abs_sum_inf_abs_sum_eq_zero`: finite sums of crosswise disjoint terms are disjoint.
* `Finset.sum_inf_le_sum_inf_of_nonneg` and `Finset.abs_sum_le_sum_abs_lattice`: subadditivity
  for taking the infimum on the positive cone and for absolute value.
* `Finset.abs_sum_le_sum_of_abs_le`: sum separate entrywise absolute-value bounds.
* `Finset.sum_abs_le_iff_forall_sum_units_smul_le`: a sum of absolute values is below `u` exactly
  when all signed sums are.
* `Finset.abs_sum_le_card_nsmul`: `|∑ i ∈ s, f i| ≤ #s • B` when `|f i| ≤ B` for every `i ∈ s`.
* `Finset.abs_sub_le_sum_abs`: two terms of a finite family differ by at most `∑ k ∈ s, |f k|`.
* `Finset.card_nsmul_le_sum_sum_of_exists_le`: the total of a finite family of nonnegative
  weights bounds the cardinality of a subset times the threshold reached at each of its points.
* `Finset.le_sum_mul_of_pos`: a term `k a` of positive weight `N a` is at most the weighted sum
  `∑ b ∈ s, N b * k b` of natural numbers.
* `Finset.sum_range_card_le_sum`: the sum of a finset of naturals is at least the sum of the
  initial segment with the same cardinality.
* `Finset.one_le_prod_of_subset_of_one_le_prod`, `Finset.sum_nonneg_of_subset_of_sum_nonneg`:
  a nonnegative sum stays nonnegative when it drops terms that are at most each kept term.
* `Finset.prod_univ_sup'`, `Finset.sum_univ_sup'`: `∏ i, (t i).sup' (f i)` is the maximum of
  `∏ i, f i (x i)` over `x ∈ Fintype.piFinset t`, and likewise for sums.
* `Fintype.sum_le_mul_sum_div_add_card_mul`: a finite sum is bounded by the sum of its quotients
  times the divisor plus the number of terms times one less than the divisor.
* `Fintype.exists_eq_ite_of_sum_eq_one`: a family of natural numbers summing to `1` is the
  indicator of a single index.
* `Fintype.eq_one_or_exists_eq_one_of_add_sum_eq_one`: if a nonnegative integer and a finite family
  of nonnegative integers add up to `1`, exactly one of them is `1` and the others vanish.
* `Fintype.sum_sum_nonneg_and_eq_empty_of_le`: weights of at least `ε ≥ 0` at the points of finitely
  many finsets have a nonnegative total, and if the total is less than `ε` the finsets are empty.
* `Fintype.sum_sum_nonneg_and_eq_empty_of_pos`: positive weights at the points of finitely many
  finsets have a nonnegative total, and if the total is at most `0` the finsets are empty.
* `Finset.prod_pow_self_le_sum_pow_sum`: `∏ i ∈ s, a i ^ a i ≤ (∑ i ∈ s, a i) ^ (∑ i ∈ s, a i)`
  for natural numbers `a`.
* `Finset.card_filter_odd_le_sum`: at most `∑ i ∈ s, d i` of the natural numbers `d i` are odd.
* `Finset.eq_of_sum_le_one`: a family that is nonnegative on `s` and sums to at most `1` over `s`
  takes the value `1` at most once on `s`.
* `Finset.add_eq_and_forall_eq_and_sum_add_eq_of_sum_le_sum_add`: if `f ≤ g` termwise, the sums
  differ by at most `a`, and the terms at `q` differ by at least `a`, then `f` and `g` differ by
  exactly `a` at `q` and agree elsewhere.
* `TauCeti.sum_filter_nonneg_of_sum_eq_zero`: every prefix sum of a zero-sum signed family whose
  nonnegative terms precede its negative terms is nonnegative.
* `TauCeti.sum_filter_le_sum_filter_of_nonneg_of_nonpos`: any filtered sum of a signed family is
  bounded above by the sum over its nonnegative part.
* `Multiset.card_sub_card_toFinset`: the entries of a multiset beyond the first copy of each
  distinct entry number `∑ a ∈ s.toFinset, (s.count a - 1)`.
* `Multiset.sum_count_sub_one_le_card_sub_card_toFinset`: the elements of any finset `t` account
  for at least `∑ a ∈ t, (s.count a - 1)` of them.
-/

public section

open Fintype

namespace Finset

section AbsSum

variable {ι R : Type*} [AddCommGroup R] [Lattice R] [IsOrderedAddMonoid R]

/-- A sum of terms with absolute value at most `B` has absolute value at most `#s • B`. -/
theorem abs_sum_le_card_nsmul {s : Finset ι} {f : ι → R} {B : R} (h : ∀ i ∈ s, |f i| ≤ B) :
    |∑ i ∈ s, f i| ≤ #s • B :=
  Multiset.abs_sum_map_le_card_nsmul s.val f h

/-- Two terms of a finite family differ by at most the sum of the absolute values of its terms. -/
theorem abs_sub_le_sum_abs {s : Finset ι} (f : ι → R) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    |f i - f j| ≤ ∑ k ∈ s, |f k| := by
  have h_nonneg (k : ι) (_ : k ∈ s) : 0 ≤ |f k| := abs_nonneg (f k)
  rcases eq_or_ne i j with rfl | hij
  · simpa using sum_nonneg h_nonneg
  · calc |f i - f j| ≤ |f i| + |f j| := by
          simpa [sub_eq_add_neg] using abs_add_le (f i) (-f j)
      _ ≤ ∑ k ∈ s, |f k| := add_le_sum h_nonneg hi hj hij

end AbsSum

section Ordered

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- The lattice-ordered group form of `Finset.abs_sum_le_sum_abs`. -/
theorem abs_sum_le_sum_abs_lattice {ι : Type*} (u : ι → E) (s : Finset ι) :
    |∑ i ∈ s, u i| ≤ ∑ i ∈ s, |u i| :=
  le_sum_of_subadditive abs abs_zero.le abs_add_le s u

/-- The absolute value of a finite sum is bounded by the sum of any entrywise bounds. -/
theorem abs_sum_le_sum_of_abs_le {ι : Type*} {s : Finset ι} {f g : ι → E}
    (h : ∀ i ∈ s, |f i| ≤ g i) : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, g i :=
  (abs_sum_le_sum_abs_lattice f s).trans (sum_le_sum h)

/-- In a lattice-ordered commutative group, a sum of absolute values lies below `u` exactly when
all signed sums do. -/
theorem sum_abs_le_iff_forall_sum_units_smul_le {ι : Type*} {s : Finset ι} {a : ι → E} {u : E} :
    ∑ i ∈ s, |a i| ≤ u ↔ ∀ ε : ι → ℤˣ, ∑ i ∈ s, ε i • a i ≤ u := by
  classical
  refine ⟨fun h ε ↦ (sum_le_sum fun i _ ↦ ?_).trans h, fun h ↦ ?_⟩
  · rcases Int.units_eq_one_or (ε i) with hi | hi
    · simpa [hi] using le_abs_self (a i)
    · simpa [hi] using neg_le_abs (a i)
  induction s using Finset.induction_on generalizing u with
  | empty => simpa using h
  | insert j s hj ih =>
    -- Fix the sign at `j` and move that term to the right-hand side.
    have key (c : ℤˣ) : ∑ i ∈ s, |a i| ≤ u - c • a j := ih fun ε ↦ by
      have hε := h (Function.update ε j c)
      rw [sum_insert hj, Function.update_self] at hε
      rw [le_sub_iff_add_le']
      refine (add_le_add_right (sum_le_sum fun i hi ↦ ?_) _).trans hε
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
    rw [sum_insert hj, ← le_sub_iff_add_le]
    refine abs_le'.2 ⟨?_, ?_⟩
    · simpa using le_sub_comm.1 (key 1)
    · exact le_sub_comm.1 (by simpa using key (-1))

/-- The infimum of a nonnegative sum with a nonnegative element is at most the sum of infima. -/
theorem sum_inf_le_sum_inf_of_nonneg {ι : Type*} (S : Finset ι) (u : ι → E)
    (h0 : ∀ i ∈ S, 0 ≤ u i) {c : E}
    (hc : 0 ≤ c) : (∑ i ∈ S, u i) ⊓ c ≤ ∑ i ∈ S, u i ⊓ c :=
  le_sum_of_subadditive_on_pred (fun x => x ⊓ c) (fun x => 0 ≤ x) (by simp [hc])
    (fun _ _ ha hb => TauCeti.add_inf_le_inf_add_inf_of_nonneg ha hb hc)
    (fun _ _ => add_nonneg) u h0

/-- If each term indexed by `A` is disjoint from each term indexed by `B`, their sums
are disjoint. -/
theorem abs_sum_inf_abs_sum_eq_zero {ι : Type*} (u : ι → E) {A B : Finset ι}
    (hdis : ∀ i ∈ A, ∀ j ∈ B, |u i| ⊓ |u j| = 0) :
    |∑ i ∈ A, u i| ⊓ |∑ j ∈ B, u j| = 0 := by
  set a := ∑ i ∈ A, |u i|
  set b := ∑ j ∈ B, |u j|
  have hb0 : 0 ≤ b := sum_nonneg fun j _ => abs_nonneg _
  have hab : a ⊓ b = 0 := by
    apply le_antisymm
    · calc a ⊓ b ≤ ∑ i ∈ A, |u i| ⊓ b :=
          sum_inf_le_sum_inf_of_nonneg A _ (fun _ _ => abs_nonneg _) hb0
        _ ≤ ∑ i ∈ A, ∑ j ∈ B, |u i| ⊓ |u j| := by
            refine sum_le_sum fun i _ => ?_
            rw [inf_comm]
            have hB := sum_inf_le_sum_inf_of_nonneg B (fun j => |u j|)
              (fun _ _ => abs_nonneg _) (abs_nonneg (u i))
            refine hB.trans ?_
            exact le_of_eq (sum_congr rfl fun j _ => inf_comm _ _)
        _ = 0 := sum_eq_zero fun i hi => sum_eq_zero fun j hj => hdis i hi j hj
    · exact le_inf (sum_nonneg fun i _ => abs_nonneg _) hb0
  apply le_antisymm
  · rw [← hab]
    exact inf_le_inf (abs_sum_le_sum_abs_lattice u A) (abs_sum_le_sum_abs_lattice u B)
  · exact le_inf (abs_nonneg _) (abs_nonneg _)

end Ordered

/-- A counting form of Markov's inequality for a finite family of weight functions. Each term
counted by `s` reaches the common threshold `r` in at least one of the weights indexed by `I`. -/
theorem card_nsmul_le_sum_sum_of_exists_le {α ι R : Type*} [AddCommMonoid R] [Preorder R]
    [IsOrderedAddMonoid R] (s : Finset α) {t : Finset α} (hst : s ⊆ t) (I : Finset ι)
    (w : ι → α → R) {r : R} (hw : ∀ i ∈ I, ∀ x ∈ t, 0 ≤ w i x)
    (hr : ∀ x ∈ s, ∃ i ∈ I, r ≤ w i x) : s.card • r ≤ ∑ i ∈ I, ∑ x ∈ t, w i x := by
  calc
    _ ≤ ∑ x ∈ s, ∑ i ∈ I, w i x := s.card_nsmul_le_sum _ _ fun x hx ↦ by
      obtain ⟨i, hi, hrx⟩ := hr x hx
      exact hrx.trans (single_le_sum (fun j hj ↦ hw j hj x (hst hx)) hi)
    _ ≤ ∑ x ∈ t, ∑ i ∈ I, w i x :=
      sum_le_sum_of_subset_of_nonneg hst fun x hx _ ↦ sum_nonneg fun i hi ↦ hw i hi x hx
    _ = _ := sum_comm

/-- A term `k a` of positive weight `N a` is at most the weighted sum `∑ b ∈ s, N b * k b` of
natural numbers. -/
theorem le_sum_mul_of_pos {ι : Type*} {s : Finset ι} {N k : ι → ℕ} {a : ι} (ha : a ∈ s)
    (hN : 0 < N a) : k a ≤ ∑ b ∈ s, N b * k b :=
  (Nat.le_mul_of_pos_left (k a) hN).trans
    (single_le_sum_of_canonicallyOrdered (f := fun b ↦ N b * k b) ha)

/-- Among finsets of natural numbers with a given cardinality, the initial segment has
the least sum. -/
theorem sum_range_card_le_sum (s : Finset ℕ) : ∑ j ∈ range s.card, j ≤ ∑ j ∈ s, j := by
  let e := (Nat.castOrderEmbedding (α := ℤ)).toEmbedding
  have h := sum_range_le_sum (s := s.map e) (c := 0) fun z hz ↦ by
    obtain ⟨a, _, rfl⟩ := mem_map.mp hz
    simpa only [e, RelEmbedding.coe_toEmbedding, Nat.castOrderEmbedding_apply] using
      Int.natCast_nonneg a
  simp only [card_map, zero_add, sum_map, e, RelEmbedding.coe_toEmbedding,
    Nat.castOrderEmbedding_apply] at h
  apply Int.ofNat_le.mp
  simpa only [Nat.cast_sum] using h

/-- If `s ⊆ t` and every term of `f` on `s` is at least every term on `t \ s`, then a product
over `t` that is at least `1` stays at least `1` when it is restricted to `s`. -/
@[to_additive sum_nonneg_of_subset_of_sum_nonneg /-- If `s ⊆ t` and every term of `f` on `s` is
at least every term on `t \ s`, then a nonnegative sum over `t` stays nonnegative when it is
restricted to `s`. -/]
theorem one_le_prod_of_subset_of_one_le_prod {ι M : Type*} [CommMonoid M] [LinearOrder M]
    [MulLeftMono M] {s t : Finset ι} {f : ι → M} (hst : s ⊆ t)
    (hf : ∀ i ∈ s, ∀ j ∈ t, j ∉ s → f j ≤ f i) (ht : 1 ≤ ∏ i ∈ t, f i) :
    1 ≤ ∏ i ∈ s, f i := by
  by_cases h : ∀ j ∈ t, j ∉ s → f j ≤ 1
  · exact ht.trans (prod_le_prod_of_subset_of_le_one hst h)
  · push Not at h
    obtain ⟨j, hjt, hjs, hfj⟩ := h
    exact one_le_prod fun i hi ↦ hfj.le.trans (hf i hi j hjt hjs)

section ProdSup

variable {ι M : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι]
  [CommMonoid M] [LinearOrder M] [IsOrderedMonoid M]

/-- A product of nonempty finite maxima is the maximum of the products over all choices of one
index from each family. -/
@[to_additive /-- A sum of nonempty finite maxima is the maximum of the sums over all choices of
one index from each family. -/]
theorem prod_univ_sup' (t : ∀ i, Finset (κ i)) (ht : ∀ i, (t i).Nonempty) (f : ∀ i, κ i → M) :
    ∏ i, (t i).sup' (ht i) (f i) =
      (piFinset t).sup' (piFinset_nonempty.2 ht) fun x => ∏ i, f i (x i) := by
  refine le_antisymm ?_ <| sup'_le _ _ fun x hx =>
    prod_le_prod fun i _ => le_sup' (f i) (mem_piFinset.1 hx i)
  choose x hx hxf using fun i => exists_mem_eq_sup' (ht i) (f i)
  calc ∏ i, (t i).sup' (ht i) (f i) = ∏ i, f i (x i) := prod_congr rfl fun i _ => hxf i
    _ ≤ _ := le_sup' (fun x => ∏ i, f i (x i)) (mem_piFinset.2 hx)

end ProdSup

/-- For natural numbers `a`, `∏ i ∈ s, a i ^ a i ≤ (∑ i ∈ s, a i) ^ (∑ i ∈ s, a i)`. -/
theorem prod_pow_self_le_sum_pow_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    ∏ i ∈ s, a i ^ a i ≤ (∑ i ∈ s, a i) ^ ∑ i ∈ s, a i := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod fun i hi ↦ Nat.pow_le_pow_left (single_le_sum (fun _ _ ↦ Nat.zero_le _) hi) _

/-- At most `∑ i ∈ s, d i` of the natural numbers `d i` are odd. -/
theorem card_filter_odd_le_sum {ι : Type*} (s : Finset ι) (d : ι → ℕ) :
    #{i ∈ s | Odd (d i)} ≤ ∑ i ∈ s, d i := by
  rw [card_filter]
  exact sum_le_sum fun i _ ↦ by split_ifs with h; exacts [h.pos, Nat.zero_le _]

/-- Two entries equal to `1` of a family that is nonnegative on `s` and sums to at most `1` over
`s` are the same entry. -/
theorem eq_of_sum_le_one {ι M : Type*} [AddCommMonoidWithOne M] [PartialOrder M]
    [IsOrderedCancelAddMonoid M] [NeZero (1 : M)] {s : Finset ι} {f : ι → M}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hs : ∑ i ∈ s, f i ≤ 1) {a b : ι} (ha : a ∈ s) (hb : b ∈ s)
    (hfa : f a = 1) (hfb : f b = 1) : a = b := by
  classical
  by_contra hab
  have h := sum_le_sum_of_subset_of_nonneg (insert_subset ha (singleton_subset_iff.2 hb))
    fun i hi _ ↦ h0 i hi
  rw [sum_pair hab, hfa, hfb] at h
  have h1 : (1 : M) ≤ 0 := le_of_add_le_add_left (a := 1) (by simpa using h.trans hs)
  exact one_ne_zero (h1.antisymm (hfa ▸ h0 a ha))

/-- If `f ≤ g` on `s`, the product of `g` exceeds that of `f` by at most the factor `a`, and `g`
exceeds `f` at `q` by at least the factor `a`, then `q` accounts for the whole excess: it is exactly
`a` at `q`, the other factors agree, and the products differ exactly by `a`. -/
@[to_additive /-- If `f ≤ g` on `s`, the sum of `g` exceeds that of `f` by at most `a`, and `g`
exceeds `f` at `q` by at least `a`, then `q` accounts for the whole excess: it is exactly `a` at
`q`, the other terms agree, and the sums differ exactly by `a`. -/]
theorem mul_eq_and_forall_eq_and_prod_mul_eq_of_prod_le_prod_mul {ι M : Type*} [CommMonoid M]
    [PartialOrder M] [IsOrderedCancelMonoid M] {s : Finset ι} {f g : ι → M} {a : M} {q : ι}
    (h : ∀ i ∈ s, f i ≤ g i) (hprod : ∏ i ∈ s, g i ≤ (∏ i ∈ s, f i) * a) (hq : q ∈ s)
    (hfq : f q * a ≤ g q) :
    f q * a = g q ∧ (∀ i ∈ s, i ≠ q → f i = g i) ∧ (∏ i ∈ s, f i) * a = ∏ i ∈ s, g i := by
  classical
  have hle : ∀ i ∈ s, f i * (if i = q then a else 1) ≤ g i := fun i hi ↦ by
    split_ifs with hiq
    · exact hiq ▸ hfq
    · simpa using h i hi
  have hmul : ∏ i ∈ s, f i * (if i = q then a else 1) = (∏ i ∈ s, f i) * a := by
    rw [prod_mul_distrib, prod_ite_eq' s q, ite_eq_left hq]
  have hprod' := (prod_le_prod hle).antisymm (hprod.trans_eq hmul.symm)
  have heq := (prod_eq_prod_iff_of_le hle).1 hprod'
  exact ⟨by simpa using heq q hq, fun i hi hiq ↦ by simpa [hiq] using heq i hi,
    hmul.symm.trans hprod'⟩

end Finset

namespace Fintype

/-- For nonzero `p`, a finite sum of natural numbers is bounded by `p` times the sum of
the quotients by `p`, plus `p - 1` for each index. -/
theorem sum_le_mul_sum_div_add_card_mul {ι : Type*} [Fintype ι] {p : ℕ} (hp : p ≠ 0) (w : ι → ℕ) :
    ∑ i, w i ≤ p * ∑ i, w i / p + Fintype.card ι * (p - 1) := by
  rw [Finset.mul_sum, ← Finset.card_univ,
    ← Finset.sum_const_nat (f := fun _ : ι ↦ p - 1) (fun _ _ ↦ rfl), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have := Nat.div_add_mod (w i) p
  have := Nat.mod_lt (w i) (Nat.pos_of_ne_zero hp)
  omega

/-- A family of natural numbers summing to `1` is `1` at one index and `0` elsewhere. -/
theorem exists_eq_ite_of_sum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℕ}
    (h : ∑ i, f i = 1) : ∃ k, ∀ i, f i = if i = k then 1 else 0 := by
  obtain ⟨k, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.symm ▸ one_ne_zero)
  have hrest := Finset.add_sum_erase _ f hk.1
  refine ⟨k, fun i ↦ ?_⟩
  split_ifs with hik
  · subst hik
    omega
  · exact Finset.sum_eq_zero_iff.mp (by omega) i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)

/-- If a nonnegative integer `b` and finitely many nonnegative integers `ν p` add up to `1`, then
either `b` is `1` and all `ν p` vanish, or `b` is `0`, one of the `ν p` is `1`, and the others
vanish. The case `b = 0` is the integer form of `Fintype.exists_eq_ite_of_sum_eq_one`. -/
theorem eq_one_or_exists_eq_one_of_add_sum_eq_one {ι : Type*} [Fintype ι] {b : ℤ} {ν : ι → ℤ}
    (hb : 0 ≤ b) (hν : ∀ p, 0 ≤ ν p) (h : b + ∑ p, ν p = 1) :
    (b = 1 ∧ ∀ p, ν p = 0) ∨ (b = 0 ∧ ∃ p, ν p = 1 ∧ ∀ r ≠ p, ν r = 0) := by
  classical
  by_cases h₀ : ∀ p, ν p = 0
  · exact .inl ⟨by simpa [h₀] using h, h₀⟩
  obtain ⟨p, hp⟩ := not_forall.1 h₀
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at h
  have hs := Finset.sum_nonneg fun r (_ : r ∈ Finset.univ.erase p) ↦ hν r
  have hp₀ := hν p
  refine .inr ⟨by lia, p, by lia, fun r hr ↦ ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hν r).1 (by lia) r
    (Finset.mem_erase.2 ⟨hr, Finset.mem_univ r⟩)

/-- Weights `μ i z ≥ ε` at the points `z` of finitely many finsets `Z i`, for some `ε ≥ 0`, have a
nonnegative total, and if the total is less than `ε`, then all the `Z i` are empty. -/
theorem sum_sum_nonneg_and_eq_empty_of_le {ι α R : Type*} [Fintype ι] [AddCommMonoid R]
    [PartialOrder R] [IsOrderedAddMonoid R] {ε : R} (hε : 0 ≤ ε) {Z : ι → Finset α}
    {μ : ι → α → R} (hμ : ∀ i, ∀ z ∈ Z i, ε ≤ μ i z) :
    0 ≤ ∑ i, ∑ z ∈ Z i, μ i z ∧ (∑ i, ∑ z ∈ Z i, μ i z < ε → ∀ i, Z i = ∅) := by
  have h₀ (i : ι) (z : α) (hz : z ∈ Z i) : 0 ≤ μ i z := hε.trans (hμ i z hz)
  have h (i : ι) : 0 ≤ ∑ z ∈ Z i, μ i z := Finset.sum_nonneg (h₀ i)
  refine ⟨Finset.sum_nonneg fun i _ ↦ h i, fun hlt i ↦
    Finset.eq_empty_of_forall_notMem fun z hz ↦ ?_⟩
  exact (((hμ i z hz).trans (Finset.single_le_sum (h₀ i) hz)).trans
    (Finset.single_le_sum (fun i _ ↦ h i) (Finset.mem_univ i))).not_gt hlt

/-- Positive weights `μ i z` at the points `z` of finitely many finsets `Z i` have a nonnegative
total, and if the total is at most `0`, then all the `Z i` are empty. Compared with
`Fintype.sum_sum_nonneg_and_eq_empty_of_le`, the weights need no common positive lower bound. -/
theorem sum_sum_nonneg_and_eq_empty_of_pos {ι α R : Type*} [Fintype ι] [AddCommMonoid R]
    [PartialOrder R] [IsOrderedAddMonoid R] {Z : ι → Finset α} {μ : ι → α → R}
    (hμ : ∀ i, ∀ z ∈ Z i, 0 < μ i z) :
    0 ≤ ∑ i, ∑ z ∈ Z i, μ i z ∧ (∑ i, ∑ z ∈ Z i, μ i z ≤ 0 → ∀ i, Z i = ∅) := by
  have h (i : ι) : 0 ≤ ∑ z ∈ Z i, μ i z := Finset.sum_nonneg fun z hz ↦ (hμ i z hz).le
  refine ⟨Finset.sum_nonneg fun i _ ↦ h i, fun hle i ↦
    Finset.eq_empty_of_forall_notMem fun z hz ↦ ?_⟩
  exact (((hμ i z hz).trans_le (Finset.single_le_sum (fun z hz ↦ (hμ i z hz).le) hz)).trans_le
    (Finset.single_le_sum (fun i _ ↦ h i) (Finset.mem_univ i))).not_ge hle

end Fintype

namespace Multiset

variable {α : Type*} [DecidableEq α]

/-- The entries of a multiset beyond the first copy of each distinct entry number the sum, over
the distinct entries, of their multiplicities minus one. -/
theorem card_sub_card_toFinset (s : Multiset α) :
    card s - s.toFinset.card = ∑ a ∈ s.toFinset, (s.count a - 1) := by
  rw [← s.toFinset_sum_count_eq, s.toFinset.card_eq_sum_ones,
    ← Finset.sum_tsub_distrib _ (by simp [one_le_count_iff_mem])]

/-- The multiplicities minus one of the elements of any finset `t` add up to at most the number of
entries of the multiset `s` beyond the first copy of each distinct entry. -/
theorem sum_count_sub_one_le_card_sub_card_toFinset (s : Multiset α) (t : Finset α) :
    ∑ a ∈ t, (s.count a - 1) ≤ card s - s.toFinset.card := by
  rw [card_sub_card_toFinset]
  exact Finset.sum_le_sum_of_ne_zero fun a _ ha ↦
    mem_toFinset.mpr <| count_ne_zero.mp fun h ↦ ha (by simp [h])

end Multiset

namespace TauCeti

/-- **Prefix nonnegativity for a zero-sum signed family.** If `∑ k ∈ S, x k = 0` with `x ≥ 0` on
`p` and `x ≤ 0` on `¬p`, and `q` is down-closed with respect to `p` (whenever `p i`, `¬p j`, and
`q j`, we have `q i`), then `0 ≤ ∑ k ∈ S with q k, x k`. -/
theorem sum_filter_nonneg_of_sum_eq_zero {ι R : Type*} [AddCommMonoid R] [Preorder R]
    [IsOrderedAddMonoid R] {S : Finset ι} {p q : ι → Prop} [DecidablePred q] {x : ι → R}
    (hq : ∀ i ∈ S, ∀ j ∈ S, p i → ¬p j → q j → q i) (hsum : ∑ k ∈ S, x k = 0)
    (hpos : ∀ k ∈ S, p k → 0 ≤ x k) (hneg : ∀ k ∈ S, ¬p k → x k ≤ 0) :
    0 ≤ ∑ k ∈ S with q k, x k := by
  by_cases h : ∀ k ∈ S, q k → 0 ≤ x k
  · exact Finset.sum_nonneg fun k hk ↦ h k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2
  · push Not at h
    obtain ⟨j, hjS, hqj, hjneg⟩ := h
    have hnpj : ¬p j := fun hpj ↦ hjneg (hpos j hjS hpj)
    rw [← hsum, Finset.sum_filter]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    split_ifs with hqi
    · exact le_rfl
    · exact hneg i hi fun hpi ↦ hqi (hq i hi j hjS hpi hnpj hqj)

/-- **Upper bound by the nonnegative part.** If `x ≥ 0` on `p` and `x ≤ 0` on `¬p`, then for any
predicate `q`, `∑ k ∈ S with q k, x k ≤ ∑ k ∈ S with p k, x k`. -/
theorem sum_filter_le_sum_filter_of_nonneg_of_nonpos {ι R : Type*} [AddCommMonoid R] [Preorder R]
    [IsOrderedAddMonoid R] {S : Finset ι} {p q : ι → Prop} [DecidablePred p] [DecidablePred q]
    {x : ι → R} (hpos : ∀ k ∈ S, p k → 0 ≤ x k) (hneg : ∀ k ∈ S, ¬p k → x k ≤ 0) :
    ∑ k ∈ S with q k, x k ≤ ∑ k ∈ S with p k, x k := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  split_ifs with hqk hpk hpk
  · exact le_rfl
  · exact hneg k hk hpk
  · exact hpos k hk hpk
  · exact le_rfl

end TauCeti
