/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Algebra.BigOperators.Finset.PartialSum

/-!
# Sums and products of antitone sequences over finite sets of indices

For a nonnegative antitone sequence `f : ℕ → R` in an ordered commutative monoid with zero, the
product of `f` over a finite set `s` of indices is largest when `s` is an initial segment: it is
at most the product over `range #s` (`Finset.prod_le_prod_range_card`), and for a finite sequence
`f : Fin n → R` at most the product over the indices below `#s`
(`Finset.prod_le_prod_filter_val_lt_card`). More generally, the product over `s` is at most the
product over any set `t` of the same size having, below every threshold, at least as many indices
as `s` (`Finset.prod_le_prod_of_card_filter_lt_le`). If `s`
has `n + 1` elements and is not the initial segment `range (n + 1)`, then it contains an index at
least `n + 1`, and its product is at most `(∏ i ∈ range n, f i) * f (n + 1)`
(`Finset.prod_le_prod_range_mul_of_not_subset`). For a strictly decreasing positive sequence the
right-hand side is strictly smaller than the product over `range (n + 1)`, which gives an explicit
gap between the initial segment and every other set of the same size. This is how a dominant term
is singled out among the products of `n` entries of a decreasing sequence of norms. The geometric
means of the initial segments decrease: `(∏ k ∈ range j, f k) ^ i ≤ (∏ k ∈ range i, f k) ^ j` for
`i ≤ j` (`Finset.prod_range_pow_le_prod_range_pow`).

The additive counterpart holds in any ordered additive commutative monoid, with no sign condition:
the sum of an antitone sequence over `s` is at most its sum over `range #s`
(`Finset.sum_le_sum_range_card`). Applied to the images of initial segments under a permutation `σ`
of `ℕ`, it says that the partial sums of `w ∘ σ` are at most those of an antitone `w`. Abel's
inequality then gives the **rearrangement inequality**
`∑_{n < N} w (σ n) * a n ≤ ∑_{n < N} w n * a n` against every nonnegative antitone `a`
(`Finset.sum_range_mul_comp_perm_le`). Unlike Mathlib's
rearrangement inequality `Monovary.sum_mul_comp_perm_le_sum_mul`, the permutation need not
preserve the index set `range N`. On `ℝ≥0` the nonnegativity of `a` is automatic
(`NNReal.sum_range_mul_comp_perm_le`).

For an antitone sequence `T : ℕ → ℤ` and a floor `b`, the steps `T i - max (T (i + 1)) b`,
counted when they are positive, add up to at most `T 0 - b` (`Antitone.sum_toNat_sub_max_le`):
the values `max (T i) b` telescope, and each positive step is one step of them.
-/

public section

namespace Finset

variable {R : Type*} [CommMonoidWithZero R] [Preorder R] [PosMulMono R]
  {f : ℕ → R}

/-- **Products along a count domination.** For a nonnegative antitone sequence `f`, let `s` and
`t` be finite sets of indices of the same size such that, below every threshold `k`, `s` has at
most as many indices as `t`. Then the product of `f` over `s` is at most its product over `t`. -/
theorem prod_le_prod_of_card_filter_lt_le (hf₀ : ∀ i, 0 ≤ f i) (hf : Antitone f)
    {s t : Finset ℕ} (hst : #s = #t) (h : ∀ k, #{i ∈ s | i < k} ≤ #{i ∈ t | i < k}) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  have := PosMulMono.toMulPosMono (α := R)
  induction hn : #s generalizing s t with
  | zero => rw [card_eq_zero.1 hn, card_eq_zero.1 (by omega : #t = 0)]
  | succ n ih =>
    obtain ⟨a, has, ha⟩ : ∃ a ∈ s, ∀ i ∈ s, i ≤ a :=
      ⟨s.max' (card_pos.1 (by omega)), s.max'_mem _, s.le_max'⟩
    obtain ⟨b, hbt, hb⟩ : ∃ b ∈ t, ∀ i ∈ t, i ≤ b :=
      ⟨t.max' (card_pos.1 (by omega)), t.max'_mem _, t.le_max'⟩
    -- The largest index of `s` is at least the largest index of `t`: otherwise all of `s`, but
    -- not all of `t`, lies below `b`.
    have hba : b ≤ a := by
      by_contra! hab
      have h₁ : {i ∈ s | i < b} = s := filter_true_of_mem fun i hi ↦ (ha i hi).trans_lt hab
      have h₂ : #{i ∈ t | i < b} < #t := card_lt_card (filter_ssubset.2 ⟨b, hbt, lt_irrefl b⟩)
      have := h b
      rw [h₁] at this
      omega
    have herase (k : ℕ) : #{i ∈ s.erase a | i < k} ≤ #{i ∈ t.erase b | i < k} := by
      have hk := h k
      rw [filter_erase, filter_erase]
      by_cases hak : a < k
      · have has' : a ∈ {i ∈ s | i < k} := mem_filter.2 ⟨has, hak⟩
        have hbt' : b ∈ {i ∈ t | i < k} := mem_filter.2 ⟨hbt, hba.trans_lt hak⟩
        rw [card_erase_of_mem has', card_erase_of_mem hbt']
        omega
      have has' : a ∉ {i ∈ s | i < k} := fun hm ↦ hak (mem_filter.1 hm).2
      rw [erase_eq_of_notMem has']
      by_cases hbk : b < k
      · -- All of `t`, but not all of `s`, lies below `k`.
        have h₁ : #{i ∈ s | i < k} < #s := card_lt_card (filter_ssubset.2 ⟨a, has, hak⟩)
        have h₂ : {i ∈ t | i < k} = t := filter_true_of_mem fun i hi ↦ (hb i hi).trans_lt hbk
        have hbt' : b ∈ {i ∈ t | i < k} := mem_filter.2 ⟨hbt, hbk⟩
        rw [card_erase_of_mem hbt', h₂]
        omega
      · have hbt' : b ∉ {i ∈ t | i < k} := fun hm ↦ hbk (mem_filter.1 hm).2
        rwa [erase_eq_of_notMem hbt']
    rw [← mul_prod_erase s f has, ← mul_prod_erase t f hbt]
    have hcard : #(t.erase b) = n := by rw [card_erase_of_mem hbt, ← hst, hn, Nat.add_sub_cancel]
    have hcards : #(s.erase a) = n := by rw [card_erase_of_mem has, hn, Nat.add_sub_cancel]
    have hle := ih (hcards.trans hcard.symm) herase hcards
    obtain rfl | hn0 := n.eq_zero_or_pos
    · rw [card_eq_zero.1 hcards, card_eq_zero.1 hcard, prod_empty, mul_one, mul_one]
      exact hf hba
    · exact mul_le_mul (hf hba) hle
        (prod_nonneg_of_nonempty (card_pos.1 (hcards ▸ hn0)) fun i _ ↦ hf₀ i) (hf₀ b)

/-- For a nonnegative antitone sequence `f`, the product of `f` over a finite set `s` of indices
is at most its product over the initial segment `range #s` of the same size. -/
theorem prod_le_prod_range_card (hf₀ : ∀ i, 0 ≤ f i) (hf : Antitone f) (s : Finset ℕ) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ range #s, f i := by
  refine prod_le_prod_of_card_filter_lt_le hf₀ hf (card_range _).symm fun k ↦ ?_
  have hk : {i ∈ range #s | i < k} = range (min #s k) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [hk, card_range]
  exact le_min (card_filter_le _ _)
    ((card_le_card fun i hi ↦ mem_range.2 (mem_filter.1 hi).2).trans_eq (card_range k))

/-- **The geometric means of a nonnegative antitone sequence decrease**, written without roots: for
`i ≤ j`, the `i`-th power of the product of the first `j` terms is at most the `j`-th power of the
product of the first `i` terms. -/
theorem prod_range_pow_le_prod_range_pow (hf₀ : ∀ i, 0 ≤ f i) (hf : Antitone f) {i j : ℕ}
    (hij : i ≤ j) : (∏ k ∈ range j, f k) ^ i ≤ (∏ k ∈ range i, f k) ^ j := by
  obtain rfl | hi := i.eq_zero_or_pos
  · simp
  have := PosMulMono.toMulPosMono (α := R)
  -- Nonnegativity of nonempty products replaces that of powers, which needs `0 ≤ 1`.
  have hpow {a : R} (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n) : 0 ≤ a ^ n := by
    rw [← card_range n, ← prod_const]
    exact prod_nonneg_of_nonempty (nonempty_range_iff.2 hn.ne') fun _ _ ↦ ha
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have hle : f j ^ i ≤ ∏ k ∈ range i, f k := by
      rw [← card_range i, ← prod_const, card_range]
      exact prod_le_prod_of_nonneg_of_le (fun _ _ ↦ hf₀ j) fun k hk ↦
        hf ((mem_range.1 hk).le.trans hij)
    rw [prod_range_succ, mul_pow, pow_succ]
    exact mul_le_mul ih hle (hpow (hf₀ j) hi) (hpow (prod_nonneg_of_nonempty
      (nonempty_range_iff.2 hi.ne') fun k _ ↦ hf₀ k) (hi.trans_le hij))

/-- For a finite nonnegative antitone sequence `f`, the product of `f` over a set `s` of indices is
at most its product over the initial segment of the same size. -/
theorem prod_le_prod_filter_val_lt_card {n : ℕ} {f : Fin n → R} (hf₀ : ∀ i, 0 ≤ f i)
    (hf : Antitone f) (s : Finset (Fin n)) :
    ∏ i ∈ s, f i ≤ ∏ i with i.val < #s, f i := by
  -- Extend `f` by zero to `ℕ`.
  let g : ℕ → R := fun i ↦ if h : i < n then f ⟨i, h⟩ else 0
  have hg (i : Fin n) : g i = f i := by simp [g]
  have h := prod_le_prod_range_card (f := g) (fun i ↦ by dsimp only [g]; split_ifs <;> simp [hf₀])
    (fun i j hij ↦ by
      dsimp only [g]
      split_ifs with hj hi hi
      · exact hf hij
      · omega
      · exact hf₀ _
      · exact le_rfl) (s.map Fin.valEmbedding)
  have hs : #s ≤ n := by simpa using card_le_univ s
  rw [card_map, prod_map, ← min_eq_left hs, ← TauCeti.prod_filter_val_lt_eq_prod_range] at h
  simpa [hg] using h

/-- For a nonnegative antitone sequence `f`, a set `s` of `n + 1` indices that is not contained in
the initial segment `range (n + 1)` has product at most `(∏ i ∈ range n, f i) * f (n + 1)`. -/
theorem prod_le_prod_range_mul_of_not_subset (hf₀ : ∀ i, 0 ≤ f i) (hf : Antitone f)
    {s : Finset ℕ} {n : ℕ} (hs : #s = n + 1) (hsub : ¬s ⊆ range (n + 1)) :
    ∏ i ∈ s, f i ≤ (∏ i ∈ range n, f i) * f (n + 1) := by
  have := PosMulMono.toMulPosMono (α := R)
  obtain ⟨m, hms, hm⟩ := not_subset.1 hsub
  rw [mem_range, not_lt] at hm
  rw [← mul_prod_erase s f hms, mul_comm]
  have herase := prod_le_prod_range_card hf₀ hf (s.erase m)
  rw [card_erase_of_mem hms, hs, Nat.add_sub_cancel] at herase
  obtain rfl | hn := n.eq_zero_or_pos
  · rw [card_eq_zero.1 (by rw [card_erase_of_mem hms, hs] : #(s.erase m) = 0), prod_empty,
      range_zero, prod_empty, one_mul, one_mul]
    exact hf hm
  · exact mul_le_mul herase (hf hm) (hf₀ m)
      (prod_nonneg_of_nonempty (nonempty_range_iff.2 hn.ne') fun i _ ↦ hf₀ i)

/-- For an antitone sequence `f` in an ordered additive commutative monoid, the sum of `f` over a
finite set `s` of indices is at most its sum over the initial segment `range #s` of the same size.
No sign condition on `f` is needed. -/
theorem sum_le_sum_range_card {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {f : ℕ → M} (hf : Antitone f) (s : Finset ℕ) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ range #s, f i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    -- The new largest index `a` is at least the number of smaller indices.
    have hcard : #s ≤ a := by
      simpa using card_le_card (fun i hi ↦ mem_range.2 (ha i hi) : s ⊆ range a)
    rw [sum_insert has, card_insert_of_notMem has, sum_range_succ, add_comm]
    exact add_le_add ih (hf hcard)

/-- **Rearrangement inequality for antitone sequences.** Let `w` be antitone and `a` antitone and
nonnegative. For every permutation `σ` of `ℕ`, permuting the weights does not increase the weighted
sum of the first `N` terms: `∑_{n < N} w (σ n) * a n ≤ ∑_{n < N} w n * a n`. The permutation may
move indices below `N` to indices above it. -/
theorem sum_range_mul_comp_perm_le {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    {w a : ℕ → R} (hw : Antitone w) (ha : Antitone a) (ha₀ : ∀ n, 0 ≤ a n)
    (σ : Equiv.Perm ℕ) (N : ℕ) :
    ∑ n ∈ range N, w (σ n) * a n ≤ ∑ n ∈ range N, w n * a n :=
  -- Abel's inequality with the weight `a`: the partial sums of `w ∘ σ` are at most those of `w`.
  sum_mul_le_sum_mul_of_sum_range_le
    (fun k _ ↦ by simpa using sum_le_sum_range_card hw ((range k).map σ.toEmbedding)) ha₀
    (ha.antitoneOn _)

end Finset

namespace NNReal

open Finset

/-- **Rearrangement inequality for antitone sequences in `ℝ≥0`.** For antitone `w a : ℕ → ℝ≥0` and
every permutation `σ` of `ℕ`, `∑_{n < N} w (σ n) * a n ≤ ∑_{n < N} w n * a n`. This is
`Finset.sum_range_mul_comp_perm_le` cast from `ℝ`. -/
theorem sum_range_mul_comp_perm_le {w a : ℕ → ℝ≥0} (hw : Antitone w) (ha : Antitone a)
    (σ : Equiv.Perm ℕ) (N : ℕ) :
    ∑ n ∈ range N, w (σ n) * a n ≤ ∑ n ∈ range N, w n * a n := by
  have h := Finset.sum_range_mul_comp_perm_le (w := fun n ↦ (w n : ℝ)) (a := fun n ↦ (a n : ℝ))
    (fun _ _ h ↦ NNReal.coe_le_coe.2 (hw h)) (fun _ _ h ↦ NNReal.coe_le_coe.2 (ha h))
    (fun n ↦ NNReal.coe_nonneg (a n)) σ N
  exact_mod_cast h

end NNReal

namespace Antitone

/-- For an antitone sequence `T` of integers and a floor `b`, the steps `T i - max (T (i + 1)) b`
(counted when positive) add up to at most `T 0 - b`. -/
theorem sum_toNat_sub_max_le {T : ℕ → ℤ} (hT : Antitone T) (b : ℤ) (K : ℕ) :
    ∑ i ∈ Finset.range K, (T i - max (T (i + 1)) b).toNat ≤ (T 0 - b).toNat := by
  have key : ∀ K, ∑ i ∈ Finset.range K, (T i - max (T (i + 1)) b).toNat +
      (max (T K) b - b).toNat ≤ (T 0 - b).toNat := by
    intro K
    induction K with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      omega
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have : T (K + 1) ≤ T K := hT (Nat.le_succ K)
      omega
  exact (Nat.le_add_right _ _).trans (key K)

end Antitone
