/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Support, disjointness and size of function antidiagonals

`Finset.piAntidiag s n` is the finset of functions with support contained in `s` whose values sum
to `n` over `s`. Such a function therefore vanishes at every point outside `s`, and for a fixed `s`
the finsets `Finset.piAntidiag s n` are pairwise disjoint across sums `n`. For `s = univ` in a
finite type `ι` and `μ = ℕ`, the members of the antidiagonals of sums `< T` have every entry `< T`,
so there are at most `T ^ card ι` of them; this counts the Taylor coefficients of degree `< T` of a
function of `card ι` variables.

## Main results

* `Finset.piAntidiag_singleton_eq`: the compositions of `n` supported on a singleton `{i}` are
  the single function with value `n` at `i`.
* `Finset.eq_zero_of_notMem_of_mem_piAntidiag`: a member of `Finset.piAntidiag s n` vanishes off
  `s`.
* `Finset.pairwiseDisjoint_piAntidiag`, `Finset.sum_biUnion_piAntidiag`: the function antidiagonals
  over `s` are pairwise disjoint across target sums, so a sum over a union of antidiagonals is taken
  value by value.
* `Finset.sum_le_of_mem_biUnion_piAntidiag`: the members of the antidiagonals of sums `≤ T` over
  `s` have sum `≤ T` over `s`.
* `Finset.sum_filter_piAntidiag_ne_zero`, `Finset.filter_piAntidiag_ne_zero_eq_empty`: the
  functions `ι → ℕ` of sum `n` over `s` that are positive on `s` are the shifts by the indicator
  of `s` of the functions of sum `n - #s`, and there are none when `n < #s`.
* `Finset.card_piAntidiag_nat_eq_choose`: there are `(#s + n - 1).choose n` functions `ι → ℕ`
  supported in `s` with sum `n`.
* `Finset.card_filter_piAntidiag_two_le_eq_choose`,
  `Finset.card_filter_piAntidiag_two_le_le_choose`: for nonempty `s` and `2 * #s ≤ n`, exactly
  `(n - #s - 1).choose (#s - 1)` of them are at least `2` on all of `s`, and in general at most
  that many. These are the multiplicity vectors in the method of moments in which every variable
  that occurs is repeated.
* `Finset.prod_piAntidiag_univ_comp`, `Finset.sum_piAntidiag_univ_comp`,
  `Finset.card_filter_piAntidiag_univ_comp`: reindexing the functions of sum `n` along a bijection
  of the index types preserves products and sums over them, and the number of those with a given
  property.
* `Finset.card_biUnion_range_piAntidiag_le`: there are at most `T ^ card ι` multi-indices
  `α : ι → ℕ` of total degree `< T`.
* `Finset.sigmaPiAntidiagUnivEquiv`: the disjoint union of the antidiagonals
  `Finset.piAntidiag univ n` over all `n` is the type of all functions `ι → μ`, so a series over
  multi-indices can be grouped by total degree.
-/

public section

namespace Finset

variable {ι μ : Type*} [DecidableEq ι] [AddCommMonoid μ] [HasAntidiagonal μ] [DecidableEq μ]
  {s : Finset ι} {n : μ} {f : ι → μ} {i : ι}

/-- A function in `Finset.piAntidiag s n` has support contained in `s`, so it takes the value `0`
at every point outside `s`. -/
theorem eq_zero_of_notMem_of_mem_piAntidiag (hi : i ∉ s) (hf : f ∈ piAntidiag s n) : f i = 0 :=
  not_not.1 fun h ↦ hi ((mem_piAntidiag.1 hf).2 i h)

/-- The compositions of `N` supported on a singleton `{i}` are the single vector with value `N`
at `i`. -/
@[simp]
theorem piAntidiag_singleton_eq (i : ι) (N : μ) :
    piAntidiag {i} N = {Function.update (0 : ι → μ) i N} := by
  ext f
  simp only [mem_piAntidiag, sum_singleton, mem_singleton]
  constructor
  · rintro ⟨hf, hs⟩
    ext j
    by_cases hji : j = i
    · subst j; simpa using hf
    · simp only [Function.update_of_ne hji]
      exact not_ne_iff.mp (fun h ↦ hji (hs j h))
  · rintro rfl
    refine ⟨by simp, fun j hj ↦ ?_⟩
    by_contra hji
    simp [Function.update_of_ne hji] at hj

/-- Reindexing along a bijection `e : ι ≃ κ`: for every `F : (ι → μ) → M`, the product of
`F (f ∘ e)` over the functions `f : κ → μ` of sum `n` equals the product of `F g` over the functions
`g : ι → μ` of sum `n`. -/
@[to_additive /-- Reindexing along a bijection `e : ι ≃ κ`: for every `F : (ι → μ) → M`, the sum of
`F (f ∘ e)` over the functions `f : κ → μ` of sum `n` equals the sum of `F g` over the functions
`g : ι → μ` of sum `n`. -/]
theorem prod_piAntidiag_univ_comp {κ M : Type*} [DecidableEq κ] [Fintype ι] [Fintype κ]
    [CommMonoid M] (n : μ) (e : ι ≃ κ) (F : (ι → μ) → M) :
    ∏ f ∈ piAntidiag (univ : Finset κ) n, F (f ∘ e) =
      ∏ g ∈ piAntidiag (univ : Finset ι) n, F g := by
  have he (f : κ → μ) : e.symm.arrowCongr (Equiv.refl μ) f = f ∘ e := by
    ext i
    simp
  refine prod_equiv (e.symm.arrowCongr (Equiv.refl μ)) (fun f ↦ ?_) fun f _ ↦ by rw [he]
  simp [he, e.sum_comp f]

/-- Reindexing along a bijection `e : ι ≃ κ`: the functions `f : κ → μ` of sum `n` for which `f ∘ e`
has a property `p` are as many as the functions `ι → μ` of sum `n` with the property `p`. -/
theorem card_filter_piAntidiag_univ_comp {κ : Type*} [DecidableEq κ] [Fintype ι] [Fintype κ]
    (n : μ) (e : ι ≃ κ) (p : (ι → μ) → Prop) [DecidablePred p] :
    #{f ∈ piAntidiag (univ : Finset κ) n | p (f ∘ e)} =
      #{g ∈ piAntidiag (univ : Finset ι) n | p g} := by
  simpa only [card_filter] using sum_piAntidiag_univ_comp n e fun g ↦ if p g then 1 else 0

/-- The function antidiagonals `Finset.piAntidiag s n` are pairwise disjoint across sums `n`. -/
theorem pairwiseDisjoint_piAntidiag (s : Finset ι) (t : Set μ) :
    t.PairwiseDisjoint (piAntidiag s) :=
  fun _ _ _ _ hmn ↦ disjoint_left.2 fun _ hm hn ↦
    hmn ((mem_piAntidiag.1 hm).1.symm.trans (mem_piAntidiag.1 hn).1)

/-- A product over a union of function antidiagonals is taken antidiagonal by antidiagonal. -/
@[to_additive /-- A sum over a union of function antidiagonals is taken antidiagonal by
antidiagonal. -/]
theorem prod_biUnion_piAntidiag {M : Type*} [CommMonoid M] [DecidableEq (ι → μ)] (s : Finset ι)
    (t : Finset μ) (g : (ι → μ) → M) :
    ∏ f ∈ t.biUnion (piAntidiag s), g f = ∏ k ∈ t, ∏ f ∈ piAntidiag s k, g f :=
  prod_biUnion (pairwiseDisjoint_piAntidiag s (t : Set μ))

/-- A function `α : ι → ℕ` in one of the antidiagonals `piAntidiag s k`, `k ≤ T`, has sum
`∑ i ∈ s, α i ≤ T`. -/
theorem sum_le_of_mem_biUnion_piAntidiag [DecidableEq (ι → ℕ)] {T : ℕ} {α : ι → ℕ}
    (hα : α ∈ (range (T + 1)).biUnion (piAntidiag s)) : ∑ i ∈ s, α i ≤ T := by
  obtain ⟨k, hk, hαk⟩ := mem_biUnion.1 hα
  exact (mem_piAntidiag.1 hαk).1.trans_le (Nat.lt_succ_iff.1 (mem_range.1 hk))

/-- There are at most `T ^ card ι` multi-indices `α : ι → ℕ` of total degree `< T`: each of their
entries is `< T`. -/
theorem card_biUnion_range_piAntidiag_le {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ℕ) :
    #((range T).biUnion (piAntidiag (univ : Finset ι))) ≤ T ^ Fintype.card ι := by
  calc #((range T).biUnion (piAntidiag (univ : Finset ι)))
      ≤ #(Fintype.piFinset fun _ : ι ↦ range T) := by
        refine card_le_card fun α hα ↦ ?_
        obtain ⟨k, hk, hαk⟩ := mem_biUnion.1 hα
        rw [mem_range] at hk
        rw [mem_piAntidiag] at hαk
        exact Fintype.mem_piFinset.2 fun i ↦ mem_range.2 <|
          (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_lt (hαk.1 ▸ hk)
    _ = T ^ Fintype.card ι := by simp

/-- When `#s ≤ n`, the functions `w : ι → ℕ` in `piAntidiag s n` that are positive on `s` are the
shifts `w + 1_s` of the functions in `piAntidiag s (n - #s)`, where `1_s` is the indicator of `s`;
so a sum over the former is a sum over the latter. -/
theorem sum_filter_piAntidiag_ne_zero {β : Type*} [AddCommMonoid β] (s : Finset ι) {n : ℕ}
    (hn : #s ≤ n) (f : (ι → ℕ) → β) :
    ∑ w ∈ piAntidiag s n with ∀ e ∈ s, w e ≠ 0, f w =
      ∑ w ∈ piAntidiag s (n - #s), f (w + (s : Set ι).indicator 1) := by
  symm
  -- Shift by the constant weight `1` on `s`, with inverse the truncated subtraction.
  refine sum_nbij' (· + (s : Set ι).indicator 1) (fun w e ↦ w e - 1) (fun w hw ↦ ?_)
    (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun w _ ↦ rfl)
  -- The shift maps the functions of sum `n - #s` into the positive ones of sum `n`.
  · simp only [mem_piAntidiag, mem_filter, Pi.add_apply] at hw ⊢
    refine ⟨⟨?_, fun e he ↦ ?_⟩, fun e he ↦ by simp [Set.indicator_of_mem (mem_coe.2 he)]⟩
    · rw [sum_add_distrib, hw.1, sum_congr rfl fun e he ↦ Set.indicator_of_mem (mem_coe.2 he) 1]
      simp only [Pi.one_apply, sum_const, smul_eq_mul, mul_one]
      exact Nat.sub_add_cancel hn
    · by_cases hes : e ∈ s
      · exact hes
      · exact hw.2 e (by simpa [Set.indicator_of_notMem (mt mem_coe.1 hes)] using he)
  -- The truncated subtraction maps back.
  · simp only [mem_piAntidiag, mem_filter] at hw ⊢
    refine ⟨?_, fun e he ↦ hw.1.2 e (by omega)⟩
    rw [sum_tsub_distrib s fun e he ↦ Nat.one_le_iff_ne_zero.2 (hw.2 e he), hw.1.1,
      sum_const, smul_eq_mul, mul_one]
  -- Subtraction undoes the shift.
  · simp only [mem_piAntidiag] at hw
    funext e
    by_cases hes : e ∈ s
    · simp [Set.indicator_of_mem (mem_coe.2 hes)]
    · have : w e = 0 := by_contra fun h ↦ hes (hw.2 e h)
      simp [Set.indicator_of_notMem (mt mem_coe.1 hes), this]
  -- The shift undoes subtraction on the positive functions.
  · simp only [mem_piAntidiag, mem_filter] at hw
    funext e
    by_cases hes : e ∈ s
    · have := hw.2 e hes
      simp only [Pi.add_apply, Set.indicator_of_mem (mem_coe.2 hes), Pi.one_apply]
      omega
    · have : w e = 0 := by_contra fun h ↦ hes (hw.1.2 e h)
      simp [Set.indicator_of_notMem (mt mem_coe.1 hes), this]

/-- When `n < #s`, no function `w : ι → ℕ` in `piAntidiag s n` is positive on all of `s`. -/
theorem filter_piAntidiag_ne_zero_eq_empty (s : Finset ι) {n : ℕ} (hn : n < #s) :
    {w ∈ piAntidiag s n | ∀ e ∈ s, w e ≠ 0} = ∅ := by
  refine filter_eq_empty_iff.2 fun w hw hpos ↦ hn.not_ge ?_
  rw [← (mem_piAntidiag.1 hw).1, card_eq_sum_ones]
  exact sum_le_sum fun e he ↦ Nat.one_le_iff_ne_zero.2 (hpos e he)

/-- There are `(#s + n - 1).choose n` functions `ι → ℕ` supported in `s` with sum `n`. This is
`Finset.card_finsuppAntidiag_nat_eq_choose` for functions rather than finitely supported
functions. -/
theorem card_piAntidiag_nat_eq_choose (s : Finset ι) (n : ℕ) :
    #(s.piAntidiag n) = (#s + n - 1).choose n := by
  rw [← card_finsuppAntidiag_nat_eq_choose]
  -- Forgetting finite support is a bijection: a function supported in `s` is `Finsupp.onFinset s`.
  refine (card_nbij (fun f : ι →₀ ℕ ↦ ⇑f) (fun f hf ↦ ?_) DFunLike.coe_injective.injOn
    fun w hw ↦ ?_).symm
  · obtain ⟨hsum, hsupp⟩ := mem_finsuppAntidiag.1 hf
    exact mem_piAntidiag.2 ⟨hsum, fun i hi ↦ hsupp (Finsupp.mem_support_iff.2 hi)⟩
  · obtain ⟨hsum, hsupp⟩ := mem_piAntidiag.1 (mem_coe.1 hw)
    refine ⟨Finsupp.onFinset s w hsupp, mem_coe.2 (mem_finsuppAntidiag.2 ⟨?_, ?_⟩), rfl⟩
    · simpa using hsum
    · exact Finsupp.support_onFinset_subset

/-- **Compositions with parts at least two.** For nonempty `s` and `2 * #s ≤ n`, the functions
`w : ι → ℕ` in `piAntidiag s n` with `2 ≤ w e` for every `e ∈ s` number
`(n - #s - 1).choose (#s - 1)`: subtracting `2` on `s` identifies them with all the functions in
`piAntidiag s (n - 2 * #s)`. -/
theorem card_filter_piAntidiag_two_le_eq_choose (hs : s.Nonempty) {n : ℕ} (hn : 2 * #s ≤ n) :
    #{w ∈ s.piAntidiag n | ∀ e ∈ s, 2 ≤ w e} = (n - #s - 1).choose (#s - 1) := by
  have hs1 : 1 ≤ #s := hs.card_pos
  -- Subtract the indicator of `s` twice: an entry at least `2` is nonzero, and stays nonzero after
  -- subtracting `1`.
  have h1 : #{w ∈ s.piAntidiag n | ∀ e ∈ s, 2 ≤ w e} =
      ∑ w ∈ s.piAntidiag n with ∀ e ∈ s, w e ≠ 0, if ∀ e ∈ s, 2 ≤ w e then 1 else 0 := by
    rw [← card_filter, filter_filter]
    congr 1
    exact filter_congr fun w _ ↦ ⟨fun h ↦ ⟨fun e he ↦ by have := h e he; omega, h⟩, And.right⟩
  have h2 (w : ι → ℕ) : (if ∀ e ∈ s, 2 ≤ (w + (s : Set ι).indicator (1 : ι → ℕ)) e then 1 else 0) =
      if ∀ e ∈ s, w e ≠ 0 then 1 else 0 := by
    refine if_congr (forall₂_congr fun e he ↦ ?_) rfl rfl
    simp only [Pi.add_apply, Set.indicator_of_mem (mem_coe.2 he), Pi.one_apply]
    omega
  -- The first subtraction turns `2 ≤ w e` into `w e ≠ 0`; the second removes the condition.
  have hshift : #{w ∈ s.piAntidiag n | ∀ e ∈ s, 2 ≤ w e} =
      #{w ∈ s.piAntidiag (n - #s) | ∀ e ∈ s, w e ≠ 0} := by
    rw [h1, sum_filter_piAntidiag_ne_zero s (by omega), card_filter]
    exact sum_congr rfl fun w _ ↦ h2 w
  have hcount : #{w ∈ s.piAntidiag (n - #s) | ∀ e ∈ s, w e ≠ 0} = #(s.piAntidiag (n - 2 * #s)) := by
    have hsub : n - #s - #s = n - 2 * #s := by omega
    rw [card_eq_sum_ones, sum_filter_piAntidiag_ne_zero s (by omega), hsub]
    simp
  have hchoose : #s + (n - 2 * #s) - 1 = n - #s - 1 := by omega
  rw [hshift, hcount, card_piAntidiag_nat_eq_choose, hchoose]
  exact Nat.choose_symm_of_eq_add (by omega)

/-- At most `(n - #s - 1).choose (#s - 1)` functions `w : ι → ℕ` in `piAntidiag s n` satisfy
`2 ≤ w e` for every `e ∈ s`. There are exactly that many when `s` is nonempty and `2 * #s ≤ n`
(`Finset.card_filter_piAntidiag_two_le_eq_choose`), none when `n < 2 * #s`, and at most one when
`s` is empty. -/
theorem card_filter_piAntidiag_two_le_le_choose (s : Finset ι) (n : ℕ) :
    #{w ∈ s.piAntidiag n | ∀ e ∈ s, 2 ≤ w e} ≤ (n - #s - 1).choose (#s - 1) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [card_empty, Nat.zero_sub, Nat.choose_zero_right]
    refine (card_filter_le _ _).trans ?_
    rw [piAntidiag_empty]
    split_ifs <;> simp
  rcases lt_or_ge n (2 * #s) with hn | hn
  · -- Entries at least `2` on `s` sum to at least `2 * #s`.
    rw [filter_eq_empty_iff.2 fun w hw h2 ↦ hn.not_ge ?_, card_empty]
    · exact Nat.zero_le _
    rw [← (mem_piAntidiag.1 hw).1, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum h2
  · exact (card_filter_piAntidiag_two_le_eq_choose hs hn).le

/-- The disjoint union `Σ n, piAntidiag univ n` of the function antidiagonals over a finite type
`ι` is the type `ι → μ` of all functions, by forgetting the sum `n`. -/
@[expose, simps]
def sigmaPiAntidiagUnivEquiv (ι μ : Type*) [Fintype ι] [DecidableEq ι] [AddCommMonoid μ]
    [HasAntidiagonal μ] [DecidableEq μ] :
    (Σ n : μ, piAntidiag (univ : Finset ι) n) ≃ (ι → μ) where
  toFun x := x.2
  invFun f := ⟨∑ i, f i, f, mem_piAntidiag.2 ⟨rfl, fun i _ ↦ mem_univ i⟩⟩
  left_inv := by
    rintro ⟨n, f, hf⟩
    obtain ⟨rfl, -⟩ := mem_piAntidiag.1 hf
    rfl
  right_inv _ := rfl

end Finset
