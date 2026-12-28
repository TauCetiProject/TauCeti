/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Reduced
import TauCeti.Algebra.BigOperators.Group.Finset.Subtype
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Subposet

/-!
# Rank-selected Möbius functions

Let `P` be a locally finite poset graded by `ℕ`, and `S` a set of natural numbers. The
*rank-selected interval* `[s, t]_S` consists of `s`, `t` and the elements `u` of `[s, t]` whose rank
`grade ℕ u - grade ℕ s` above `s` belongs to `S`. It is a poset with the induced order, and
`μ_S(s, t)` denotes its Möbius function at the pair of its end points. For the Veronese subposet
`P^(k)`, the elements of grade divisible by `k`, the Möbius function is `μ_S` for `S` the set of
multiples of `k`.

Let `P` be a binomial poset with factorial function `B`. Then `μ_S(s, t)` only depends on the length
`n` of `[s, t]`; write it as `μ_S(n)`. Its generating function satisfies
`-∑_{n ≥ 1} μ_S(n) xⁿ / B(n) = (∑_{n ≥ 1} xⁿ / B(n)) (1 + ∑_{n ∈ S, n ≥ 1} μ_S(n) xⁿ / B(n))`,
and if `S` is the set of multiples of `k`, then the last factor is the inverse of
`∑_{k ∣ n} xⁿ / B(n)`. These series are used to count permutations by their descent sets.

The number `0` plays no role in `S`, as `s` belongs to `[s, t]_S` in any case
(`TauCeti.rankSelectedMu_congr`).

## Main definitions

* `TauCeti.rankSelectedIcc s t S`: the rank-selected interval `[s, t]_S`.
* `TauCeti.rankSelectedMu K S`: the function `μ_S`, as an element of the incidence algebra.

## Main results

* `TauCeti.rankSelectedMu_eq_mu_subtype`: `μ_S(s, t)` is the value at `(s, t)` of the Möbius
  function of any subset which contains `s` and `t` and agrees with `[s, t]_S` between them.
* `TauCeti.sum_Icc_filter_rankSelectedMu`, `TauCeti.rankSelectedMu_eq_neg_sum_Ico_of_ne`: the
  recursion for `μ_S`.
* `TauCeti.sum_Icc_filter_dvd_rankSelectedMu`: the recursion for the multiples of `k`, as a
  convolution.
* `TauCeti.VeroneseSubposet.mu_eq_rankSelectedMu`: the Möbius function of a Veronese subposet.
* `TauCeti.IsBinomialPoset.isReducedFun_rankSelectedMu`: in a binomial poset, `μ_S(s, t)` only
  depends on the length of `[s, t]`.
* `TauCeti.IsBinomialPoset.one_sub_mk_rankSelectedMu_eq_mul`: the generating function of `μ_S`.
* `TauCeti.IsBinomialPoset.mk_ite_rankSelectedMu_dvd_eq_ringInverse`,
  `TauCeti.IsBinomialPoset.one_sub_mk_rankSelectedMu_dvd_eq_mul_ringInverse`: the generating
  functions for `S` the set of multiples of `k`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.19: Lemmas 3.19.1 and
  3.19.2, Corollary 3.19.3, (3.94) and (3.95).
* R. P. Stanley, *Binomial posets, Möbius inversion, and permutation enumeration*, J. Combin. Theory
  Ser. A 20 (1976), 336–356.
* The definitions are adapted from `rankSelectedInterval` and `rankSelectedMu` in
  `EnumerativeCombinatorics/Definitions.lean`, and the statements from
  `rankSelectedMu_eq_mu_rankSelectedInterval`, `rankSelectedMu_self`, `rankSelectedMu_eq_neg_sum`,
  `IsBinomialPoset.rankSelectedMu_eq_neg_sum_range`, `rankSelectedMu_eq_of_intervalLength_eq`,
  `mu_veronese_eq_rankSelectedMu`, `neg_mk_rankSelectedMu_eq_mul`,
  `one_add_mk_rankSelectedMu_eq_inv` and `neg_mk_rankSelectedMu_eq_mul_inv` in
  `EnumerativeCombinatorics/IncidenceAlgebra/RankSelectedMoebius.lean`, all in the namespace
  `EnumerativeCombinatorics`, of `AxiomMath/EnumerativeCombinatorics` (Colin Defant, Apache-2.0),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. The proofs of the recursions and of the
  dependence on the length follow that file; those of the generating functions work in the reduced
  incidence algebra instead.
-/

public section

open Finset PowerSeries IncidenceAlgebra
open scoped Ring

namespace TauCeti

section GradeOrder

variable {P : Type*} [PartialOrder P] [GradeOrder ℕ P]

/-! ### Rank-selected intervals -/

/-- The *rank-selected interval* `[s, t]_S` of a poset graded by `ℕ`: the elements `u` of `[s, t]`
which are `s`, or `t`, or whose rank `grade ℕ u - grade ℕ s` above `s` belongs to `S`. -/
def rankSelectedIcc (s t : P) (S : Set ℕ) : Set P :=
  {u ∈ Set.Icc s t | u = s ∨ u = t ∨ grade ℕ u - grade ℕ s ∈ S}

variable {s t u : P} {S : Set ℕ}

/-- The elements of the rank-selected interval `[s, t]_S`. -/
@[simp]
theorem mem_rankSelectedIcc :
    u ∈ rankSelectedIcc s t S ↔ (s ≤ u ∧ u ≤ t) ∧ (u = s ∨ u = t ∨ grade ℕ u - grade ℕ s ∈ S) :=
  Iff.rfl

/-- The lower end point `s` belongs to `[s, t]_S` exactly when `s ≤ t`. -/
theorem left_mem_rankSelectedIcc : s ∈ rankSelectedIcc s t S ↔ s ≤ t := by
  simp

/-- The upper end point `t` belongs to `[s, t]_S` exactly when `s ≤ t`. -/
theorem right_mem_rankSelectedIcc : t ∈ rankSelectedIcc s t S ↔ s ≤ t := by
  simp

/-- The rank-selected interval `[s, t]_S` only depends on the nonzero elements of `S`. -/
theorem rankSelectedIcc_congr {S T : Set ℕ} (h : ∀ n ≠ 0, n ∈ S ↔ n ∈ T) (s t : P) :
    rankSelectedIcc s t S = rankSelectedIcc s t T := by
  ext u
  simp only [mem_rankSelectedIcc]
  refine and_congr_right fun hu ↦ or_congr_right' fun hne ↦ or_congr_right ?_
  exact h _ (mt hu.1.grade_sub_grade_eq_zero_iff.1 (Ne.symm hne))

/-- Adding `0` to `S` does not change `[s, t]_S`. -/
@[simp]
theorem rankSelectedIcc_insert_zero (s t : P) (S : Set ℕ) :
    rankSelectedIcc s t (insert 0 S) = rankSelectedIcc s t S :=
  rankSelectedIcc_congr (fun n hn ↦ by simp [hn]) s t

/-- If all ranks are selected, then `[s, t]_S` is the interval `[s, t]`. -/
@[simp]
theorem rankSelectedIcc_univ (s t : P) : rankSelectedIcc s t Set.univ = Set.Icc s t := by
  ext u
  simp

/-- If no rank is selected, then `[s, t]_S` consists of `s` and `t`. -/
theorem rankSelectedIcc_empty (hst : s ≤ t) : rankSelectedIcc s t ∅ = {s, t} := by
  ext u
  simp only [mem_rankSelectedIcc, Set.mem_empty_iff_false, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff, and_iff_right_iff_imp]
  rintro (rfl | rfl)
  exacts [⟨le_rfl, hst⟩, ⟨hst, le_rfl⟩]

/-- The rank-selected interval `[s, s]_S` consists of `s`. -/
@[simp]
theorem rankSelectedIcc_self (s : P) (S : Set ℕ) : rankSelectedIcc s s S = {s} := by
  ext u
  simp only [mem_rankSelectedIcc, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1.2.antisymm h.1.1, by rintro rfl; simp⟩

variable [LocallyFiniteOrder P]

/-! ### The rank-selected Möbius function -/

section AddCommGroup

variable (K : Type*) [AddCommGroup K] [One K]

open scoped Classical in
/-- The *rank-selected Möbius function* `μ_S` with values in `K`: for `s ≤ t`, the value `μ_S(s, t)`
is that of the Möbius function of the rank-selected interval `[s, t]_S` at its end points `s` and
`t`. -/
noncomputable def rankSelectedMu (S : Set ℕ) : IncidenceAlgebra K P where
  toFun s t :=
    if hst : s ≤ t then
      letI : LocallyFiniteOrder (rankSelectedIcc s t S) :=
        Subtype.instLocallyFiniteOrder (· ∈ rankSelectedIcc s t S)
      mu K (⟨s, left_mem_rankSelectedIcc.2 hst⟩ : rankSelectedIcc s t S)
        ⟨t, right_mem_rankSelectedIcc.2 hst⟩
    else 0
  eq_zero_of_not_le' _ _ hst := dite_eq_right hst

variable {K}

/-- The value `μ_S(s, t)` is the Möbius function of `[s, t]_S` at its end points. -/
theorem rankSelectedMu_apply [LocallyFiniteOrder (rankSelectedIcc s t S)]
    [DecidableEq (rankSelectedIcc s t S)] (hst : s ≤ t) :
    rankSelectedMu K S s t = mu K (⟨s, left_mem_rankSelectedIcc.2 hst⟩ : rankSelectedIcc s t S)
      ⟨t, right_mem_rankSelectedIcc.2 hst⟩ := by
  classical
  exact (dite_eq_left hst).trans (mu_subtype_congr _ _ _ _ fun _ _ _ ↦ Iff.rfl)

/-- Let `Q = {x // q x}` be a subset of `P` which contains `s` and `t` and whose elements strictly
between `s` and `t` are those with rank above `s` in `S`. Then `μ_S(s, t)` is the value at `(s, t)`
of the Möbius function of `Q`. -/
theorem rankSelectedMu_eq_mu_subtype {q : P → Prop} [LocallyFiniteOrder (Subtype q)]
    [DecidableEq (Subtype q)] (hs : q s) (ht : q t)
    (h : ∀ x, s < x → x < t → (q x ↔ grade ℕ x - grade ℕ s ∈ S)) :
    rankSelectedMu K S s t = mu K (⟨s, hs⟩ : Subtype q) ⟨t, ht⟩ := by
  classical
  by_cases hst : s ≤ t
  · rw [rankSelectedMu_apply hst]
    refine mu_subtype_congr _ _ _ _ fun x hsx hxt ↦ ?_
    obtain rfl | hsx' := hsx.eq_or_lt
    · simp [hs, hst]
    obtain rfl | hxt' := hxt.eq_or_lt
    · simp [ht, hst]
    simp [hsx, hxt, hsx'.ne', hxt'.ne, h x hsx' hxt']
  · rw [apply_eq_zero_of_not_le hst, apply_eq_zero_of_not_le (mt Subtype.coe_le_coe.2 hst)]

/-- The function `μ_S` only depends on the nonzero elements of `S`. -/
theorem rankSelectedMu_congr {S T : Set ℕ} (h : ∀ n ≠ 0, n ∈ S ↔ n ∈ T) :
    (rankSelectedMu K S : IncidenceAlgebra K P) = rankSelectedMu K T := by
  classical
  ext s t hst
  rw [rankSelectedMu_apply (S := T) hst]
  refine rankSelectedMu_eq_mu_subtype _ _ fun x hsx hxt ↦ ?_
  simp [hsx.le, hxt.le, hsx.ne', hxt.ne, h _ (Nat.sub_pos_of_lt (grade_strictMono hsx)).ne']

/-- Adding `0` to `S` does not change `μ_S`. -/
@[simp]
theorem rankSelectedMu_insert_zero (S : Set ℕ) :
    (rankSelectedMu K (insert 0 S) : IncidenceAlgebra K P) = rankSelectedMu K S :=
  rankSelectedMu_congr fun n hn ↦ by simp [hn]

/-- If all ranks are selected, then `μ_S` is the Möbius function of `P`. -/
@[simp]
theorem rankSelectedMu_univ [DecidableEq P] :
    (rankSelectedMu K Set.univ : IncidenceAlgebra K P) = mu K := by
  classical
  ext s t -
  rw [rankSelectedMu_eq_mu_subtype (q := (· ∈ (Set.univ : Set P))) (Set.mem_univ s) (Set.mem_univ t)
    (by simp)]
  exact mu_subtype (s := Set.univ) _ _

/-- The value of `μ_S` on an interval with one element is `1`. -/
@[simp]
theorem rankSelectedMu_self (S : Set ℕ) (s : P) : rankSelectedMu K S s s = 1 := by
  classical
  rw [rankSelectedMu_apply le_rfl, mu_self]

/-- The values `μ_S(s, u)` for `u` in the rank-selected interval `[s, t]_S` sum to `1` if `s = t`,
and to `0` otherwise. -/
theorem sum_Icc_filter_rankSelectedMu [DecidableEq P] (S : Set ℕ) (s t : P)
    [DecidablePred (· ∈ rankSelectedIcc s t S)] :
    ∑ u ∈ Icc s t with u ∈ rankSelectedIcc s t S, rankSelectedMu K S s u =
      if s = t then 1 else 0 := by
  classical
  by_cases hst : s ≤ t
  swap
  · simp [Icc_eq_empty hst, mt le_of_eq hst]
  rw [← sum_Icc_subtype (p := (· ∈ rankSelectedIcc s t S)) ⟨s, left_mem_rankSelectedIcc.2 hst⟩
    ⟨t, right_mem_rankSelectedIcc.2 hst⟩]
  have hsum := sum_Icc_mu_right (𝕜 := K) (⟨s, left_mem_rankSelectedIcc.2 hst⟩ :
    rankSelectedIcc s t S) ⟨t, right_mem_rankSelectedIcc.2 hst⟩
  rw [if_congr Subtype.mk_eq_mk rfl rfl] at hsum
  rw [← hsum]
  refine sum_congr rfl fun u _ ↦ rankSelectedMu_eq_mu_subtype _ u.property fun x hsx hxu ↦ ?_
  have hxt : x < t := hxu.trans_le u.property.1.2
  simp [hsx.le, hxt.le, hsx.ne', hxt.ne]

/-- The recursion for `μ_S`: for `s ≠ t`, the value `μ_S(s, t)` is minus the sum of `μ_S(s, u)` over
the elements `u ≠ t` of the rank-selected interval `[s, t]_S`. -/
theorem rankSelectedMu_eq_neg_sum_Ico_of_ne [DecidableEq P] (S : Set ℕ) [DecidablePred (· ∈ S)]
    (hst : s ≠ t) :
    rankSelectedMu K S s t =
      -∑ u ∈ Ico s t with u = s ∨ grade ℕ u - grade ℕ s ∈ S, rankSelectedMu K S s u := by
  classical
  by_cases hle : s ≤ t
  swap
  · simp [apply_eq_zero_of_not_le hle, Ico_eq_empty (mt le_of_lt hle)]
  have hsum := sum_Icc_filter_rankSelectedMu (K := K) S s t
  rw [ite_eq_right hst, Icc_eq_cons_Ico hle, filter_cons,
    ite_eq_left (right_mem_rankSelectedIcc.2 hle), sum_cons] at hsum
  rw [eq_neg_of_add_eq_zero_left hsum]
  refine congrArg _ (sum_congr (filter_congr fun u hu ↦ ?_) fun _ _ ↦ rfl)
  obtain ⟨hsu, hut⟩ := mem_Ico.1 hu
  simp [hsu, hut.le, hut.ne]

/-- If no rank is selected, then `μ_S(s, t) = -1` for `s < t`: the only elements of `[s, t]_S` are
`s` and `t`. -/
@[simp]
theorem rankSelectedMu_empty_of_lt (hst : s < t) : rankSelectedMu K ∅ s t = -1 := by
  classical
  rw [rankSelectedMu_eq_neg_sum_Ico_of_ne ∅ hst.ne]
  simp [sum_filter, hst]

/-- Let `S` be the set of multiples of `k`. The values `μ_S(s, u)`, for the elements `u` of `[s, t]`
such that `k` divides the lengths of both `[s, u]` and `[u, t]`, sum to `1` if `s = t`, and to `0`
otherwise. -/
theorem sum_Icc_filter_dvd_rankSelectedMu [DecidableEq P] (k : ℕ) (s t : P) :
    ∑ u ∈ Icc s t with k ∣ grade ℕ u - grade ℕ s ∧ k ∣ grade ℕ t - grade ℕ u,
      rankSelectedMu K {n | k ∣ n} s u = if s = t then 1 else 0 := by
  classical
  have hadd {u : P} (hu : u ∈ Icc s t) :
      grade ℕ u - grade ℕ s + (grade ℕ t - grade ℕ u) = grade ℕ t - grade ℕ s := by
    rw [add_comm]
    exact tsub_add_tsub_cancel (grade_mono (mem_Icc.1 hu).2) (grade_mono (mem_Icc.1 hu).1)
  by_cases hk : k ∣ grade ℕ t - grade ℕ s
  · rw [← sum_Icc_filter_rankSelectedMu {n | k ∣ n}]
    refine sum_congr (filter_congr fun u hu ↦ ?_) fun _ _ ↦ rfl
    rw [and_iff_left_of_imp fun hu' ↦ (Nat.dvd_add_right hu').1 (hadd hu ▸ hk),
      mem_rankSelectedIcc, and_iff_right (mem_Icc.1 hu), Set.mem_ofPred_eq]
    exact ⟨fun h ↦ .inr (.inr h), by rintro (rfl | rfl | h) <;> simp [*]⟩
  · rw [filter_false_of_mem fun u hu h ↦ hk (hadd hu ▸ dvd_add h.1 h.2), sum_empty, ite_eq_right]
    rintro rfl
    simp at hk

variable {L F : Type*} [AddCommGroup L] [One L] [FunLike F K L] [AddMonoidHomClass F K L]

/-- An additive map preserving `1` carries `μ_S` with values in `K` to `μ_S` with values in `L`. -/
@[simp]
theorem map_rankSelectedMu (f : F) (hf : f 1 = 1) (S : Set ℕ) (s t : P) :
    f (rankSelectedMu K S s t) = rankSelectedMu L S s t := by
  classical
  by_cases hst : s ≤ t
  · rw [rankSelectedMu_apply hst, rankSelectedMu_apply hst, map_mu f hf]
  · simp [apply_eq_zero_of_not_le hst]

/-- The Möbius function of the Veronese subposet `P^(k)`, the elements of `P` of grade divisible by
`k`, is the restriction of `μ_S` for `S` the set of multiples of `k`. -/
theorem VeroneseSubposet.mu_eq_rankSelectedMu {k : ℕ} [LocallyFiniteOrder (VeroneseSubposet P k)]
    [DecidableEq (VeroneseSubposet P k)] (s t : VeroneseSubposet P k) :
    mu K s t = rankSelectedMu K {n | k ∣ n} (s : P) t :=
  (rankSelectedMu_eq_mu_subtype (q := fun x : P ↦ k ∣ grade ℕ x) s.property t.property
    fun _ hsx _ ↦ (Nat.dvd_sub_iff_left (grade_mono hsx.le) s.property).symm).symm

end AddCommGroup

end GradeOrder

/-! ### Rank-selected Möbius functions of binomial posets -/

namespace IsBinomialPoset

variable {P : Type*} [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P] [GradeMinOrder ℕ P]
  {B : ℕ → ℕ} {K : Type*}

/-- The recursion for `μ_S` in a binomial poset: let `[s, t]` be an interval of length `n > 0`. If
`μ_S(s, u)` has the value `a i` for all `u < t` in `[s, t]` of rank `i` above `s`, then `μ_S(s, t)`
is minus the sum of `B n / (B i * B (n - i)) • a i` over the `i < n` with `i = 0` or `i ∈ S`. -/
theorem rankSelectedMu_eq_neg_sum_range (h : IsBinomialPoset P B) [AddCommGroup K] [One K]
    (S : Set ℕ) [DecidablePred (· ∈ S)] {a : ℕ → K} {s t : P} (hst : s < t)
    (ha : ∀ u, s ≤ u → u < t → rankSelectedMu K S s u = a (grade ℕ u - grade ℕ s)) :
    rankSelectedMu K S s t = -∑ i ∈ range (grade ℕ t - grade ℕ s) with i = 0 ∨ i ∈ S,
      (B (grade ℕ t - grade ℕ s) / (B i * B (grade ℕ t - grade ℕ s - i))) • a i := by
  classical
  have hsum := h.sum_Ico_eq_sum_range (fun i ↦ if i = 0 ∨ i ∈ S then a i else 0) hst.le
  simp only [smul_ite, smul_zero] at hsum
  rw [rankSelectedMu_eq_neg_sum_Ico_of_ne S hst.ne, neg_inj, sum_filter, sum_filter, ← hsum]
  refine sum_congr rfl fun u hu ↦ ?_
  obtain ⟨hsu, hut⟩ := mem_Ico.1 hu
  simp only [hsu.grade_sub_grade_eq_zero_iff, ha u hsu hut, eq_comm]

/-- In a binomial poset, `μ_S(s, t)` only depends on the length of `[s, t]`. -/
theorem isReducedFun_rankSelectedMu (h : IsBinomialPoset P B) [AddCommGroup K] [One K]
    (S : Set ℕ) : (rankSelectedMu K S : IncidenceAlgebra K P).IsReducedFun := by
  classical
  choose c hc using h.exists_grade_eq
  refine isReducedFun_iff_exists.2 ⟨fun n ↦ rankSelectedMu K S ⊥ (c n), fun s t hst ↦ ?_⟩
  beta_reduce
  have hc' (n : ℕ) : grade ℕ (c n) - grade ℕ (⊥ : P) = n := by simp [hc]
  induction hn : grade ℕ t - grade ℕ s using Nat.strong_induction_on generalizing s t with
  | _ n ih =>
  obtain rfl | hpos := n.eq_zero_or_pos
  · rw [← hst.grade_sub_grade_eq_zero_iff.1 hn,
      ← (bot_le.grade_sub_grade_eq_zero_iff).1 (hc' 0), rankSelectedMu_self, rankSelectedMu_self]
  have key {x y : P} (hxy : x ≤ y) (hl : grade ℕ y - grade ℕ x = n) :=
    h.rankSelectedMu_eq_neg_sum_range (K := K) S (a := fun n ↦ rankSelectedMu K S ⊥ (c n))
      (hxy.lt_of_ne fun he ↦ (hl ▸ hpos).ne' (hxy.grade_sub_grade_eq_zero_iff.2 he))
      fun u hxu huy ↦ ih _ (hl ▸ Nat.sub_lt_sub_right (grade_mono hxu) (grade_strictMono huy))
        _ _ hxu rfl
  rw [key hst hn, key bot_le (hc' n), hn, hc' n]

section PowerSeries

variable [CommRing K] [Algebra ℚ K] {m : ℕ → K}

/-- **The generating function of a rank-selected Möbius function** (Stanley, Lemma 3.19.1). In a
binomial poset with factorial function `B`, let `m n` be the value of `μ_S` on the intervals of
length `n`. As `B 0 = m 0 = 1`, the statement reads
`-∑ n ≥ 1, m n / B n * X ^ n = (∑ n ≥ 1, X ^ n / B n) * (1 + ∑ n ∈ S \ {0}, m n / B n * X ^ n)`. -/
theorem one_sub_mk_rankSelectedMu_eq_mul (h : IsBinomialPoset P B) (S : Set ℕ)
    [DecidablePred (· ∈ S)]
    (hm : ∀ s t : P, s ≤ t → rankSelectedMu K S s t = m (grade ℕ t - grade ℕ s)) :
    1 - (PowerSeries.mk fun n ↦ (B n : ℚ)⁻¹ • m n) =
      ((PowerSeries.mk fun n ↦ algebraMap ℚ K (B n : ℚ)⁻¹) - 1) *
        PowerSeries.mk fun n ↦ if n = 0 ∨ n ∈ S then (B n : ℚ)⁻¹ • m n else 0 := by
  classical
  have hm0 : m 0 = 1 := by simpa using (hm ⊥ ⊥ le_rfl).symm
  -- The three power series, in the form `∑ n, a n / B n * X ^ n`.
  have hleft : 1 - (PowerSeries.mk fun n ↦ (B n : ℚ)⁻¹ • m n) =
      .mk fun n ↦ (B n : ℚ)⁻¹ • if n = 0 then 0 else -m n := by
    rw [h.one_eq_mk_smul]
    ext n
    obtain rfl | hn := eq_or_ne n 0 <;> simp [*]
  have hzeta : (PowerSeries.mk fun n ↦ algebraMap ℚ K (B n : ℚ)⁻¹) - 1 =
      .mk fun n ↦ (B n : ℚ)⁻¹ • if n = 0 then 0 else 1 := by
    rw [h.one_eq_mk_smul]
    ext n
    obtain rfl | hn := eq_or_ne n 0 <;> simp [*, Algebra.algebraMap_eq_smul_one]
  have hsel : (PowerSeries.mk fun n ↦ if n = 0 ∨ n ∈ S then (B n : ℚ)⁻¹ • m n else 0) =
      .mk fun n ↦ (B n : ℚ)⁻¹ • if n = 0 ∨ n ∈ S then m n else 0 := by
    simp only [smul_ite, smul_zero]
  rw [mul_comm, hleft, hzeta, hsel]
  refine (h.mk_smul_mul_mk_smul fun s t hst ↦ ?_).symm
  obtain rfl | hne := eq_or_ne s t
  · simp
  rw [Icc_eq_cons_Ico hst, sum_cons, ite_eq_right (mt hst.grade_sub_grade_eq_zero_iff.1 hne),
    ← hm s t hst, rankSelectedMu_eq_neg_sum_Ico_of_ne S hne, neg_neg, sum_filter]
  simp only [Nat.sub_self, ite_true, mul_zero, zero_add]
  refine sum_congr rfl fun u hu ↦ ?_
  obtain ⟨hsu, hut⟩ := mem_Ico.1 hu
  rw [ite_eq_right (Nat.sub_pos_of_lt (grade_strictMono hut)).ne', mul_one, hm s u hsu]
  simp only [hsu.grade_sub_grade_eq_zero_iff, eq_comm]

/-- **Selecting the multiples of `k`** (Stanley, Lemma 3.19.2). In a binomial poset with factorial
function `B`, let `m n` be the value on the intervals of length `n` of `μ_S`, for `S` the set of
multiples of `k`. Then `∑ m n / B n * X ^ n`, over the multiples `n` of `k`, is the inverse of the
sum `∑ X ^ n / B n` over the same `n`. -/
theorem mk_ite_rankSelectedMu_dvd_eq_ringInverse (h : IsBinomialPoset P B) (k : ℕ)
    (hm : ∀ s t : P, s ≤ t → rankSelectedMu K {n | k ∣ n} s t = m (grade ℕ t - grade ℕ s)) :
    (PowerSeries.mk fun n ↦ if k ∣ n then (B n : ℚ)⁻¹ • m n else 0) =
      (PowerSeries.mk fun n ↦ if k ∣ n then algebraMap ℚ K (B n : ℚ)⁻¹ else 0)⁻¹ʳ := by
  classical
  have hmul : (PowerSeries.mk fun n ↦ if k ∣ n then (B n : ℚ)⁻¹ • m n else 0) *
      (PowerSeries.mk fun n ↦ if k ∣ n then algebraMap ℚ K (B n : ℚ)⁻¹ else 0) = 1 := by
    rw [h.one_eq_mk_smul]
    simp only [Algebra.algebraMap_eq_smul_one, ← smul_ite_zero]
    refine h.mk_smul_mul_mk_smul fun s t hst ↦ ?_
    rw [if_congr hst.grade_sub_grade_eq_zero_iff rfl rfl, ← sum_Icc_filter_dvd_rankSelectedMu k,
      sum_filter]
    refine sum_congr rfl fun u hu ↦ ?_
    rw [hm s u (mem_Icc.1 hu).1, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  simpa using (Ring.eq_mul_inverse_iff_mul_eq _ 1 _ (.of_mul_eq_one_right _ hmul)).2 hmul

/-- **The generating function for the multiples of `k`** (Stanley, Corollary 3.19.3). In a binomial
poset with factorial function `B`, let `m n` be the value on the intervals of length `n` of `μ_S`,
for `S` the set of multiples of `k`. As `B 0 = m 0 = 1`, the statement reads
`-∑ n ≥ 1, m n / B n * X ^ n = (∑ n ≥ 1, X ^ n / B n) * (∑ k ∣ n, X ^ n / B n)⁻¹`. -/
theorem one_sub_mk_rankSelectedMu_dvd_eq_mul_ringInverse (h : IsBinomialPoset P B) (k : ℕ)
    (hm : ∀ s t : P, s ≤ t → rankSelectedMu K {n | k ∣ n} s t = m (grade ℕ t - grade ℕ s)) :
    1 - (PowerSeries.mk fun n ↦ (B n : ℚ)⁻¹ • m n) =
      ((PowerSeries.mk fun n ↦ algebraMap ℚ K (B n : ℚ)⁻¹) - 1) *
        (PowerSeries.mk fun n ↦ if k ∣ n then algebraMap ℚ K (B n : ℚ)⁻¹ else 0)⁻¹ʳ := by
  rw [h.one_sub_mk_rankSelectedMu_eq_mul _ hm, ← h.mk_ite_rankSelectedMu_dvd_eq_ringInverse k hm]
  have hdvd (n : ℕ) : n = 0 ∨ n ∈ {n | k ∣ n} ↔ k ∣ n :=
    or_iff_right_of_imp fun hn ↦ hn ▸ dvd_zero k
  simp only [hdvd]

end PowerSeries

end IsBinomialPoset

end TauCeti
