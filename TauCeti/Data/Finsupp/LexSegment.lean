/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finsupp.Order
public import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.Finsupp.Multiset

/-!
# Lex segments of monomials and their upper shadows

Monomials in the variables `σ` are exponent vectors `u : σ →₀ ℕ`, of total degree `u.degree`,
ordered lexicographically through `Lex (σ →₀ ℕ)`: the first variable at which two exponent
vectors differ decides, and the larger exponent wins, so the smallest variable in `σ` is the
largest one in the monomial order.

For bounds `e : σ → ℕ∞`, `TauCeti.boxMonomials e d` is the set of monomials of degree `d` whose
exponent of each variable `i` is below `e i` (the bound `⊤` imposes nothing); these are the
monomials that survive in `k[X] ⧸ (X i ^ e i)`. A *lex segment* of it is a finite subset that
contains, with each of its members, every lexicographically larger member of
`boxMonomials e d`. The *upper shadow* `Finset.monomialUpShadow A` of a set of monomials is the set
of all products `X i * u` with `u ∈ A`; unlike Mathlib's `Finset.upShadow`, which adds an element
to each set of a family of sets, it multiplies each monomial by a variable.

Lex segments are the extremal sets of Macaulay's theory of Hilbert functions. When there are
finitely many variables and the bounds increase along them, the upper shadow of a lex segment has
at most as many members below the bounds as that of any set of monomials of `boxMonomials e d` of
at least its size. This is the Clements–Lindström theorem,
`TauCeti.IsLexSegment.card_filter_monomialUpShadow_le`, proved in
`TauCeti.Combinatorics.Enumerative.Macaulay.ClementsLindstrom`. Macaulay's lex ideal of a
homogeneous ideal has a lex segment as its set of monomials in each degree. This file sets up the
basic theory used there: two lex segments of the same set of monomials are nested, so a lex segment
is determined by its size, and when there are finitely many monomials there is one of every size up
to their number. The main result is that the members below the bounds of the upper shadow of a lex
segment of degree `d` form a lex segment of degree `d + 1`.

## Main declarations

* `Finset.monomialUpShadow A`: the monomials `u + single i 1` with `u ∈ A`.
* `Finset.add_single_mem_filter_monomialUpShadow`: the products of a member of `A` below given
  bounds with a variable whose exponent stays below its bound are members of the upper shadow below
  the bounds.
* `TauCeti.boxMonomials e d`: the monomials of degree `d` with exponents below the bounds `e`.
* `TauCeti.add_single_mem_boxMonomials`: `boxMonomials e d` is closed under replacing a variable by
  another one whose exponent stays below its bound.
* `TauCeti.IsLexSegment e d A`: `A` is a lex segment of `boxMonomials e d`.
* `TauCeti.IsLexSegment.subset_or_subset`, `TauCeti.IsLexSegment.eq_of_card_eq`: lex segments
  are nested, and determined by their size.
* `TauCeti.exists_isLexSegment_card`: when `boxMonomials e d` is finite, there is a lex segment of
  each size up to its number of members.
* `TauCeti.IsLexSegment.filter_monomialUpShadow`: the members below the bounds `e` of the upper
  shadow of a lex segment of `boxMonomials e d` form a lex segment of `boxMonomials e (d + 1)`.
* `TauCeti.IsLexSegment.monomialUpShadow`: the case without bounds, where the whole upper shadow
  of a lex segment of the monomials of degree `d` is a lex segment.
* `Finsupp.toLex_le_toLex_tsub_single`: the lexicographic comparison behind it. Removing the
  smallest variable of `v` gives a monomial at least as large as every `u` with
  `u.degree < v.degree` and `X i * u ≤ v`.
* `Finsupp.forall_le_of_toLex_le`, `Finsupp.toLex_lt_toLex_of_forall_lt`,
  `Finsupp.toLex_le_toLex_single_degree`: lexicographic comparisons with the monomials in the
  variables from a given one on. A monomial below one in these variables is again in these
  variables, those not involving the first of them come before every monomial divisible by it, and
  the power `X s ^ k` is the largest of degree `k`.
* `Finsupp.le_of_add_single_eq_add_single`,
  `Finsupp.exists_forall_le_tsub_single_add_single_eq`: every monomial `v ≠ 0` is `X q * u` for
  exactly one pair with `q` at least every variable of `u`, namely with `q` the last variable of
  `v`.
* `Finsupp.exists_add_single_eq_and_toLex_le_add_single`: if `u ≤ v`, the degree of `u` is at
  most that of `v`, and `X z` has a smaller exponent in `v` than in `u`, then another variable of
  `v` can be exchanged for `X z` so that the result is still at least `u`.

## References

* J. Mermin, *Lexicographic ideals*, PhD thesis, Cornell University (2006), Proposition 1.2.5.
* J. Mermin and I. Peeva, *Hilbert functions and lex ideals*, J. Algebra 313 (2007), Lemma 2.7.
-/

public section

open Finset

namespace Finset

variable {σ : Type*} [DecidableEq σ] [Fintype σ]

/-- The upper shadow of a finite set `A` of monomials: all products `X i * u` with `u ∈ A`,
written additively on exponent vectors. -/
noncomputable def monomialUpShadow (A : Finset (σ →₀ ℕ)) : Finset (σ →₀ ℕ) :=
  univ.biUnion fun i ↦ A.image (· + Finsupp.single i 1)

@[simp]
theorem mem_monomialUpShadow {A : Finset (σ →₀ ℕ)} {v : σ →₀ ℕ} :
    v ∈ A.monomialUpShadow ↔ ∃ u ∈ A, ∃ i, u + Finsupp.single i 1 = v := by
  simp only [monomialUpShadow, mem_biUnion, mem_univ, true_and, mem_image]
  exact ⟨fun ⟨i, u, hu, h⟩ ↦ ⟨u, hu, i, h⟩, fun ⟨u, hu, i, h⟩ ↦ ⟨i, u, hu, h⟩⟩

theorem add_single_mem_monomialUpShadow {A : Finset (σ →₀ ℕ)} {u : σ →₀ ℕ} (hu : u ∈ A)
    (i : σ) : u + Finsupp.single i 1 ∈ A.monomialUpShadow :=
  mem_monomialUpShadow.2 ⟨u, hu, i, rfl⟩

/-- Let `u` be a member of `A` with exponents below the bounds `e`. If the exponent of `X k` in
`X k * u` is still below its bound, then `X k * u` is a member below the bounds of the upper shadow
of `A`. -/
theorem add_single_mem_filter_monomialUpShadow {A : Finset (σ →₀ ℕ)} {e : σ → ℕ∞} {u : σ →₀ ℕ}
    {k : σ} (hu : u ∈ A) (hbox : ∀ i, (u i : ℕ∞) < e i) (hk : (u k : ℕ∞) + 1 < e k) :
    u + Finsupp.single k 1 ∈ {v ∈ A.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} := by
  refine mem_filter.2 ⟨add_single_mem_monomialUpShadow hu k, fun i ↦ ?_⟩
  rcases eq_or_ne i k with rfl | hi
  · simpa using hk
  · simpa [Finsupp.single_eq_of_ne hi] using hbox i

@[simp]
theorem monomialUpShadow_empty : (∅ : Finset (σ →₀ ℕ)).monomialUpShadow = ∅ := by
  ext; simp

theorem monomialUpShadow_monotone : Monotone (monomialUpShadow (σ := σ)) := fun _ _ h _ hv ↦ by
  obtain ⟨u, hu, i, rfl⟩ := mem_monomialUpShadow.1 hv
  exact add_single_mem_monomialUpShadow (h hu) i

/-- The upper shadow of a set of monomials of degree `d` consists of monomials of degree
`d + 1`. -/
theorem degree_eq_of_mem_monomialUpShadow {A : Finset (σ →₀ ℕ)} {d : ℕ}
    (hA : ∀ u ∈ A, u.degree = d) {v : σ →₀ ℕ} (hv : v ∈ A.monomialUpShadow) :
    v.degree = d + 1 := by
  obtain ⟨u, hu, i, rfl⟩ := mem_monomialUpShadow.1 hv
  simp [hA u hu]

end Finset

namespace Finsupp

variable {σ : Type*} [LinearOrder σ]

/-- The case `q < i` of `Finsupp.toLex_le_toLex_tsub_single`, where `X i` does not occur in
`v`. -/
private theorem toLex_le_toLex_tsub_single_of_lt {u v : σ →₀ ℕ} {i q : σ}
    (hdeg : u.degree < v.degree) (hq : q ∈ v.support) (hmax : ∀ j ∈ v.support, j ≤ q)
    (hqi : q < i) (h : toLex (u + single i 1) ≤ toLex v) :
    toLex u ≤ toLex (v - single q 1) := by
  -- `X i` does not occur in `v`, so `X i * u < v`. Let `p` be the first variable at which they
  -- differ; then `p ≤ q`, and `u` agrees with `v / X q` before `p`.
  have hvi : v i = 0 := by_contra fun hne ↦ (hmax i (mem_support_iff.2 hne)).not_gt hqi
  have hlt : toLex (u + single i 1) < toLex v := by
    refine h.lt_of_ne fun heq ↦ ?_
    have := congr_arg (fun w : Lex (σ →₀ ℕ) ↦ (ofLex w : σ →₀ ℕ) i) heq
    simp [hvi] at this
  obtain ⟨p, hp, hpv⟩ := Lex.lt_iff.1 hlt
  -- `Lex.lt_iff` evaluates through `ofLex`; restate its components at `σ →₀ ℕ`.
  have hp : ∀ j < p, u j + single i 1 j = v j := hp
  have hpv : u p + single i 1 p < v p := hpv
  have hpq : p ≤ q := hmax p (mem_support_iff.2 (by omega))
  have hip : ∀ j ≤ p, single i 1 j = 0 := fun j hj ↦
    single_eq_of_ne' (ne_of_gt (lt_of_le_of_lt (hj.trans hpq) hqi))
  rw [hip p le_rfl, add_zero] at hpv
  have hagree : ∀ j < p, u j = (v - single q 1 : σ →₀ ℕ) j := fun j hj ↦ by
    have := hp j hj
    rw [hip j hj.le, add_zero] at this
    simp [this, single_eq_of_ne' (ne_of_gt (lt_of_lt_of_le hj hpq))]
  have hup : u p ≤ (v - single q 1 : σ →₀ ℕ) p := by
    rw [tsub_apply, single_apply]
    split_ifs <;> omega
  rcases hup.lt_or_eq with hup | hup
  · exact (Lex.lt_iff.2 ⟨p, hagree, hup⟩).le
  -- Equality at `p` forces `p = q`. Then `v / X q` vanishes after `q`, so it lies below `u`
  -- coordinatewise, and the degrees force equality.
  obtain rfl : p = q := hpq.eq_or_lt.resolve_right fun hpq' ↦ by
    rw [tsub_apply, single_eq_of_ne' (ne_of_gt hpq'), Nat.sub_zero] at hup
    omega
  have hle : v - single p 1 ≤ u := fun j ↦ by
    rcases lt_trichotomy j p with hj | rfl | hj
    · exact (hagree j hj).ge
    · exact hup.ge
    · have hvj : v j = 0 := by_contra fun hne ↦ (hmax j (mem_support_iff.2 hne)).not_gt hj
      simp [hvj]
  have hdeg' : u.degree ≤ (v - single p 1).degree := by
    have := degree_tsub_single_add_one (mem_support_iff.1 hq)
    omega
  exact (congr_arg toLex (hle.eq_of_not_lt fun hlt ↦ (degree_strictMono hlt).not_ge hdeg')).ge

/-- Let `q` be at least every variable occurring in `v`, so that `X q` is at most every variable of
`v` in the lexicographic order on monomials, and write `v / X q` for `v - single q 1`. If
`X i * u ≤ v` lexicographically and `u` has smaller degree than `v`, then `u ≤ v / X q`
lexicographically. When `X q` divides `v`, `v / X q` is the lexicographically largest monomial of
degree `v.degree - 1` dividing `v`, and this is what makes upper shadows of lex segments lex
segments. -/
theorem toLex_le_toLex_tsub_single {u v : σ →₀ ℕ} {i q : σ} (hdeg : u.degree < v.degree)
    (hmax : ∀ j ∈ v.support, j ≤ q) (h : toLex (u + single i 1) ≤ toLex v) :
    toLex u ≤ toLex (v - single q 1) := by
  by_cases hq : q ∈ v.support
  swap
  · -- Then `v / X q` is `v` itself, and `u ≤ X i * u ≤ v`.
    have hvq : v - single q 1 = v := by
      ext j
      by_cases hj : q = j
      · subst hj
        simp [notMem_support_iff.1 hq]
      · simp [single_eq_of_ne' hj]
    rw [hvq, ← add_zero (toLex u)]
    exact (add_le_add_right bot_le _).trans h
  rcases le_or_gt i q with hiq | hqi
  · -- `X q ≤ X i`, so `X q * u ≤ X i * u ≤ v = X q * (v / X q)`; cancel `X q`.
    refine le_of_add_le_add_right (a := toLex (single q 1)) ?_
    rw [← toLex_add, ← toLex_add, sub_add_single_one_cancel (mem_support_iff.1 hq)]
    refine le_trans ?_ h
    rw [toLex_add, toLex_add]
    exact add_le_add_right (Lex.single_le_iff.2 hiq) _
  · exact toLex_le_toLex_tsub_single_of_lt hdeg hq hmax hqi h


/-- If every variable of `u` is at least `s`, so that `X s` is at least every variable of `u` in
the lexicographic order on monomials, then so is every variable of a lexicographically smaller
monomial `v`. -/
theorem forall_le_of_toLex_le {u v : σ →₀ ℕ} {s : σ} (hs : ∀ j ∈ u.support, s ≤ j)
    (huv : toLex v ≤ toLex u) : ∀ j ∈ v.support, s ≤ j := by
  intro j hj
  by_contra! hjs
  have hu0 : ∀ i < s, u i = 0 := fun i hi ↦
    notMem_support_iff.1 fun h ↦ (hs i h).not_gt hi
  rcases huv.lt_or_eq with hlt | heq
  · obtain ⟨p, hp, hpv⟩ := Lex.lt_iff.1 hlt
    simp only [ofLex_toLex] at hp hpv
    have hsp : s ≤ p := hs p (mem_support_iff.2 (by omega))
    exact mem_support_iff.1 hj ((hp j (hjs.trans_le hsp)).trans (hu0 j hjs))
  · exact mem_support_iff.1 hj (by rw [toLex_inj.1 heq]; exact hu0 j hjs)

/-- A monomial in the variables after `s` is lexicographically smaller than every monomial
divisible by `X s`. -/
theorem toLex_lt_toLex_of_forall_lt {u v : σ →₀ ℕ} {s : σ} (hus : u s ≠ 0)
    (hv : ∀ j ∈ v.support, s < j) : toLex v < toLex u := by
  -- they first differ at the first variable `p ≤ s` of `u`, which does not occur in `v`
  have hsu : s ∈ u.support := mem_support_iff.2 hus
  have hps : u.support.min' ⟨s, hsu⟩ ≤ s := min'_le _ _ hsu
  have hv0 : ∀ i ≤ s, v i = 0 := fun i hi ↦
    notMem_support_iff.1 fun h ↦ (hv i h).not_ge hi
  refine Lex.lt_iff.2 ⟨u.support.min' ⟨s, hsu⟩, fun i hi ↦ ?_, ?_⟩ <;>
    rw [ofLex_toLex, ofLex_toLex]
  · rw [hv0 i (hi.le.trans hps), eq_comm]
    exact notMem_support_iff.1 fun h ↦ (min'_le _ _ h).not_gt hi
  · rw [hv0 _ hps]
    exact Nat.pos_of_ne_zero (mem_support_iff.1 (min'_mem _ _))

/-- `X s ^ u.degree` is lexicographically at least every monomial `u` in the variables from `s`
on. -/
theorem toLex_le_toLex_single_degree {u : σ →₀ ℕ} {s : σ} (hs : ∀ j ∈ u.support, s ≤ j) :
    toLex u ≤ toLex (single s u.degree) := by
  rcases (le_degree s u).lt_or_eq with hlt | heq
  · refine (Lex.lt_iff.2 ⟨s, fun i hi ↦ ?_, ?_⟩).le <;> rw [ofLex_toLex, ofLex_toLex]
    · rw [single_eq_of_ne hi.ne]
      exact notMem_support_iff.1 fun h ↦ (hs i h).not_gt hi
    · rwa [single_eq_same]
  · -- all of the degree of `u` sits at `s`
    have h : (single s (u s)).degree + (u.erase s).degree = u.degree := by
      rw [← map_add, single_add_erase]
    rw [degree_single, heq] at h
    have hu : single s (u s) + u.erase s = single s u.degree := by
      rw [(degree_eq_zero_iff (u.erase s)).1 (by omega), add_zero, heq]
    rw [single_add_erase] at hu
    exact (congrArg toLex hu).le

/-- Decomposition of a monomial by its last variable, uniqueness: if `q` is at least every
variable of `u`, then `q` is the last variable of `X q * u`, so every way of writing `X q * u` as
`X q' * u'` has `q' ≤ q`. -/
theorem le_of_add_single_eq_add_single {u u' : σ →₀ ℕ} {q q' : σ}
    (hu : ∀ j ∈ u.support, j ≤ q) (h : u + single q 1 = u' + single q' 1) : q' ≤ q := by
  by_contra! hlt
  have h' := DFunLike.congr_fun h q'
  simp only [add_apply, single_eq_same, single_eq_of_ne hlt.ne'] at h'
  exact hlt.not_ge (hu q' (mem_support_iff.2 (by omega)))

/-- Decomposition of a monomial by its last variable, existence: every monomial `v ≠ 0` is
`X q * (v / X q)` for a variable `q` that is at least every variable of `v / X q`. -/
theorem exists_forall_le_tsub_single_add_single_eq {v : σ →₀ ℕ} (hv : v ≠ 0) :
    ∃ q, (∀ j ∈ (v - single q 1).support, j ≤ q) ∧ v - single q 1 + single q 1 = v := by
  have hne : v.support.Nonempty := support_nonempty_iff.2 hv
  exact ⟨_, fun j hj ↦ le_max' _ _ (support_mono tsub_le_self hj),
    sub_add_single_one_cancel (mem_support_iff.1 (v.support.max'_mem hne))⟩

/-- An exchange of variables between two monomials. If `u ≤ v` lexicographically, the degree of `u`
is at most that of `v`, and `X z` has a smaller exponent in `v` than in `u`, then `v = X q * w` for
a variable `q ≠ z` such that still `u ≤ X z * w`. -/
theorem exists_add_single_eq_and_toLex_le_add_single {u v : σ →₀ ℕ} {z : σ}
    (hdeg : u.degree ≤ v.degree) (huv : toLex u ≤ toLex v) (hz : v z < u z) :
    ∃ w q, q ≠ z ∧ w + single q 1 = v ∧ toLex u ≤ toLex (w + single z 1) := by
  -- compare `u / X z ^ (v z + 1)` with `v / X z ^ v z`, which does not involve `X z`
  have hv1 : v.erase z + single z (v z) = v := erase_add_single z v
  have hu1 : u - single z (v z + 1) + single z (v z + 1) = u :=
    tsub_add_cancel_of_le (single_le_iff.2 hz)
  have hdv : (v.erase z).degree + v z = v.degree := by
    conv_rhs => rw [← hv1, map_add, degree_single]
  have hdu : (u - single z (v z + 1)).degree + (v z + 1) = u.degree := by
    conv_rhs => rw [← hu1, map_add, degree_single]
  have hne : v.erase z ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hdv
    omega
  -- exchange the last variable `X q` of `v` other than `X z`
  obtain ⟨q, hq, hqv⟩ := exists_forall_le_tsub_single_add_single_eq hne
  refine ⟨v.erase z - single q 1 + single z (v z), q, ?_, ?_, ?_⟩
  · rintro rfl
    simpa using DFunLike.congr_fun hqv q
  · rw [add_right_comm, hqv, hv1]
  · rw [add_assoc, ← single_add, ← hu1, toLex_add, toLex_add]
    refine add_le_add_left (toLex_le_toLex_tsub_single (i := z) (by omega) (fun j hj ↦ ?_) ?_) _
    · rw [← hqv] at hj
      rcases mem_union.1 (support_add hj) with hj | hj
      · exact hq j hj
      · exact (mem_singleton.1 (support_single_subset hj)).le
    · refine le_of_add_le_add_right (a := toLex (single z (v z))) ?_
      rwa [← toLex_add, ← toLex_add, add_assoc, ← single_add, add_comm 1, hu1, hv1]

end Finsupp

namespace TauCeti

variable {σ : Type*}

/-- The monomials of degree `d` whose exponent of each variable `i` is below `e i`, where the
bound `e i = ⊤` imposes nothing: the monomials that survive in `k[X] ⧸ (X i ^ e i)`. -/
def boxMonomials (e : σ → ℕ∞) (d : ℕ) : Set (σ →₀ ℕ) :=
  {u | u.degree = d ∧ ∀ i, (u i : ℕ∞) < e i}

@[simp]
theorem mem_boxMonomials {e : σ → ℕ∞} {d : ℕ} {u : σ →₀ ℕ} :
    u ∈ boxMonomials e d ↔ u.degree = d ∧ ∀ i, (u i : ℕ∞) < e i :=
  Iff.rfl

@[simp]
theorem boxMonomials_top (d : ℕ) : boxMonomials (⊤ : σ → ℕ∞) d = {u | u.degree = d} := by
  ext; simp

theorem boxMonomials_subset (e : σ → ℕ∞) (d : ℕ) : boxMonomials e d ⊆ {u | u.degree = d} :=
  fun _ hu ↦ hu.1

theorem finite_boxMonomials [Finite σ] (e : σ → ℕ∞) (d : ℕ) : (boxMonomials e d).Finite :=
  (Finsupp.finite_of_degree_eq d).subset (boxMonomials_subset e d)

/-- Replacing a variable `X j` of a member of `boxMonomials e d` by `X i` gives a member of
`boxMonomials e d` again, provided that the new exponent of `X i` is below its bound. -/
theorem add_single_mem_boxMonomials {e : σ → ℕ∞} {d : ℕ} {w : σ →₀ ℕ} {i j : σ}
    (hw : w + Finsupp.single j 1 ∈ boxMonomials e d) (hi : (w i : ℕ∞) + 1 < e i) :
    w + Finsupp.single i 1 ∈ boxMonomials e d := by
  refine ⟨by simpa using hw.1, fun k ↦ ?_⟩
  rcases eq_or_ne k i with rfl | hk
  · simpa using hi
  · refine lt_of_le_of_lt ?_ (hw.2 k)
    simp [Finsupp.single_eq_of_ne hk]

variable [LinearOrder σ]

/-- `A` is a lex segment of `boxMonomials e d`: a finite set of such monomials that contains,
with each of its members, every member of `boxMonomials e d` that is lexicographically at least
as large. -/
structure IsLexSegment (e : σ → ℕ∞) (d : ℕ) (A : Finset (σ →₀ ℕ)) : Prop where
  /-- A lex segment consists of monomials of `boxMonomials e d`. -/
  subset_boxMonomials : (A : Set (σ →₀ ℕ)) ⊆ boxMonomials e d
  /-- A lex segment contains every member of `boxMonomials e d` lexicographically at least as
  large as one of its members. -/
  mem_of_toLex_le ⦃u v : σ →₀ ℕ⦄ : u ∈ A → v ∈ boxMonomials e d → toLex u ≤ toLex v → v ∈ A

variable {e : σ → ℕ∞} {d : ℕ} {A B : Finset (σ →₀ ℕ)}

@[simp]
theorem isLexSegment_empty : IsLexSegment e d ∅ :=
  ⟨by simp, fun _ _ hu ↦ by simp at hu⟩

/-- Two lex segments of the same set of monomials are nested. -/
theorem IsLexSegment.subset_or_subset (hA : IsLexSegment e d A) (hB : IsLexSegment e d B) :
    A ⊆ B ∨ B ⊆ A := by
  by_contra! h
  obtain ⟨⟨a, haA, haB⟩, ⟨b, hbB, hbA⟩⟩ := And.intro (not_subset.1 h.1) (not_subset.1 h.2)
  rcases le_total (toLex a) (toLex b) with hab | hba
  · exact hbA (hA.mem_of_toLex_le haA (hB.subset_boxMonomials hbB) hab)
  · exact haB (hB.mem_of_toLex_le hbB (hA.subset_boxMonomials haA) hba)

theorem IsLexSegment.subset_of_card_le (hA : IsLexSegment e d A) (hB : IsLexSegment e d B)
    (h : A.card ≤ B.card) : A ⊆ B := by
  rcases hA.subset_or_subset hB with hAB | hBA
  · exact hAB
  · exact (eq_of_subset_of_card_le hBA h) ▸ subset_rfl

/-- A lex segment of `boxMonomials e d` is determined by its size. -/
theorem IsLexSegment.eq_of_card_eq (hA : IsLexSegment e d A) (hB : IsLexSegment e d B)
    (h : A.card = B.card) : A = B :=
  (hA.subset_of_card_le hB h.le).antisymm (hB.subset_of_card_le hA h.ge)

/-- There is a lex segment of `boxMonomials e d` of every size `k` up to its `Set.ncard`: the
lexicographically largest `k` of its members. When `boxMonomials e d` is finite, for instance when
`σ` is finite (`TauCeti.finite_boxMonomials`), this is its number of members; when it is infinite,
its `Set.ncard` is `0` and the statement only gives the empty lex segment. -/
theorem exists_isLexSegment_card (e : σ → ℕ∞) (d : ℕ) {k : ℕ}
    (hk : k ≤ (boxMonomials e d).ncard) : ∃ A, IsLexSegment e d A ∧ A.card = k := by
  classical
  by_cases hfin : (boxMonomials e d).Finite
  swap
  · -- An infinite set has `ncard` zero.
    rw [Set.Infinite.ncard hfin, Nat.le_zero] at hk
    exact ⟨∅, isLexSegment_empty, by simp [hk]⟩
  set M := hfin.toFinset
  have hM : (boxMonomials e d).ncard = M.card := Set.ncard_eq_toFinset_card _ hfin
  induction k with
  | zero => exact ⟨∅, isLexSegment_empty, rfl⟩
  | succ k ih =>
    obtain ⟨A, hA, rfl⟩ := ih (by omega)
    -- Add the lexicographically largest monomial not yet in `A`.
    have hne : (M \ A).Nonempty :=
      sdiff_nonempty.2 fun hMA ↦ by have := card_le_card hMA; omega
    obtain ⟨m, hm, hmax⟩ := (M \ A).exists_max_image toLex hne
    rw [mem_sdiff, Set.Finite.mem_toFinset] at hm
    refine ⟨insert m A, ⟨?_, fun u v hu hv huv ↦ ?_⟩, card_insert_of_notMem hm.2⟩
    · simpa [Set.insert_subset_iff] using ⟨hm.1, hA.subset_boxMonomials⟩
    rcases mem_insert.1 hu with rfl | hu
    · by_cases hvA : v ∈ A
      · exact mem_insert_of_mem hvA
      · have := hmax v (mem_sdiff.2 ⟨(Set.Finite.mem_toFinset _).2 hv, hvA⟩)
        rw [toLex_inj.1 (this.antisymm huv)]
        exact mem_insert_self _ _
    · exact mem_insert_of_mem (hA.mem_of_toLex_le hu hv huv)

/-- The members below the bounds `e` of the upper shadow of a lex segment of `boxMonomials e d` form
a lex segment of `boxMonomials e (d + 1)`. -/
theorem IsLexSegment.filter_monomialUpShadow [Fintype σ] (hA : IsLexSegment e d A) :
    IsLexSegment e (d + 1) {v ∈ A.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} := by
  have hdeg : ∀ u ∈ A, u.degree = d := fun u hu ↦ (hA.subset_boxMonomials hu).1
  refine ⟨fun v hv ↦ ?_, fun w v hw hv hwv ↦ ?_⟩
  · obtain ⟨hv, hve⟩ := mem_filter.1 hv
    exact ⟨degree_eq_of_mem_monomialUpShadow hdeg hv, hve⟩
  obtain ⟨u, hu, i, rfl⟩ := mem_monomialUpShadow.1 (mem_filter.1 hw).1
  refine mem_filter.2 ⟨?_, hv.2⟩
  have hvdeg : v.degree = d + 1 := hv.1
  have hv0 : v.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    simp at hvdeg
  -- `v` is `X q` times `v / X q`, where `X q` is the smallest variable occurring in `v`.
  set q := v.support.max' hv0
  have hq : q ∈ v.support := max'_mem _ _
  have hdeg' : (v - Finsupp.single q 1).degree = d := by
    have := Finsupp.degree_tsub_single_add_one (Finsupp.mem_support_iff.1 hq)
    omega
  have hbox : v - Finsupp.single q 1 ∈ boxMonomials e d :=
    ⟨hdeg', fun k ↦ lt_of_le_of_lt (by simp) (hv.2 k)⟩
  rw [← Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hq)]
  refine add_single_mem_monomialUpShadow (hA.mem_of_toLex_le hu hbox ?_) q
  exact Finsupp.toLex_le_toLex_tsub_single (by rw [hdeg u hu]; omega)
    (fun j hj ↦ le_max' _ _ hj) hwv

/-- Without bounds, the upper shadow of a lex segment of the monomials of degree `d` is a lex
segment of the monomials of degree `d + 1`. -/
theorem IsLexSegment.monomialUpShadow [Fintype σ] {L : Finset (σ →₀ ℕ)}
    (hL : IsLexSegment ⊤ d L) : IsLexSegment ⊤ (d + 1) L.monomialUpShadow := by
  simpa using hL.filter_monomialUpShadow

omit [LinearOrder σ] in
/-- In a sequence of finite sets of monomials each containing the upper shadow of the previous one,
a monomial divisible by a monomial of degree `d` in the `d`-th set belongs to the set of its own
degree. -/
theorem mem_of_monomialUpShadow_subset_of_le [DecidableEq σ] [Fintype σ]
    {L : ℕ → Finset (σ →₀ ℕ)} (hsh : ∀ d, (L d).monomialUpShadow ⊆ L (d + 1))
    {s c : σ →₀ ℕ} (hsd : s.degree = d) (hs : s ∈ L d) (hsc : s ≤ c) : c ∈ L c.degree := by
  -- Induct on the quotient `c - s`, multiplying by one variable at a time.
  have key : s + (c - s) ∈ L (d + (c - s).degree) := by
    induction c - s using Finsupp.induction_add_single_one with
    | zero => simpa using hs
    | add_single_one i t ih =>
      rw [← add_assoc, map_add, Finsupp.degree_single, ← add_assoc]
      exact hsh _ (add_single_mem_monomialUpShadow ih i)
  rwa [add_tsub_cancel_of_le hsc, ← hsd, ← map_add, add_tsub_cancel_of_le hsc] at key

end TauCeti
