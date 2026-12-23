/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.LexSegment

/-!
# Strongly stable sets of monomials and Bigatti's formula

Monomials in the variables `σ` are exponent vectors `u : σ →₀ ℕ`, and the smallest variable in
`σ` is the largest one in the lexicographic order, as in `TauCeti.IsLexSegment`. For bounds
`e : σ → ℕ∞`, a monomial is *below the bounds* when its exponent of each variable `i` is below
`e i` (the bound `⊤` imposes nothing); these are the monomials that survive in
`k[X] ⧸ (X i ^ e i)`.

A finite set `A` of monomials below the bounds is *strongly stable*, or *Borel*, if replacing a
variable of one of its members by an earlier variable gives a member of `A` again, whenever the
result is below the bounds: if `X j * w ∈ A` and `i < j`, then `X i * w ∈ A` unless the exponent
of `X i` reaches `e i`. Lex segments are strongly stable. So is, in at least three variables,
every set of monomials of one degree that is compressed in each variable (Mermin–Peeva, §2), which
is how strongly stable sets enter the proof of the Clements–Lindström theorem.

The upper shadow of a strongly stable set is easy to count. Every monomial `v ≠ 1` is `X q * u`
for exactly one pair with `q` at least every variable of `u`, namely with `q` the last variable of
`v`; and when `v` is below the bounds, it lies in the upper shadow of a strongly stable set `A`
exactly when this `u` lies in `A`. Hence the members of the upper shadow below the bounds
correspond to the pairs of a variable `i` and a member `u` of `A` in the variables up to `i` for
which `X i * u` is below the bounds. This is Bigatti's formula. It reduces the comparison of the
upper shadows of two strongly stable sets to a comparison of these counts, variable by variable,
which is how the Clements–Lindström theorem is proved for a lex segment against a compressed set.

## Main declarations

* `TauCeti.IsStronglyStable e A`: `A` is a strongly stable set of monomials below the bounds `e`.
* `TauCeti.IsLexSegment.isStronglyStable`: lex segments are strongly stable.
* `TauCeti.IsStronglyStable.add_single_mem_monomialUpShadow_iff`: if `q` is at least every
  variable of `u` and the exponents of `u` of the variables before `q` are below the bounds, then
  `X q * u` lies in the upper shadow of a strongly stable set `A` if and only if `u ∈ A`.
* `TauCeti.IsStronglyStable.card_filter_monomialUpShadow`: Bigatti's formula for the number of
  members of the upper shadow of a strongly stable set that are below the bounds.

## References

* J. Mermin and I. Peeva, *Hilbert functions and lex ideals*, J. Algebra 313 (2007), Lemma 2.5
  (the formula) and the proof of Theorem 2.20.
* A. M. Bigatti, *Upper bounds for the Betti numbers of a given Hilbert function*, Comm. Algebra
  21 (1993), the formula without bounds.
* S. Eliahou and M. Kervaire, *Minimal resolutions of some monomial ideals*, J. Algebra 129
  (1990), the decomposition of a monomial by its last variable.
-/

public section

open Finset Finsupp

namespace TauCeti

section LT

variable {σ : Type*} [LT σ] {e : σ → ℕ∞}

/-- `A` is a strongly stable (or Borel) set of monomials below the bounds `e`: a finite set of
monomials whose exponent of each variable `i` is below `e i`, such that replacing a variable
`X j` of a member of `A` by an earlier variable `X i` gives a member of `A`, whenever the new
exponent of `X i` is still below `e i`. -/
structure IsStronglyStable (e : σ → ℕ∞) (A : Finset (σ →₀ ℕ)) : Prop where
  /-- The exponents of the members of a strongly stable set are below the bounds. -/
  apply_lt ⦃u : σ →₀ ℕ⦄ (hu : u ∈ A) (i : σ) : (u i : ℕ∞) < e i
  /-- If `X j * w` lies in a strongly stable set and `i < j`, then so does `X i * w`, provided
  that its exponent of `X i` is below the bound. -/
  add_single_mem ⦃w : σ →₀ ℕ⦄ ⦃i j : σ⦄ (hij : i < j) (hw : w + single j 1 ∈ A)
    (hi : (w i : ℕ∞) + 1 < e i) : w + single i 1 ∈ A

@[simp]
theorem isStronglyStable_empty : IsStronglyStable e ∅ :=
  ⟨fun _ hu ↦ by simp at hu, fun _ _ _ _ hw ↦ by simp at hw⟩

end LT

variable {σ : Type*} [LinearOrder σ] {e : σ → ℕ∞} {A : Finset (σ →₀ ℕ)}

/-- A lex segment of the monomials of degree `d` below the bounds `e` is strongly stable:
replacing a variable of a monomial by an earlier one makes it lexicographically larger. -/
theorem IsLexSegment.isStronglyStable {d : ℕ} (hA : IsLexSegment e d A) :
    IsStronglyStable e A := by
  refine ⟨fun u hu ↦ (mem_boxMonomials.1 (hA.subset_boxMonomials hu)).2,
    fun w i j hij hw hi ↦ ?_⟩
  have hbox := mem_boxMonomials.1 (hA.subset_boxMonomials hw)
  refine hA.mem_of_toLex_le hw (mem_boxMonomials.2 ⟨?_, fun k ↦ ?_⟩) ?_
  · simpa using hbox.1
  · rcases eq_or_ne k i with rfl | hk
    · simpa using hi
    · refine lt_of_le_of_lt ?_ (hbox.2 k)
      simp [single_eq_of_ne hk]
  · rw [toLex_add, toLex_add]
    exact add_le_add_right (Lex.single_le_iff.2 hij.le) _

namespace IsStronglyStable

variable [Fintype σ]

/-- Let `A` be a strongly stable set of monomials below the bounds `e`. If `q` is at least every
variable of `u`, so that `X q` is the last variable of `X q * u`, and the exponent of `u` of each
variable `i` before `q` is below `e i`, then `X q * u` lies in the upper shadow of `A` if and only
if `u` lies in `A`. Nothing is assumed at `q` itself, so `X q * u` may reach the bound there. -/
theorem add_single_mem_monomialUpShadow_iff (hA : IsStronglyStable e A) {u : σ →₀ ℕ} {q : σ}
    (hu : ∀ j ∈ u.support, j ≤ q) (hbox : ∀ i < q, (u i : ℕ∞) < e i) :
    u + single q 1 ∈ A.monomialUpShadow ↔ u ∈ A := by
  refine ⟨fun h ↦ ?_, fun h ↦ add_single_mem_monomialUpShadow h q⟩
  obtain ⟨u', hu', p, h⟩ := mem_monomialUpShadow.1 h
  rcases (le_of_add_single_eq_add_single hu h.symm).eq_or_lt with rfl | hpq
  · rwa [← add_right_cancel h]
  -- `X q` divides `u'`, and `u` is `u'` with `X q` replaced by the earlier variable `X p`
  have hq : u' q ≠ 0 := by
    have := DFunLike.congr_fun h q
    simp only [add_apply, single_eq_same, single_eq_of_ne hpq.ne'] at this
    omega
  rw [← sub_add_single_one_cancel hq, add_right_comm] at h
  obtain rfl := add_right_cancel h
  refine hA.add_single_mem hpq (by rwa [sub_add_single_one_cancel hq]) ?_
  simpa using hbox p hpq

/-- **Bigatti's formula.** The members below the bounds `e` of the upper shadow of a strongly
stable set `A` of monomials are counted variable by variable: the variable `i` contributes the
members `u` of `A` in the variables up to `i` for which `X i * u` is still below the bounds. -/
theorem card_filter_monomialUpShadow (hA : IsStronglyStable e A) :
    #{v ∈ A.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} =
      ∑ i, #{u ∈ A | (∀ j ∈ u.support, j ≤ i) ∧ (u i : ℕ∞) + 1 < e i} := by
  rw [← card_sigma]
  symm
  refine card_bij (fun x _ ↦ x.2 + single x.1 1) (fun x hx ↦ ?_) (fun x hx y hy h ↦ ?_)
    (fun v hv ↦ ?_)
  · obtain ⟨i, u⟩ := x
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hx
    refine mem_filter.2 ⟨add_single_mem_monomialUpShadow hx.1 i, fun k ↦ ?_⟩
    rcases eq_or_ne k i with rfl | hk
    · simpa using hx.2.2
    · simpa [single_eq_of_ne hk] using hA.apply_lt hx.1 k
  · obtain ⟨i, u⟩ := x
    obtain ⟨i', u'⟩ := y
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hx hy
    obtain rfl := (le_of_add_single_eq_add_single hy.2.1 h.symm).antisymm
      (le_of_add_single_eq_add_single hx.2.1 h)
    obtain rfl := add_right_cancel h
    rfl
  · rw [mem_filter] at hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      obtain ⟨u, -, i, h⟩ := mem_monomialUpShadow.1 hv.1
      simpa using DFunLike.congr_fun h i
    obtain ⟨q, hq, hvq⟩ := exists_forall_le_tsub_single_add_single_eq hv0
    rw [← hvq] at hv
    refine ⟨⟨q, v - single q 1⟩, ?_, hvq⟩
    simp only [mem_sigma, mem_univ, mem_filter, true_and]
    have hlt : ∀ i < q, ((v - single q 1 : σ →₀ ℕ) i : ℕ∞) < e i := fun i hi ↦ by
      simpa [single_eq_of_ne hi.ne] using hv.2 i
    exact ⟨(hA.add_single_mem_monomialUpShadow_iff hq hlt).1 hv.1, hq, by simpa using hv.2 q⟩

end IsStronglyStable

end TauCeti
