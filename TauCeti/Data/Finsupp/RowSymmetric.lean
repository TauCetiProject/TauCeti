/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import TauCeti.Algebra.Order.Monoid.Units
public import TauCeti.Data.Finsupp.Prod

/-!
# Margins of arrays with rows symmetric about the diagonal

Let `a : ι × ι →₀ M` be a finitely supported array indexed by a linearly ordered additive
commutative group `ι` (for instance `ℤ`), with values in a cancellative additive commutative
monoid `M` without nonzero additive units (for instance `ℕ`). Its row margin is
`a.mapDomain Prod.fst`, whose value at `i` is `∑ k, a (i, k)`, and its column margin is
`a.mapDomain Prod.snd`, whose value at `k` is `∑ i, a (i, k)`.

Call the rows of `a` symmetric about the diagonal when `a (i, i + j) = a (i, i - j)` for all
`i` and `j`. For such an array the two margins agree only in the trivial case: either `a` is
supported on the diagonal, and then the margins are equal, or, when `M` is partially ordered with
least element `0` and strictly monotone addition, at the greatest index where the margins differ
the column margin is strictly larger. This is Property A of Ciubotaru and Harris.

The source of such arrays is the weight–monodromy theory of a lisse sheaf `L` with integer
weights on an open subcurve at a missing place `u`: if `a (i, k)` is the multiplicity of the
Frobenius weight `k` at `u` on the `i`-th graded piece of the weight filtration of `L`, then purity
of the local Weil–Deligne representation on each graded piece makes the rows symmetric about the
diagonal. The row margin is then the global weight pattern and the column margin the weight
multiplicities at `u`, and Property A compares the two; the array is supported on the diagonal
exactly when every local monodromy operator on the graded pieces vanishes.

## Main results

* `Finsupp.mapDomain_fst_eq_mapDomain_snd_iff_support_subset_diagonal`: an array with rows
  symmetric about the diagonal has equal margins exactly when it is supported on the diagonal.
  This needs no order on `M`.
* `Finsupp.support_subset_diagonal_or_exists_mapDomain_fst_lt_mapDomain_snd` (Property A): an
  array with rows symmetric about the diagonal is supported on the diagonal, or there is an index
  `i₀` above which its margins agree and at which the row margin is smaller than the column
  margin.
* `Finsupp.mapDomain_fst_le_mapDomain_snd_of_forall_lt`: for such an array, at every index above
  which the margins agree, the row margin is at most the column margin.
* `Finsupp.mapDomain_fst_lt_mapDomain_snd_of_isGreatest` (Property A, second form): at the
  greatest index where the margins of such an array differ, the column margin is larger.

## Implementation notes

The greatest discrepancy is the column index `m` greatest among the off-diagonal entries of the
support: by the symmetry of the rows, every row index of an off-diagonal entry is smaller than
`m`, so the off-diagonal part contributes nothing to the row margin from `m` on, and nothing to the
column margin above `m`, but something to the column margin at `m`.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1 (2023), Section 10.2, Property A, and Remark 10.8. The proof here
  locates the greatest discrepancy directly instead of by the downward induction used there.
-/

public section

namespace Finsupp

variable {ι M : Type*} [AddCommMonoid M] {a : ι × ι →₀ M}

variable [AddCommGroup ι] [LinearOrder ι] [IsOrderedAddMonoid ι]

/-- The off-diagonal part of an array with rows symmetric about the diagonal has rows symmetric
about the diagonal. -/
private theorem filter_ne_apply_add_eq_apply_sub (h : ∀ i j, a (i, i + j) = a (i, i - j))
    (i j : ι) :
    a.filter (fun p ↦ ¬p.1 = p.2) (i, i + j) = a.filter (fun p ↦ ¬p.1 = p.2) (i, i - j) := by
  simp [filter_apply, h i j, eq_sub_iff_add_eq]

/-- If the rows of an array without diagonal entries are symmetric about the diagonal, then every
row index of its support is smaller than some column index of its support. -/
private theorem exists_lt_snd_of_mem_support (h : ∀ i j, a (i, i + j) = a (i, i - j))
    (hd : ∀ p ∈ a.support, p.1 ≠ p.2) {p : ι × ι} (hp : p ∈ a.support) :
    ∃ q ∈ a.support, p.1 < q.2 := by
  obtain ⟨i, k⟩ := p
  rcases lt_or_gt_of_ne (hd _ hp) with hik | hki
  · exact ⟨(i, k), hp, hik⟩
  · -- The reflection `(i, i - (k - i))` of `(i, k)` through the diagonal lies to its right.
    refine ⟨(i, i - (k - i)), ?_, ?_⟩
    · rw [mem_support_iff, ← h, add_sub_cancel]
      exact mem_support_iff.mp hp
    · rw [lt_sub_iff_add_lt, add_sub_cancel]
      exact hki

/-- The off-diagonal part of an array with rows symmetric about the diagonal: if it is nonzero,
there is an index from which its row margin vanishes, above which its column margin vanishes,
and at which its column margin does not vanish. -/
private theorem exists_mapDomain_fst_eq_zero_of_ne_zero [Subsingleton (AddUnits M)]
    (h : ∀ i j, a (i, i + j) = a (i, i - j)) (hd : ∀ p ∈ a.support, p.1 ≠ p.2) (ha : a ≠ 0) :
    ∃ m, (∀ x, m ≤ x → a.mapDomain Prod.fst x = 0) ∧
      (∀ x, m < x → a.mapDomain Prod.snd x = 0) ∧ a.mapDomain Prod.snd m ≠ 0 := by
  classical
  have hs : (a.support.image Prod.snd).Nonempty := by simpa using ha
  set m := (a.support.image Prod.snd).max' hs
  have hsnd : ∀ q ∈ a.support, q.2 ≤ m := fun q hq ↦
    (a.support.image Prod.snd).le_max' _ (Finset.mem_image_of_mem _ hq)
  have hfst : ∀ q ∈ a.support, q.1 < m := fun q hq ↦ by
    obtain ⟨q', hq', hlt⟩ := exists_lt_snd_of_mem_support h hd hq
    exact hlt.trans_le (hsnd q' hq')
  refine ⟨m, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · refine mapDomain_of_notMem_image_support ?_
    rintro ⟨q, hq, rfl⟩
    exact (hfst q hq).not_ge hx
  · refine mapDomain_of_notMem_image_support ?_
    rintro ⟨q, hq, rfl⟩
    exact (hsnd q hq).not_gt hx
  · rw [← mem_support_iff, mapDomain_support_of_subsingletonAddUnits]
    exact (a.support.image Prod.snd).max'_mem hs

/-- If the rows of `a` are symmetric about the diagonal, then either `a` is supported on the
diagonal, or there is an index at which the column margin is the row margin plus a nonzero term,
and above which the margins agree. -/
private theorem support_subset_diagonal_or_exists_mapDomain_snd_eq_add
    [Subsingleton (AddUnits M)] (h : ∀ i j, a (i, i + j) = a (i, i - j)) :
    (a.support : Set (ι × ι)) ⊆ Set.diagonal ι ∨
      ∃ i₀, ∃ c ≠ 0, a.mapDomain Prod.snd i₀ = a.mapDomain Prod.fst i₀ + c ∧
        ∀ i, i₀ < i → a.mapDomain Prod.fst i = a.mapDomain Prod.snd i := by
  classical
  -- Split `a` into its diagonal part `d` and its off-diagonal part `b`.
  set d := a.filter (fun p ↦ p.1 = p.2)
  set b := a.filter (fun p ↦ ¬p.1 = p.2)
  by_cases hb : b = 0
  · exact .inl (support_subset_iff.mpr ((filter_eq_zero_iff (fun p : ι × ι ↦ ¬p.1 = p.2) a).mp hb))
  obtain ⟨m, hfst, hsnd, hm⟩ := exists_mapDomain_fst_eq_zero_of_ne_zero
    (filter_ne_apply_add_eq_apply_sub h)
    (fun p hp ↦ by simp only [support_filter, Finset.mem_filter] at hp; exact hp.2) hb
  have hdiag : d.mapDomain Prod.fst = d.mapDomain Prod.snd :=
    mapDomain_fst_eq_mapDomain_snd_of_support_subset_diagonal
      fun p hp ↦ by
        simp only [d, Finset.mem_coe, support_filter, Finset.mem_filter] at hp
        exact hp.2
  have hab : a = d + b := (filter_add_filter_not a _).symm
  refine .inr ⟨m, b.mapDomain Prod.snd m, hm, ?_, fun i hi ↦ ?_⟩
  -- Both margins of `a` are the common margin of `d` plus the corresponding margin of `b`.
  · rw [hab, mapDomain_add, mapDomain_add, add_apply, add_apply, hdiag, hfst m le_rfl, add_zero]
  · rw [hab, mapDomain_add, mapDomain_add, add_apply, add_apply, hdiag, hfst i hi.le, hsnd i hi]

/-- A finitely supported array whose rows are symmetric about the diagonal has equal row and
column margins exactly when it is supported on the diagonal. -/
theorem mapDomain_fst_eq_mapDomain_snd_iff_support_subset_diagonal
    [Subsingleton (AddUnits M)] [IsCancelAdd M]
    (h : ∀ i j, a (i, i + j) = a (i, i - j)) :
    a.mapDomain Prod.fst = a.mapDomain Prod.snd ↔ (a.support : Set (ι × ι)) ⊆ Set.diagonal ι := by
  refine ⟨fun heq ↦ ?_, mapDomain_fst_eq_mapDomain_snd_of_support_subset_diagonal⟩
  rcases support_subset_diagonal_or_exists_mapDomain_snd_eq_add h with ha | ⟨m, c, hc, hm, -⟩
  · exact ha
  · rw [← heq] at hm
    exact absurd (left_eq_add.mp hm) hc

variable [PartialOrder M] [IsBotZeroClass M] [AddLeftStrictMono M]

/-- **Property A.** If the rows of a finitely supported array `a` are symmetric about the
diagonal, then either `a` is supported on the diagonal, or there is an index `i₀` such that the
row and column margins of `a` agree at every index above `i₀`, while the row margin at `i₀` is
strictly smaller than the column margin. Such an `i₀` is the greatest index at which the margins
differ. -/
theorem support_subset_diagonal_or_exists_mapDomain_fst_lt_mapDomain_snd
    (h : ∀ i j, a (i, i + j) = a (i, i - j)) :
    (a.support : Set (ι × ι)) ⊆ Set.diagonal ι ∨
      ∃ i₀, a.mapDomain Prod.fst i₀ < a.mapDomain Prod.snd i₀ ∧
        ∀ i, i₀ < i → a.mapDomain Prod.fst i = a.mapDomain Prod.snd i := by
  have := addLeftMono_of_addLeftStrictMono M
  have := AddUnits.subsingleton_of_isBotZeroClass M
  refine (support_subset_diagonal_or_exists_mapDomain_snd_eq_add h).imp_right ?_
  rintro ⟨m, c, hc, hm, hgt⟩
  exact ⟨m, hm ▸ lt_add_of_pos_right _ (pos_iff_ne_zero.mpr hc), hgt⟩

/-- If the rows of a finitely supported array are symmetric about the diagonal, then at every
index `i₀` above which its row and column margins agree, the row margin is at most the column
margin. -/
theorem mapDomain_fst_le_mapDomain_snd_of_forall_lt (h : ∀ i j, a (i, i + j) = a (i, i - j))
    {i₀ : ι} (hi₀ : ∀ i, i₀ < i → a.mapDomain Prod.fst i = a.mapDomain Prod.snd i) :
    a.mapDomain Prod.fst i₀ ≤ a.mapDomain Prod.snd i₀ := by
  rcases support_subset_diagonal_or_exists_mapDomain_fst_lt_mapDomain_snd h with
    ha | ⟨m, hm, hgt⟩
  · rw [mapDomain_fst_eq_mapDomain_snd_of_support_subset_diagonal ha]
  rcases lt_trichotomy i₀ m with hlt | rfl | hgt'
  · exact absurd (hi₀ m hlt) hm.ne
  · exact hm.le
  · exact (hgt i₀ hgt').le

/-- **Property A**, at the greatest discrepancy. If the rows of a finitely supported array are
symmetric about the diagonal, then at the greatest index `i₀` where its row and column margins
differ, the row margin is strictly smaller than the column margin. -/
theorem mapDomain_fst_lt_mapDomain_snd_of_isGreatest (h : ∀ i j, a (i, i + j) = a (i, i - j))
    {i₀ : ι} (hi₀ : IsGreatest {i | a.mapDomain Prod.fst i ≠ a.mapDomain Prod.snd i} i₀) :
    a.mapDomain Prod.fst i₀ < a.mapDomain Prod.snd i₀ :=
  (mapDomain_fst_le_mapDomain_snd_of_forall_lt h fun _ hi ↦
    not_not.mp fun hne ↦ (hi₀.2 hne).not_gt hi).lt_of_ne hi₀.1

end Finsupp
