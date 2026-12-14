/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Data.Finsupp.Basic

/-!
# Margins of arrays with rows symmetric about the diagonal

Let `a : ι × ι →₀ M` be a finitely supported array indexed by a linearly ordered additive
commutative group `ι` (for instance `ℤ`), with values in a canonically ordered cancellative
additive monoid `M` (for instance `ℕ`). Its row margin is `a.mapDomain Prod.fst`, whose value at
`i` is `∑ k, a (i, k)`, and its column margin is `a.mapDomain Prod.snd`, whose value at `k` is
`∑ i, a (i, k)`.

Call the rows of `a` symmetric about the diagonal when `a (i, i + j) = a (i, i - j)` for all
`i` and `j`. For such an array the two margins agree only in the trivial case: either `a` is
supported on the diagonal, and then the margins are equal, or at the greatest index where the
margins differ the column margin is strictly larger. This is Property A of Ciubotaru and Harris.

The source of such arrays is the weight–monodromy theory of a lisse sheaf `L` with integer
weights on an open subcurve at a missing place `u`: if `a (i, k)` is the multiplicity of the
Frobenius weight `k` at `u` on the `i`-th graded piece of the weight filtration of `L`, then purity
of the local Weil–Deligne representation on each graded piece makes the rows symmetric about the
diagonal. The row margin is then the global weight pattern and the column margin the weight
multiplicities at `u`, and Property A compares the two; the array is supported on the diagonal
exactly when every local monodromy operator on the graded pieces vanishes.

## Main results

* `Finsupp.mapDomain_fst_eq_mapDomain_snd_of_support_subset_diagonal`: an array supported on the
  diagonal has equal row and column margins.
* `Finsupp.support_subset_diagonal_or_exists_mapDomain_fst_lt_mapDomain_snd` (Property A): an
  array with rows symmetric about the diagonal is supported on the diagonal, or there is an index
  `i₀` above which its margins agree and at which the row margin is smaller than the column
  margin.
* `Finsupp.mapDomain_fst_apply_le_mapDomain_snd_apply`: for such an array, at every index above
  which the margins agree, the row margin is at most the column margin.
* `Finsupp.mapDomain_fst_eq_mapDomain_snd_iff`: such an array has equal margins exactly when it is
  supported on the diagonal.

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

/-- An array supported on the diagonal has equal row and column margins. -/
theorem mapDomain_fst_eq_mapDomain_snd_of_support_subset_diagonal
    (ha : (a.support : Set (ι × ι)) ⊆ Set.diagonal ι) :
    a.mapDomain Prod.fst = a.mapDomain Prod.snd :=
  mapDomain_congr rfl fun _ hp ↦ ha hp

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

variable [PartialOrder M] [CanonicallyOrderedAdd M]

/-- The off-diagonal part of an array with rows symmetric about the diagonal: if it is nonzero,
there is an index from which its row margin vanishes, above which its column margin vanishes,
and at which its column margin does not vanish. -/
private theorem exists_mapDomain_fst_eq_zero_of_ne_zero (h : ∀ i j, a (i, i + j) = a (i, i - j))
    (hd : ∀ p ∈ a.support, p.1 ≠ p.2) (ha : a ≠ 0) :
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
  · rw [← notMem_support_iff, mapDomain_support_of_subsingletonAddUnits]
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun q hq hqx ↦ (hfst q hq).not_ge (hqx ▸ hx)
  · rw [← notMem_support_iff, mapDomain_support_of_subsingletonAddUnits]
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun q hq hqx ↦ (hsnd q hq).not_gt (hqx ▸ hx)
  · rw [← mem_support_iff, mapDomain_support_of_subsingletonAddUnits]
    exact (a.support.image Prod.snd).max'_mem hs

variable [IsOrderedCancelAddMonoid M]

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
  classical
  -- Split `a` into its diagonal part `d` and its off-diagonal part `b`.
  set d := a.filter (fun p ↦ p.1 = p.2)
  set b := a.filter (fun p ↦ ¬p.1 = p.2)
  by_cases hb : b = 0
  · refine .inl fun p hp ↦ by_contra fun hne ↦ ?_
    have : b p = a p := filter_apply_pos _ _ hne
    rw [hb, zero_apply] at this
    exact mem_support_iff.mp hp this.symm
  obtain ⟨m, hfst, hsnd, hm⟩ := exists_mapDomain_fst_eq_zero_of_ne_zero
    (filter_ne_apply_add_eq_apply_sub h)
    (fun p hp ↦ by simp only [support_filter, Finset.mem_filter] at hp; exact hp.2) hb
  have hdiag : d.mapDomain Prod.fst = d.mapDomain Prod.snd :=
    mapDomain_fst_eq_mapDomain_snd_of_support_subset_diagonal
      fun p hp ↦ by
        simp only [d, Finset.mem_coe, support_filter, Finset.mem_filter] at hp
        exact hp.2
  have hab : a = d + b := (filter_add_filter_not a _).symm
  refine .inr ⟨m, ?_, fun i hi ↦ ?_⟩
  -- Both margins of `a` are the common margin of `d` plus the corresponding margin of `b`.
  · rw [hab, mapDomain_add, mapDomain_add, add_apply, add_apply, hdiag, hfst m le_rfl, add_zero]
    exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr hm)
  · rw [hab, mapDomain_add, mapDomain_add, add_apply, add_apply, hdiag, hfst i hi.le, hsnd i hi]

/-- If the rows of a finitely supported array are symmetric about the diagonal, then at every
index `i₀` above which its row and column margins agree, the row margin is at most the column
margin. -/
theorem mapDomain_fst_apply_le_mapDomain_snd_apply (h : ∀ i j, a (i, i + j) = a (i, i - j))
    {i₀ : ι} (hi₀ : ∀ i, i₀ < i → a.mapDomain Prod.fst i = a.mapDomain Prod.snd i) :
    a.mapDomain Prod.fst i₀ ≤ a.mapDomain Prod.snd i₀ := by
  rcases support_subset_diagonal_or_exists_mapDomain_fst_lt_mapDomain_snd h with
    ha | ⟨m, hm, hgt⟩
  · rw [mapDomain_fst_eq_mapDomain_snd_of_support_subset_diagonal ha]
  rcases lt_trichotomy i₀ m with hlt | rfl | hgt'
  · exact absurd (hi₀ m hlt) hm.ne
  · exact hm.le
  · exact (hgt i₀ hgt').le

/-- A finitely supported array whose rows are symmetric about the diagonal has equal row and
column margins exactly when it is supported on the diagonal. -/
theorem mapDomain_fst_eq_mapDomain_snd_iff (h : ∀ i j, a (i, i + j) = a (i, i - j)) :
    a.mapDomain Prod.fst = a.mapDomain Prod.snd ↔ (a.support : Set (ι × ι)) ⊆ Set.diagonal ι := by
  refine ⟨fun heq ↦ ?_, mapDomain_fst_eq_mapDomain_snd_of_support_subset_diagonal⟩
  rcases support_subset_diagonal_or_exists_mapDomain_fst_lt_mapDomain_snd h with
    ha | ⟨m, hm, -⟩
  · exact ha
  · exact absurd (congr($heq m)) hm.ne

end Finsupp
