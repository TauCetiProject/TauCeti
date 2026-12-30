/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.OrderIsoNat

/-!
# The elements of a set in increasing order

For a set `S` in a conditionally complete linear order, `Set.nthLeast S n` is the `n`-th smallest
element of `S`, counted from `0`. It is defined by `Set.nthLeast S 0 = sInf S` and
`Set.nthLeast S (n + 1) = sInf (S ∩ Ioi (Set.nthLeast S n))`. The definition is meaningful for sets
that are infinite and have finitely many elements below each point, such as the spectrum of a
differential operator on an interval that is bounded below: for those, `Set.nthLeast S` is the
strictly increasing sequence with range `S`.

## Main definitions

* `Set.nthLeast S n`: the `n`-th smallest element of `S`, counted from `0`.

## Main results

* `Set.nthLeast_zero`, `Set.nthLeast_succ`: the recursion.
* `StrictMono.nthLeast_range`: if `f : ℕ → α` is strictly increasing, then `f n` is the `n`-th
  smallest element of its range.
* `Set.nthLeast_mem`, `Set.strictMono_nthLeast`, `Set.range_nthLeast`: for an infinite set `S` with
  finitely many elements below each point, `Set.nthLeast S` is strictly increasing with range `S`.
* `Set.ncard_inter_Iio_nthLeast`: then exactly `n` elements of `S` are smaller than the `n`-th.
* `Set.tendsto_nthLeast_atTop`: then the sequence tends to `atTop`.

## References

* The definition follows the conventions of the Tau Ceti development of Mathieu functions. The
  counterpart in B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
  `DLMFMathlib/Order/Set/NthLeast.lean`, selects the element with `n` smaller elements.
-/

public section

open Set Filter

variable {α : Type*} [ConditionallyCompleteLinearOrder α]

namespace Set

/-- The `n`-th smallest element of a set, counted from `0`: the infimum of the set for `n = 0`, and
then the infimum of the elements larger than the previous one. For a set with at most `n` elements,
or one that is not discrete, the value need not lie in the set. -/
noncomputable def nthLeast (S : Set α) : ℕ → α
  | 0 => sInf S
  | n + 1 => sInf (S ∩ Ioi (nthLeast S n))

theorem nthLeast_zero (S : Set α) : nthLeast S 0 = sInf S := by
  rw [nthLeast]

theorem nthLeast_succ (S : Set α) (n : ℕ) :
    nthLeast S (n + 1) = sInf (S ∩ Ioi (nthLeast S n)) := by
  rw [nthLeast]

end Set

/-- The `n`-th smallest element of the range of a strictly increasing sequence `f` is `f n`. -/
theorem StrictMono.nthLeast_range {f : ℕ → α} (hf : StrictMono f) (n : ℕ) :
    nthLeast (range f) n = f n := by
  induction n with
  | zero =>
    rw [nthLeast_zero]
    exact IsLeast.csInf_eq ⟨mem_range_self 0, forall_mem_range.2 fun k ↦ hf.monotone k.zero_le⟩
  | succ n ih =>
    rw [nthLeast_succ, ih]
    refine IsLeast.csInf_eq ⟨⟨mem_range_self _, hf n.lt_succ_self⟩, ?_⟩
    rintro _ ⟨⟨k, rfl⟩, hk⟩
    exact hf.monotone (hf.lt_iff_lt.1 hk)

namespace Set

variable {S : Set α}

/-- A nonempty subset of a set with finitely many elements below each point has a least element. -/
private theorem isLeast_csInf_of_finite_inter_Iio (hfin : ∀ x, (S ∩ Iio x).Finite) {T : Set α}
    (hTS : T ⊆ S) (hT : T.Nonempty) : IsLeast T (sInf T) := by
  obtain ⟨x, hx⟩ := hT
  obtain ⟨y, hy, hle⟩ := exists_min_image (insert x (T ∩ Iio x)) id
    (((hfin x).subset (inter_subset_inter_left _ hTS)).insert x) (insert_nonempty _ _)
  have h : IsLeast T y := by
    refine ⟨hy.elim (fun h ↦ h ▸ hx) And.left, fun z hz ↦ ?_⟩
    rcases lt_or_ge z x with hzx | hxz
    exacts [hle z (mem_insert_of_mem _ ⟨hz, hzx⟩), (hle x (mem_insert _ _)).trans hxz]
  exact h.csInf_eq.symm ▸ h

variable (hinf : S.Infinite) (hfin : ∀ x, (S ∩ Iio x).Finite)
include hinf hfin

private theorem nonempty_inter_Ioi (x : α) : (S ∩ Ioi x).Nonempty := by
  by_contra h
  refine hinf (((hfin x).insert x).subset fun y hy ↦ ?_)
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · exact mem_insert_of_mem _ ⟨hy, hyx⟩
  · exact mem_insert _ _
  · exact absurd ⟨y, hy, hxy⟩ h

/-- The members of the sequence `Set.nthLeast S` lie in `S`, if `S` is infinite with finitely many
elements below each point. -/
theorem nthLeast_mem (n : ℕ) : nthLeast S n ∈ S := by
  cases n with
  | zero =>
    rw [nthLeast_zero]
    exact (isLeast_csInf_of_finite_inter_Iio hfin subset_rfl hinf.nonempty).1
  | succ n =>
    rw [nthLeast_succ]
    exact (isLeast_csInf_of_finite_inter_Iio hfin inter_subset_left
      (nonempty_inter_Ioi hinf hfin _)).1.1

/-- The sequence `Set.nthLeast S` is strictly increasing, if `S` is infinite with finitely many
elements below each point. -/
theorem strictMono_nthLeast : StrictMono (nthLeast S) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [nthLeast_succ]
  exact (isLeast_csInf_of_finite_inter_Iio hfin inter_subset_left
    (nonempty_inter_Ioi hinf hfin _)).1.2

/-- The sequence `Set.nthLeast S` lists all of `S`, if `S` is infinite with finitely many elements
below each point. -/
theorem range_nthLeast : range (nthLeast S) = S := by
  refine (range_subset_iff.2 (nthLeast_mem hinf hfin)).antisymm fun x hx ↦ ?_
  by_contra hne
  have hlt (n : ℕ) : nthLeast S n < x := by
    induction n with
    | zero =>
      rw [nthLeast_zero]
      refine lt_of_le_of_ne
        ((isLeast_csInf_of_finite_inter_Iio hfin subset_rfl hinf.nonempty).2 hx) fun h ↦ ?_
      exact hne ⟨0, (nthLeast_zero S).trans h⟩
    | succ n ih =>
      rw [nthLeast_succ]
      refine lt_of_le_of_ne ((isLeast_csInf_of_finite_inter_Iio hfin inter_subset_left
        (nonempty_inter_Ioi hinf hfin _)).2 ⟨hx, ih⟩) fun h ↦ ?_
      exact hne ⟨n + 1, (nthLeast_succ S n).trans h⟩
  exact infinite_of_injective_forall_mem (strictMono_nthLeast hinf hfin).injective
    (fun n ↦ mem_inter (nthLeast_mem hinf hfin n) (hlt n)) (hfin x)

/-- Exactly `n` elements of `S` are smaller than its `n`-th smallest element, counted from `0`, if
`S` is infinite with finitely many elements below each point. -/
theorem ncard_inter_Iio_nthLeast (n : ℕ) : (S ∩ Iio (nthLeast S n)).ncard = n := by
  have hmono := strictMono_nthLeast hinf hfin
  have h : S ∩ Iio (nthLeast S n) = nthLeast S '' Iio n := by
    ext x
    constructor
    · rintro ⟨hx, hxn⟩
      rw [← range_nthLeast hinf hfin] at hx
      obtain ⟨k, rfl⟩ := hx
      exact mem_image_of_mem _ (hmono.lt_iff_lt.1 hxn)
    · rintro ⟨k, hk, rfl⟩
      exact ⟨nthLeast_mem hinf hfin k, hmono hk⟩
  rw [h, ncard_image_of_injective _ hmono.injective, ← Finset.coe_Iio, ncard_coe_finset,
    Nat.card_Iio]

/-- The sequence `Set.nthLeast S` tends to `atTop`, if `S` is infinite with finitely many elements
below each point. -/
theorem tendsto_nthLeast_atTop : Tendsto (nthLeast S) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (strictMono_nthLeast hinf hfin).monotone fun x ↦ ?_
  obtain ⟨y, hy, hxy⟩ := nonempty_inter_Ioi hinf hfin x
  rw [← range_nthLeast hinf hfin] at hy
  obtain ⟨n, rfl⟩ := hy
  exact ⟨n, le_of_lt hxy⟩

end Set
