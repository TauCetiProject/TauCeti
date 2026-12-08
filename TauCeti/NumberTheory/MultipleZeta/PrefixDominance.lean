/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MultipleZeta.Basic
import TauCeti.Algebra.Order.BigOperators.Group.List

/-!
# Prefix dominance of multiple zeta indices

We define the preorder relation `PrefixDominates` on lists of natural numbers.
`PrefixDominates.length_le` bounds the depth of a `PositiveIndex` by that of an index
that dominates it, using `List.sum_take_add_le_sum_take`.
-/

public section

namespace TauCeti.MultipleZeta

/-- An index `k` prefix-dominates `l` if they have equal weight and every prefix of `k`
has weight at most that of the corresponding prefix of `l`. Prefixes beyond the end
of a list are taken to be the whole list. This is the order of Ngo Dac (2021, §2.1)
on positive indices, extended to all lists of natural numbers. -/
def PrefixDominates (k l : List ℕ) : Prop :=
  k.sum = l.sum ∧ ∀ n : ℕ, (k.take n).sum ≤ (l.take n).sum

/-- Prefix dominance is equivalent to equality of weights and the prefix-sum inequalities.
Not a simp lemma: keeping `PrefixDominates` folded lets simp use lemmas stated in terms of it. -/
theorem prefixDominates_iff {k l : List ℕ} :
    PrefixDominates k l ↔ k.sum = l.sum ∧ ∀ n : ℕ, (k.take n).sum ≤ (l.take n).sum :=
  Iff.rfl

/-- If `k` prefix-dominates `l`, they have equal weight. -/
theorem PrefixDominates.sum_eq {k l : List ℕ} (h : PrefixDominates k l) : k.sum = l.sum :=
  (prefixDominates_iff.mp h).1

/-- If `k` prefix-dominates `l`, its prefix of length `n` has at most the corresponding weight. -/
theorem PrefixDominates.sum_take_le {k l : List ℕ} (h : PrefixDominates k l) (n : ℕ) :
    (k.take n).sum ≤ (l.take n).sum :=
  (prefixDominates_iff.mp h).2 n

/-- Every index prefix-dominates itself. -/
@[refl]
theorem PrefixDominates.refl (k : List ℕ) : PrefixDominates k k :=
  prefixDominates_iff.mpr ⟨rfl, fun _ ↦ le_rfl⟩

/-- Prefix dominance is transitive. -/
@[trans]
theorem PrefixDominates.trans {k l m : List ℕ}
    (hkl : PrefixDominates k l) (hlm : PrefixDominates l m) : PrefixDominates k m :=
  prefixDominates_iff.mpr ⟨hkl.sum_eq.trans hlm.sum_eq,
    fun n ↦ (hkl.sum_take_le n).trans (hlm.sum_take_le n)⟩

/-- Prefix dominance is a preorder on lists of natural numbers. -/
instance : IsPreorder (List ℕ) PrefixDominates where
  refl := PrefixDominates.refl
  trans _ _ _ := PrefixDominates.trans

/-- An index prefix-dominating a `PositiveIndex` has at least as large a depth
(Im–Kim–Le–Ngo Dac–Pham, Remark 1.1 in arXiv:2205.07165v2). -/
theorem PrefixDominates.length_le {k l : List ℕ} (h : PrefixDominates k l)
    (hl : PositiveIndex l) : l.length ≤ k.length := by
  by_contra! hlen
  have hprefix : l.sum ≤ (l.take k.length).sum := by
    simpa only [List.take_length, h.sum_eq] using h.sum_take_le k.length
  have hgap : (l.take k.length).sum + 1 ≤ l.sum := by
    simpa only [List.take_length] using
      List.sum_take_add_le_sum_take (c := 1) (fun _ hn ↦ hl.pos hn) hlen hlen
  omega

end TauCeti.MultipleZeta
