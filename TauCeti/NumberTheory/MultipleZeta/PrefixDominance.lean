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

We define `prefixDominates` on lists of natural numbers. The relation is reflexive and
transitive, and `prefixDominates_length` bounds the depth of a `PositiveIndex` by that of
an index that dominates it, using `List.sum_take_add_le_sum_take`.
-/

public section

namespace TauCeti.MultipleZeta

/-- An index `k` prefix-dominates `l` if they have equal weight and every prefix of `k`
has weight at most that of the corresponding prefix of `l`. Prefixes beyond the end
of a list are taken to be the whole list. This is the order of Ngo Dac (2021, §2.1)
on positive indices, extended to all lists of natural numbers. -/
def prefixDominates (k l : List ℕ) : Prop :=
  k.sum = l.sum ∧ ∀ n : ℕ, (k.take n).sum ≤ (l.take n).sum

/-- Prefix dominance is equivalent to equality of weights and the prefix-sum inequalities. -/
@[simp]
theorem prefixDominates_iff {k l : List ℕ} :
    prefixDominates k l ↔ k.sum = l.sum ∧ ∀ n : ℕ, (k.take n).sum ≤ (l.take n).sum :=
  Iff.rfl

/-- Every index prefix-dominates itself. -/
@[refl]
theorem prefixDominates_refl (k : List ℕ) : prefixDominates k k :=
  prefixDominates_iff.mpr ⟨rfl, fun _ ↦ le_rfl⟩

/-- Prefix dominance is transitive. -/
theorem prefixDominates_trans {k l m : List ℕ}
    (hkl : prefixDominates k l) (hlm : prefixDominates l m) : prefixDominates k m := by
  obtain ⟨hwt₁, hprefix₁⟩ := prefixDominates_iff.mp hkl
  obtain ⟨hwt₂, hprefix₂⟩ := prefixDominates_iff.mp hlm
  exact prefixDominates_iff.mpr ⟨hwt₁.trans hwt₂, fun n ↦ (hprefix₁ n).trans (hprefix₂ n)⟩

/-- An index prefix-dominating a `PositiveIndex` has at least as large a depth
(Im–Kim–Le–Ngo Dac–Pham, Remark 1.1 in arXiv:2205.07165v2). -/
theorem prefixDominates_length {k l : List ℕ} (h : prefixDominates k l)
    (hl : PositiveIndex l) : l.length ≤ k.length := by
  by_contra! hlen
  obtain ⟨hwt, hle⟩ := prefixDominates_iff.mp h
  have hprefix : l.sum ≤ (l.take k.length).sum := by
    simpa only [List.take_length, hwt] using hle k.length
  have hgap : (l.take k.length).sum + 1 ≤ l.sum := by
    simpa only [List.take_length] using
      List.sum_take_add_le_sum_take (c := 1) (fun _ hn ↦ hl.pos hn) hlen hlen
  omega

end TauCeti.MultipleZeta
