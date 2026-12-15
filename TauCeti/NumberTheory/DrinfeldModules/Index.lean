/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
public import TauCeti.NumberTheory.MultipleZeta.PrefixDominance

/-!
# Prefix dominance of fixed-weight indices

`Composition.PrefixLE` restricts `TauCeti.MultipleZeta.PrefixDominates` to the block lists of
compositions of a fixed weight. It is a partial order and reverses the order on depths
(Im–Kim–Le–Ngo Dac–Pham, Remark 1.1).
-/

public section

namespace Composition

open TauCeti

variable {w : ℕ}

/-- An index `s` prefix-dominates an index `t` of the same weight if every prefix
sum of `s` is at most the corresponding prefix sum of `t`. -/
def PrefixLE : Composition w → Composition w → Prop :=
  Function.onFun MultipleZeta.PrefixDominates Composition.blocks

/-- Prefix dominance of compositions is list-level prefix dominance of their blocks.
Not a simp lemma: keeping `PrefixLE` folded lets simp use composition-level lemmas. -/
theorem prefixLE_iff_prefixDominates {s t : Composition w} :
    s.PrefixLE t ↔ MultipleZeta.PrefixDominates s.blocks t.blocks :=
  Iff.rfl

/-- Prefix dominance of fixed-weight indices is equivalent to pointwise comparison of
`Composition.sizeUpTo`, the sum of the first `i` blocks (or all blocks if `i` is larger). -/
-- Intentionally not `@[simp]`: keep `PrefixLE` folded for composition-level simp lemmas.
theorem prefixLE_iff {s t : Composition w} :
    s.PrefixLE t ↔ ∀ i : ℕ, s.sizeUpTo i ≤ t.sizeUpTo i := by
  rw [prefixLE_iff_prefixDominates, MultipleZeta.prefixDominates_iff]
  simpa only [sizeUpTo] using and_iff_right (s.blocks_sum.trans t.blocks_sum.symm)

/-- Every index prefix-dominates itself. -/
@[simp, refl]
theorem PrefixLE.refl (s : Composition w) : s.PrefixLE s :=
  prefixLE_iff_prefixDominates.mpr (MultipleZeta.PrefixDominates.refl s.blocks)

/-- Prefix dominance is transitive on indices of a fixed weight. -/
@[trans]
theorem PrefixLE.trans {s t u : Composition w} (hst : s.PrefixLE t) (htu : t.PrefixLE u) :
    s.PrefixLE u :=
  prefixLE_iff_prefixDominates.mpr
    ((prefixLE_iff_prefixDominates.mp hst).trans (prefixLE_iff_prefixDominates.mp htu))

/-- An index prefix-dominating another index of the same weight has at least as large a depth. -/
theorem PrefixLE.length_le {s t : Composition w} (h : s.PrefixLE t) : t.length ≤ s.length :=
  (prefixLE_iff_prefixDominates.mp h).length_le
    (MultipleZeta.positiveIndex_iff.mpr fun _ ↦ t.blocks_pos)

/-- Two indices of a fixed weight that prefix-dominate each other are equal. -/
theorem PrefixLE.antisymm {s t : Composition w} (hst : s.PrefixLE t) (hts : t.PrefixLE s) :
    s = t := by
  have hlen : s.length = t.length := le_antisymm hts.length_le hst.length_le
  have hsum (i : ℕ) : s.sizeUpTo i = t.sizeUpTo i :=
    le_antisymm (prefixLE_iff.mp hst i) (prefixLE_iff.mp hts i)
  apply Composition.ext
  apply List.ext_getElem hlen
  intro i hi hj
  have hstep : s.sizeUpTo i + s.blocks[i] = t.sizeUpTo i + t.blocks[i] := by
    rw [← s.sizeUpTo_succ hi, ← t.sizeUpTo_succ hj, hsum]
  rw [hsum] at hstep
  exact Nat.add_left_cancel hstep

/-- Prefix dominance is a partial order on compositions of a fixed weight. -/
instance : IsPartialOrder (Composition w) PrefixLE where
  refl := PrefixLE.refl
  trans _ _ _ := PrefixLE.trans
  antisymm _ _ := PrefixLE.antisymm

end Composition
