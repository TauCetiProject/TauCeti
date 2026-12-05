/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
import TauCeti.NumberTheory.MultipleZeta.PrefixDominance

/-!
# Prefix dominance of fixed-weight indices

`TauCeti.DrinfeldModules.Index.prefixLE` restricts `TauCeti.MultipleZeta.PrefixDominates`
to the block lists of compositions of a fixed weight. On these indices, prefix dominance
is antisymmetric and reverses the order on depths (Im–Kim–Le–Ngo Dac–Pham, Remark 1.1).
-/

public section

namespace TauCeti.DrinfeldModules.Index

variable {w : ℕ}

/-- An index `s` is prefix-dominated by an index `t` of the same weight if every prefix
sum of `s` is at most the corresponding prefix sum of `t`. -/
def prefixLE (s t : Composition w) : Prop :=
  MultipleZeta.PrefixDominates s.blocks t.blocks

/-- Prefix dominance of fixed-weight indices is equivalent to pointwise comparison of
`Composition.sizeUpTo`, the sum of the first `i` blocks (or all blocks if `i` is larger). -/
@[simp]
theorem prefixLE_iff {s t : Composition w} : prefixLE s t ↔ ∀ i : ℕ, s.sizeUpTo i ≤ t.sizeUpTo i :=
  ⟨fun h i ↦ h.sum_take_le i,
    fun h ↦ MultipleZeta.prefixDominates_iff.mpr ⟨s.blocks_sum.trans t.blocks_sum.symm, h⟩⟩

/-- Every index prefix-dominates itself. -/
@[refl]
theorem prefixLE_refl (s : Composition w) : prefixLE s s :=
  MultipleZeta.PrefixDominates.refl s.blocks

/-- Prefix dominance is transitive on indices of a fixed weight. -/
@[trans]
theorem prefixLE_trans {s t u : Composition w} (hst : prefixLE s t) (htu : prefixLE t u) :
    prefixLE s u :=
  MultipleZeta.PrefixDominates.trans hst htu

/-- A prefix-dominated index has depth at least that of the index dominating it. -/
theorem prefixLE_depth {s t : Composition w} (h : prefixLE s t) : t.length ≤ s.length :=
  MultipleZeta.PrefixDominates.length_le h (MultipleZeta.positiveIndex_iff.mpr fun _ ↦ t.blocks_pos)

/-- Two indices of a fixed weight that prefix-dominate each other are equal. -/
theorem prefixLE_antisymm {s t : Composition w} (hst : prefixLE s t) (hts : prefixLE t s) :
    s = t := by
  have hlen : s.length = t.length := le_antisymm (prefixLE_depth hts) (prefixLE_depth hst)
  have hsum (i : ℕ) : s.sizeUpTo i = t.sizeUpTo i :=
    le_antisymm (prefixLE_iff.mp hst i) (prefixLE_iff.mp hts i)
  apply Composition.ext
  apply List.ext_getElem hlen
  intro i hi hj
  have hstep : s.sizeUpTo i + s.blocks[i] = t.sizeUpTo i + t.blocks[i] := by
    rw [← s.sizeUpTo_succ hi, ← t.sizeUpTo_succ hj, hsum]
  rw [hsum] at hstep
  exact Nat.add_left_cancel hstep

end TauCeti.DrinfeldModules.Index
