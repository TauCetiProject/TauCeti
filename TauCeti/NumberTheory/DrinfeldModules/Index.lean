/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
public import TauCeti.NumberTheory.MultipleZeta.Collapse

/-!
# Prefix dominance and collapse of fixed-weight indices

`Composition.PrefixLE` restricts `TauCeti.MultipleZeta.PrefixDominates` to the block lists of
compositions of a fixed weight. It is a partial order and reverses the order on depths
(Im–Kim–Le–Ngo Dac–Pham, Remark 1.1).

`Composition.collapse i` is Ngo Dac's collapse `T_i`, `TauCeti.MultipleZeta.collapse`, on the
blocks of a composition: it merges the first `i` blocks into one and keeps the weight. It is
monotone for `Composition.PrefixLE` (`Composition.PrefixLE.collapse`), and a comparison of
`T_i`-collapses implies the same comparison of `T_j`-collapses for `j ≥ i`
(`Composition.prefixLE_collapse_of_le`) (Ngo Dac 2021, §2.1).

## References

* T. Ngo Dac, *On Zagier–Hoffman's conjectures in positive characteristic*, Ann. of Math. 194
  (2021), §2.1.
* B.-H. Im, H. Kim, K. N. Le, T. Ngo Dac, L. H. Pham, *Zagier–Hoffman's conjectures in positive
  characteristic*, arXiv:2205.07165, §1.1.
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

/-! ### The collapse operators -/

/-- An index of positive weight has at least one block. -/
theorem blocks_ne_nil_of_pos (hw : 0 < w) (s : Composition w) : s.blocks ≠ [] :=
  List.ne_nil_of_length_pos ((s.length_pos_of_pos hw).trans_eq s.blocks_length.symm)

/-- The collapse `T_i(s)` of an index `s` of weight `w`: its first `i` blocks (all of them if
`i ≥ s.length`) are merged into one, the remaining blocks are kept, and the weight is unchanged.
`T_0` and `T_1` are the identity. See `TauCeti.MultipleZeta.collapse`. -/
def collapse (i : ℕ) (s : Composition w) : Composition w where
  blocks := MultipleZeta.collapse i s.blocks
  blocks_pos h :=
    ((MultipleZeta.positiveIndex_iff.mpr fun _ ↦ s.blocks_pos).collapse i).pos h
  blocks_sum := by rw [MultipleZeta.sum_collapse, s.blocks_sum]

@[simp]
theorem blocks_collapse (i : ℕ) (s : Composition w) :
    (s.collapse i).blocks = MultipleZeta.collapse i s.blocks :=
  (rfl)

/-- `T_1` is the identity. -/
@[simp]
theorem collapse_one (s : Composition w) : s.collapse 1 = s :=
  Composition.ext (by simp)

/-- `T_0` is the identity, like `T_1`. -/
@[simp]
theorem collapse_zero (s : Composition w) : s.collapse 0 = s :=
  Composition.ext (by simp)

/-- The composition law `T_j ∘ T_i = T_{i+j-1}` of the collapses, for `i, j ≥ 1`. -/
theorem collapse_collapse {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) (s : Composition w) :
    (s.collapse i).collapse j = s.collapse (i + j - 1) :=
  Composition.ext (by simp [MultipleZeta.collapse_collapse hi hj])

/-- If an index of positive weight `w` has at most `i` blocks, its collapse `T_i` is the
single block `w`. -/
theorem collapse_of_length_le {i : ℕ} (hw : 0 < w) {s : Composition w} (h : s.length ≤ i) :
    s.collapse i = single w hw :=
  Composition.ext (by
    simp [MultipleZeta.collapse_of_length_le (s.blocks_ne_nil_of_pos hw) (s.blocks_length ▸ h),
      s.blocks_sum])

/-- The depth of `T_i(s)` is `s.length - i + 1` for an index `s` of positive weight and
`i ≥ 1`. -/
theorem length_collapse {i : ℕ} (hi : i ≠ 0) (hw : 0 < w) (s : Composition w) :
    (s.collapse i).length = s.length - i + 1 := by
  simp only [← blocks_length, blocks_collapse,
    MultipleZeta.length_collapse hi (s.blocks_ne_nil_of_pos hw)]

/-- The collapse does not increase the depth. -/
theorem length_collapse_le (i : ℕ) (s : Composition w) : (s.collapse i).length ≤ s.length := by
  simpa only [← blocks_length, blocks_collapse] using
    MultipleZeta.length_collapse_le i s.blocks

/-- The `n + 1`-st partial sum of the blocks of `T_i(s)` is the `n + i`-th partial sum of the
blocks of `s`, for `i ≥ 1`. -/
theorem sizeUpTo_succ_collapse {i : ℕ} (hi : i ≠ 0) (s : Composition w) (n : ℕ) :
    (s.collapse i).sizeUpTo (n + 1) = s.sizeUpTo (n + i) := by
  simp only [sizeUpTo, blocks_collapse]
  exact MultipleZeta.sum_take_succ_collapse hi s.blocks n

/-- The collapses are monotone for prefix dominance: if `s ≤ t` then `T_i(s) ≤ T_i(t)`
(Ngo Dac 2021, §2.1). -/
theorem PrefixLE.collapse {s t : Composition w} (h : s.PrefixLE t) (i : ℕ) :
    (s.collapse i).PrefixLE (t.collapse i) :=
  prefixLE_iff_prefixDominates.mpr ((prefixLE_iff_prefixDominates.mp h).collapse i)

/-- If `T_i(s) ≤ T_i(t)` then `T_j(s) ≤ T_j(t)` for every `j ≥ i` (Ngo Dac 2021, §2.1). -/
theorem prefixLE_collapse_of_le {i j : ℕ} (hij : i ≤ j) {s t : Composition w}
    (h : (s.collapse i).PrefixLE (t.collapse i)) : (s.collapse j).PrefixLE (t.collapse j) :=
  prefixLE_iff_prefixDominates.mpr
    (MultipleZeta.prefixDominates_collapse_of_le hij (prefixLE_iff_prefixDominates.mp h))

end Composition
