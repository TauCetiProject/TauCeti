/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.ValMinAbs
public import TauCeti.Combinatorics.AssociationScheme.ClassGraph
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.AssociationScheme.Metric
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Data.Fin.Basic

/-!
# The cyclic association schemes

The cyclic class of two residues `x y : ZMod m` is the absolute value of the representative of
`x - y` nearest to `0`, that is `min (x - y) (y - x)` for the representatives in `[0, m)`
(`TauCeti.cyclicRel`, `TauCeti.cyclicRel_val_eq_min`). These classes form a symmetric association
scheme with `⌊m / 2⌋` classes (`TauCeti.isAssocScheme_cyclicRel`): two pairs in the same class
have the same difference up to sign, so a translation or a reflection of `ZMod m` carries one to
the other. Class `i` has valency `2`, except that class `0` and, for even `m`, class `m / 2` have
valency `1` (`TauCeti.valency_cyclicRel`).

The class of a pair is its distance in the cycle graph `C_m` (`TauCeti.cyclicRel_natCast_val`), and
the scheme is metric (`TauCeti.dist_classGraph_cyclicRel`).

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §11.1 (association schemes)
  and §11.6 (metric schemes).
-/

public section

open Finset SimpleGraph

namespace TauCeti

variable {m : ℕ} [NeZero m]

variable (m) in
/-- The cyclic class of two residues modulo `m`: the absolute value of the representative of their
difference nearest to `0`, which is at most `m / 2`. -/
def cyclicRel (x y : ZMod m) : Fin (m / 2 + 1) :=
  ⟨(x - y).valMinAbs.natAbs, Nat.lt_succ_of_le (ZMod.natAbs_valMinAbs_le _)⟩

/-- The natural-number value of a cyclic class. -/
@[simp]
theorem cyclicRel_val (x y : ZMod m) :
    (cyclicRel m x y : ℕ) = (x - y).valMinAbs.natAbs :=
  (rfl)

/-- The cyclic class of `x` and `y` is the smaller of the representatives of `x - y` and of `y - x`
in `[0, m)`, the second being read as `m` when `x = y`. -/
theorem cyclicRel_val_eq_min (x y : ZMod m) :
    (cyclicRel m x y : ℕ) = min (x - y).val (m - (x - y).val) := by
  rw [cyclicRel_val, ZMod.valMinAbs_natAbs_eq_min]

/-- Two residues are in cyclic class `i` exactly when they differ by `i` or by `-i`. -/
theorem cyclicRel_eq_iff (x y : ZMod m) (i : Fin (m / 2 + 1)) :
    cyclicRel m x y = i ↔ x - y = (i : ℕ) ∨ x - y = -(i : ℕ) := by
  have hi : ((i : ℕ) : ZMod m).valMinAbs.natAbs = i := by
    rw [ZMod.valMinAbs_natCast_of_le_half (Nat.le_of_lt_succ i.isLt), Int.natAbs_natCast]
  rw [← ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs, hi, Fin.ext_iff, cyclicRel_val]

/-- Two pairs of residues are in the same cyclic class exactly when their differences agree up to
sign. -/
theorem cyclicRel_eq_cyclicRel_iff (x y x' y' : ZMod m) :
    cyclicRel m x y = cyclicRel m x' y' ↔ x - y = x' - y' ∨ x - y = -(x' - y') := by
  rw [Fin.ext_iff, cyclicRel_val, cyclicRel_val, ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs]

/-- Cyclic classes are symmetric. -/
theorem cyclicRel_comm (x y : ZMod m) : cyclicRel m x y = cyclicRel m y x :=
  (cyclicRel_eq_cyclicRel_iff x y y x).2 (Or.inr (neg_sub y x).symm)

/-- The diagonal is exactly cyclic class zero. -/
@[simp]
theorem cyclicRel_eq_zero_iff (x y : ZMod m) : cyclicRel m x y = 0 ↔ x = y := by
  simp [cyclicRel_eq_iff, sub_eq_zero]

/-- The cyclic class of a residue with itself is zero. -/
@[simp]
theorem cyclicRel_self (x : ZMod m) : cyclicRel m x x = 0 :=
  (cyclicRel_eq_zero_iff x x).2 rfl

/-- The number of residues in cyclic class `i` with `x` and class `j` with `y` depends only on the
cyclic class of `(x, y)`. -/
theorem card_filter_cyclicRel_and_eq_of_cyclicRel_eq (i j : Fin (m / 2 + 1)) (x y x' y' : ZMod m)
    (h : cyclicRel m x y = cyclicRel m x' y') :
    #{z | cyclicRel m x z = i ∧ cyclicRel m z y = j} =
      #{z | cyclicRel m x' z = i ∧ cyclicRel m z y' = j} := by
  rcases (cyclicRel_eq_cyclicRel_iff x y x' y').1 h with h | h
  · refine card_equiv (Equiv.addRight (x' - x)) fun z ↦ ?_
    have hx : cyclicRel m x' (z + (x' - x)) = cyclicRel m x z :=
      (cyclicRel_eq_cyclicRel_iff ..).2 (Or.inl (by ring))
    have hy : cyclicRel m (z + (x' - x)) y' = cyclicRel m z y :=
      (cyclicRel_eq_cyclicRel_iff ..).2 (Or.inl (by linear_combination -h))
    simp only [mem_filter_univ, Equiv.coe_addRight, hx, hy]
  · refine card_equiv (Equiv.subLeft (x + x')) fun z ↦ ?_
    have hx : cyclicRel m x' (x + x' - z) = cyclicRel m x z :=
      (cyclicRel_eq_cyclicRel_iff ..).2 (Or.inr (by ring))
    have hy : cyclicRel m (x + x' - z) y' = cyclicRel m z y :=
      (cyclicRel_eq_cyclicRel_iff ..).2 (Or.inr (by linear_combination h))
    simp only [mem_filter_univ, Equiv.subLeft_apply, hx, hy]

/-- **The cyclic scheme.** The cyclic classes of the residues modulo `m` form a symmetric
association scheme with `m / 2` classes. -/
theorem isAssocScheme_cyclicRel : IsAssocScheme (cyclicRel m) where
  rel_eq_zero_iff := cyclicRel_eq_zero_iff
  rel_comm := cyclicRel_comm
  exists_rel_eq i := ⟨(i : ℕ), 0, (cyclicRel_eq_iff _ _ i).2 (Or.inl (sub_zero _))⟩
  card_eq := card_filter_cyclicRel_and_eq_of_cyclicRel_eq

/-- The valency of cyclic class `i` is `2`, except that class `0` and, for even `m`, the class
`m / 2` of antipodal pairs have valency `1`. -/
theorem valency_cyclicRel (i : Fin (m / 2 + 1)) :
    valency (cyclicRel m) i = if (i : ℕ) = 0 ∨ 2 * (i : ℕ) = m then 1 else 2 := by
  have hf : ({y | cyclicRel m 0 y = i} : Finset (ZMod m)) =
      {-((i : ℕ) : ZMod m), ((i : ℕ) : ZMod m)} := by
    ext y
    simp only [mem_filter_univ, cyclicRel_eq_iff, zero_sub, mem_insert, mem_singleton,
      neg_eq_iff_eq_neg, neg_neg]
  have hi : -((i : ℕ) : ZMod m) = (i : ℕ) ↔ (i : ℕ) = 0 ∨ 2 * (i : ℕ) = m := by
    have hlt := i.isLt
    have hm := NeZero.pos m
    rw [neg_eq_iff_add_eq_zero, ← two_mul, ← Nat.cast_two, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨c, hc⟩
      obtain rfl | rfl | hc2 : c = 0 ∨ c = 1 ∨ 2 ≤ c := by omega
      · omega
      · omega
      · have := Nat.mul_le_mul_left m hc2
        omega
    · rintro (h | h)
      · simp [h]
      · rw [h]
  rw [isAssocScheme_cyclicRel.valency_eq_card i 0, hf]
  split_ifs with h
  · rw [hi.2 h, pair_eq_singleton, card_singleton, Nat.cast_one]
  · rw [card_pair (mt hi.1 h), Nat.cast_two]

/-! ### The cycle graph -/

/-- The cyclic class of two residues is their distance in the cycle graph `C_m`. -/
theorem cyclicRel_natCast_val (x y : Fin m) :
    (cyclicRel m (x : ℕ) (y : ℕ) : ℕ) = (cycleGraph m).dist x y := by
  wlog h : y ≤ x generalizing x y
  · rw [cyclicRel_comm, dist_comm, this y x (le_of_not_ge h)]
  rw [Fin.le_def] at h
  rw [cyclicRel_val_eq_min, cycleGraph_dist, ← Nat.cast_sub h,
    ZMod.val_natCast_of_lt ((Nat.sub_le _ _).trans_lt x.isLt), Nat.dist_eq_sub_of_le_right h]

/-- **The cyclic scheme is metric.** The cyclic class of two residues is their distance in the
graph joining the distinct residues that differ by `1` or `-1`. -/
theorem dist_classGraph_cyclicRel (x y : ZMod m) :
    (classGraph (cyclicRel m) {1}).dist x y = cyclicRel m x y := by
  have h := isAssocScheme_cyclicRel (m := m)
  refine h.metric_iff_intersectionNumber.2 ⟨fun j k hjk ↦ ?_, fun j k hjk ↦ ?_⟩ x y
  · -- The absolute value of the nearest representative satisfies the triangle inequality.
    obtain ⟨x, y, rfl⟩ := h.exists_rel_eq k
    by_contra hn
    obtain ⟨z, hx, hy⟩ := h.intersectionNumber_ne_zero_iff.1 hn
    have ht := (ZMod.natAbs_valMinAbs_add_le (x - z) (z - y)).trans (Int.natAbs_add_le _ _)
    rw [sub_add_sub_cancel, ← cyclicRel_val, ← cyclicRel_val, ← cyclicRel_val, hx, hy,
      Fin.val_one_of_two_le (by have := (cyclicRel m x y).isLt; omega)] at ht
    omega
  · -- The residues `k`, `j` and `0` have `k - j = 1`.
    have hk (l : Fin (m / 2 + 1)) : cyclicRel m (l : ℕ) 0 = l :=
      (cyclicRel_eq_iff _ _ l).2 (Or.inl (sub_zero _))
    rw [← hk k]
    refine h.intersectionNumber_ne_zero_iff.2
      ⟨(j : ℕ), (cyclicRel_eq_iff _ _ _).2 (Or.inl ?_), hk j⟩
    rw [Fin.val_one_of_two_le (by have := k.isLt; omega), hjk]
    push_cast
    ring

end TauCeti
