/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The Stern–Brocot tree

The Stern–Brocot tree assigns to every finite path `w` of left and right turns from the root a
pair of *bounds* `(a / b, c / d)` and a *value*, the mediant `(a + c) / (b + d)` of the bounds.
The root has bounds `(0 / 1, 1 / 0)` and value `1 / 1`. The left child of a node keeps the lower
bound and takes the value of the node as its upper bound; the right child takes the value of the
node as its lower bound and keeps the upper bound.

A path is a `List Bool`, read from the root, with `false` for left and `true` for right. A bound
is a pair of natural numbers, the numerator and the denominator, so that `(1, 0)` can stand for
`∞`; the bounds of a node are a pair `((a, b), (c, d))` of such pairs. In the statements below,
`a`, `b`, `c` and `d` are `(sternBrocotBounds w).1.1`, `(sternBrocotBounds w).1.2`,
`(sternBrocotBounds w).2.1` and `(sternBrocotBounds w).2.2`.

Mathlib's absence of a point at infinity in `ℚ` is the reason the bounds are pairs: on the
rightmost branch the upper bound is `1 / 0`, to which `Rat.mediant` does not apply.

## Main definitions

* `TauCeti.sternBrocotBounds w`: the bounds `((a, b), (c, d))` of the node at the path `w`.
* `TauCeti.sternBrocot w`: the value `(a + c) / (b + d)` of the node at the path `w`, a rational
  number.

## Main results

* `TauCeti.sternBrocotBounds_snd_fst_mul_fst_snd`: `c * b = a * d + 1` at every node.
* `TauCeti.num_sternBrocot`, `TauCeti.den_sternBrocot`: the value has numerator `a + c` and
  denominator `b + d`, because these are coprime (`TauCeti.coprime_add_add_sternBrocotBounds`).
* `TauCeti.div_lt_sternBrocot`, `TauCeti.sternBrocot_lt_div`: the value lies strictly between the
  bounds.
* `TauCeti.sternBrocot_lt_sternBrocot_append_true`: every node of the right subtree of `w` has a
  larger value than `w`.
* `TauCeti.sternBrocot_append_false_lt`: every node of the left subtree of `w` has a smaller
  value than `w`.
* `TauCeti.exists_sternBrocot_append_eq_iff`: the values of the subtree of `w` are exactly the
  rationals strictly between the bounds of `w`.
* `TauCeti.range_sternBrocot`, `TauCeti.sternBrocot_injective`: every positive rational occurs
  exactly once in the Stern–Brocot tree.

## References

* A. Hatcher, *Topology of Numbers*, Section 1.1 (the tree, p. 21, and Proposition 1.3, p. 26,
  that every positive rational occurs in it).
-/

public section

namespace TauCeti

/-- One step down the Stern–Brocot tree. If a node has bounds `(l, u)`, its mediant is the
componentwise sum `l + u`; the left child (`false`) has bounds `(l, l + u)` and the right child
(`true`) has bounds `(l + u, u)`. -/
def sternBrocotStep (B : (ℕ × ℕ) × (ℕ × ℕ)) : Bool → (ℕ × ℕ) × (ℕ × ℕ)
  | false => (B.1, B.1 + B.2)
  | true => (B.1 + B.2, B.2)

@[simp]
theorem sternBrocotStep_false (B : (ℕ × ℕ) × (ℕ × ℕ)) :
    sternBrocotStep B false = (B.1, B.1 + B.2) := (rfl)

@[simp]
theorem sternBrocotStep_true (B : (ℕ × ℕ) × (ℕ × ℕ)) :
    sternBrocotStep B true = (B.1 + B.2, B.2) := (rfl)

/-- The bounds `((a, b), (c, d))` of the node of the Stern–Brocot tree at the path `w`, read from
the root with `false` for left and `true` for right. The lower bound is `a / b` and the upper
bound is `c / d`, where `(1, 0)` stands for `∞`. -/
def sternBrocotBounds (w : List Bool) : (ℕ × ℕ) × (ℕ × ℕ) :=
  w.foldl sternBrocotStep ((0, 1), (1, 0))

/-- The value of the node of the Stern–Brocot tree at the path `w`: the mediant
`(a + c) / (b + d)` of its bounds `((a, b), (c, d))`. -/
def sternBrocot (w : List Bool) : ℚ :=
  (((sternBrocotBounds w).1 + (sternBrocotBounds w).2).1 : ℚ) /
    ((sternBrocotBounds w).1 + (sternBrocotBounds w).2).2

/-! ### The bounds along a path -/

/-- The bounds at a path, computed by following the path from the bounds `(0 / 1, 1 / 0)` of the
root. This unfolds the definition, for instance to compute the bounds at a concrete path. -/
theorem sternBrocotBounds_eq_foldl (w : List Bool) :
    sternBrocotBounds w = w.foldl sternBrocotStep ((0, 1), (1, 0)) := (rfl)

/-- The root has bounds `(0 / 1, 1 / 0)`. -/
@[simp]
theorem sternBrocotBounds_nil : sternBrocotBounds [] = ((0, 1), (1, 0)) := (rfl)

/-- The bounds at `w ++ v` are obtained from the bounds at `w` by following `v`. -/
theorem sternBrocotBounds_append (w v : List Bool) :
    sternBrocotBounds (w ++ v) = v.foldl sternBrocotStep (sternBrocotBounds w) := by
  rw [sternBrocotBounds_eq_foldl, List.foldl_append, ← sternBrocotBounds_eq_foldl]

/-- The left child keeps the lower bound and takes the mediant as its upper bound. -/
@[simp]
theorem sternBrocotBounds_concat_false (w : List Bool) :
    sternBrocotBounds (w ++ [false]) =
      ((sternBrocotBounds w).1, (sternBrocotBounds w).1 + (sternBrocotBounds w).2) := by
  rw [sternBrocotBounds_append, List.foldl_cons, List.foldl_nil, sternBrocotStep_false]

/-- The right child takes the mediant as its lower bound and keeps the upper bound. -/
@[simp]
theorem sternBrocotBounds_concat_true (w : List Bool) :
    sternBrocotBounds (w ++ [true]) =
      ((sternBrocotBounds w).1 + (sternBrocotBounds w).2, (sternBrocotBounds w).2) := by
  rw [sternBrocotBounds_append, List.foldl_cons, List.foldl_nil, sternBrocotStep_true]

/-- **The determinant of the bounds.** The bounds `((a, b), (c, d))` of every node of the
Stern–Brocot tree satisfy `c * b = a * d + 1`. -/
theorem sternBrocotBounds_snd_fst_mul_fst_snd (w : List Bool) :
    (sternBrocotBounds w).2.1 * (sternBrocotBounds w).1.2 =
      (sternBrocotBounds w).1.1 * (sternBrocotBounds w).2.2 + 1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w r ih =>
    cases r
    · -- Left: `(a + c) * b = a * (b + d) + 1`.
      simp only [sternBrocotBounds_concat_false, Prod.fst_add, Prod.snd_add]
      linarith [ih]
    · -- Right: `c * (b + d) = (a + c) * d + 1`.
      simp only [sternBrocotBounds_concat_true, Prod.fst_add, Prod.snd_add]
      linarith [ih]

/-- The denominator `b` of the lower bound of a node is nonzero. -/
theorem sternBrocotBounds_fst_snd_ne_zero (w : List Bool) : (sternBrocotBounds w).1.2 ≠ 0 := by
  intro h
  have hdet := sternBrocotBounds_snd_fst_mul_fst_snd w
  rw [h, mul_zero] at hdet
  exact Nat.succ_ne_zero _ hdet.symm

/-- The numerator `c` of the upper bound of a node is nonzero. -/
theorem sternBrocotBounds_snd_fst_ne_zero (w : List Bool) : (sternBrocotBounds w).2.1 ≠ 0 := by
  intro h
  have hdet := sternBrocotBounds_snd_fst_mul_fst_snd w
  rw [h, zero_mul] at hdet
  exact Nat.succ_ne_zero _ hdet.symm

/-- The denominator `b + d` of the mediant of the bounds of a node is positive. -/
theorem sternBrocotBounds_fst_snd_add_snd_snd_pos (w : List Bool) :
    0 < (sternBrocotBounds w).1.2 + (sternBrocotBounds w).2.2 :=
  Nat.add_pos_left (Nat.pos_of_ne_zero (sternBrocotBounds_fst_snd_ne_zero w)) _

/-- The numerator `a + c` and the denominator `b + d` of the mediant of the bounds of a node are
coprime: `b * (a + c) - a * (b + d) = c * b - a * d = 1`. -/
theorem coprime_add_add_sternBrocotBounds (w : List Bool) :
    ((sternBrocotBounds w).1.1 + (sternBrocotBounds w).2.1).Coprime
      ((sternBrocotBounds w).1.2 + (sternBrocotBounds w).2.2) := by
  have hdet : ((sternBrocotBounds w).2.1 : ℤ) * (sternBrocotBounds w).1.2 =
      (sternBrocotBounds w).1.1 * (sternBrocotBounds w).2.2 + 1 :=
    mod_cast sternBrocotBounds_snd_fst_mul_fst_snd w
  exact Nat.isCoprime_iff_coprime.1
    ⟨(sternBrocotBounds w).1.2, -(sternBrocotBounds w).1.1, by
      push_cast
      linear_combination hdet⟩

/-! ### The value along a path -/

/-- The value of a node with bounds `((a, b), (c, d))` is `(a + c) / (b + d)`. -/
theorem sternBrocot_eq_div (w : List Bool) :
    sternBrocot w = ((sternBrocotBounds w).1.1 + (sternBrocotBounds w).2.1 : ℚ) /
      ((sternBrocotBounds w).1.2 + (sternBrocotBounds w).2.2) := by
  rw [sternBrocot, Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_add]

/-- The denominator `b + d` of the value of a node is positive in `ℚ`. -/
private theorem cast_add_pos (w : List Bool) :
    (0 : ℚ) < (sternBrocotBounds w).1.2 + (sternBrocotBounds w).2.2 :=
  mod_cast sternBrocotBounds_fst_snd_add_snd_snd_pos w

/-- The determinant of the bounds, in `ℚ`. -/
private theorem cast_det (w : List Bool) :
    ((sternBrocotBounds w).2.1 : ℚ) * (sternBrocotBounds w).1.2 =
      (sternBrocotBounds w).1.1 * (sternBrocotBounds w).2.2 + 1 :=
  mod_cast sternBrocotBounds_snd_fst_mul_fst_snd w

/-- The value of a node as a quotient of integer casts, the form of Mathlib's lemmas on the
numerator and denominator of a quotient of coprime integers. -/
private theorem sternBrocot_eq_intCast_div (w : List Bool) :
    sternBrocot w =
      (((sternBrocotBounds w).1.1 + (sternBrocotBounds w).2.1 : ℕ) : ℤ) /
        (((sternBrocotBounds w).1.2 + (sternBrocotBounds w).2.2 : ℕ) : ℤ) := by
  push_cast
  exact sternBrocot_eq_div w

/-- The denominator `b + d` is positive, in `ℤ`. -/
private theorem intCast_add_pos (w : List Bool) :
    (0 : ℤ) < ((sternBrocotBounds w).1.2 + (sternBrocotBounds w).2.2 : ℕ) :=
  Int.natCast_pos.2 (sternBrocotBounds_fst_snd_add_snd_snd_pos w)

/-- The coprimality of `a + c` and `b + d`, for their integer casts. -/
private theorem coprime_natAbs_intCast (w : List Bool) :
    (((sternBrocotBounds w).1.1 + (sternBrocotBounds w).2.1 : ℕ) : ℤ).natAbs.Coprime
      (((sternBrocotBounds w).1.2 + (sternBrocotBounds w).2.2 : ℕ) : ℤ).natAbs := by
  simpa only [Int.natAbs_natCast] using coprime_add_add_sternBrocotBounds w

/-- The value of a node with bounds `((a, b), (c, d))` has numerator `a + c`: the fraction
`(a + c) / (b + d)` is in lowest terms. -/
theorem num_sternBrocot (w : List Bool) :
    (sternBrocot w).num = ((sternBrocotBounds w).1.1 + (sternBrocotBounds w).2.1 : ℕ) := by
  rw [sternBrocot_eq_intCast_div]
  exact Rat.num_div_eq_of_coprime (intCast_add_pos w) (coprime_natAbs_intCast w)

/-- The value of a node with bounds `((a, b), (c, d))` has denominator `b + d`: the fraction
`(a + c) / (b + d)` is in lowest terms. -/
theorem den_sternBrocot (w : List Bool) :
    (sternBrocot w).den = (sternBrocotBounds w).1.2 + (sternBrocotBounds w).2.2 := by
  rw [sternBrocot_eq_intCast_div]
  exact Int.natCast_inj.1
    (Rat.den_div_eq_of_coprime (intCast_add_pos w) (coprime_natAbs_intCast w))

/-- The values of the Stern–Brocot tree are positive. -/
theorem sternBrocot_pos (w : List Bool) : 0 < sternBrocot w := by
  rw [sternBrocot_eq_div]
  exact div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero (sternBrocotBounds_snd_fst_ne_zero w)))) (cast_add_pos w)

/-- The value of a node is greater than its lower bound `a / b`. -/
theorem div_lt_sternBrocot (w : List Bool) :
    ((sternBrocotBounds w).1.1 : ℚ) / (sternBrocotBounds w).1.2 < sternBrocot w := by
  have hb : (0 : ℚ) < (sternBrocotBounds w).1.2 :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (sternBrocotBounds_fst_snd_ne_zero w))
  rw [sternBrocot_eq_div, div_lt_div_iff₀ hb (cast_add_pos w)]
  linarith [cast_det w]

/-- The value of a node and its upper bound `c / d`, cross-multiplied: `value * d < c`. This
holds on the rightmost branch too, where the upper bound is `1 / 0`. -/
theorem sternBrocot_mul_lt (w : List Bool) :
    sternBrocot w * (sternBrocotBounds w).2.2 < (sternBrocotBounds w).2.1 := by
  rw [sternBrocot_eq_div, div_mul_eq_mul_div, div_lt_iff₀ (cast_add_pos w)]
  linarith [cast_det w]

/-- The value of a node is less than its upper bound `c / d`, when the upper bound is finite. -/
theorem sternBrocot_lt_div {w : List Bool} (hd : (sternBrocotBounds w).2.2 ≠ 0) :
    sternBrocot w < ((sternBrocotBounds w).2.1 : ℚ) / (sternBrocotBounds w).2.2 :=
  (lt_div_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd))).2 (sternBrocot_mul_lt w)

/-- The lower bound of the right child of a node is the value of the node. -/
theorem sternBrocotBounds_concat_true_fst_div (w : List Bool) :
    ((sternBrocotBounds (w ++ [true])).1.1 : ℚ) / (sternBrocotBounds (w ++ [true])).1.2 =
      sternBrocot w := by
  simp only [sternBrocotBounds_concat_true, sternBrocot]

/-- The upper bound of the left child of a node is the value of the node. -/
theorem sternBrocotBounds_concat_false_snd_div (w : List Bool) :
    ((sternBrocotBounds (w ++ [false])).2.1 : ℚ) / (sternBrocotBounds (w ++ [false])).2.2 =
      sternBrocot w := by
  simp only [sternBrocotBounds_concat_false, sternBrocot]

/-! ### The bounds of a subtree -/

/-- The lower bounds increase along a path: the lower bound at `w ++ v` is at least the lower
bound at `w`. -/
theorem sternBrocotBounds_fst_div_le_append (w v : List Bool) :
    ((sternBrocotBounds w).1.1 : ℚ) / (sternBrocotBounds w).1.2 ≤
      (sternBrocotBounds (w ++ v)).1.1 / (sternBrocotBounds (w ++ v)).1.2 := by
  induction v using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton v r ih =>
    rw [← List.append_assoc]
    cases r
    · -- The left child has the same lower bound.
      simpa only [sternBrocotBounds_concat_false] using ih
    · -- The lower bound of the right child is the value of its parent.
      rw [sternBrocotBounds_concat_true_fst_div]
      exact ih.trans (div_lt_sternBrocot (w ++ v)).le

/-- If the upper bound at `w` is finite, so is the upper bound at every node below `w`. -/
theorem sternBrocotBounds_append_snd_snd_ne_zero {w : List Bool}
    (hd : (sternBrocotBounds w).2.2 ≠ 0) (v : List Bool) :
    (sternBrocotBounds (w ++ v)).2.2 ≠ 0 := by
  induction v using List.reverseRecOn with
  | nil => rwa [List.append_nil]
  | append_singleton v r ih =>
    rw [← List.append_assoc]
    cases r
    · simp only [sternBrocotBounds_concat_false, Prod.snd_add]
      exact (Nat.add_pos_right _ (Nat.pos_of_ne_zero ih)).ne'
    · simpa only [sternBrocotBounds_concat_true] using ih

/-- The upper bounds decrease along a path: if the upper bound at `w` is finite, the upper bound
at `w ++ v` is at most the upper bound at `w`. -/
theorem sternBrocotBounds_append_snd_div_le {w : List Bool}
    (hd : (sternBrocotBounds w).2.2 ≠ 0) (v : List Bool) :
    ((sternBrocotBounds (w ++ v)).2.1 : ℚ) / (sternBrocotBounds (w ++ v)).2.2 ≤
      (sternBrocotBounds w).2.1 / (sternBrocotBounds w).2.2 := by
  induction v using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton v r ih =>
    rw [← List.append_assoc]
    cases r
    · -- The upper bound of the left child is the value of its parent.
      rw [sternBrocotBounds_concat_false_snd_div]
      exact (sternBrocot_lt_div (sternBrocotBounds_append_snd_snd_ne_zero hd v)).le.trans ih
    · -- The right child has the same upper bound.
      simpa only [sternBrocotBounds_concat_true] using ih

/-! ### The values of a subtree -/

/-- **The right subtree lies above its root.** Every node of the right subtree of `w` has a
larger value than `w`. -/
theorem sternBrocot_lt_sternBrocot_append_true (w v : List Bool) :
    sternBrocot w < sternBrocot (w ++ true :: v) := by
  -- The value at `w` is the lower bound of the right child of `w`.
  have hlower := sternBrocotBounds_fst_div_le_append (w ++ [true]) v
  rw [sternBrocotBounds_concat_true_fst_div, List.append_assoc, List.singleton_append] at hlower
  exact hlower.trans_lt (div_lt_sternBrocot _)

/-- **The left subtree lies below its root.** Every node of the left subtree of `w` has a smaller
value than `w`. -/
theorem sternBrocot_append_false_lt (w v : List Bool) :
    sternBrocot (w ++ false :: v) < sternBrocot w := by
  -- The value at `w` is the upper bound of the left child of `w`, which is finite.
  have hd : (sternBrocotBounds (w ++ [false])).2.2 ≠ 0 := by
    simp only [sternBrocotBounds_concat_false, Prod.snd_add]
    exact (sternBrocotBounds_fst_snd_add_snd_snd_pos w).ne'
  have hd' := sternBrocotBounds_append_snd_snd_ne_zero hd v
  have hupper := sternBrocotBounds_append_snd_div_le hd v
  rw [sternBrocotBounds_concat_false_snd_div] at hupper
  rw [List.append_assoc, List.singleton_append] at hupper hd'
  exact (sternBrocot_lt_div hd').trans_le hupper

/-! ### Every positive rational occurs exactly once -/

/-- Let `((a, b), (c, d))` be the bounds of `w`. If `U = b * num q - a * den q` and
`V = c * den q - d * num q` are positive, then some node of the subtree of `w` has value `q`. -/
private theorem exists_sternBrocot_append_eq_of_pos (q : ℚ) (w : List Bool)
    (hU : 0 < ((sternBrocotBounds w).1.2 : ℤ) * q.num - (sternBrocotBounds w).1.1 * q.den)
    (hV : 0 < ((sternBrocotBounds w).2.1 : ℤ) * q.den - (sternBrocotBounds w).2.2 * q.num) :
    ∃ v, sternBrocot (w ++ v) = q := by
  -- Induct on a bound `n` for `U + V`. If `U = V`, the value of `w` is `q`; if `U < V` the
  -- left child has `(U, V - U)`, and if `U > V` the right child has `(U - V, V)`.
  suffices h : ∀ (n : ℕ) (w : List Bool),
      0 < ((sternBrocotBounds w).1.2 : ℤ) * q.num - (sternBrocotBounds w).1.1 * q.den →
      0 < ((sternBrocotBounds w).2.1 : ℤ) * q.den - (sternBrocotBounds w).2.2 * q.num →
      ((sternBrocotBounds w).1.2 : ℤ) * q.num - (sternBrocotBounds w).1.1 * q.den +
          ((sternBrocotBounds w).2.1 * q.den - (sternBrocotBounds w).2.2 * q.num) ≤ n →
      ∃ v, sternBrocot (w ++ v) = q from
    h _ w hU hV (Int.self_le_toNat _)
  clear hU hV
  intro n
  induction n with
  | zero =>
    intro w hU hV hn
    push_cast at hn
    linarith
  | succ n ih =>
    intro w hU hV hn
    have hpos := sternBrocotBounds_fst_snd_add_snd_snd_pos w
    have hval := sternBrocot_eq_div w
    have hleft := sternBrocotBounds_concat_false w
    have hright := sternBrocotBounds_concat_true w
    rcases hB : sternBrocotBounds w with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rw [hB] at hU hV hn hpos hval hleft hright
    dsimp only at hU hV hn hpos hval hleft hright
    push_cast at hn
    rcases lt_trichotomy ((b : ℤ) * q.num - a * q.den) (c * q.den - d * q.num)
      with hlt | heq | hgt
    · -- `U < V`: the target lies in the left subtree.
      obtain ⟨v, hv⟩ := ih (w ++ [false])
        (by rw [hleft]; dsimp only; linarith)
        (by rw [hleft]; dsimp only [Prod.fst_add, Prod.snd_add]; push_cast; linarith)
        (by rw [hleft]; dsimp only [Prod.fst_add, Prod.snd_add]; push_cast; linarith)
      exact ⟨false :: v, by rwa [List.append_assoc, List.singleton_append] at hv⟩
    · -- `U = V`: the target is the value at `w`, since `num q * (b + d) = (a + c) * den q`.
      refine ⟨[], ?_⟩
      have hbd : ((b + d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
      have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
      push_cast at hbd
      have hcross : ((a + c : ℕ) : ℤ) * q.den = q.num * ((b + d : ℕ) : ℤ) := by
        push_cast
        linarith
      rw [List.append_nil, hval, ← Rat.num_div_den q, div_eq_div_iff hbd hden]
      exact_mod_cast hcross
    · -- `U > V`: the target lies in the right subtree.
      obtain ⟨v, hv⟩ := ih (w ++ [true])
        (by rw [hright]; dsimp only [Prod.fst_add, Prod.snd_add]; push_cast; linarith)
        (by rw [hright]; dsimp only; linarith)
        (by rw [hright]; dsimp only [Prod.fst_add, Prod.snd_add]; push_cast; linarith)
      exact ⟨true :: v, by rwa [List.append_assoc, List.singleton_append] at hv⟩

/-- **The subtree of a node.** The values of the nodes of the subtree of `w` are exactly the
rationals `q` strictly between the bounds `a / b` and `c / d` of `w`. The upper inequality is
cross-multiplied, `q * d < c`: on the rightmost branch, where the upper bound is `1 / 0`, it holds
for every `q`. -/
theorem exists_sternBrocot_append_eq_iff {w : List Bool} {q : ℚ} :
    (∃ v, sternBrocot (w ++ v) = q) ↔
      ((sternBrocotBounds w).1.1 : ℚ) / (sternBrocotBounds w).1.2 < q ∧
        q * (sternBrocotBounds w).2.2 < (sternBrocotBounds w).2.1 := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨(sternBrocotBounds_fst_div_le_append w v).trans_lt (div_lt_sternBrocot _), ?_⟩
    by_cases hd : (sternBrocotBounds w).2.2 = 0
    · rw [hd, Nat.cast_zero, mul_zero, Nat.cast_pos]
      exact Nat.pos_of_ne_zero (sternBrocotBounds_snd_fst_ne_zero w)
    · rw [← lt_div_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd))]
      exact (sternBrocot_lt_div (sternBrocotBounds_append_snd_snd_ne_zero hd v)).trans_le
        (sternBrocotBounds_append_snd_div_le hd v)
  · rintro ⟨hlo, hhi⟩
    have hb : (0 : ℚ) < (sternBrocotBounds w).1.2 :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (sternBrocotBounds_fst_snd_ne_zero w))
    have hden : (0 : ℚ) < q.den := Nat.cast_pos.2 q.den_pos
    rw [← Rat.num_div_den q, div_lt_div_iff₀ hb hden] at hlo
    rw [← Rat.num_div_den q, div_mul_eq_mul_div, div_lt_iff₀ hden] at hhi
    -- Clear denominators: `U = b * num q - a * den q` and `V = c * den q - d * num q` are
    -- positive integers.
    have hlo' : ((sternBrocotBounds w).1.1 : ℤ) * q.den < q.num * (sternBrocotBounds w).1.2 := by
      exact_mod_cast hlo
    have hhi' : q.num * ((sternBrocotBounds w).2.2 : ℤ) < (sternBrocotBounds w).2.1 * q.den := by
      exact_mod_cast hhi
    exact exists_sternBrocot_append_eq_of_pos q w (by linarith) (by linarith)

/-- **Every positive rational occurs in the Stern–Brocot tree.** The values of the Stern–Brocot
tree are exactly the positive rationals. -/
theorem range_sternBrocot : Set.range sternBrocot = Set.Ioi 0 := by
  ext q
  simpa using exists_sternBrocot_append_eq_iff (w := []) (q := q)

/-- **Every positive rational occurs only once in the Stern–Brocot tree.** Distinct paths have
distinct values. -/
theorem sternBrocot_injective : Function.Injective sternBrocot := by
  -- Two paths either diverge, and then their values are separated by the value at the node where
  -- they diverge, or one lies in a subtree of the other.
  -- Induct on the path `w`, generalising over a common prefix `u`.
  suffices h : ∀ w u w' : List Bool, sternBrocot (u ++ w) = sternBrocot (u ++ w') → w = w' from
    fun w w' hw => h w [] w' hw
  intro w
  induction w with
  | nil =>
    rintro u (_ | ⟨_ | _, v⟩) h
    · rfl
    all_goals rw [List.append_nil] at h
    · exact absurd h (sternBrocot_append_false_lt u v).ne'
    · exact absurd h (sternBrocot_lt_sternBrocot_append_true u v).ne
  | cons b v ih =>
    rintro u (_ | ⟨b', v'⟩) h
    · rw [List.append_nil] at h
      cases b
      · exact absurd h (sternBrocot_append_false_lt u v).ne
      · exact absurd h (sternBrocot_lt_sternBrocot_append_true u v).ne'
    · cases b <;> cases b'
      · rw [ih (u ++ [false]) v' (by simpa only [List.append_assoc, List.singleton_append])]
      · -- The paths diverge at `u`: the left one ends below `u`, the right one above.
        exact absurd h ((sternBrocot_append_false_lt u v).trans
          (sternBrocot_lt_sternBrocot_append_true u v')).ne
      · exact absurd h ((sternBrocot_append_false_lt u v').trans
          (sternBrocot_lt_sternBrocot_append_true u v)).ne'
      · rw [ih (u ++ [true]) v' (by simpa only [List.append_assoc, List.singleton_append])]

/-- Two nodes of the Stern–Brocot tree have the same value only if they are the same node. -/
@[simp]
theorem sternBrocot_inj {w w' : List Bool} : sternBrocot w = sternBrocot w' ↔ w = w' :=
  sternBrocot_injective.eq_iff

/-! ### Examples -/

/-- The root is `1 / 1`. -/
example : sternBrocot [] = 1 := by
  norm_num [sternBrocot_eq_div]

/-- The left child of the root has bounds `0 / 1` and `1 / 1`, and value `1 / 2`. -/
example : sternBrocotBounds [false] = ((0, 1), (1, 1)) ∧ sternBrocot [false] = 1 / 2 := by
  have h : sternBrocotBounds [false] = ((0, 1), (1, 1)) := by
    simp [sternBrocotBounds_eq_foldl]
  exact ⟨h, by norm_num [sternBrocot_eq_div, h]⟩

/-- The right child of the root has bounds `1 / 1` and `1 / 0`, and value `2 / 1`. -/
example : sternBrocotBounds [true] = ((1, 1), (1, 0)) ∧ sternBrocot [true] = 2 := by
  have h : sternBrocotBounds [true] = ((1, 1), (1, 0)) := by
    simp [sternBrocotBounds_eq_foldl]
  exact ⟨h, by norm_num [sternBrocot_eq_div, h]⟩

/-- Left, then right: bounds `1 / 2` and `1 / 1`, and value `2 / 3`. -/
example : sternBrocotBounds [false, true] = ((1, 2), (1, 1)) ∧
    sternBrocot [false, true] = 2 / 3 := by
  have h : sternBrocotBounds [false, true] = ((1, 2), (1, 1)) := by
    simp [sternBrocotBounds_eq_foldl]
  exact ⟨h, by norm_num [sternBrocot_eq_div, h]⟩

/-- The node `1 / 2` is stored with denominator `2`, in lowest terms. -/
example : (sternBrocot [false]).den = 2 := by
  have h : sternBrocotBounds [false] = ((0, 1), (1, 1)) := by
    simp [sternBrocotBounds_eq_foldl]
  simp [den_sternBrocot, h]

/-- `3 / 8 = [0; 2, 1, 2]` is the value along left, left, right, left, through `1 / 2`, `1 / 3`
and `2 / 5`. -/
example : sternBrocot [false, false, true, false] = 3 / 8 := by
  have h : sternBrocotBounds [false, false, true, false] = ((1, 3), (2, 5)) := by
    simp [sternBrocotBounds_eq_foldl]
  norm_num [sternBrocot_eq_div, h]

end TauCeti
