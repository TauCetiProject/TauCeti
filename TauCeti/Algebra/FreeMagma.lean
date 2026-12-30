/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Free
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith

/-!
# Leaves, depth and weight of free magmas, and the number of trees

The list of leaves records the generators in a formal non-associative product or sum, in order.
Its length agrees with the existing free-magma length. The depth counts operations along the
longest path from a leaf to the root, and is strictly smaller than the number of leaves.
Both projections commute with relabelling. They support reasoning about evaluation trees
without choosing an operation on the leaf values.

Given a weight `w x` for every generator `x`, the weight of a tree is the sum of the weights of its
leaves, in order. When all weights are positive integers, a tree has at most its weight many leaves.
Over `q` generators there are at most `(q + 2) ^ 3 ^ n` trees with at most `n` leaves.

The leaf and depth constructions are adapted from `lean-NASC`
(https://github.com/bjbraams/lean-NASC), `NASC/FloatingPoint/RoundingError.lean`.
-/

public section

namespace FreeMagma

variable {ι κ : Type*}

/-- The leaves in evaluation order. -/
@[to_additive /-- The leaves in evaluation order. -/]
def leaves : FreeMagma ι → List ι
  | .of i => [i]
  | .mul a b => a.leaves ++ b.leaves

@[to_additive (attr := simp)]
theorem leaves_of (i : ι) : (of i).leaves = [i] := (rfl)

@[to_additive (attr := simp)]
theorem leaves_mul (a b : FreeMagma ι) : (a * b).leaves = a.leaves ++ b.leaves := (rfl)

/-- The length of the leaf list is the length of the free magma. -/
@[to_additive (attr := simp)]
theorem length_leaves (t : FreeMagma ι) : t.leaves.length = t.length := by
  induction t using FreeMagma.recOnMul with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [iha, ihb]

/-- The depth, the largest number of multiplications on a path from a leaf to the root. -/
@[to_additive
  /-- The depth, the largest number of additions on a path from a leaf to the root. -/]
def depth : FreeMagma ι → ℕ
  | .of _ => 0
  | .mul a b => max a.depth b.depth + 1

@[to_additive (attr := simp)]
theorem depth_of (i : ι) : (of i).depth = 0 := (rfl)

@[to_additive (attr := simp)]
theorem depth_mul (a b : FreeMagma ι) : (a * b).depth = max a.depth b.depth + 1 := (rfl)

/-- Every tree has more leaves than the number of multiplications on any path. -/
@[to_additive /-- Every tree has more leaves than the number of additions on any path. -/]
theorem depth_lt_length (t : FreeMagma ι) : t.depth < t.length := by
  induction t using FreeMagma.recOnMul with
  | ih1 i => simp
  | ih2 a b iha ihb =>
    simp only [depth_mul, length]
    omega

@[to_additive (attr := simp)]
theorem leaves_map (f : ι → κ) (t : FreeMagma ι) : (map f t).leaves = t.leaves.map f := by
  induction t using FreeMagma.recOnMul with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [iha, ihb]

@[to_additive (attr := simp)]
theorem depth_map (f : ι → κ) (t : FreeMagma ι) : (map f t).depth = t.depth := by
  induction t using FreeMagma.recOnMul with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [iha, ihb]

/-! ### Weights -/

section Weight

variable {M : Type*} [AddMonoid M]

/-- The weight of a tree whose leaf `i` has weight `w i`: the sum of the weights of its leaves, in
order. -/
@[to_additive
  /-- The weight of a tree whose leaf `i` has weight `w i`: the sum of the weights of its leaves, in
  order. -/]
def weight (w : ι → M) (t : FreeMagma ι) : M :=
  (t.leaves.map w).sum

/-- The weight of a tree is the sum of the weights of its leaves. -/
@[to_additive /-- The weight of a tree is the sum of the weights of its leaves. -/]
theorem weight_def (w : ι → M) (t : FreeMagma ι) : t.weight w = (t.leaves.map w).sum := (rfl)

/-- A leaf has its prescribed weight. -/
@[to_additive (attr := simp) /-- A leaf has its prescribed weight. -/]
theorem weight_of (w : ι → M) (i : ι) : (of i).weight w = w i := by simp [weight_def]

/-- Multiplying two trees adds their weights. -/
@[to_additive (attr := simp) /-- Adding two trees adds their weights. -/]
theorem weight_mul (w : ι → M) (a b : FreeMagma ι) :
    (a * b).weight w = a.weight w + b.weight w := by simp [weight_def]

/-- Relabelling the leaves along `f` precomposes the weight with `f`. -/
@[to_additive (attr := simp) /-- Relabelling the leaves along `f` precomposes the weight with
`f`. -/]
theorem weight_map (w : κ → M) (f : ι → κ) (t : FreeMagma ι) :
    (map f t).weight w = t.weight (w ∘ f) := by simp [weight_def]

/-- If every leaf has the same weight `c`, the weight of a tree is `c` times its number of
leaves. -/
@[to_additive (attr := simp) /-- If every leaf has the same weight `c`, the weight of a tree is `c`
times its number of leaves. -/]
theorem weight_const (c : M) (t : FreeMagma ι) : t.weight (fun _ => c) = t.length • c := by
  simp [weight_def, List.map_const']

/-- If every leaf has weight at least one, a tree has at most its weight many leaves. -/
@[to_additive /-- If every leaf has weight at least one, a tree has at most its weight many
leaves. -/]
theorem length_le_weight {w : ι → ℕ} {t : FreeMagma ι} (hw : ∀ i ∈ t.leaves, 1 ≤ w i) :
    t.length ≤ t.weight w := by
  simpa [weight_def] using List.length_le_sum_of_one_le (t.leaves.map w) (by simpa using hw)

end Weight

/-! ### Counting trees -/

/-- A tree with at most `n + 1` leaves is a generator or a product of two trees with at most `n`
leaves. -/
@[to_additive]
private theorem setOf_length_le_succ_subset (n : ℕ) :
    {t : FreeMagma ι | t.length ≤ n + 1} ⊆ Set.range of ∪
      Set.image2 (· * ·) {t | t.length ≤ n} {t | t.length ≤ n} := by
  intro t ht
  cases t with
  | of i => exact .inl ⟨i, rfl⟩
  | mul a b =>
    have ha := a.length_pos
    have hb := b.length_pos
    simp only [Set.mem_ofPred_eq, length] at ht
    exact .inr ⟨a, by simp only [Set.mem_ofPred_eq]; omega,
      b, by simp only [Set.mem_ofPred_eq]; omega, rfl⟩

/-- Over finitely many generators there are finitely many trees with at most `n` leaves. -/
@[to_additive
  /-- Over finitely many generators there are finitely many trees with at most `n` leaves. -/]
theorem finite_setOf_length_le [Finite ι] (n : ℕ) : {t : FreeMagma ι | t.length ≤ n}.Finite := by
  induction n with
  | zero => simp [(length_pos _).ne']
  | succ n ih =>
    exact ((Set.finite_range _).union (ih.image2 _ ih)).subset (setOf_length_le_succ_subset n)

/-- **Counting trees.** Over `q` generators there are at most `(q + 2) ^ 3 ^ n` trees with at most
`n` leaves. -/
@[to_additive /-- **Counting trees.** Over `q` generators there are at most `(q + 2) ^ 3 ^ n` trees
with at most `n` leaves. -/]
theorem ncard_setOf_length_le (n : ℕ) :
    {t : FreeMagma ι | t.length ≤ n}.ncard ≤ (Nat.card ι + 2) ^ 3 ^ n := by
  rcases finite_or_infinite ι with _ | _
  swap
  · -- Over infinitely many generators the set is empty or infinite, so its `ncard` is zero.
    rcases n with _ | n
    · simp [(length_pos _).ne']
    · rw [Set.Infinite.ncard]
      · exact Nat.zero_le _
      · refine (Set.infinite_range_of_injective (f := (of : ι → FreeMagma ι))
          fun _ _ h => by simpa using congrArg leaves h).mono ?_
        rintro _ ⟨i, rfl⟩
        simp
  induction n with
  | zero => simp [(length_pos _).ne']
  | succ n ih =>
    have hfin := finite_setOf_length_le (ι := ι) n
    set b := (Nat.card ι + 2) ^ 3 ^ n
    have hb : Nat.card ι + 2 ≤ b := Nat.le_self_pow (pow_ne_zero n three_ne_zero) _
    calc {t : FreeMagma ι | t.length ≤ n + 1}.ncard
        ≤ Nat.card ι + b * b := by
          refine (Set.ncard_le_ncard (setOf_length_le_succ_subset n)
            ((Set.finite_range _).union (hfin.image2 _ hfin))).trans
            ((Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ ?_))
          · exact (Nat.card_coe_set_eq _).symm.trans_le (Finite.card_range_le _)
          · exact (Set.ncard_image2_le hfin hfin).trans (Nat.mul_le_mul ih ih)
      _ ≤ b ^ 3 := by nlinarith [Nat.mul_le_mul_right (b * b) hb]
      _ = (Nat.card ι + 2) ^ 3 ^ (n + 1) := by rw [← pow_mul, ← pow_succ]

end FreeMagma
