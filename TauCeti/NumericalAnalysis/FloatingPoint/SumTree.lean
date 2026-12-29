/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.StandardModel
public import TauCeti.Algebra.FreeMagma
public import Mathlib.Data.List.FinRange
import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.SumError
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summation on trees

Every scheme that sums a list of terms by repeatedly replacing two members by their computed sum
(recursive summation in any order, pairwise summation, insertion) is the evaluation of a binary
tree `FreeAddMagma ι` whose leaves are the terms, with one rounding at each internal node. The
depth of the tree, the largest number of additions on a path from a leaf to the root, controls
the error under the standard model of floating-point arithmetic. With correct rounding to nearest
in a floating-point format, terms that are numbers of the format and no overflow, the error of
every tree with `n` leaves is at most `(n - 1) u` times the sum of the absolute values of the
terms, without the second-order terms of `γ_{n-1}`.

## Main definitions

* `FreeAddMagma ι`: binary summation trees with leaves in `ι`, with their leaves in evaluation
  order (`FreeAddMagma.leaves`), depth (`FreeAddMagma.depth`), relabelling
  (`FreeAddMagma.map`) and evaluation with a rounding map `rnd` at every addition
  (`FreeAddMagma.roundedEval`).
* `FreeAddMagma.HasStableEvaluation`, `FreeAddMagma.HasInverseRelativeError`: the standard
  model `∘(a + b) = (a + b)(1 + δ)` and its inverse form `a + b = ∘(a + b)(1 + δ)`, `|δ| ≤ u`, at
  every addition.
* `FreeAddMagma.sumAbsComputed`: the sum of the absolute values of the computed partial sums.
* `FreeAddMagma.SumsBoundedBy`: no overflow, every exact sum that is rounded is at most `M` in
  absolute value.
* `FreeAddMagma.leftComb n`, `FreeAddMagma.balanced r`: recursive summation of `n + 1`
  terms and pairwise summation of `2 ^ r` terms.

## Main results

* `FreeAddMagma.leftComb_balanced`: `leftComb n` has leaves `0, …, n` and depth `n`;
  `balanced r` has leaves `0, …, 2 ^ r - 1` and depth `r`.
* `FreeAddMagma.exists_roundedEval_eq_sum_mul`: **backward error**. A tree summing `n` terms, each
  once, under the standard model with `(n - 1) u < 1` has depth at most `n - 1` and returns
  `∑ xᵢ (1 + εᵢ)` with `|εᵢ| ≤ γ_depth`.
* `FreeAddMagma.exists_roundedEval_mul_eq_sum_map_leaves_mul`: **backward error relative to one
  leaf**. For a tree with `n` distinct leaves and `(n - 1) u < 1`, the computed sum times
  `1 + θ₀`, `|θ₀| ≤ γ_(n-1)`, is `x i₀ + ∑ xᵢ (1 + εᵢ)` over the other leaves, `|εᵢ| ≤ γ_(n-2)`.
* `FreeAddMagma.abs_roundedEval_sub_sum_le`: **forward error** `|S' - S| ≤ γ_depth ∑ |xᵢ|` for the
  computed sum `S'`, hence `≤ γ_{n-1} ∑ |xᵢ|`.
* `FreeAddMagma.abs_roundedEval_balanced_sub_sum_le`: **pairwise summation** of `2 ^ r` terms has
  forward error at most `γ_r ∑ |xᵢ|` whenever `r u < 1`.
* `FreeAddMagma.abs_roundedEval_sub_sum_le_computed`: **a posteriori bound**. Under the inverse
  model,
  `|S' - S| ≤ u ∑ |Tᵢ'|` over the computed partial sums `Tᵢ'`.
* `FreeAddMagma.hasStableEvaluation_of_isRoundToNearest`,
  `FreeAddMagma.hasInverseRelativeError_of_isRoundToNearest`: with correct rounding to nearest
  in a floating-point format, terms that are numbers of the format and no overflow, both models
  hold with the unit roundoff of rounding to nearest, so the bounds above apply to actual
  floating-point sums.
* `FreeAddMagma.abs_roundedEval_sub_sum_le_of_isRoundToNearest`: **Rump's bound**. With correct
  rounding to nearest, terms that are numbers of the format and no overflow, summation of `n`
  terms on any tree has error at most `(n - 1) u ∑ |xᵢ|`, for every `n`.
* `FreeAddMagma.abs_roundedEval_sub_sum_map_leaves_le_of_hasRelativeError`: **the Jeannerod–Rump
  bound**. If the `k` leaves are themselves rounded, numbers of the format within relative error
  `u` of reals `pᵢ`, the computed sum is within `k u ∑ |pᵢ|` of `∑ pᵢ`; this gives the bound
  `n u` for inner products.

The general forms `FreeAddMagma.abs_roundedEval_sub_sum_map_leaves_le` and
`FreeAddMagma.abs_roundedEval_sub_sum_map_leaves_le_of_isRoundToNearest` (any tree, terms possibly
repeated) and `FreeAddMagma.exists_roundedEval_eq_sum_map_leaves_mul` (leaves without repetition)
are stated for the list of leaves.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Algorithm 4.1 and (4.1)–(4.6), pp. 89–92, and the proof of Lemma 8.4, p. 154.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  Algorithm 5.5, (5.5) and (5.13), pp. 168–178; Theorem 5.1, p. 171, and its extension to
  every summation order, p. 172.
* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, Theorem 2.1 / (2.5), p. 303.
* S. M. Rump, *Error estimation of floating-point summation and dot product*, BIT Numerical
  Mathematics 52 (2012), 201–220 (the bound `(n - 1) u` for recursive summation).
* C.-P. Jeannerod and S. M. Rump, *Improved error bounds for inner products in floating-point
  arithmetic*, SIAM J. Matrix Anal. Appl. 34 (2013), 338–344 (the bound for every order).

The evaluation and the standard-model predicates, the forward error bound and the
a posteriori bound are adapted from `lean-NASC` (https://github.com/bjbraams/lean-NASC),
`NASC/FloatingPoint/RoundingError.lean` (`SumTree`, `abs_eval_sub_sum_le_of_leaf_error`,
`depth_lt_length_leaves`, `abs_eval_sub_sum_le_computed`).
-/

public section

noncomputable section

open TauCeti

namespace FreeAddMagma

variable {ι κ : Type*}

/-! ### Evaluation and the arithmetic models -/

/-- Evaluation with one rounding at each addition. -/
def roundedEval (rnd : ℝ → ℝ) (x : ι → ℝ) : FreeAddMagma ι → ℝ
  | .of i => x i
  | .add a b => rnd (a.roundedEval rnd x + b.roundedEval rnd x)

@[simp]
theorem roundedEval_of (rnd : ℝ → ℝ) (x : ι → ℝ) (i : ι) : (of i).roundedEval rnd x = x i := (rfl)

@[simp]
theorem roundedEval_add (rnd : ℝ → ℝ) (x : ι → ℝ) (a b : FreeAddMagma ι) :
    (a + b).roundedEval rnd x = rnd (a.roundedEval rnd x + b.roundedEval rnd x) := (rfl)

/-- Evaluating a relabelled tree is evaluating the tree on the relabelled terms. -/
@[simp]
theorem roundedEval_map (rnd : ℝ → ℝ) (x : κ → ℝ) (f : ι → κ) (t : FreeAddMagma ι) :
    (map f t).roundedEval rnd x = t.roundedEval rnd (x ∘ f) := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [iha, ihb]

/-- Exact addition evaluates a tree to the sum of its leaves. -/
@[simp]
theorem roundedEval_id (x : ι → ℝ) (t : FreeAddMagma ι) :
    t.roundedEval id x = (t.leaves.map x).sum := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [iha, ihb]

/-- If the terms and all values of the rounding map lie in a set `s`, then so does the computed
sum. -/
theorem roundedEval_mem {s : Set ℝ} {rnd : ℝ → ℝ} {x : ι → ℝ} (hrnd : ∀ y, rnd y ∈ s)
    (hx : ∀ i, x i ∈ s) (t : FreeAddMagma ι) : t.roundedEval rnd x ∈ s := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => exact hx i
  | ih2 a b _ _ => exact hrnd _

/-- The standard model `∘(a + b) = (a + b)(1 + δ)`, `|δ| ≤ u`, at every addition. -/
def HasStableEvaluation (rnd : ℝ → ℝ) (x : ι → ℝ) (u : ℝ) : FreeAddMagma ι → Prop
  | .of _ => True
  | .add a b =>
    a.HasStableEvaluation rnd x u ∧ b.HasStableEvaluation rnd x u ∧
      HasRelativeError u (a.roundedEval rnd x + b.roundedEval rnd x) ((a + b).roundedEval rnd x)

@[simp]
theorem hasStableEvaluation_of (rnd : ℝ → ℝ) (x : ι → ℝ) (u : ℝ) (i : ι) :
    (of i).HasStableEvaluation rnd x u := trivial

@[simp]
theorem hasStableEvaluation_add_iff {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ} {a b : FreeAddMagma ι} :
    (a + b).HasStableEvaluation rnd x u ↔
      a.HasStableEvaluation rnd x u ∧ b.HasStableEvaluation rnd x u ∧
        HasRelativeError u (a.roundedEval rnd x + b.roundedEval rnd x)
          ((a + b).roundedEval rnd x) :=
  Iff.rfl

/-- The standard model is preserved by relabelling the terms. -/
@[simp]
theorem hasStableEvaluation_map (rnd : ℝ → ℝ) (x : κ → ℝ) (u : ℝ)
    (f : ι → κ) (t : FreeAddMagma ι) :
    (map f t).HasStableEvaluation rnd x u ↔ t.HasStableEvaluation rnd (x ∘ f) u := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [hasStableEvaluation_add_iff, iha, ihb]

/-- Exact addition satisfies the standard model for every `0 ≤ u`. -/
theorem hasStableEvaluation_id (x : ι → ℝ) (t : FreeAddMagma ι) {u : ℝ} (hu : 0 ≤ u) :
    t.HasStableEvaluation id x u := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb => exact ⟨iha, ihb, hasRelativeError_self hu⟩

/-- The inverse model `a + b = ∘(a + b)(1 + δ)`, `|δ| ≤ u`, at every addition. -/
def HasInverseRelativeError (rnd : ℝ → ℝ) (x : ι → ℝ) (u : ℝ) : FreeAddMagma ι → Prop
  | .of _ => True
  | .add a b =>
    a.HasInverseRelativeError rnd x u ∧ b.HasInverseRelativeError rnd x u ∧
      HasRelativeError u ((a + b).roundedEval rnd x) (a.roundedEval rnd x + b.roundedEval rnd x)

@[simp]
theorem hasInverseRelativeError_of (rnd : ℝ → ℝ) (x : ι → ℝ) (u : ℝ) (i : ι) :
    (of i).HasInverseRelativeError rnd x u := trivial

@[simp]
theorem hasInverseRelativeError_add_iff {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ}
    {a b : FreeAddMagma ι} :
    (a + b).HasInverseRelativeError rnd x u ↔
      a.HasInverseRelativeError rnd x u ∧ b.HasInverseRelativeError rnd x u ∧
        HasRelativeError u ((a + b).roundedEval rnd x)
          (a.roundedEval rnd x + b.roundedEval rnd x) :=
  Iff.rfl

/-- The inverse model is preserved by relabelling the terms. -/
@[simp]
theorem hasInverseRelativeError_map (rnd : ℝ → ℝ) (x : κ → ℝ) (u : ℝ)
    (f : ι → κ) (t : FreeAddMagma ι) :
    (map f t).HasInverseRelativeError rnd x u ↔ t.HasInverseRelativeError rnd (x ∘ f) u := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [hasInverseRelativeError_add_iff, iha, ihb]

/-- `∑ |Tᵢ'|`, the sum of the absolute values of the computed partial sums, one for each
addition. -/
def sumAbsComputed (rnd : ℝ → ℝ) (x : ι → ℝ) : FreeAddMagma ι → ℝ
  | .of _ => 0
  | .add a b =>
    |(a + b).roundedEval rnd x| + a.sumAbsComputed rnd x + b.sumAbsComputed rnd x

@[simp]
theorem sumAbsComputed_of (rnd : ℝ → ℝ) (x : ι → ℝ) (i : ι) :
    (of i).sumAbsComputed rnd x = 0 := (rfl)

@[simp]
theorem sumAbsComputed_add (rnd : ℝ → ℝ) (x : ι → ℝ) (a b : FreeAddMagma ι) :
    (a + b).sumAbsComputed rnd x =
      |rnd (a.roundedEval rnd x + b.roundedEval rnd x)| +
        a.sumAbsComputed rnd x + b.sumAbsComputed rnd x :=
  (rfl)

/-- Relabelling the terms preserves the sum of absolute computed partial sums. -/
@[simp]
theorem sumAbsComputed_map (rnd : ℝ → ℝ) (x : κ → ℝ) (f : ι → κ) (t : FreeAddMagma ι) :
    (map f t).sumAbsComputed rnd x = t.sumAbsComputed rnd (x ∘ f) := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [iha, ihb]

/-- No addition overflows: every exact sum `a + b` of two computed values that the evaluation
rounds has absolute value at most `M`. -/
def SumsBoundedBy (rnd : ℝ → ℝ) (x : ι → ℝ) (M : ℝ) : FreeAddMagma ι → Prop
  | .of _ => True
  | .add a b =>
    a.SumsBoundedBy rnd x M ∧ b.SumsBoundedBy rnd x M ∧
      |a.roundedEval rnd x + b.roundedEval rnd x| ≤ M

@[simp]
theorem sumsBoundedBy_of (rnd : ℝ → ℝ) (x : ι → ℝ) (M : ℝ) (i : ι) :
    (of i).SumsBoundedBy rnd x M := trivial

@[simp]
theorem sumsBoundedBy_add_iff {rnd : ℝ → ℝ} {x : ι → ℝ} {M : ℝ} {a b : FreeAddMagma ι} :
    (a + b).SumsBoundedBy rnd x M ↔
      a.SumsBoundedBy rnd x M ∧ b.SumsBoundedBy rnd x M ∧
        |a.roundedEval rnd x + b.roundedEval rnd x| ≤ M :=
  Iff.rfl

/-- The absence of overflow is preserved by relabelling the terms. -/
@[simp]
theorem sumsBoundedBy_map (rnd : ℝ → ℝ) (x : κ → ℝ) (M : ℝ) (f : ι → κ) (t : FreeAddMagma ι) :
    (map f t).SumsBoundedBy rnd x M ↔ t.SumsBoundedBy rnd (x ∘ f) M := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [sumsBoundedBy_add_iff, iha, ihb]

/-! ### Recursive and pairwise summation -/

/-- Recursive summation `((x₀ + x₁) + x₂) + ⋯ + xₙ`, the left comb. -/
def leftComb : (n : ℕ) → FreeAddMagma (Fin (n + 1))
  | 0 => .of 0
  | n + 1 => map Fin.castSucc (leftComb n) + of (Fin.last (n + 1))

/-- Recursive summation of one term performs no addition. -/
@[simp]
theorem leftComb_zero : leftComb 0 = of 0 := (rfl)

/-- Recursive summation appends the last term to the previous partial sum. -/
@[simp]
theorem leftComb_succ (n : ℕ) :
    leftComb (n + 1) = map Fin.castSucc (leftComb n) + of (Fin.last (n + 1)) := (rfl)

/-- Pairwise summation of `2 ^ r` terms, the balanced tree. -/
def balanced : (r : ℕ) → FreeAddMagma (Fin (2 ^ r))
  | 0 => .of 0
  | r + 1 =>
    map (Fin.cast (by rw [pow_succ, mul_two]) ∘ Fin.castAdd (2 ^ r)) (balanced r) +
      map (Fin.cast (by rw [pow_succ, mul_two]) ∘ Fin.natAdd (2 ^ r)) (balanced r)

/-- Pairwise summation of one term performs no addition. -/
@[simp]
theorem balanced_zero : balanced 0 = of 0 := (rfl)

/-- Pairwise summation joins the balanced sums of the two halves. -/
@[simp]
theorem balanced_succ (r : ℕ) :
    balanced (r + 1) =
      map (Fin.cast (by rw [pow_succ, mul_two]) ∘ Fin.castAdd (2 ^ r)) (balanced r) +
        map (Fin.cast (by rw [pow_succ, mul_two]) ∘ Fin.natAdd (2 ^ r)) (balanced r) := (rfl)

/-- The leaves of recursive summation are the indices in order. -/
@[simp]
theorem leaves_leftComb (n : ℕ) : (leftComb n).leaves = List.finRange (n + 1) := by
  induction n with
  | zero => simp [List.finRange_succ_last]
  | succ n ih => simp [ih, List.finRange_succ_last (n := n + 1)]

/-- Recursive summation of `n + 1` terms has depth `n`. -/
@[simp]
theorem depth_leftComb (n : ℕ) : (leftComb n).depth = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- The leaves of pairwise summation are the indices in order. -/
@[simp]
theorem leaves_balanced (r : ℕ) : (balanced r).leaves = List.finRange (2 ^ r) := by
  induction r with
  | zero => simp [List.finRange_succ_last]
  | succ r ih =>
    simp only [balanced_succ, leaves_add, leaves_map, ih]
    refine List.ext_getElem (by simp [pow_succ, mul_two]) fun i h₁ h₂ ↦ ?_
    rw [List.getElem_append]
    split_ifs with hi
    · simp
    · simp [Fin.ext_iff] at hi ⊢
      omega

/-- Pairwise summation of `2 ^ r` terms has depth `r`. -/
@[simp]
theorem depth_balanced (r : ℕ) : (balanced r).depth = r := by
  induction r with
  | zero => simp
  | succ r ih => simp [ih]

/-- **Recursive and pairwise summation.** `leftComb n` has leaves `0, …, n` and depth `n`, and
`balanced r` has leaves `0, …, 2 ^ r - 1` and depth `r`. -/
theorem leftComb_balanced (n r : ℕ) :
    (leftComb n).leaves = List.finRange (n + 1) ∧ (leftComb n).depth = n ∧
      (balanced r).leaves = List.finRange (2 ^ r) ∧ (balanced r).depth = r := by
  simp

/-! ### Error bounds -/

/-- The standard model at an addition forces `0 ≤ u`, so `0 ≤ u` for a tree with at least one
addition under the standard model. -/
theorem HasStableEvaluation.nonneg {t : FreeAddMagma ι} {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ}
    (ht : t.HasStableEvaluation rnd x u) (hd : 0 < t.depth) : 0 ≤ u := by
  cases t with
  | of i => simp at hd
  | add a b => exact (hasStableEvaluation_add_iff.1 ht).2.2.nonneg

/-- The exact sum of the leaves is at most the sum of their absolute values. -/
private theorem abs_sum_map_leaves_le (x : ι → ℝ) (t : FreeAddMagma ι) :
    |(t.leaves.map x).sum| ≤ (t.leaves.map fun i ↦ |x i|).sum := by
  simpa [Function.comp_def] using
    Multiset.abs_sum_le_sum_abs (s := ((t.leaves.map x : List ℝ) : Multiset ℝ))

private theorem stableEvaluation_add_step {a b : FreeAddMagma ι} {rnd : ℝ → ℝ}
    {x : ι → ℝ} {u : ℝ} (hd : ((a + b).depth : ℝ) * u < 1)
    (ht : (a + b).HasStableEvaluation rnd x u) :
    a.HasStableEvaluation rnd x u ∧ b.HasStableEvaluation rnd x u ∧ 0 ≤ u ∧
      (∀ {k : ℕ}, k ≤ max a.depth b.depth + 1 → (k : ℝ) * u < 1) ∧
      ∃ δ : ℝ, |δ| ≤ roundingGamma u 1 ∧
        (a + b).roundedEval rnd x = (a.roundedEval rnd x + b.roundedEval rnd x) * (1 + δ) := by
  rw [depth_add] at hd
  obtain ⟨ha, hb, hrel⟩ := hasStableEvaluation_add_iff.1 ht
  have hlt {k : ℕ} (hk : k ≤ max a.depth b.depth + 1) : (k : ℝ) * u < 1 :=
    natCast_mul_lt_one_of_le hk hd
  exact ⟨ha, hb, hrel.nonneg, hlt,
    hrel.mono (le_roundingGamma_one (by simpa using hlt (Nat.le_add_left 1 _)))⟩

/-- **Forward error on a tree.** Under the standard model at every addition, with
`depth · u < 1`, the computed sum differs from the exact sum of the leaves by at most
`γ_depth ∑ |xᵢ|`, the sums running over the leaves with multiplicity. -/
theorem abs_roundedEval_sub_sum_map_leaves_le (t : FreeAddMagma ι) {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ}
    (hd : (t.depth : ℝ) * u < 1) (ht : t.HasStableEvaluation rnd x u) :
    |t.roundedEval rnd x - (t.leaves.map x).sum| ≤
      roundingGamma u t.depth * (t.leaves.map fun i ↦ |x i|).sum := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb =>
    obtain ⟨ha, hb, hu, hlt, δ, hδ, hnode⟩ := stableEvaluation_add_step hd ht
    rw [depth_add] at hd ⊢
    set d := max a.depth b.depth
    have hA (v : FreeAddMagma ι) : 0 ≤ (v.leaves.map fun i ↦ |x i|).sum :=
      List.sum_nonneg (by simp)
    -- Each subtree has error at most `γ_d` times its absolute sum.
    have hsub (v : FreeAddMagma ι) (hv : v.depth ≤ d)
        (ih : (v.depth : ℝ) * u < 1 → |v.roundedEval rnd x - (v.leaves.map x).sum| ≤
          roundingGamma u v.depth * (v.leaves.map fun i ↦ |x i|).sum) :
        |v.roundedEval rnd x - (v.leaves.map x).sum| ≤
          roundingGamma u d * (v.leaves.map fun i ↦ |x i|).sum :=
      (ih (hlt (hv.trans d.le_succ))).trans (mul_le_mul_of_nonneg_right
        (roundingGamma_mono hu hv (hlt d.le_succ)) (hA v))
    have hsum :
        |a.roundedEval rnd x + b.roundedEval rnd x -
          ((a.leaves.map x).sum + (b.leaves.map x).sum)| ≤
        roundingGamma u d * ((a.leaves.map fun i ↦ |x i|).sum +
          (b.leaves.map fun i ↦ |x i|).sum) := by
      rw [add_sub_add_comm, mul_add]
      exact (abs_add_le _ _).trans (add_le_add (hsub a (le_max_left _ _) fun h ↦ iha h ha)
        (hsub b (le_max_right _ _) fun h ↦ ihb h hb))
    rw [hnode]
    simp only [leaves_add, List.map_append, List.sum_append]
    refine (abs_mul_one_add_sub_le_of_abs_sub_le hsum ((abs_add_le _ _).trans
      (add_le_add (abs_sum_map_leaves_le x a) (abs_sum_map_leaves_le x b))) hδ).trans ?_
    exact mul_le_mul_of_nonneg_right (roundingGamma_add_add_mul_le hd) (add_nonneg (hA a) (hA b))

/-- **Backward error on a tree.** If no index occurs twice among the leaves, then under the
standard model at every addition, with `depth · u < 1`, the computed sum is
`∑ xᵢ (1 + εᵢ)` over the leaves, with `|εᵢ| ≤ γ_depth` for every index `i`. -/
theorem exists_roundedEval_eq_sum_map_leaves_mul (t : FreeAddMagma ι) (hnd : t.leaves.Nodup)
    {rnd : ℝ → ℝ}
    {x : ι → ℝ} {u : ℝ} (hd : (t.depth : ℝ) * u < 1) (ht : t.HasStableEvaluation rnd x u) :
    ∃ ε : ι → ℝ, t.roundedEval rnd x = (t.leaves.map fun i ↦ x i * (1 + ε i)).sum ∧
      ∀ i, |ε i| ≤ roundingGamma u t.depth := by
  classical
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => exact ⟨0, by simp, by simp⟩
  | ih2 a b iha ihb =>
    obtain ⟨ha, hb, hu, hlt, δ, hδ, hnode⟩ := stableEvaluation_add_step hd ht
    rw [depth_add] at hd ⊢
    rw [leaves_add, List.nodup_append] at hnd
    set d := max a.depth b.depth
    obtain ⟨εa, hεa, hεa'⟩ := iha hnd.1 (hlt ((le_max_left _ _).trans d.le_succ)) ha
    obtain ⟨εb, hεb, hεb'⟩ := ihb hnd.2.1 (hlt ((le_max_right _ _).trans d.le_succ)) hb
    -- The factor of a leaf of `a` (or `b`) is its factor in `a` times the node factor `1 + δ`.
    refine ⟨fun i ↦ if i ∈ a.leaves then (1 + εa i) * (1 + δ) - 1 else (1 + εb i) * (1 + δ) - 1,
      ?_, fun i ↦ ?_⟩
    · have hb' : ∀ i ∈ b.leaves, i ∉ a.leaves := fun i hi hia ↦ hnd.2.2 i hia i hi rfl
      rw [hnode, hεa, hεb]
      simp only [leaves_add, List.map_append, List.sum_append, add_mul,
        ← List.sum_map_mul_right]
      congr 1
      · refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
        simp only [hi, ↓reduceIte]
        ring
      · refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
        simp only [hb' i hi, ↓reduceIte]
        ring
    · have hθ (θ : ℝ) (hθ : |θ| ≤ roundingGamma u d) : |(1 + θ) * (1 + δ) - 1| ≤
          roundingGamma u (d + 1) := by
        simpa using abs_one_add_mul_one_add_sub_one_le hd hθ hδ
      have hmono {k : ℕ} (hk : k ≤ d) : roundingGamma u k ≤ roundingGamma u d :=
        roundingGamma_mono hu hk (hlt d.le_succ)
      dsimp only
      split_ifs
      · exact hθ _ ((hεa' i).trans (hmono (le_max_left _ _)))
      · exact hθ _ ((hεb' i).trans (hmono (le_max_right _ _)))

/-- One addition joining the subtree with the distinguished leaf `i₀` (leaves `ls`) and another
subtree (leaves `lo`): the inverse of the new rounding factor joins the factor on `x i₀`, and the
leaves of `lo` take the factor of `i₀` in the first subtree. -/
private theorem exists_mul_eq_sum_append_step {ls lo : List ι} {i₀ : ι} (hi₀ : i₀ ∈ ls)
    (hdisj : ∀ j ∈ lo, j ∉ ls) {ns no : ℕ} (hns : 1 ≤ ns) (hno : 1 ≤ no) {x εs η : ι → ℝ}
    {u θs δ Ss So : ℝ} (hu : 0 ≤ u) (hn : ((ns + no - 1 : ℕ) : ℝ) * u < 1)
    (hθs : |θs| ≤ roundingGamma u (ns - 1)) (hεs₀ : εs i₀ = 0)
    (hεs : ∀ i ≠ i₀, |εs i| ≤ roundingGamma u (ns - 2))
    (hS : Ss * (1 + θs) = (ls.map fun i ↦ x i * (1 + εs i)).sum)
    (hη : ∀ i, |η i| ≤ roundingGamma u (no - 1)) (hO : So = (lo.map fun i ↦ x i * (1 + η i)).sum)
    (hδ : |δ| ≤ u) :
    ∃ (θ₀ : ℝ) (ε : ι → ℝ), |θ₀| ≤ roundingGamma u (ns + no - 1) ∧ ε i₀ = 0 ∧
      (∀ i ≠ i₀, |ε i| ≤ roundingGamma u (ns + no - 2)) ∧
      (Ss + So) * (1 + δ) * (1 + θ₀) =
        (ls.map fun i ↦ x i * (1 + ε i)).sum + (lo.map fun i ↦ x i * (1 + ε i)).sum := by
  classical
  have hu1 : u < 1 := lt_one_of_natCast_mul_lt_one (by omega) hn
  have hδ0 : 1 + δ ≠ 0 := by linarith [(abs_le.1 hδ).1]
  have hmono {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ ns + no - 1) :
      roundingGamma u j ≤ roundingGamma u k :=
    roundingGamma_mono hu hjk (natCast_mul_lt_one_of_le hk hn)
  -- The new factor on `x i₀` is `(1 + θs) / (1 + δ)`.
  have hθ₀ := abs_one_add_mul_inv_one_add_sub_one_le
    (natCast_mul_lt_one_of_le (k := ns + no - 1) (by omega) hn) hθs hδ
  refine ⟨(1 + θs) * (1 + δ)⁻¹ - 1,
    fun i ↦ if i ∈ ls then εs i else (1 + η i) * (1 + θs) - 1, ?_, by simp [hi₀, hεs₀],
    fun i hi ↦ ?_, ?_⟩
  · exact hθ₀.trans (hmono (by omega) le_rfl)
  · dsimp only
    split_ifs
    · exact (hεs i hi).trans (hmono (by omega) (by omega))
    · have := abs_one_add_mul_one_add_sub_one_le
        (natCast_mul_lt_one_of_le (k := ns + no - 1) (by omega) hn) (hη i) hθs
      simpa [show no - 1 + (ns - 1) = ns + no - 2 by omega] using this
  · rw [add_sub_cancel, show (Ss + So) * (1 + δ) * ((1 + θs) * (1 + δ)⁻¹) =
        Ss * (1 + θs) + So * (1 + θs) by field_simp, hS, hO, ← List.sum_map_mul_right]
    congr 1
    · refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
      simp [hi]
    · refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
      simp only [hdisj i hi, ↓reduceIte]
      ring

/-- **Backward error relative to one leaf.** If no index occurs twice among the `n` leaves, then
under the standard model at every addition, with `(n - 1) u < 1`, the computed sum, multiplied by
a factor `1 + θ₀` with `|θ₀| ≤ γ_(n-1)`, is `x i₀ + ∑ xᵢ (1 + εᵢ)` over the other leaves, with
`|εᵢ| ≤ γ_(n-2)`. The rounding factors that the leaf `i₀` shares with another leaf cancel. -/
theorem exists_roundedEval_mul_eq_sum_map_leaves_mul (t : FreeAddMagma ι) (hnd : t.leaves.Nodup)
    {i₀ : ι} (hi₀ : i₀ ∈ t.leaves) {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ}
    (hn : ((t.length - 1 : ℕ) : ℝ) * u < 1) (ht : t.HasStableEvaluation rnd x u) :
    ∃ (θ₀ : ℝ) (ε : ι → ℝ), |θ₀| ≤ roundingGamma u (t.length - 1) ∧ ε i₀ = 0 ∧
      (∀ i ≠ i₀, |ε i| ≤ roundingGamma u (t.length - 2)) ∧
      t.roundedEval rnd x * (1 + θ₀) = (t.leaves.map fun i ↦ x i * (1 + ε i)).sum := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i =>
    obtain rfl : i₀ = i := by simpa using hi₀
    exact ⟨0, 0, by simp, rfl, fun j _ ↦ by simp, by simp⟩
  | ih2 a b iha ihb =>
    obtain ⟨ha, hb, δ, hδ, hnode⟩ := hasStableEvaluation_add_iff.1 ht
    have hu := (abs_nonneg δ).trans hδ
    rw [leaves_add, List.nodup_append] at hnd
    rw [leaves_add, List.mem_append] at hi₀
    simp only [length, leaves_add, List.map_append, List.sum_append, roundedEval_add] at hn hnode ⊢
    have hla := a.length_pos
    have hlb := b.length_pos
    -- The subtree without `i₀` is a plain backward error sum, with depth below its length.
    have hother (v : FreeAddMagma ι) (hv : v.leaves.Nodup)
        (hl : v.length - 1 ≤ a.length + b.length - 1) (hvs : v.HasStableEvaluation rnd x u) :
        ∃ η : ι → ℝ, v.roundedEval rnd x = (v.leaves.map fun i ↦ x i * (1 + η i)).sum ∧
          ∀ i, |η i| ≤ roundingGamma u (v.length - 1) := by
      have hd : v.depth ≤ v.length - 1 := by have := v.depth_lt_length; omega
      have hlt := natCast_mul_lt_one_of_le hl hn
      obtain ⟨η, hη, hη'⟩ := v.exists_roundedEval_eq_sum_map_leaves_mul hv
        (natCast_mul_lt_one_of_le hd hlt) hvs
      exact ⟨η, hη, fun i ↦ (hη' i).trans (roundingGamma_mono hu hd hlt)⟩
    rcases hi₀ with hia | hib
    · obtain ⟨θa, εa, hθa, hεa₀, hεa, hSa⟩ := iha hnd.1 hia
        (natCast_mul_lt_one_of_le (by omega) hn) ha
      obtain ⟨η, hSb, hη⟩ := hother b hnd.2.1 (by omega) hb
      have hdisj : ∀ j ∈ b.leaves, j ∉ a.leaves := fun j hj hja ↦ hnd.2.2 j hja j hj rfl
      obtain ⟨θ₀, ε, h⟩ := exists_mul_eq_sum_append_step hia hdisj hla hlb hu hn hθa hεa₀ hεa
        hSa hη hSb hδ
      exact ⟨θ₀, ε, by rwa [hnode]⟩
    · obtain ⟨θb, εb, hθb, hεb₀, hεb, hSb⟩ := ihb hnd.2.1 hib
        (natCast_mul_lt_one_of_le (by omega) hn) hb
      obtain ⟨η, hSa, hη⟩ := hother a hnd.1 (by omega) ha
      have hdisj : ∀ j ∈ a.leaves, j ∉ b.leaves := fun j hj hjb ↦ hnd.2.2 j hj j hjb rfl
      obtain ⟨θ₀, ε, h₁, h₂, h₃, h₄⟩ := exists_mul_eq_sum_append_step hib hdisj hlb hla hu
        (by rwa [add_comm b.length]) hθb hεb₀ hεb hSb hη hSa hδ
      refine ⟨θ₀, ε, by rwa [add_comm a.length], h₂, by rwa [add_comm a.length], ?_⟩
      rw [hnode, add_comm (a.roundedEval rnd x), h₄, add_comm]

/-- A tree whose leaves are a permutation of `0, …, n - 1` sums every function on `Fin n`. -/
theorem sum_map_leaves_eq_sum {n : ℕ} {t : FreeAddMagma (Fin n)}
    (hperm : t.leaves.Perm (List.finRange n)) (f : Fin n → ℝ) :
    (t.leaves.map f).sum = ∑ i, f i := by
  rw [(hperm.map f).sum_eq, Fin.sum_univ_def]

/-- A tree whose leaves are a permutation of `0, …, n - 1` has depth at most `n - 1`. -/
theorem depth_le_of_perm {n : ℕ} {t : FreeAddMagma (Fin n)}
    (hperm : t.leaves.Perm (List.finRange n)) : t.depth ≤ n - 1 := by
  have := t.depth_lt_length
  rw [← length_leaves, hperm.length_eq, List.length_finRange] at this
  omega

/-- **Backward error of summation.** A scheme adding `n` terms by `n - 1` additions under the
standard model, with `(n - 1) u < 1`, has depth at most `n - 1` and returns
`∑ xᵢ (1 + εᵢ)` with `|εᵢ| ≤ γ_depth`. -/
theorem exists_roundedEval_eq_sum_mul {n : ℕ} (t : FreeAddMagma (Fin n))
    (hperm : t.leaves.Perm (List.finRange n)) {rnd : ℝ → ℝ} {x : Fin n → ℝ} {u : ℝ}
    (hn : ((n - 1 : ℕ) : ℝ) * u < 1) (ht : t.HasStableEvaluation rnd x u) :
    t.depth ≤ n - 1 ∧ ∃ ε : Fin n → ℝ, t.roundedEval rnd x = ∑ i, x i * (1 + ε i) ∧
      ∀ i, |ε i| ≤ roundingGamma u t.depth := by
  have hdepth := depth_le_of_perm hperm
  obtain ⟨ε, heval, hε⟩ := t.exists_roundedEval_eq_sum_map_leaves_mul
    (hperm.nodup_iff.2 (List.nodup_finRange n)) (natCast_mul_lt_one_of_le hdepth hn) ht
  exact ⟨hdepth, ε, heval.trans (sum_map_leaves_eq_sum hperm _), hε⟩

/-- **Forward error of summation.** A scheme adding `n` terms under the standard model, with
`(n - 1) u < 1`, has error at most `γ_depth ∑ |xᵢ|`, hence at most
`γ_{n-1} ∑ |xᵢ|`. -/
theorem abs_roundedEval_sub_sum_le {n : ℕ} (t : FreeAddMagma (Fin n))
    (hperm : t.leaves.Perm (List.finRange n)) {rnd : ℝ → ℝ} {x : Fin n → ℝ} {u : ℝ}
    (hn : ((n - 1 : ℕ) : ℝ) * u < 1) (ht : t.HasStableEvaluation rnd x u) :
    |t.roundedEval rnd x - ∑ i, x i| ≤ roundingGamma u t.depth * ∑ i, |x i| ∧
      |t.roundedEval rnd x - ∑ i, x i| ≤ roundingGamma u (n - 1) * ∑ i, |x i| := by
  have hdepth := depth_le_of_perm hperm
  have h := t.abs_roundedEval_sub_sum_map_leaves_le (natCast_mul_lt_one_of_le hdepth hn) ht
  rw [sum_map_leaves_eq_sum hperm, sum_map_leaves_eq_sum hperm] at h
  refine ⟨h, h.trans ?_⟩
  rcases Nat.eq_zero_or_pos t.depth with h0 | h0
  · -- A tree without additions is a single leaf, so `n = 1`.
    cases t with
    | of i =>
      have hn1 : n = 1 := by simpa using hperm.length_eq.symm
      simp [hn1]
    | add a b => simp at h0
  · exact mul_le_mul_of_nonneg_right (roundingGamma_mono (ht.nonneg h0) hdepth hn)
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i))

/-- **Pairwise summation.** Summing `2 ^ r` terms pairwise under the standard model, with
`r u < 1`, has error at most `γ_r ∑ |xᵢ|`. -/
theorem abs_roundedEval_balanced_sub_sum_le {r : ℕ} {rnd : ℝ → ℝ} {x : Fin (2 ^ r) → ℝ} {u : ℝ}
    (hr : (r : ℝ) * u < 1) (ht : (balanced r).HasStableEvaluation rnd x u) :
    |(balanced r).roundedEval rnd x - ∑ i, x i| ≤ roundingGamma u r * ∑ i, |x i| := by
  have h := (balanced r).abs_roundedEval_sub_sum_map_leaves_le (by rwa [depth_balanced]) ht
  rwa [leaves_balanced, depth_balanced, ← Fin.sum_univ_def, ← Fin.sum_univ_def] at h

/-- **A posteriori bound.** Under the inverse model at every addition, the computed sum differs
from the exact sum of the leaves by at most `u ∑ |Tᵢ'|` over the computed partial sums. -/
theorem abs_roundedEval_sub_sum_le_computed (t : FreeAddMagma ι) {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ}
    (ht : t.HasInverseRelativeError rnd x u) :
    |t.roundedEval rnd x - (t.leaves.map x).sum| ≤ u * t.sumAbsComputed rnd x := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb =>
    obtain ⟨ha, hb, hnode⟩ := hasInverseRelativeError_add_iff.1 ht
    have hloc := hnode.abs_sub_le
    rw [abs_sub_comm] at hloc
    simp only [leaves_add, List.map_append, List.sum_append, sumAbsComputed_add, mul_add]
    rw [← roundedEval_add rnd x a b]
    calc
      |(a + b).roundedEval rnd x - ((a.leaves.map x).sum + (b.leaves.map x).sum)|
        = |((a + b).roundedEval rnd x - (a.roundedEval rnd x + b.roundedEval rnd x)) +
            (a.roundedEval rnd x - (a.leaves.map x).sum) +
              (b.roundedEval rnd x - (b.leaves.map x).sum)| := by
          congr 1
          ring
      _ ≤ |(a + b).roundedEval rnd x - (a.roundedEval rnd x + b.roundedEval rnd x)| +
            |a.roundedEval rnd x - (a.leaves.map x).sum| +
              |b.roundedEval rnd x - (b.leaves.map x).sum| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add hloc (iha ha)) (ihb hb)

/-! ### Correct rounding to nearest in a format -/

section Nearest

variable {F : FloatingPointFormat} {rnd : ℝ → ℝ} {x : ι → ℝ}

/-- **Correctly rounded summation satisfies the standard model.** If `rnd` rounds to nearest in a
format `F`, the terms are numbers of `F` and no addition overflows, then every addition satisfies
`∘(a + b) = (a + b)(1 + δ)` with `|δ| ≤ u`, the unit roundoff of rounding to nearest. -/
theorem hasStableEvaluation_of_isRoundToNearest (h : F.IsRoundToNearest rnd)
    (hx : ∀ i, x i ∈ F.numbers) {t : FreeAddMagma ι} (hΩ : t.SumsBoundedBy rnd x F.maxFinite) :
    t.HasStableEvaluation rnd x (F.unitRoundoff .nearest) := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb =>
    obtain ⟨ha, hb, hab⟩ := sumsBoundedBy_add_iff.1 hΩ
    exact ⟨iha ha, ihb hb, (h.hasRelativeError_add (roundedEval_mem h.mem_numbers hx a)
      (roundedEval_mem h.mem_numbers hx b) hab).1⟩

/-- **Correctly rounded summation satisfies the inverse model.** If `rnd` rounds to nearest in a
format `F`, the terms are numbers of `F` and no addition overflows, then every addition satisfies
`a + b = ∘(a + b)(1 + δ)` with `|δ| ≤ u`, the unit roundoff of rounding to nearest. -/
theorem hasInverseRelativeError_of_isRoundToNearest (h : F.IsRoundToNearest rnd)
    (hx : ∀ i, x i ∈ F.numbers) {t : FreeAddMagma ι} (hΩ : t.SumsBoundedBy rnd x F.maxFinite) :
    t.HasInverseRelativeError rnd x (F.unitRoundoff .nearest) := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb =>
    obtain ⟨ha, hb, hab⟩ := sumsBoundedBy_add_iff.1 hΩ
    exact ⟨iha ha, ihb hb, (h.hasRelativeError_add (roundedEval_mem h.mem_numbers hx a)
      (roundedEval_mem h.mem_numbers hx b) hab).2⟩

/-- One addition in Rump's bound. Let `a`, `b` be computed sums of two groups of terms, with
exact sums `A`, `B`, absolute sums `S`, `T` and errors at most `m u S` and `n u T`. If the
rounded sum `y` of `a + b` has error at most `u |a + b|`, `|a|` and `|b|`, then its error from
`A + B` is at most `(m + n + 1) u (S + T)`. -/
private theorem abs_sub_add_le_of_abs_sub_le_min {A B a b y S T m n u : ℝ} (hu₀ : 0 ≤ u)
    (hu₁ : u ≤ 1) (hm : 0 ≤ m) (hn : 0 ≤ n) (hA : |A| ≤ S) (hB : |B| ≤ T)
    (ha : |a - A| ≤ m * u * S) (hb : |b - B| ≤ n * u * T) (hy : |y - (a + b)| ≤ u * |a + b|)
    (hymin : |y - (a + b)| ≤ min |a| |b|) :
    |y - (A + B)| ≤ (m + n + 1) * u * (S + T) := by
  have hS : 0 ≤ S := (abs_nonneg A).trans hA
  have hT : 0 ≤ T := (abs_nonneg B).trans hB
  have ha' : |a| ≤ S + m * u * S := by linarith [abs_sub_abs_le_abs_sub a A]
  have hb' : |b| ≤ T + n * u * T := by linarith [abs_sub_abs_le_abs_sub b B]
  have hmu : 0 ≤ m * u := mul_nonneg hm hu₀
  have hnu : 0 ≤ n * u := mul_nonneg hn hu₀
  -- The rounding error at this addition is within the budget left by the subtree errors. If one
  -- absolute sum is at most `u` times the other, bound it by the smaller summand; otherwise bound
  -- it by `u |a + b|`, where `u` times each subtree error is absorbed by the other absolute sum.
  have hδ : |y - (a + b)| ≤ u * (S + T) + n * u * S + m * u * T := by
    rcases le_or_gt T (u * S) with hTS | hTS
    · have hTS' : T ≤ S := hTS.trans (mul_le_of_le_one_left hS hu₁)
      have := mul_le_mul_of_nonneg_left hTS' hnu
      have := (le_min_iff.1 hymin).2
      linarith [mul_nonneg hu₀ hT, mul_nonneg hmu hT]
    rcases le_or_gt S (u * T) with hST | hST
    · have hST' : S ≤ T := hST.trans (mul_le_of_le_one_left hT hu₁)
      have := mul_le_mul_of_nonneg_left hST' hmu
      have := (le_min_iff.1 hymin).1
      linarith [mul_nonneg hu₀ hS, mul_nonneg hnu hS]
    have hab : |a + b| ≤ S + T + m * u * S + n * u * T :=
      (abs_add_le a b).trans (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hab hu₀
    have h₂ := mul_le_mul_of_nonneg_left hTS.le hmu
    have h₃ := mul_le_mul_of_nonneg_left hST.le hnu
    linarith
  have hsplit : y - (A + B) = (y - (a + b)) + (a - A) + (b - B) := by ring
  rw [hsplit]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  linarith

/-- **Rump's bound on a tree.** If `rnd` rounds to nearest in a format `F` with unit roundoff `u`,
the terms are numbers of `F` and no addition overflows, then a tree with `n` leaves returns a
computed sum within `(n - 1) u ∑ |xᵢ|` of the exact sum, the sums running over the leaves with
multiplicity. -/
theorem abs_roundedEval_sub_sum_map_leaves_le_of_isRoundToNearest (h : F.IsRoundToNearest rnd)
    (hx : ∀ i, x i ∈ F.numbers) {t : FreeAddMagma ι} (hΩ : t.SumsBoundedBy rnd x F.maxFinite) :
    |t.roundedEval rnd x - (t.leaves.map x).sum| ≤
      ((t.length - 1 : ℕ) : ℝ) * F.unitRoundoff .nearest * (t.leaves.map fun i ↦ |x i|).sum := by
  have hu₀ := (F.unitRoundoff_pos .nearest).le
  have hu₁ : F.unitRoundoff .nearest ≤ 1 := F.unitRoundoff_nearest_le_one_div_four.trans
    (by norm_num)
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb =>
    obtain ⟨ha, hb, hab⟩ := sumsBoundedBy_add_iff.1 hΩ
    have hma := roundedEval_mem h.mem_numbers hx a
    have hmb := roundedEval_mem h.mem_numbers hx b
    have hlen : (((a + b).length - 1 : ℕ) : ℝ) =
        ((a.length - 1 : ℕ) : ℝ) + ((b.length - 1 : ℕ) : ℝ) + 1 := by
      have := a.length_pos
      have := b.length_pos
      simp only [FreeAddMagma.length]
      norm_cast
      omega
    simp only [roundedEval_add, leaves_add, List.map_append, List.sum_append, hlen]
    exact abs_sub_add_le_of_abs_sub_le_min hu₀ hu₁ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (abs_sum_map_leaves_le x a) (abs_sum_map_leaves_le x b) (iha ha) (ihb hb)
      (h.hasRelativeError_add hma hmb hab).1.abs_sub_le (h.abs_sub_add_le_min hma hmb)

/-- **Rump's bound.** If `rnd` rounds to nearest in a format `F` with unit roundoff `u`, the `n`
terms are numbers of `F` and no addition overflows, then summation in any order, on any tree whose
leaves are a permutation of the terms, returns a computed sum within `(n - 1) u ∑ |xᵢ|` of the
exact sum, for every `n`. This improves the bound `γ_{n-1} ∑ |xᵢ|` of the standard model, and
requires no condition such as `(n - 1) u < 1`. -/
theorem abs_roundedEval_sub_sum_le_of_isRoundToNearest {n : ℕ} (t : FreeAddMagma (Fin n))
    (hperm : t.leaves.Perm (List.finRange n)) {x : Fin n → ℝ} (h : F.IsRoundToNearest rnd)
    (hx : ∀ i, x i ∈ F.numbers) (hΩ : t.SumsBoundedBy rnd x F.maxFinite) :
    |t.roundedEval rnd x - ∑ i, x i| ≤
      ((n - 1 : ℕ) : ℝ) * F.unitRoundoff .nearest * ∑ i, |x i| := by
  have hlen : t.length = n := by
    rw [← length_leaves, hperm.length_eq, List.length_finRange]
  have := abs_roundedEval_sub_sum_map_leaves_le_of_isRoundToNearest h hx hΩ
  rwa [sum_map_leaves_eq_sum hperm, sum_map_leaves_eq_sum hperm, hlen] at this

/-- One addition in the Jeannerod–Rump bound. Let `a`, `b` be computed sums of two groups of
`m ≥ 1` and `n ≥ 1` rounded terms, with exact sums `A`, `B`, absolute sums `S`, `T` and errors
at most `m u S` and `n u T`. If the rounded sum `y` of `a + b` has error at most
`u / (1 + u) |a + b|`, `|a|` and `|b|`, then its error from `A + B` is at most
`(m + n) u (S + T)`. -/
private theorem abs_sub_add_le_of_abs_sub_le_div_one_add {A B a b y S T m n u : ℝ}
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hm : 1 ≤ m) (hn : 1 ≤ n) (hA : |A| ≤ S) (hB : |B| ≤ T)
    (ha : |a - A| ≤ m * u * S) (hb : |b - B| ≤ n * u * T)
    (hy : |y - (a + b)| ≤ u / (1 + u) * |a + b|) (hymin : |y - (a + b)| ≤ min |a| |b|) :
    |y - (A + B)| ≤ (m + n) * u * (S + T) := by
  have hS : 0 ≤ S := (abs_nonneg A).trans hA
  have hT : 0 ≤ T := (abs_nonneg B).trans hB
  have ha' : |a| ≤ S + m * u * S := by linarith [abs_sub_abs_le_abs_sub a A]
  have hb' : |b| ≤ T + n * u * T := by linarith [abs_sub_abs_le_abs_sub b B]
  have hmu : 0 ≤ (m - 1) * u := mul_nonneg (by linarith) hu₀
  have hnu : 0 ≤ (n - 1) * u := mul_nonneg (by linarith) hu₀
  -- The rounding error at this addition is within the budget `n u S + m u T` left by the subtree
  -- errors. If one absolute sum is at most `u` times the other, bound it by the smaller summand;
  -- otherwise bound it by `u / (1 + u) |a + b|`.
  have hδ : |y - (a + b)| ≤ n * u * S + m * u * T := by
    rcases le_or_gt T (u * S) with hTS | hTS
    · have hTS' : T ≤ S := hTS.trans (mul_le_of_le_one_left hS hu₁)
      have := mul_le_mul_of_nonneg_left hTS' hnu
      have := (le_min_iff.1 hymin).2
      linarith [mul_nonneg hmu hT]
    rcases le_or_gt S (u * T) with hST | hST
    · have hST' : S ≤ T := hST.trans (mul_le_of_le_one_left hT hu₁)
      have := mul_le_mul_of_nonneg_left hST' hmu
      have := (le_min_iff.1 hymin).1
      linarith [mul_nonneg hnu hS]
    -- Here `u S < T` and `u T < S`, and `(1 + u)` times the budget absorbs `u |a + b|`.
    have hab : |a + b| ≤ S + T + m * u * S + n * u * T :=
      (abs_add_le a b).trans (by linarith)
    have hu1 : 0 < 1 + u := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hu1] at hy
    have h₁ := mul_le_mul_of_nonneg_left hab hu₀
    suffices u * (S + T + m * u * S + n * u * T) ≤ (n * u * S + m * u * T) * (1 + u) by
      nlinarith [abs_nonneg (y - (a + b))]
    -- Writing `m ≥ n` (or the reverse), trade the excess `(m - n) u² S` against `(m - 1) u T`
    -- using `u S < T`.
    rcases le_total n m with hnm | hmn
    · linarith [mul_le_mul_of_nonneg_left hTS.le hmu,
        mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hnm) hu₀) hu₀) hT,
        mul_nonneg hnu (mul_nonneg hu₀ hS), mul_nonneg hnu hS]
    · linarith [mul_le_mul_of_nonneg_left hST.le hnu,
        mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hmn) hu₀) hu₀) hS,
        mul_nonneg hmu (mul_nonneg hu₀ hT), mul_nonneg hmu hT]
  have hsplit : y - (A + B) = (y - (a + b)) + (a - A) + (b - B) := by ring
  rw [hsplit]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  linarith

/-- **The Jeannerod–Rump bound on a tree.** Let `rnd` round to nearest in a format `F` with unit
roundoff `u`, and let the terms `x̂ᵢ` be numbers of `F` approximating reals `pᵢ` with relative
error at most `u`, as the rounded values of reals `pᵢ` of the normal range are. If no addition
overflows, a tree with `k` leaves returns a computed sum of the `x̂ᵢ` within `k u ∑ |pᵢ|` of
`∑ pᵢ`, the sums running over the leaves with multiplicity. -/
theorem abs_roundedEval_sub_sum_map_leaves_le_of_hasRelativeError (h : F.IsRoundToNearest rnd)
    (hx : ∀ i, x i ∈ F.numbers) {p : ι → ℝ}
    (hp : ∀ i, HasRelativeError (F.unitRoundoff .nearest) (p i) (x i))
    {t : FreeAddMagma ι} (hΩ : t.SumsBoundedBy rnd x F.maxFinite) :
    |t.roundedEval rnd x - (t.leaves.map p).sum| ≤
      (t.length : ℝ) * F.unitRoundoff .nearest * (t.leaves.map fun i ↦ |p i|).sum := by
  have hu := F.unitRoundoff_pos .nearest
  have hu₁ : F.unitRoundoff .nearest ≤ 1 := F.unitRoundoff_nearest_le_one_div_four.trans
    (by norm_num)
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simpa using (hp i).abs_sub_le
  | ih2 a b iha ihb =>
    obtain ⟨ha, hb, hab⟩ := sumsBoundedBy_add_iff.1 hΩ
    have hma := roundedEval_mem h.mem_numbers hx a
    have hmb := roundedEval_mem h.mem_numbers hx b
    -- Below the normal range the sum is a number of the format, hence exact.
    have hmem : a.roundedEval rnd x + b.roundedEval rnd x ∈ F.numbers ∨
        a.roundedEval rnd x + b.roundedEval rnd x ∈ F.normalRange := by
      rcases lt_or_ge |a.roundedEval rnd x + b.roundedEval rnd x| F.minNormal with hlt | hge
      · exact .inl (F.add_mem_numbers_of_abs_lt hma hmb hlt)
      · exact .inr (F.mem_normalRange_iff.2 ⟨hge, hab⟩)
    have hlen : (((a + b).length : ℕ) : ℝ) = (a.length : ℝ) + (b.length : ℝ) := by
      simp only [FreeAddMagma.length]
      norm_cast
    simp only [roundedEval_add, leaves_add, List.map_append, List.sum_append, hlen]
    exact abs_sub_add_le_of_abs_sub_le_div_one_add hu.le hu₁
      (by exact_mod_cast a.length_pos) (by exact_mod_cast b.length_pos)
      (abs_sum_map_leaves_le p a) (abs_sum_map_leaves_le p b) (iha ha) (ihb hb)
      (h.hasRelativeError_div_one_add hmem).abs_sub_le (h.abs_sub_add_le_min hma hmb)

end Nearest

end FreeAddMagma
