/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.RoundingError
public import Mathlib.Algebra.Free
public import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Ring

/-!
# Summation on trees

Every scheme that sums a list of terms by repeatedly replacing two members by their computed sum
(recursive summation in any order, pairwise summation, insertion) is the evaluation of a binary
tree `FreeAddMagma ι` whose leaves are the terms, with one rounding at each internal node. The
depth of the tree, the largest number of additions on a path from a leaf to the root, controls
the error under the standard model of floating-point arithmetic.

## Main definitions

* `FreeAddMagma ι`: binary summation trees with leaves in `ι`, with their leaves in evaluation
  order (`FreeAddMagma.leaves`), depth (`FreeAddMagma.depth`), relabelling
  (`FreeAddMagma.map`) and evaluation with a rounding map `rnd` at every addition
  (`FreeAddMagma.eval`).
* `FreeAddMagma.HasStableEvaluation`, `FreeAddMagma.HasInverseRelativeError`: the standard
  model `∘(a + b) = (a + b)(1 + δ)` and its inverse form `a + b = ∘(a + b)(1 + δ)`, `|δ| ≤ u`, at
  every addition.
* `FreeAddMagma.sumAbsComputed`: the sum of the absolute values of the computed partial sums.
* `FreeAddMagma.leftComb n`, `FreeAddMagma.balanced r`: recursive summation of `n + 1`
  terms and pairwise summation of `2 ^ r` terms.

## Main results

* `FreeAddMagma.leftComb_balanced`: `leftComb n` has leaves `0, …, n` and depth `n`;
  `balanced r` has leaves `0, …, 2 ^ r - 1` and depth `r`.
* `FreeAddMagma.exists_eval_eq_sum_mul`: **backward error**. A tree summing `n` terms, each
  once, under the standard model with `(n - 1) u < 1` has depth at most `n - 1` and returns
  `∑ xᵢ (1 + εᵢ)` with `|εᵢ| ≤ γ_depth`.
* `FreeAddMagma.abs_eval_sub_sum_le`: **forward error** `|S' - S| ≤ γ_depth ∑ |xᵢ|` for the
  computed sum `S'`, hence `≤ γ_{n-1} ∑ |xᵢ|`; for pairwise summation of `2 ^ r` terms this is
  `γ_r ∑ |xᵢ|`.
* `FreeAddMagma.abs_eval_sub_sum_le_computed`: **a posteriori bound**. Under the inverse model,
  `|S' - S| ≤ u ∑ |Tᵢ'|` over the computed partial sums `Tᵢ'`.

The general forms `FreeAddMagma.abs_eval_sub_sum_map_leaves_le` (any tree, terms possibly
repeated) and `FreeAddMagma.exists_eval_eq_sum_map_leaves_mul` (leaves without repetition)
are stated for the list of leaves.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Algorithm 4.1 and (4.1)–(4.6), pp. 89–92.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  Algorithm 5.5, (5.5) and (5.13), pp. 168–178.
* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, Theorem 2.1 / (2.5), p. 303.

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

/-! ### Leaves, depth and relabelling -/

/-- The leaves in evaluation order. -/
def leaves : FreeAddMagma ι → List ι
  | .of i => [i]
  | .add a b => a.leaves ++ b.leaves

@[simp]
theorem leaves_of (i : ι) : (of i).leaves = [i] := (rfl)

@[simp]
theorem leaves_add (a b : FreeAddMagma ι) : (a + b).leaves = a.leaves ++ b.leaves := (rfl)

/-- The length of the leaf list is the length of the free additive magma. -/
@[simp]
theorem length_leaves (t : FreeAddMagma ι) : t.leaves.length = t.length := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [iha, ihb]

/-- The depth, the largest number of additions on a path from a leaf to the root. -/
def depth : FreeAddMagma ι → ℕ
  | .of _ => 0
  | .add a b => max a.depth b.depth + 1

@[simp]
theorem depth_of (i : ι) : (of i).depth = 0 := (rfl)

@[simp]
theorem depth_add (a b : FreeAddMagma ι) : (a + b).depth = max a.depth b.depth + 1 := (rfl)

/-- Every tree has more leaves than the number of additions on any path. -/
theorem depth_lt_length (t : FreeAddMagma ι) : t.depth < t.length := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb =>
    simp only [depth_add, length]
    omega

@[simp]
theorem leaves_map (f : ι → κ) (t : FreeAddMagma ι) : (map f t).leaves = t.leaves.map f := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [iha, ihb]

@[simp]
theorem depth_map (f : ι → κ) (t : FreeAddMagma ι) : (map f t).depth = t.depth := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [iha, ihb]

/-! ### Evaluation and the arithmetic models -/

/-- Evaluation with one rounding at each addition. -/
def eval (rnd : ℝ → ℝ) (x : ι → ℝ) : FreeAddMagma ι → ℝ
  | .of i => x i
  | .add a b => rnd (a.eval rnd x + b.eval rnd x)

@[simp]
theorem eval_of (rnd : ℝ → ℝ) (x : ι → ℝ) (i : ι) : (of i).eval rnd x = x i := (rfl)

@[simp]
theorem eval_add (rnd : ℝ → ℝ) (x : ι → ℝ) (a b : FreeAddMagma ι) :
    (a + b).eval rnd x = rnd (a.eval rnd x + b.eval rnd x) := (rfl)

/-- Evaluating a relabelled tree is evaluating the tree on the relabelled terms. -/
@[simp]
theorem eval_map (rnd : ℝ → ℝ) (x : κ → ℝ) (f : ι → κ) (t : FreeAddMagma ι) :
    (map f t).eval rnd x = t.eval rnd (x ∘ f) := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [iha, ihb]

/-- The standard model `∘(a + b) = (a + b)(1 + δ)`, `|δ| ≤ u`, at every addition. -/
def HasStableEvaluation (rnd : ℝ → ℝ) (x : ι → ℝ) (u : ℝ) : FreeAddMagma ι → Prop
  | .of _ => True
  | .add a b =>
    a.HasStableEvaluation rnd x u ∧ b.HasStableEvaluation rnd x u ∧
      HasRelativeError u (a.eval rnd x + b.eval rnd x) ((a + b).eval rnd x)

@[simp]
theorem hasStableEvaluation_of (rnd : ℝ → ℝ) (x : ι → ℝ) (u : ℝ) (i : ι) :
    (of i).HasStableEvaluation rnd x u := trivial

@[simp]
theorem hasStableEvaluation_add_iff {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ} {a b : FreeAddMagma ι} :
    (a + b).HasStableEvaluation rnd x u ↔
      a.HasStableEvaluation rnd x u ∧ b.HasStableEvaluation rnd x u ∧
        HasRelativeError u (a.eval rnd x + b.eval rnd x) ((a + b).eval rnd x) :=
  Iff.rfl

/-- The standard model is preserved by relabelling the terms. -/
@[simp]
theorem hasStableEvaluation_map (rnd : ℝ → ℝ) (x : κ → ℝ) (u : ℝ)
    (f : ι → κ) (t : FreeAddMagma ι) :
    (map f t).HasStableEvaluation rnd x u ↔ t.HasStableEvaluation rnd (x ∘ f) u := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [hasStableEvaluation_add_iff, iha, ihb]

/-- The inverse model `a + b = ∘(a + b)(1 + δ)`, `|δ| ≤ u`, at every addition. -/
def HasInverseRelativeError (rnd : ℝ → ℝ) (x : ι → ℝ) (u : ℝ) : FreeAddMagma ι → Prop
  | .of _ => True
  | .add a b =>
    a.HasInverseRelativeError rnd x u ∧ b.HasInverseRelativeError rnd x u ∧
      HasRelativeError u ((a + b).eval rnd x) (a.eval rnd x + b.eval rnd x)

@[simp]
theorem hasInverseRelativeError_of (rnd : ℝ → ℝ) (x : ι → ℝ) (u : ℝ) (i : ι) :
    (of i).HasInverseRelativeError rnd x u := trivial

@[simp]
theorem hasInverseRelativeError_add_iff {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ}
    {a b : FreeAddMagma ι} :
    (a + b).HasInverseRelativeError rnd x u ↔
      a.HasInverseRelativeError rnd x u ∧ b.HasInverseRelativeError rnd x u ∧
        HasRelativeError u ((a + b).eval rnd x) (a.eval rnd x + b.eval rnd x) :=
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
  | .add a b => |(a + b).eval rnd x| + a.sumAbsComputed rnd x + b.sumAbsComputed rnd x

@[simp]
theorem sumAbsComputed_of (rnd : ℝ → ℝ) (x : ι → ℝ) (i : ι) :
    (of i).sumAbsComputed rnd x = 0 := (rfl)

@[simp]
theorem sumAbsComputed_add (rnd : ℝ → ℝ) (x : ι → ℝ) (a b : FreeAddMagma ι) :
    (a + b).sumAbsComputed rnd x =
      |rnd (a.eval rnd x + b.eval rnd x)| + a.sumAbsComputed rnd x + b.sumAbsComputed rnd x :=
  (rfl)

/-- Relabelling the terms preserves the sum of absolute computed partial sums. -/
@[simp]
theorem sumAbsComputed_map (rnd : ℝ → ℝ) (x : κ → ℝ) (f : ι → κ) (t : FreeAddMagma ι) :
    (map f t).sumAbsComputed rnd x = t.sumAbsComputed rnd (x ∘ f) := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [iha, ihb]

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
  | zero => rfl
  | succ n ih => simp [ih, List.finRange_succ_last (n := n + 1)]

/-- Recursive summation of `n + 1` terms has depth `n`. -/
@[simp]
theorem depth_leftComb (n : ℕ) : (leftComb n).depth = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- The leaves of pairwise summation are the indices in order. -/
@[simp]
theorem leaves_balanced (r : ℕ) : (balanced r).leaves = List.finRange (2 ^ r) := by
  induction r with
  | zero => rfl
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
  | zero => rfl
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

private theorem stableEvaluation_add_step {a b : FreeAddMagma ι} {rnd : ℝ → ℝ}
    {x : ι → ℝ} {u : ℝ} (hd : ((a + b).depth : ℝ) * u < 1)
    (ht : (a + b).HasStableEvaluation rnd x u) :
    a.HasStableEvaluation rnd x u ∧ b.HasStableEvaluation rnd x u ∧ 0 ≤ u ∧
      (∀ {k : ℕ}, k ≤ max a.depth b.depth + 1 → (k : ℝ) * u < 1) ∧
      ∃ δ : ℝ, |δ| ≤ roundingGamma u 1 ∧
        (a + b).eval rnd x = (a.eval rnd x + b.eval rnd x) * (1 + δ) := by
  rw [depth_add] at hd
  obtain ⟨ha, hb, hrel⟩ := hasStableEvaluation_add_iff.1 ht
  have hlt {k : ℕ} (hk : k ≤ max a.depth b.depth + 1) : (k : ℝ) * u < 1 :=
    natCast_mul_lt_one_of_le hk hd
  exact ⟨ha, hb, hrel.nonneg, hlt,
    hrel.mono (le_roundingGamma_one (by simpa using hlt (Nat.le_add_left 1 _)))⟩

/-- **Forward error on a tree.** Under the standard model at every addition, with
`depth · u < 1`, the computed sum differs from the exact sum of the leaves by at most
`γ_depth ∑ |xᵢ|`, the sums running over the leaves with multiplicity. -/
theorem abs_eval_sub_sum_map_leaves_le (t : FreeAddMagma ι) {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ}
    (hd : (t.depth : ℝ) * u < 1) (ht : t.HasStableEvaluation rnd x u) :
    |t.eval rnd x - (t.leaves.map x).sum| ≤
      roundingGamma u t.depth * (t.leaves.map fun i ↦ |x i|).sum := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb =>
    obtain ⟨ha, hb, hu, hlt, δ, hδ, hnode⟩ := stableEvaluation_add_step hd ht
    rw [depth_add] at hd ⊢
    set d := max a.depth b.depth
    have hA (v : FreeAddMagma ι) : 0 ≤ (v.leaves.map fun i ↦ |x i|).sum :=
      List.sum_nonneg (by simp)
    have habs (v : FreeAddMagma ι) :
        |(v.leaves.map x).sum| ≤ (v.leaves.map fun i ↦ |x i|).sum := by
      simpa [Function.comp_def] using
        Multiset.abs_sum_le_sum_abs (s := ((v.leaves.map x : List ℝ) : Multiset ℝ))
    -- Each subtree has error at most `γ_d` times its absolute sum.
    have hsub (v : FreeAddMagma ι) (hv : v.depth ≤ d)
        (ih : (v.depth : ℝ) * u < 1 → |v.eval rnd x - (v.leaves.map x).sum| ≤
          roundingGamma u v.depth * (v.leaves.map fun i ↦ |x i|).sum) :
        |v.eval rnd x - (v.leaves.map x).sum| ≤
          roundingGamma u d * (v.leaves.map fun i ↦ |x i|).sum :=
      (ih (hlt (hv.trans d.le_succ))).trans (mul_le_mul_of_nonneg_right
        (roundingGamma_mono hu hv (hlt d.le_succ)) (hA v))
    have hsum : |a.eval rnd x + b.eval rnd x - ((a.leaves.map x).sum + (b.leaves.map x).sum)| ≤
        roundingGamma u d * ((a.leaves.map fun i ↦ |x i|).sum +
          (b.leaves.map fun i ↦ |x i|).sum) := by
      rw [add_sub_add_comm, mul_add]
      exact (abs_add_le _ _).trans (add_le_add (hsub a (le_max_left _ _) fun h ↦ iha h ha)
        (hsub b (le_max_right _ _) fun h ↦ ihb h hb))
    rw [hnode]
    simp only [leaves_add, List.map_append, List.sum_append]
    refine (abs_mul_one_add_sub_le_of_abs_sub_le hsum ((abs_add_le _ _).trans
      (add_le_add (habs a) (habs b))) hδ).trans ?_
    exact mul_le_mul_of_nonneg_right (roundingGamma_add_add_mul_le hd) (add_nonneg (hA a) (hA b))

/-- **Backward error on a tree.** If no index occurs twice among the leaves, then under the
standard model at every addition, with `depth · u < 1`, the computed sum is
`∑ xᵢ (1 + εᵢ)` over the leaves, with `|εᵢ| ≤ γ_depth` for every index `i`. -/
theorem exists_eval_eq_sum_map_leaves_mul (t : FreeAddMagma ι) (hnd : t.leaves.Nodup) {rnd : ℝ → ℝ}
    {x : ι → ℝ} {u : ℝ} (hd : (t.depth : ℝ) * u < 1) (ht : t.HasStableEvaluation rnd x u) :
    ∃ ε : ι → ℝ, t.eval rnd x = (t.leaves.map fun i ↦ x i * (1 + ε i)).sum ∧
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
        simpa using hasRelativeError_one_left_iff.1
          (hasRelativeError_mul_of_roundingGamma hd hθ hδ)
      have hmono {k : ℕ} (hk : k ≤ d) : roundingGamma u k ≤ roundingGamma u d :=
        roundingGamma_mono hu hk (hlt d.le_succ)
      dsimp only
      split_ifs
      · exact hθ _ ((hεa' i).trans (hmono (le_max_left _ _)))
      · exact hθ _ ((hεb' i).trans (hmono (le_max_right _ _)))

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
theorem exists_eval_eq_sum_mul {n : ℕ} (t : FreeAddMagma (Fin n))
    (hperm : t.leaves.Perm (List.finRange n)) {rnd : ℝ → ℝ} {x : Fin n → ℝ} {u : ℝ}
    (hn : ((n - 1 : ℕ) : ℝ) * u < 1) (ht : t.HasStableEvaluation rnd x u) :
    t.depth ≤ n - 1 ∧ ∃ ε : Fin n → ℝ, t.eval rnd x = ∑ i, x i * (1 + ε i) ∧
      ∀ i, |ε i| ≤ roundingGamma u t.depth := by
  have hdepth := depth_le_of_perm hperm
  obtain ⟨ε, heval, hε⟩ := t.exists_eval_eq_sum_map_leaves_mul
    (hperm.nodup_iff.2 (List.nodup_finRange n)) (natCast_mul_lt_one_of_le hdepth hn) ht
  exact ⟨hdepth, ε, heval.trans (sum_map_leaves_eq_sum hperm _), hε⟩

/-- **Forward error of summation.** A scheme adding `n` terms under the standard model, with
`(n - 1) u < 1`, has error at most `γ_depth ∑ |xᵢ|`, hence at most
`γ_{n-1} ∑ |xᵢ|`. -/
theorem abs_eval_sub_sum_le {n : ℕ} (t : FreeAddMagma (Fin n))
    (hperm : t.leaves.Perm (List.finRange n)) {rnd : ℝ → ℝ} {x : Fin n → ℝ} {u : ℝ}
    (hn : ((n - 1 : ℕ) : ℝ) * u < 1) (ht : t.HasStableEvaluation rnd x u) :
    |t.eval rnd x - ∑ i, x i| ≤ roundingGamma u t.depth * ∑ i, |x i| ∧
      |t.eval rnd x - ∑ i, x i| ≤ roundingGamma u (n - 1) * ∑ i, |x i| := by
  have hdepth := depth_le_of_perm hperm
  have h := t.abs_eval_sub_sum_map_leaves_le (natCast_mul_lt_one_of_le hdepth hn) ht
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

/-- **A posteriori bound.** Under the inverse model at every addition, the computed sum differs
from the exact sum of the leaves by at most `u ∑ |Tᵢ'|` over the computed partial sums. -/
theorem abs_eval_sub_sum_le_computed (t : FreeAddMagma ι) {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ}
    (ht : t.HasInverseRelativeError rnd x u) :
    |t.eval rnd x - (t.leaves.map x).sum| ≤ u * t.sumAbsComputed rnd x := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb =>
    obtain ⟨ha, hb, hnode⟩ := hasInverseRelativeError_add_iff.1 ht
    have hloc := hnode.abs_sub_le
    rw [abs_sub_comm] at hloc
    simp only [leaves_add, List.map_append, List.sum_append, sumAbsComputed_add, mul_add]
    rw [← eval_add rnd x a b]
    calc |(a + b).eval rnd x - ((a.leaves.map x).sum + (b.leaves.map x).sum)|
        = |((a + b).eval rnd x - (a.eval rnd x + b.eval rnd x)) +
            (a.eval rnd x - (a.leaves.map x).sum) + (b.eval rnd x - (b.leaves.map x).sum)| := by
          congr 1
          ring
      _ ≤ |(a + b).eval rnd x - (a.eval rnd x + b.eval rnd x)| +
            |a.eval rnd x - (a.leaves.map x).sum| + |b.eval rnd x - (b.leaves.map x).sum| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add hloc (iha ha)) (ihb hb)

end FreeAddMagma
