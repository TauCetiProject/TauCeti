/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.RoundingError
public import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Ring

/-!
# Summation on trees

Every scheme that sums a list of terms by repeatedly replacing two members by their computed sum
(recursive summation in any order, pairwise summation, insertion) is the evaluation of a binary
tree `TauCeti.SumTree ι` whose leaves are the terms, with one rounding at each internal node. The
depth of the tree, the largest number of additions on a path from a leaf to the root, controls
the error under the standard model of floating-point arithmetic.

## Main definitions

* `TauCeti.SumTree ι`: binary summation trees with leaves in `ι`, with their leaves in evaluation
  order (`SumTree.leaves`), depth (`SumTree.depth`), relabelling (`SumTree.map`) and evaluation
  with a rounding map `rnd` at every addition (`SumTree.eval`).
* `TauCeti.SumTree.HasStableEvaluation`, `TauCeti.SumTree.HasInverseRelativeError`: the standard
  model `∘(a + b) = (a + b)(1 + δ)` and its inverse form `a + b = ∘(a + b)(1 + δ)`, `|δ| ≤ u`, at
  every addition.
* `TauCeti.SumTree.sumAbsComputed`: the sum of the absolute values of the computed partial sums.
* `TauCeti.SumTree.leftComb n`, `TauCeti.SumTree.balanced r`: recursive summation of `n + 1`
  terms and pairwise summation of `2 ^ r` terms.

## Main results

* `TauCeti.SumTree.leftComb_balanced`: `leftComb n` has leaves `0, …, n` and depth `n`;
  `balanced r` has leaves `0, …, 2 ^ r - 1` and depth `r`.
* `TauCeti.SumTree.exists_eval_eq_sum_mul`: **backward error**. A tree summing `n` terms, each
  once, under the standard model with `(n - 1) u < 1` has depth at most `n - 1` and returns
  `∑ xᵢ (1 + εᵢ)` with `|εᵢ| ≤ γ_depth`.
* `TauCeti.SumTree.abs_eval_sub_sum_le`: **forward error** `|S' - S| ≤ γ_depth ∑ |xᵢ|` for the
  computed sum `S'`, hence `≤ γ_{n-1} ∑ |xᵢ|`; for pairwise summation of `2 ^ r` terms this is
  `γ_r ∑ |xᵢ|`.
* `TauCeti.SumTree.abs_eval_sub_sum_le_computed`: **a posteriori bound**. Under the inverse model,
  `|S' - S| ≤ u ∑ |Tᵢ'|` over the computed partial sums `Tᵢ'`.

The general forms `TauCeti.SumTree.abs_eval_sub_sum_map_leaves_le` (any tree, terms possibly
repeated) and `TauCeti.SumTree.exists_eval_eq_sum_map_leaves_mul` (leaves without repetition)
are stated for the list of leaves.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Algorithm 4.1 and (4.1)–(4.6), pp. 89–92.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  Algorithm 5.5, (5.5) and (5.13), pp. 168–178.
* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, Theorem 2.1 / (2.5), p. 303.

The tree, its evaluation and the standard-model predicates, the forward error bound and the
a posteriori bound are adapted from `lean-NASC` (https://github.com/bjbraams/lean-NASC),
`NASC/FloatingPoint/RoundingError.lean` (`SumTree`, `abs_eval_sub_sum_le_of_leaf_error`,
`depth_lt_length_leaves`, `abs_eval_sub_sum_le_computed`).
-/

public section

noncomputable section

namespace TauCeti

/-- A binary summation tree: the order in which a summation scheme adds its terms. -/
inductive SumTree (ι : Type*)
  /-- A single summand, the term with index `i`. -/
  | leaf (i : ι)
  /-- The rounded sum of the values of two subtrees. -/
  | branch (left right : SumTree ι)

namespace SumTree

variable {ι κ : Type*}

/-! ### Leaves, depth and relabelling -/

/-- The leaves in evaluation order. -/
def leaves : SumTree ι → List ι
  | .leaf i => [i]
  | .branch a b => a.leaves ++ b.leaves

@[simp]
theorem leaves_leaf (i : ι) : (leaf i).leaves = [i] := (rfl)

@[simp]
theorem leaves_branch (a b : SumTree ι) : (branch a b).leaves = a.leaves ++ b.leaves := (rfl)

/-- The depth, the largest number of additions on a path from a leaf to the root. -/
def depth : SumTree ι → ℕ
  | .leaf _ => 0
  | .branch a b => max a.depth b.depth + 1

@[simp]
theorem depth_leaf (i : ι) : (leaf i).depth = 0 := (rfl)

@[simp]
theorem depth_branch (a b : SumTree ι) : (branch a b).depth = max a.depth b.depth + 1 := (rfl)

/-- Every tree has more leaves than the number of additions on any path. -/
theorem depth_lt_length_leaves (t : SumTree ι) : t.depth < t.leaves.length := by
  induction t with
  | leaf i => simp
  | branch a b iha ihb =>
    simp only [depth_branch, leaves_branch, List.length_append]
    omega

/-- Relabel the leaves. -/
def map (f : ι → κ) : SumTree ι → SumTree κ
  | .leaf i => .leaf (f i)
  | .branch a b => .branch (a.map f) (b.map f)

@[simp]
theorem map_leaf (f : ι → κ) (i : ι) : (leaf i).map f = leaf (f i) := (rfl)

@[simp]
theorem map_branch (f : ι → κ) (a b : SumTree ι) :
    (branch a b).map f = branch (a.map f) (b.map f) := (rfl)

/-- Relabelling by the identity leaves the tree unchanged. -/
@[simp]
theorem map_id (t : SumTree ι) : t.map id = t := by
  induction t with
  | leaf i => simp
  | branch a b iha ihb => simp [iha, ihb]

/-- Successive relabellings compose. -/
@[simp]
theorem map_map {η : Type*} (g : κ → η) (f : ι → κ) (t : SumTree ι) :
    (t.map f).map g = t.map (g ∘ f) := by
  induction t with
  | leaf i => simp
  | branch a b iha ihb => simp [iha, ihb]

@[simp]
theorem leaves_map (f : ι → κ) (t : SumTree ι) : (t.map f).leaves = t.leaves.map f := by
  induction t with
  | leaf i => simp
  | branch a b iha ihb => simp [iha, ihb]

@[simp]
theorem depth_map (f : ι → κ) (t : SumTree ι) : (t.map f).depth = t.depth := by
  induction t with
  | leaf i => simp
  | branch a b iha ihb => simp [iha, ihb]

/-! ### Evaluation and the arithmetic models -/

/-- Evaluation with one rounding at each addition. -/
def eval (rnd : ℝ → ℝ) (x : ι → ℝ) : SumTree ι → ℝ
  | .leaf i => x i
  | .branch a b => rnd (a.eval rnd x + b.eval rnd x)

@[simp]
theorem eval_leaf (rnd : ℝ → ℝ) (x : ι → ℝ) (i : ι) : (leaf i).eval rnd x = x i := (rfl)

@[simp]
theorem eval_branch (rnd : ℝ → ℝ) (x : ι → ℝ) (a b : SumTree ι) :
    (branch a b).eval rnd x = rnd (a.eval rnd x + b.eval rnd x) := (rfl)

/-- Evaluating a relabelled tree is evaluating the tree on the relabelled terms. -/
@[simp]
theorem eval_map (rnd : ℝ → ℝ) (x : κ → ℝ) (f : ι → κ) (t : SumTree ι) :
    (t.map f).eval rnd x = t.eval rnd (x ∘ f) := by
  induction t with
  | leaf i => simp
  | branch a b iha ihb => simp [iha, ihb]

/-- The standard model `∘(a + b) = (a + b)(1 + δ)`, `|δ| ≤ u`, at every addition. -/
def HasStableEvaluation (rnd : ℝ → ℝ) (x : ι → ℝ) (u : ℝ) : SumTree ι → Prop
  | .leaf _ => True
  | .branch a b =>
    a.HasStableEvaluation rnd x u ∧ b.HasStableEvaluation rnd x u ∧
      HasRelativeError u (a.eval rnd x + b.eval rnd x) ((branch a b).eval rnd x)

@[simp]
theorem hasStableEvaluation_leaf (rnd : ℝ → ℝ) (x : ι → ℝ) (u : ℝ) (i : ι) :
    (leaf i).HasStableEvaluation rnd x u := trivial

theorem hasStableEvaluation_branch_iff {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ} {a b : SumTree ι} :
    (branch a b).HasStableEvaluation rnd x u ↔
      a.HasStableEvaluation rnd x u ∧ b.HasStableEvaluation rnd x u ∧
        HasRelativeError u (a.eval rnd x + b.eval rnd x) ((branch a b).eval rnd x) :=
  Iff.rfl

/-- The standard model is preserved by relabelling the terms. -/
@[simp]
theorem hasStableEvaluation_map (rnd : ℝ → ℝ) (x : κ → ℝ) (u : ℝ)
    (f : ι → κ) (t : SumTree ι) :
    (t.map f).HasStableEvaluation rnd x u ↔ t.HasStableEvaluation rnd (x ∘ f) u := by
  induction t with
  | leaf i => simp
  | branch a b iha ihb => simp [hasStableEvaluation_branch_iff, iha, ihb]

/-- The inverse model `a + b = ∘(a + b)(1 + δ)`, `|δ| ≤ u`, at every addition. -/
def HasInverseRelativeError (rnd : ℝ → ℝ) (x : ι → ℝ) (u : ℝ) : SumTree ι → Prop
  | .leaf _ => True
  | .branch a b =>
    a.HasInverseRelativeError rnd x u ∧ b.HasInverseRelativeError rnd x u ∧
      HasRelativeError u ((branch a b).eval rnd x) (a.eval rnd x + b.eval rnd x)

@[simp]
theorem hasInverseRelativeError_leaf (rnd : ℝ → ℝ) (x : ι → ℝ) (u : ℝ) (i : ι) :
    (leaf i).HasInverseRelativeError rnd x u := trivial

theorem hasInverseRelativeError_branch_iff {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ}
    {a b : SumTree ι} :
    (branch a b).HasInverseRelativeError rnd x u ↔
      a.HasInverseRelativeError rnd x u ∧ b.HasInverseRelativeError rnd x u ∧
        HasRelativeError u ((branch a b).eval rnd x) (a.eval rnd x + b.eval rnd x) :=
  Iff.rfl

/-- The inverse model is preserved by relabelling the terms. -/
@[simp]
theorem hasInverseRelativeError_map (rnd : ℝ → ℝ) (x : κ → ℝ) (u : ℝ)
    (f : ι → κ) (t : SumTree ι) :
    (t.map f).HasInverseRelativeError rnd x u ↔ t.HasInverseRelativeError rnd (x ∘ f) u := by
  induction t with
  | leaf i => simp
  | branch a b iha ihb => simp [hasInverseRelativeError_branch_iff, iha, ihb]

/-- `∑ |Tᵢ'|`, the sum of the absolute values of the computed partial sums, one for each
addition. -/
def sumAbsComputed (rnd : ℝ → ℝ) (x : ι → ℝ) : SumTree ι → ℝ
  | .leaf _ => 0
  | .branch a b => |(branch a b).eval rnd x| + a.sumAbsComputed rnd x + b.sumAbsComputed rnd x

@[simp]
theorem sumAbsComputed_leaf (rnd : ℝ → ℝ) (x : ι → ℝ) (i : ι) :
    (leaf i).sumAbsComputed rnd x = 0 := (rfl)

@[simp]
theorem sumAbsComputed_branch (rnd : ℝ → ℝ) (x : ι → ℝ) (a b : SumTree ι) :
    (branch a b).sumAbsComputed rnd x =
      |rnd (a.eval rnd x + b.eval rnd x)| + a.sumAbsComputed rnd x + b.sumAbsComputed rnd x :=
  (rfl)

/-- Relabelling the terms preserves the sum of absolute computed partial sums. -/
@[simp]
theorem sumAbsComputed_map (rnd : ℝ → ℝ) (x : κ → ℝ) (f : ι → κ) (t : SumTree ι) :
    (t.map f).sumAbsComputed rnd x = t.sumAbsComputed rnd (x ∘ f) := by
  induction t with
  | leaf i => simp
  | branch a b iha ihb => simp [iha, ihb]

/-! ### Recursive and pairwise summation -/

/-- Recursive summation `((x₀ + x₁) + x₂) + ⋯ + xₙ`, the left comb. -/
def leftComb : (n : ℕ) → SumTree (Fin (n + 1))
  | 0 => .leaf 0
  | n + 1 => .branch ((leftComb n).map Fin.castSucc) (.leaf (Fin.last (n + 1)))

/-- Recursive summation of one term performs no addition. -/
@[simp]
theorem leftComb_zero : leftComb 0 = leaf 0 := (rfl)

/-- Recursive summation appends the last term to the previous partial sum. -/
@[simp]
theorem leftComb_succ (n : ℕ) :
    leftComb (n + 1) = branch ((leftComb n).map Fin.castSucc) (leaf (Fin.last (n + 1))) := (rfl)

/-- Pairwise summation of `2 ^ r` terms, the balanced tree. -/
def balanced : (r : ℕ) → SumTree (Fin (2 ^ r))
  | 0 => .leaf 0
  | r + 1 =>
    .branch ((balanced r).map (Fin.cast (by rw [pow_succ, mul_two]) ∘ Fin.castAdd (2 ^ r)))
      ((balanced r).map (Fin.cast (by rw [pow_succ, mul_two]) ∘ Fin.natAdd (2 ^ r)))

/-- Pairwise summation of one term performs no addition. -/
@[simp]
theorem balanced_zero : balanced 0 = leaf 0 := (rfl)

/-- Pairwise summation joins the balanced sums of the two halves. -/
@[simp]
theorem balanced_succ (r : ℕ) :
    balanced (r + 1) =
      branch ((balanced r).map (Fin.cast (by rw [pow_succ, mul_two]) ∘ Fin.castAdd (2 ^ r)))
        ((balanced r).map (Fin.cast (by rw [pow_succ, mul_two]) ∘ Fin.natAdd (2 ^ r))) := (rfl)

/-- **Recursive and pairwise summation.** `leftComb n` has leaves `0, …, n` and depth `n`, and
`balanced r` has leaves `0, …, 2 ^ r - 1` and depth `r`. -/
theorem leftComb_balanced (n r : ℕ) :
    (leftComb n).leaves = List.finRange (n + 1) ∧ (leftComb n).depth = n ∧
      (balanced r).leaves = List.finRange (2 ^ r) ∧ (balanced r).depth = r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · induction n with
    | zero => rfl
    | succ n ih => simp [ih, List.finRange_succ_last (n := n + 1)]
  · induction n with
    | zero => rfl
    | succ n ih => simp [ih]
  · induction r with
    | zero => rfl
    | succ r ih =>
      simp only [balanced_succ, leaves_branch, leaves_map, ih]
      refine List.ext_getElem (by simp [pow_succ, mul_two]) fun i h₁ h₂ ↦ ?_
      rw [List.getElem_append]
      split_ifs with hi
      · simp
      · simp only [List.length_map, List.length_finRange] at hi
        simp [Fin.ext_iff]
        omega
  · induction r with
    | zero => rfl
    | succ r ih => simp [ih]

/-! ### Error bounds -/

/-- The standard model at an addition forces `0 ≤ u`, so `0 ≤ u` for a tree with at least one
addition under the standard model. -/
theorem HasStableEvaluation.nonneg {t : SumTree ι} {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ}
    (ht : t.HasStableEvaluation rnd x u) (hd : 0 < t.depth) : 0 ≤ u := by
  cases t with
  | leaf i => simp at hd
  | branch a b => exact (hasStableEvaluation_branch_iff.1 ht).2.2.nonneg

/-- Common node facts for the two inductive standard-model error proofs. -/
private theorem branch_error_facts {u s s' : ℝ} {d : ℕ}
    (hd : ((d + 1 : ℕ) : ℝ) * u < 1) (hnode : HasRelativeError u s s') :
    0 ≤ u ∧ (∀ ⦃k : ℕ⦄, k ≤ d + 1 → (k : ℝ) * u < 1) ∧
      ∃ δ, |δ| ≤ roundingGamma u 1 ∧ s' = s * (1 + δ) := by
  refine ⟨hnode.nonneg, fun _ hk ↦ natCast_mul_lt_one_of_le hk hd, ?_⟩
  obtain ⟨δ, hδ, heq⟩ := hnode
  exact ⟨δ, hδ.trans (le_roundingGamma_one
    (by simpa using natCast_mul_lt_one_of_le (Nat.le_add_left 1 d) hd)), heq⟩

/-- **Forward error on a tree.** Under the standard model at every addition, with
`depth · u < 1`, the computed sum differs from the exact sum of the leaves by at most
`γ_depth ∑ |xᵢ|`, the sums running over the leaves with multiplicity. -/
theorem abs_eval_sub_sum_map_leaves_le (t : SumTree ι) {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ}
    (hd : (t.depth : ℝ) * u < 1) (ht : t.HasStableEvaluation rnd x u) :
    |t.eval rnd x - (t.leaves.map x).sum| ≤
      roundingGamma u t.depth * (t.leaves.map fun i ↦ |x i|).sum := by
  induction t with
  | leaf i => simp
  | branch a b iha ihb =>
    rw [depth_branch] at hd ⊢
    obtain ⟨ha, hb, hrel⟩ := hasStableEvaluation_branch_iff.1 ht
    set d := max a.depth b.depth
    have hd' : ((d + 1 : ℕ) : ℝ) * u < 1 := by simpa [d] using hd
    obtain ⟨hu, hlt, δ, hδ, hnode⟩ := branch_error_facts hd' hrel
    have hA (v : SumTree ι) : 0 ≤ (v.leaves.map fun i ↦ |x i|).sum :=
      List.sum_nonneg (by simp)
    have habs (v : SumTree ι) :
        |(v.leaves.map x).sum| ≤ (v.leaves.map fun i ↦ |x i|).sum := by
      simpa [Function.comp_def] using
        Multiset.abs_sum_le_sum_abs (s := ((v.leaves.map x : List ℝ) : Multiset ℝ))
    -- Each subtree has error at most `γ_d` times its absolute sum.
    have hsub (v : SumTree ι) (hv : v.depth ≤ d)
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
    rw [hnode, leaves_branch, List.map_append, List.sum_append, List.map_append, List.sum_append]
    refine (abs_mul_one_add_sub_le_of_abs_sub_le hsum ((abs_add_le _ _).trans
      (add_le_add (habs a) (habs b))) hδ).trans ?_
    exact mul_le_mul_of_nonneg_right (roundingGamma_add_add_mul_le hd') (add_nonneg (hA a) (hA b))

/-- **Backward error on a tree.** If no index occurs twice among the leaves, then under the
standard model at every addition, with `depth · u < 1`, the computed sum is
`∑ xᵢ (1 + εᵢ)` over the leaves, with `|εᵢ| ≤ γ_depth` for every index `i`. -/
theorem exists_eval_eq_sum_map_leaves_mul (t : SumTree ι) (hnd : t.leaves.Nodup) {rnd : ℝ → ℝ}
    {x : ι → ℝ} {u : ℝ} (hd : (t.depth : ℝ) * u < 1) (ht : t.HasStableEvaluation rnd x u) :
    ∃ ε : ι → ℝ, t.eval rnd x = (t.leaves.map fun i ↦ x i * (1 + ε i)).sum ∧
      ∀ i, |ε i| ≤ roundingGamma u t.depth := by
  classical
  induction t with
  | leaf i => exact ⟨0, by simp, by simp⟩
  | branch a b iha ihb =>
    rw [depth_branch] at hd ⊢
    obtain ⟨ha, hb, hrel⟩ := hasStableEvaluation_branch_iff.1 ht
    rw [leaves_branch, List.nodup_append] at hnd
    set d := max a.depth b.depth
    have hd' : ((d + 1 : ℕ) : ℝ) * u < 1 := by simpa [d] using hd
    obtain ⟨hu, hlt, δ, hδ, hnode⟩ := branch_error_facts hd' hrel
    obtain ⟨εa, hεa, hεa'⟩ := iha hnd.1 (hlt ((le_max_left _ _).trans d.le_succ)) ha
    obtain ⟨εb, hεb, hεb'⟩ := ihb hnd.2.1 (hlt ((le_max_right _ _).trans d.le_succ)) hb
    -- The factor of a leaf of `a` (or `b`) is its factor in `a` times the node factor `1 + δ`.
    refine ⟨fun i ↦ if i ∈ a.leaves then (1 + εa i) * (1 + δ) - 1 else (1 + εb i) * (1 + δ) - 1,
      ?_, fun i ↦ ?_⟩
    · have hb' : ∀ i ∈ b.leaves, i ∉ a.leaves := fun i hi hia ↦ hnd.2.2 i hia i hi rfl
      rw [hnode, hεa, hεb, leaves_branch, List.map_append, List.sum_append, add_mul,
        ← List.sum_map_mul_right, ← List.sum_map_mul_right]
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
          (hasRelativeError_mul_of_roundingGamma hd' hθ hδ)
      have hmono {k : ℕ} (hk : k ≤ d) : roundingGamma u k ≤ roundingGamma u d :=
        roundingGamma_mono hu hk (hlt d.le_succ)
      dsimp only
      split_ifs
      · exact hθ _ ((hεa' i).trans (hmono (le_max_left _ _)))
      · exact hθ _ ((hεb' i).trans (hmono (le_max_right _ _)))

/-- A tree whose leaves are a permutation of `0, …, n - 1` sums every function on `Fin n`. -/
theorem sum_map_leaves_eq_sum {n : ℕ} {t : SumTree (Fin n)}
    (hperm : t.leaves.Perm (List.finRange n)) (f : Fin n → ℝ) :
    (t.leaves.map f).sum = ∑ i, f i := by
  rw [(hperm.map f).sum_eq, Fin.sum_univ_def]

/-- A tree whose leaves are a permutation of `0, …, n - 1` has depth at most `n - 1`. -/
theorem depth_le_of_perm {n : ℕ} {t : SumTree (Fin n)}
    (hperm : t.leaves.Perm (List.finRange n)) : t.depth ≤ n - 1 := by
  have := t.depth_lt_length_leaves
  rw [hperm.length_eq, List.length_finRange] at this
  omega

/-- **Backward error of summation.** A scheme adding `n` terms by `n - 1` additions under the
standard model, with `(n - 1) u < 1`, has depth at most `n - 1` and returns
`∑ xᵢ (1 + εᵢ)` with `|εᵢ| ≤ γ_depth`. -/
theorem exists_eval_eq_sum_mul {n : ℕ} (t : SumTree (Fin n))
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
theorem abs_eval_sub_sum_le {n : ℕ} (t : SumTree (Fin n))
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
    | leaf i =>
      have hn1 : n = 1 := by simpa using hperm.length_eq.symm
      simp [hn1]
    | branch a b => simp at h0
  · exact mul_le_mul_of_nonneg_right (roundingGamma_mono (ht.nonneg h0) hdepth hn)
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i))

/-- **A posteriori bound.** Under the inverse model at every addition, the computed sum differs
from the exact sum of the leaves by at most `u ∑ |Tᵢ'|` over the computed partial sums. -/
theorem abs_eval_sub_sum_le_computed (t : SumTree ι) {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ}
    (ht : t.HasInverseRelativeError rnd x u) :
    |t.eval rnd x - (t.leaves.map x).sum| ≤ u * t.sumAbsComputed rnd x := by
  induction t with
  | leaf i => simp
  | branch a b iha ihb =>
    obtain ⟨ha, hb, hnode⟩ := hasInverseRelativeError_branch_iff.1 ht
    have hloc := hnode.abs_sub_le
    rw [abs_sub_comm] at hloc
    rw [leaves_branch, List.map_append, List.sum_append, sumAbsComputed_branch,
      ← eval_branch rnd x a b, mul_add, mul_add]
    calc |(branch a b).eval rnd x - ((a.leaves.map x).sum + (b.leaves.map x).sum)|
        = |((branch a b).eval rnd x - (a.eval rnd x + b.eval rnd x)) +
            (a.eval rnd x - (a.leaves.map x).sum) + (b.eval rnd x - (b.leaves.map x).sum)| := by
          congr 1
          ring
      _ ≤ |(branch a b).eval rnd x - (a.eval rnd x + b.eval rnd x)| +
            |a.eval rnd x - (a.leaves.map x).sum| + |b.eval rnd x - (b.leaves.map x).sum| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add hloc (iha ha)) (ihb hb)

end SumTree

end TauCeti
