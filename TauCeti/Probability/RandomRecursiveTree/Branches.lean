/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.Setoid
public import TauCeti.Probability.RandomRecursiveTree.History

/-!
# The root branches of a growing recursive tree

Delete the root `0` from a recursive tree. What remains falls into connected components, the *root
branches*, one for each child of the root: the branch of a positive label is found by following its
ancestral line down to its last positive label `h.branchRoot i`, a child of the root.

The branch of a label is decided at its birth. Hence the branches of all the trees `h.tree n` are
the restrictions of one equivalence relation `h.branches` on `ℕ`. Its label `i` stands for the
vertex `i + 1`, so that the labels start at `0`. The new label `n` starts a branch of its own when
the vertex `n + 1` is attached to the root, and joins the branch of its parent otherwise. When the
history is random, `h.branches` is a random partition of `ℕ`.

## Main definitions

* `TauCeti.RandomRecursiveTree.History.branchRoot`: the last positive label on the ancestral line.
* `TauCeti.RandomRecursiveTree.History.branches`: the partition of `ℕ` into root branches, with
  label `i` standing for the vertex `i + 1`.

## Main results

* `TauCeti.RandomRecursiveTree.History.exists_iterate_parent_eq_branchRoot`,
  `TauCeti.RandomRecursiveTree.History.parent_branchRoot`: `h.branchRoot i` is an ancestor of `i`,
  and its parent is the root.
* `TauCeti.RandomRecursiveTree.History.branches_left_iff`: the branch of a new label.
* `TauCeti.RandomRecursiveTree.History.reachable_comap_succ_tree_iff`: **the root branches are the
  connected components of the tree without its root**.
* `TauCeti.RandomRecursiveTree.History.measurable_branches`: the partition into root branches is a
  measurable function of the history.

## References

* N. Curien, *A random walk among random graphs*, version 1 (2024), §10.1.1.
* M. Drmota, *Random Trees. An Interplay between Combinatorics and Probability*, Springer, 2009,
  §6.1.1.
-/

public section

open Function

namespace TauCeti.RandomRecursiveTree.History

variable {g h : History} {n i j : ℕ}

/-! ### The last positive ancestor -/

/-- The last positive label on the ancestral line of `i`, which is the child of the root whose
branch contains `i`. The root itself is sent to `0`. -/
def branchRoot (h : History) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if (h i : ℕ) = 0 then i + 1 else h.branchRoot (h i)
decreasing_by exact (h i).isLt

/-- There is no positive label on the ancestral line of the root. -/
@[simp]
theorem branchRoot_zero (h : History) : h.branchRoot 0 = 0 := by
  rw [branchRoot]

/-- The vertex `i + 1` starts a branch when it is attached to the root, and otherwise joins the
branch of its parent `h i`. -/
theorem branchRoot_succ (h : History) (i : ℕ) :
    h.branchRoot (i + 1) = if (h i : ℕ) = 0 then i + 1 else h.branchRoot (h i) := by
  rw [branchRoot]

/-- The root and its children are their own branch roots. -/
theorem branchRoot_of_parent_eq_zero (hi : h.parent i = 0) : h.branchRoot i = i := by
  cases i with
  | zero => simp
  | succ i => simp_all [branchRoot_succ]

/-- A label lies in the branch of its parent, unless the parent is the root. -/
theorem branchRoot_parent (hi : h.parent i ≠ 0) : h.branchRoot (h.parent i) = h.branchRoot i := by
  cases i with
  | zero => simp at hi
  | succ i => simp_all [branchRoot_succ]

/-- The branch root of a label is no larger than the label. -/
theorem branchRoot_le (h : History) (i : ℕ) : h.branchRoot i ≤ i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : h.parent i = 0
    · exact (branchRoot_of_parent_eq_zero hi).le
    · have h0 : i ≠ 0 := by rintro rfl; simp at hi
      rw [← branchRoot_parent hi]
      exact (ih _ (h.parent_lt h0)).trans (h.parent_le i)

/-- The branch root of a label is a child of the root, or the root itself. -/
@[simp]
theorem parent_branchRoot (h : History) (i : ℕ) : h.parent (h.branchRoot i) = 0 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : h.parent i = 0
    · rwa [branchRoot_of_parent_eq_zero hi]
    · have h0 : i ≠ 0 := by rintro rfl; simp at hi
      rw [← branchRoot_parent hi]
      exact ih _ (h.parent_lt h0)

/-- The branch root of a label lies on its ancestral line. -/
theorem exists_iterate_parent_eq_branchRoot (h : History) (i : ℕ) :
    ∃ k, h.parent^[k] i = h.branchRoot i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : h.parent i = 0
    · exact ⟨0, (branchRoot_of_parent_eq_zero hi).symm⟩
    · have h0 : i ≠ 0 := by rintro rfl; simp at hi
      obtain ⟨k, hk⟩ := ih _ (h.parent_lt h0)
      exact ⟨k + 1, by rw [iterate_succ_apply, hk, branchRoot_parent hi]⟩

/-- Only the root has branch root `0`. -/
@[simp]
theorem branchRoot_eq_zero_iff : h.branchRoot i = 0 ↔ i = 0 := by
  refine ⟨fun hi ↦ ?_, fun hi ↦ hi ▸ h.branchRoot_zero⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h0 : h.parent i = 0
    · rwa [branchRoot_of_parent_eq_zero h0] at hi
    · by_contra hne
      exact h0 (ih _ (h.parent_lt hne) (by rwa [branchRoot_parent h0]))

/-- The labels that are their own branch roots are the root and its children. -/
theorem branchRoot_eq_self_iff : h.branchRoot i = i ↔ h.parent i = 0 :=
  ⟨fun hi ↦ hi ▸ h.parent_branchRoot i, branchRoot_of_parent_eq_zero⟩

/-- A branch root is its own branch root. -/
@[simp]
theorem branchRoot_branchRoot (h : History) (i : ℕ) :
    h.branchRoot (h.branchRoot i) = h.branchRoot i :=
  branchRoot_of_parent_eq_zero (h.parent_branchRoot i)

/-- The branch root of `i` depends only on the entries of the history before `i`. -/
theorem dependsOn_branchRoot (i : ℕ) :
    DependsOn (fun h : History ↦ h.branchRoot i) (Set.Iio i) := by
  intro g h hgh
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    cases i with
    | zero => simp
    | succ k =>
      have hk := ih _ (h k).isLt fun j hj ↦ hgh j (Set.mem_Iio.mpr (lt_trans hj (h k).isLt))
      simp_all [branchRoot_succ]

/-- The branch root of a fixed label is a measurable function of the history. -/
theorem measurable_branchRoot (i : ℕ) : Measurable fun h : History ↦ h.branchRoot i :=
  (dependsOn_branchRoot i).measurable (Set.finite_Iio i)

/-! ### The partition into root branches -/

/-- The partition of `ℕ` into the root branches of a growing recursive tree: the labels `i` and `j`
are related when the vertices `i + 1` and `j + 1` lie in the same branch. -/
def branches (h : History) : Setoid ℕ :=
  Setoid.ker fun i ↦ h.branchRoot (i + 1)

/-- Two labels lie in the same branch when their vertices have the same branch root. -/
theorem branches_iff : h.branches i j ↔ h.branchRoot (i + 1) = h.branchRoot (j + 1) := (Iff.rfl)

/-- **The branch of a new label.** The label `n` lies in the branch of an earlier label `j` exactly
when the vertex `n + 1` is attached to a vertex `i + 1`, not the root, whose label `i` lies in the
branch of `j`. -/
theorem branches_left_iff (hj : j < n) :
    h.branches n j ↔ ∃ i, (h n : ℕ) = i + 1 ∧ h.branches i j := by
  simp only [branches_iff]
  rw [branchRoot_succ h n]
  split_ifs with h0
  · have := h.branchRoot_le (j + 1)
    simp only [h0]
    constructor
    · omega
    · rintro ⟨i, hi, -⟩
      omega
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
    simp [hi]

/-- The restriction of the root branches to the first `n` labels depends only on the first `n`
entries of the history. -/
theorem dependsOn_comap_val_branches (n : ℕ) :
    DependsOn (fun h : History ↦ h.branches.comap (Fin.val : Fin n → ℕ)) (Set.Iio n) := by
  intro g h hgh
  have hroot (i : Fin n) := dependsOn_branchRoot (i + 1) fun k hk ↦
    hgh k (Set.Iio_subset_Iio (Nat.succ_le_of_lt i.isLt) hk)
  ext i j
  simp_all [Setoid.comap_rel, branches_iff]

/-- The partition into root branches is a measurable function of the history. -/
theorem measurable_branches : Measurable branches :=
  Setoid.measurable_iff_rel.2 fun i j ↦
    (measurable_branchRoot (i + 1)).eq (measurable_branchRoot (j + 1))

/-- In the tree without its root, every label is joined to the root of its branch. -/
private theorem reachable_branchRoot (h : History) (i j : Fin n)
    (hj : h.branchRoot (i + 1) = j + 1) : ((h.tree n).comap Fin.succ).Reachable i j := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    by_cases h0 : (h i : ℕ) = 0
    · have hij : i = j := by
        ext
        simpa [branchRoot_succ, h0] using hj
      exact hij ▸ .refl i
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hki : k < i := by have := (h i).isLt; omega
      let k' : Fin n := ⟨k, hki.trans i.isLt⟩
      have hadj : ((h.tree n).comap Fin.succ).Adj i k' := by
        simpa [k', Fin.succ_ne_zero] using Or.inr hk
      refine hadj.reachable.trans (ih k' hki ?_)
      simpa [k', branchRoot_succ h i, hk] using hj

/-- **Root branches are connected components.** Delete the root from the tree at time `n`, and give
the vertex `i + 1` the label `i`. Two labels are joined by a path in the remaining graph exactly
when they lie in the same root branch. -/
theorem reachable_comap_succ_tree_iff {i j : Fin n} :
    ((h.tree n).comap Fin.succ).Reachable i j ↔ h.branches i j := by
  rw [branches_iff]
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | @cons a b c hab _ ih =>
      rw [← ih]
      simp only [SimpleGraph.comap_adj, tree_adj, Fin.val_succ] at hab
      rcases hab with ⟨-, hab⟩ | ⟨-, hab⟩
      · rw [← hab, branchRoot_parent (by rw [hab]; exact Nat.succ_ne_zero _)]
      · rw [← hab, branchRoot_parent (by rw [hab]; exact Nat.succ_ne_zero _)]
  · intro hij
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (branchRoot_eq_zero_iff.not.mpr (Nat.succ_ne_zero i) : h.branchRoot (i + 1) ≠ 0)
    have hkn : k < n := by have := h.branchRoot_le (i + 1); omega
    exact (h.reachable_branchRoot i ⟨k, hkn⟩ hk).trans
      (h.reachable_branchRoot j ⟨k, hkn⟩ (hij ▸ hk)).symm

end TauCeti.RandomRecursiveTree.History
