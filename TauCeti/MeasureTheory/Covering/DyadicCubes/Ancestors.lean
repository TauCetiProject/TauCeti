/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Field.GeomSum
public import TauCeti.MeasureTheory.Covering.DyadicCubes.NetTree

/-!
# Ancestors in a net tree

For a net tree `T`, `T.ancestor k n w` is the `n`-step ancestor of `w` at level `k`, obtained
by applying the parent map `n` times. In the construction of a dyadic system the cube of
`z ∈ centers k` is built from the net points at finer levels whose ancestor at level `k` is `z`; the
bounds here give the outer and the inner ball of that cube.

The parent map moves a point of level `k + 1` by less than `δ ^ k`, so the distance to an ancestor
is at most the sum of a geometric progression. The bound by this sum holds for every scale `δ`, its
closed form for `δ ≠ 1`, and the bound `δ ^ k / (1 - δ)`, which does not depend on the number of
steps, for `0 < δ < 1`. For `0 < δ ≤ 1 / 7`, a point of `centers (k + n)` within `δ ^ k / 3` of
`z ∈ centers k` has ancestor `z`, which gives the inner ball of the cube.

## Main results

* `TauCeti.DyadicSystem.Construction.NetTree.ancestor`: the ancestor map.
* `TauCeti.DyadicSystem.Construction.NetTree.dist_ancestor_le_sum`: the bound
  `dist w (T.ancestor k n w) ≤ ∑ i < n, δ ^ (k + i)`, for every scale.
* `TauCeti.DyadicSystem.Construction.NetTree.dist_ancestor_le`,
  `TauCeti.DyadicSystem.Construction.NetTree.dist_ancestor_lt`: the geometric bounds
  `dist w (T.ancestor k n w) ≤ (1 - δ ^ n) / (1 - δ) * δ ^ k` for `δ ≠ 1` and
  `dist w (T.ancestor k n w) < δ ^ k / (1 - δ)` for `0 < δ < 1`.
* `TauCeti.DyadicSystem.Construction.NetTree.ancestor_eq_of_dist_lt`: for `0 < δ ≤ 1 / 7`, a point
  of `centers (k + n)` within `(1 / 3) * δ ^ k` of `z ∈ centers k` has ancestor `z`.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

public section

open Metric Set

namespace TauCeti.DyadicSystem.Construction

namespace NetTree

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- `n`-step ancestor from level `k + n` to level `k`. -/
noncomputable def ancestor (T : NetTree X δ) (k : ℤ) : ℕ → X → X
  | 0, x => x
  | n + 1, x => ancestor T k n (parentPt T (k + n) x)

/-- The `0`-step ancestor of `x` is `x`. -/
@[simp] theorem ancestor_zero (T : NetTree X δ) (k : ℤ) (x : X) : ancestor T k 0 x = x := (rfl)

/-- The successor step of the ancestor map: the `(n + 1)`-step ancestor is the `n`-step ancestor
of the parent. -/
theorem ancestor_succ (T : NetTree X δ) (k : ℤ) (n : ℕ) (x : X) :
    ancestor T k (n + 1) x = ancestor T k n (parentPt T (k + n) x) := (rfl)

/-- The `1`-step ancestor of `x` is its parent. -/
@[simp] theorem ancestor_one (T : NetTree X δ) (k : ℤ) (x : X) :
    ancestor T k 1 x = parentPt T k x := by
  rw [ancestor_succ, ancestor_zero, Nat.cast_zero, add_zero]

/-- The `(m + n)`-step ancestor at level `k` is the `m`-step ancestor at level `k` of the
`n`-step ancestor at level `k + m`. -/
theorem ancestor_add (T : NetTree X δ) (k : ℤ) (m : ℕ) :
    ∀ (n : ℕ) (w : X), ancestor T k (m + n) w = ancestor T k m (ancestor T (k + m) n w)
  | 0, _ => rfl
  | n + 1, w => by
    rw [← Nat.add_assoc, ancestor_succ, ancestor_succ,
      show k + ((m + n : ℕ) : ℤ) = (k + (m : ℕ)) + (n : ℕ) by omega]
    exact ancestor_add T k m n _

/-- If two points of level `k` have the same `n`-step ancestor, then they have the same `m`-step
ancestor for every `m ≥ n`. -/
theorem ancestor_eq_of_le (T : NetTree X δ) (k : ℤ) {x y : X} {n m : ℕ} (hnm : n ≤ m)
    (h : ancestor T (k - n) n x = ancestor T (k - n) n y) :
    ancestor T (k - m) m x = ancestor T (k - m) m y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hnm
  rw [ancestor_add, ancestor_add, show k - ((d + n : ℕ) : ℤ) + (d : ℤ) = k - (n : ℤ) by omega, h]

/-- The successor step of the ancestor map, taking the parent last: the `(n + 1)`-step ancestor
at level `k` is the parent of the `n`-step ancestor at level `k + 1`. -/
theorem ancestor_succ' (T : NetTree X δ) (k : ℤ) (n : ℕ) (x : X) :
    ancestor T k (n + 1) x = parentPt T k (ancestor T (k + 1) n x) := by
  rw [Nat.add_comm, ancestor_add, ancestor_one, Nat.cast_one]

/-- For a point `w` of level `k + 1`, the `(n + 1)`-step ancestor of `w` is the `n`-step ancestor of
its parent; both are at level `k - n`. -/
theorem ancestor_sub_succ (T : NetTree X δ) (k : ℤ) (n : ℕ) (w : X) :
    ancestor T (k + 1 - (n + 1 : ℕ)) (n + 1) w = ancestor T (k - n) n (parentPt T k w) := by
  rw [show k + 1 - ((n + 1 : ℕ) : ℤ) = k - (n : ℤ) by omega, ancestor_succ,
    show k - (n : ℤ) + (n : ℤ) = k by omega]

/-- Ancestors of points of `centers (k + n)` lie in `centers k`. -/
theorem ancestor_mem (T : NetTree X δ) (k : ℤ) :
    ∀ (n : ℕ) {w : X}, w ∈ centers T (k + n) → ancestor T k n w ∈ centers T k
  | 0, _, hw => by simpa using hw
  | n + 1, w, hw => ancestor_mem T k n (parentPt_mem T (k + n)
      (by rwa [show (k + (n : ℕ)) + 1 = k + ((n + 1 : ℕ) : ℤ) by omega]))

/-- Geometric distance bound along ancestor chains, for every scale `δ`:
`dist w (T.ancestor k n w) ≤ ∑ i < n, δ ^ (k + i)`. -/
theorem dist_ancestor_le_sum (T : NetTree X δ) (k : ℤ) :
    ∀ (n : ℕ) (w : X),
      dist w (T.ancestor k n w) ≤ ∑ i ∈ Finset.range n, δ ^ (k + (i : ℤ))
  | 0, _ => by simp
  | n + 1, w => by
    have hd1 := dist_parentPt_lt T (k + n) w
    have hd2 := dist_ancestor_le_sum T k n (parentPt T (k + n) w)
    calc dist w (ancestor T k (n + 1) w)
        ≤ dist w (parentPt T (k + n) w) +
            dist (parentPt T (k + n) w) (ancestor T k n (parentPt T (k + n) w)) :=
          dist_triangle _ _ _
      _ ≤ δ ^ (k + (n : ℕ)) + ∑ i ∈ Finset.range n, δ ^ (k + (i : ℤ)) := by linarith
      _ = ∑ i ∈ Finset.range (n + 1), δ ^ (k + (i : ℤ)) := by
          rw [Finset.sum_range_succ]; ring

/-- Geometric distance bound along ancestor chains, for `δ ≠ 1`:
`dist w (T.ancestor k n w) ≤ (1 - δ ^ n) / (1 - δ) * δ ^ k`. -/
theorem dist_ancestor_le (T : NetTree X δ) (hδ₁ : δ ≠ 1) (k : ℤ) (n : ℕ) (w : X) :
    dist w (T.ancestor k n w) ≤ (1 - δ ^ n) / (1 - δ) * δ ^ k := by
  rw [← geom_sum_zpow_add_eq (delta_pos T w).ne' hδ₁]
  exact dist_ancestor_le_sum T k n w

/-- For `0 < δ < 1`, the ancestor `T.ancestor k n w` lies at distance less than `δ ^ k / (1 - δ)`
from `w`, uniformly in `n`. -/
theorem dist_ancestor_lt (T : NetTree X δ) (hδ₁ : δ < 1) (k : ℤ) (n : ℕ) (w : X) :
    dist w (T.ancestor k n w) < δ ^ k / (1 - δ) := by
  have hδ₀ : 0 < δ := delta_pos T w
  have hle := dist_ancestor_le T hδ₁.ne k n w
  have hpos : 0 < δ ^ n * δ ^ k := mul_pos (pow_pos hδ₀ n) (zpow_pos hδ₀ k)
  have hden : 0 < 1 - δ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden] at hle
  rw [lt_div_iff₀ hden]
  nlinarith

/-- For `0 < δ ≤ 1 / 7`, points in `centers (k + n)` within `(1 / 3) * δ ^ k` of
`z ∈ centers k` have ancestor `z`. -/
theorem ancestor_eq_of_dist_lt (T : NetTree X δ) (hδ₇ : δ ≤ 1 / 7)
    {k : ℤ} {n : ℕ} {w z : X}
    (hw : w ∈ centers T (k + n)) (hz : z ∈ centers T k)
    (hdist : dist w z < (1 / 3) * δ ^ k) :
    ancestor T k n w = z := by
  have hδ₀ : 0 < δ := delta_pos T w
  have hδ₁ : δ < 1 := by linarith
  rcases n with _ | m
  · simp only [Nat.cast_zero, add_zero, ancestor_zero] at hw ⊢
    by_contra hne
    linarith [T.pairwise_le_dist k hw hz hne, zpow_pos hδ₀ k]
  have hwu := dist_ancestor_lt T hδ₁ (k + 1) m w
  have hzpow : 0 < δ ^ k := zpow_pos hδ₀ k
  have hstep : δ ^ (k + 1) = δ ^ k * δ := zpow_add_one₀ hδ₀.ne' k
  have hden : 0 < 1 - δ := by linarith
  have hwu' : dist (ancestor T (k + 1) m w) w < (1 / 6) * δ ^ k := by
    rw [dist_comm]
    refine hwu.trans_le ?_
    rw [hstep, div_le_iff₀ hden]
    nlinarith
  have huz : dist (ancestor T (k + 1) m w) z < (1 / 2) * δ ^ k := by
    linarith [dist_triangle (ancestor T (k + 1) m w) w z]
  rw [ancestor_succ']
  exact parentPt_eq_of_dist_lt T k (ancestor_mem T (k + 1) m (T.mem_centers_add_succ.1 hw)) hz huz

end NetTree

end TauCeti.DyadicSystem.Construction
