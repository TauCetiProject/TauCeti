/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Fin

/-!
# Last passage along a finite family of lines

In semidiscrete last passage percolation, a path from time `x` to time `y` traverses
finitely many lines in order, accumulating each line's increment between switching times.
For a traversal from level `k` to level `ℓ = k - n`, line `j : Fin (n + 1)` represents level
`k - j`. The switching time `τ j` represents the time of entry into level `k - j`, denoted
`t_(k-j)` in the references; line `j` contributes `f j (τ j.succ) - f j (τ j.castSucc)`
with `τ` indexed by `Fin (n + 2)`. Equal switching times are allowed so that paths can skip
lines or switch at the endpoints. The last passage value is the supremum of path weights.
For `x ≤ y` and lines continuous on `[x, y]`, it is attained; for `y < x` it is zero by
convention. For `x ≤ y` and continuous lines it is at least the increment of every single line, and
across lines of constant slopes it is the largest slope times `y - x`. A path attains this
value exactly when it spends no time on lines of smaller slope.

Sorting two paths level by level preserves their combined weight. This yields a quadrangle
inequality for the values and lets us choose ordered maximizers for ordered endpoints.

## References

* D. Dauvergne, *The 27 geodesic networks in the directed landscape*, Invent. Math. 242
  (2025), arXiv:2302.07802v2, equation (13).
* D. Dauvergne, J. Ortmann and B. Virág, *The directed landscape*, Acta Math. 229
  (2022), arXiv:1812.00309v7, equation (1) and §1.
-/

public section

open Set

namespace TauCeti.LastPassage

variable {n : ℕ} {x y : ℝ}

/-- Admissible switching times for traversing `n + 1` lines between `x` and `y`. -/
def jumpTimes (n : ℕ) (x y : ℝ) : Set (Fin (n + 2) → ℝ) :=
  {τ | τ 0 = x ∧ τ (Fin.last (n + 1)) = y ∧ Monotone τ}

/-- A vector of times is admissible exactly when it is monotone with the given endpoints. -/
@[simp] theorem mem_jumpTimes {τ : Fin (n + 2) → ℝ} :
    τ ∈ jumpTimes n x y ↔ τ 0 = x ∧ τ (Fin.last (n + 1)) = y ∧ Monotone τ := Iff.rfl

/-- Every admissible time lies between the endpoints. -/
theorem mem_Icc_of_mem_jumpTimes {τ : Fin (n + 2) → ℝ} (hτ : τ ∈ jumpTimes n x y)
    (i : Fin (n + 2)) : τ i ∈ Icc x y := by
  obtain ⟨hx, hy, hm⟩ := mem_jumpTimes.mp hτ
  exact ⟨hx ▸ hm (Fin.zero_le i), hy ▸ hm (Fin.le_last i)⟩

/-- Admissible times form a compact set. -/
theorem isCompact_jumpTimes (n : ℕ) (x y : ℝ) : IsCompact (jumpTimes n x y) := by
  have hclosed : IsClosed (jumpTimes n x y) := by
    rw [jumpTimes, Set.ofPred_and, Set.ofPred_and]
    exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_eq (continuous_apply _) continuous_const).inter isClosed_monotone)
  exact (isCompact_Icc (a := fun _ : Fin (n + 2) ↦ x) (b := fun _ ↦ y)).of_isClosed_subset
    hclosed
    (fun τ hτ ↦ ⟨fun i ↦ (mem_Icc_of_mem_jumpTimes hτ i).1,
      fun i ↦ (mem_Icc_of_mem_jumpTimes hτ i).2⟩)

/-- For `x ≤ y`, the switching times of the path that runs from `x` to `y` on the single line `i`
are admissible: the lines up to `i` are entered at time `x` and the later ones at time `y`. -/
theorem ite_le_castSucc_mem_jumpTimes (hxy : x ≤ y) (i : Fin (n + 1)) :
    (fun j : Fin (n + 2) ↦ if j ≤ i.castSucc then x else y) ∈ jumpTimes n x y := by
  refine mem_jumpTimes.mpr ⟨by simp, by simp [(Fin.castSucc_lt_last i).not_ge], ?_⟩
  intro j k hjk
  by_cases hk : k ≤ i.castSucc
  · simp [hk, hjk.trans hk]
  · by_cases hj : j ≤ i.castSucc <;> simp [hk, hj, hxy]

/-- Switching times exist precisely when the start time does not exceed the end time. -/
@[simp] theorem jumpTimes_nonempty_iff : (jumpTimes n x y).Nonempty ↔ x ≤ y := by
  refine ⟨?_, fun hxy ↦ ⟨_, ite_le_castSucc_mem_jumpTimes hxy 0⟩⟩
  rintro ⟨τ, hτ⟩
  have h := mem_Icc_of_mem_jumpTimes hτ 0
  rw [(mem_jumpTimes.mp hτ).1] at h
  exact h.2

/-- The set of switching times is empty exactly when the endpoints are reversed. -/
@[simp] theorem jumpTimes_eq_empty_iff : jumpTimes n x y = ∅ ↔ y < x := by
  rw [← Set.not_nonempty_iff_eq_empty, jumpTimes_nonempty_iff, not_le]

/-- The sum of line increments accumulated by a vector of switching times. -/
def pathWeight (f : Fin (n + 1) → ℝ → ℝ) (τ : Fin (n + 2) → ℝ) : ℝ :=
  ∑ i, (f i (τ i.succ) - f i (τ i.castSucc))

/-- The explicit sum for a path weight. -/
theorem pathWeight_def (f : Fin (n + 1) → ℝ → ℝ) (τ : Fin (n + 2) → ℝ) :
    pathWeight f τ = ∑ i, (f i (τ i.succ) - f i (τ i.castSucc)) := by
  unfold pathWeight
  rfl

/-- The last passage value between `x` and `y`, defined by the supremum of all admissible
path weights. It is a maximum for continuous lines and `x ≤ y`. It takes the real supremum
convention of zero when the set of weights is empty or unbounded above. -/
noncomputable def value (f : Fin (n + 1) → ℝ → ℝ) (x y : ℝ) : ℝ :=
  sSup (pathWeight f '' jumpTimes n x y)

/-- The last passage value is the supremum of the image of the set of switching times. -/
theorem value_def (f : Fin (n + 1) → ℝ → ℝ) (x y : ℝ) :
    value f x y = sSup (pathWeight f '' jumpTimes n x y) := by
  unfold value
  rfl

/-- Reversed endpoints give the zero last passage value under the real supremum convention. -/
@[simp] theorem value_of_lt (f : Fin (n + 1) → ℝ → ℝ) (h : y < x) : value f x y = 0 := by
  rw [value_def, jumpTimes_eq_empty_iff.mpr h, Set.image_empty, Real.sSup_empty]

/-- The path weight is continuous in the switching times when the lines are continuous on
the traversal interval. -/
theorem continuousOn_pathWeight {f : Fin (n + 1) → ℝ → ℝ}
    (hf : ∀ i, ContinuousOn (f i) (Icc x y)) :
    ContinuousOn (pathWeight f) (jumpTimes n x y) := by
  unfold pathWeight
  apply continuousOn_finsetSum _
  intro i _
  exact ((hf i).comp (continuous_apply i.succ).continuousOn
    (fun _ hτ ↦ mem_Icc_of_mem_jumpTimes hτ _)).sub
    ((hf i).comp (continuous_apply i.castSucc).continuousOn
      (fun _ hτ ↦ mem_Icc_of_mem_jumpTimes hτ _))

/-- When the lines are continuous on the traversal interval, the path weights are bounded
above. -/
theorem bddAbove_image_pathWeight {f : Fin (n + 1) → ℝ → ℝ}
    (hf : ∀ i, ContinuousOn (f i) (Icc x y)) :
    BddAbove (pathWeight f '' jumpTimes n x y) :=
  ((isCompact_jumpTimes n x y).image_of_continuousOn (continuousOn_pathWeight hf)).bddAbove

/-- Every admissible path weight is at most the last passage value if the weights are
bounded above. -/
theorem pathWeight_le_value {f : Fin (n + 1) → ℝ → ℝ} {τ : Fin (n + 2) → ℝ}
    (hτ : τ ∈ jumpTimes n x y) (hb : BddAbove (pathWeight f '' jumpTimes n x y)) :
    pathWeight f τ ≤ value f x y := by
  rw [value_def]
  exact le_csSup hb ⟨τ, hτ, rfl⟩

/-- An upper bound on all admissible path weights bounds the last passage value when paths
exist. -/
theorem value_le {f : Fin (n + 1) → ℝ → ℝ} {b : ℝ} (hxy : x ≤ y)
    (hb : ∀ τ ∈ jumpTimes n x y, pathWeight f τ ≤ b) : value f x y ≤ b := by
  rw [value_def]
  exact csSup_le ((jumpTimes_nonempty_iff.mpr hxy).image _) (by
    rintro _ ⟨τ, hτ, rfl⟩
    exact hb τ hτ)

/-- A maximizing path has weight equal to the last passage value. -/
theorem value_eq_of_isMaxOn {f : Fin (n + 1) → ℝ → ℝ} {τ : Fin (n + 2) → ℝ}
    (hτ : τ ∈ jumpTimes n x y) (hmax : IsMaxOn (pathWeight f) (jumpTimes n x y) τ) :
    value f x y = pathWeight f τ := by
  have hgreat : IsGreatest (pathWeight f '' jumpTimes n x y) (pathWeight f τ) :=
    ⟨⟨τ, hτ, rfl⟩, by rintro _ ⟨σ, hσ, rfl⟩; exact hmax hσ⟩
  exact hgreat.csSup_eq

/-- When admissible weights are bounded above, a path attains the last passage value
exactly when it maximizes weight among admissible paths, provided it is admissible. -/
theorem isMaxOn_pathWeight_iff_value_eq {f : Fin (n + 1) → ℝ → ℝ} {τ : Fin (n + 2) → ℝ}
    (hτ : τ ∈ jumpTimes n x y) (hb : BddAbove (pathWeight f '' jumpTimes n x y)) :
    IsMaxOn (pathWeight f) (jumpTimes n x y) τ ↔ value f x y = pathWeight f τ :=
  ⟨value_eq_of_isMaxOn hτ, fun h _ hσ ↦ (pathWeight_le_value hσ hb).trans_eq h⟩

/-- For continuous lines on a nonempty interval, the last passage supremum is attained. -/
theorem exists_isMaxOn_pathWeight {f : Fin (n + 1) → ℝ → ℝ} (hxy : x ≤ y)
    (hf : ∀ i, ContinuousOn (f i) (Icc x y)) :
    ∃ τ ∈ jumpTimes n x y, IsMaxOn (pathWeight f) (jumpTimes n x y) τ ∧
      value f x y = pathWeight f τ := by
  obtain ⟨τ, hτ, hmax⟩ := (isCompact_jumpTimes n x y).exists_isMaxOn
    (jumpTimes_nonempty_iff.mpr hxy) (continuousOn_pathWeight hf)
  exact ⟨τ, hτ, hmax, value_eq_of_isMaxOn hτ hmax⟩

/-- Taking the earlier of each pair of switching times gives a path between the earlier
endpoints. -/
theorem inf_mem_jumpTimes {u v : ℝ} {τ σ : Fin (n + 2) → ℝ}
    (hτ : τ ∈ jumpTimes n x y) (hσ : σ ∈ jumpTimes n u v) :
    τ ⊓ σ ∈ jumpTimes n (x ⊓ u) (y ⊓ v) := by
  obtain ⟨rfl, rfl, ht⟩ := mem_jumpTimes.mp hτ
  obtain ⟨rfl, rfl, hs⟩ := mem_jumpTimes.mp hσ
  exact ⟨rfl, rfl, ht.inf hs⟩

/-- Taking the later of each pair of switching times gives a path between the later endpoints. -/
theorem sup_mem_jumpTimes {u v : ℝ} {τ σ : Fin (n + 2) → ℝ}
    (hτ : τ ∈ jumpTimes n x y) (hσ : σ ∈ jumpTimes n u v) :
    τ ⊔ σ ∈ jumpTimes n (x ⊔ u) (y ⊔ v) := by
  obtain ⟨rfl, rfl, ht⟩ := mem_jumpTimes.mp hτ
  obtain ⟨rfl, rfl, hs⟩ := mem_jumpTimes.mp hσ
  exact ⟨rfl, rfl, ht.sup hs⟩

/-- Sorting the two switching times at each level preserves total weight. At each end of
each line the two evaluations are merely permuted, independently of the other end. -/
theorem pathWeight_inf_add_pathWeight_sup (f : Fin (n + 1) → ℝ → ℝ)
    (τ σ : Fin (n + 2) → ℝ) :
    pathWeight f (τ ⊓ σ) + pathWeight f (τ ⊔ σ) = pathWeight f τ + pathWeight f σ := by
  simp only [pathWeight, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have sort (j : Fin (n + 2)) :
      f i ((τ ⊓ σ) j) + f i ((τ ⊔ σ) j) = f i (τ j) + f i (σ j) := by
    rcases le_total (τ j) (σ j) with h | h
    · simp only [Pi.inf_apply, Pi.sup_apply, inf_eq_left.mpr h, sup_eq_right.mpr h]
    · simp only [Pi.inf_apply, Pi.sup_apply, inf_eq_right.mpr h, sup_eq_left.mpr h, add_comm]
  rw [sub_add_sub_comm, sort, sort, sub_add_sub_comm]

/-- The quadrangle inequality for last passage. Pairing the earlier start with the earlier
finish can only increase the combined value. Only the two sorted problems need upper bounds. -/
theorem value_add_value_le_inf_sup {u v : ℝ} {f : Fin (n + 1) → ℝ → ℝ}
    (hxy : x ≤ y) (huv : u ≤ v)
    (hi : BddAbove (pathWeight f '' jumpTimes n (x ⊓ u) (y ⊓ v)))
    (hs : BddAbove (pathWeight f '' jumpTimes n (x ⊔ u) (y ⊔ v))) :
    value f x y + value f u v ≤ value f (x ⊓ u) (y ⊓ v) + value f (x ⊔ u) (y ⊔ v) := by
  refine le_sub_iff_add_le.mp (value_le hxy fun τ hτ ↦ ?_)
  rw [le_sub_iff_add_le, add_comm]
  refine le_sub_iff_add_le.mp (value_le huv fun σ hσ ↦ ?_)
  rw [le_sub_iff_add_le, add_comm, ← pathWeight_inf_add_pathWeight_sup]
  exact add_le_add (pathWeight_le_value (inf_mem_jumpTimes hτ hσ) hi)
    (pathWeight_le_value (sup_mem_jumpTimes hτ hσ) hs)

/-- For two starts and finishes in the same order, maximizing paths can be sorted without
losing optimality. In particular, the maximizers for fixed endpoints form a sublattice. -/
theorem isMaxOn_pathWeight_inf_sup {u v : ℝ} {f : Fin (n + 1) → ℝ → ℝ}
    {τ σ : Fin (n + 2) → ℝ} (hxu : x ≤ u) (hyv : y ≤ v)
    (hτ : τ ∈ jumpTimes n x y) (hσ : σ ∈ jumpTimes n u v)
    (ht : IsMaxOn (pathWeight f) (jumpTimes n x y) τ)
    (hs : IsMaxOn (pathWeight f) (jumpTimes n u v) σ) :
    IsMaxOn (pathWeight f) (jumpTimes n x y) (τ ⊓ σ) ∧
      IsMaxOn (pathWeight f) (jumpTimes n u v) (τ ⊔ σ) := by
  have hi := inf_mem_jumpTimes hτ hσ
  have hj := sup_mem_jumpTimes hτ hσ
  rw [inf_eq_left.mpr hxu, inf_eq_left.mpr hyv] at hi
  rw [sup_eq_right.mpr hxu, sup_eq_right.mpr hyv] at hj
  have he := pathWeight_inf_add_pathWeight_sup f τ σ
  constructor
  · intro ρ hρ
    exact le_of_add_le_add_right ((add_le_add (ht hρ) (hs hj)).trans_eq he.symm)
  · intro ρ hρ
    exact le_of_add_le_add_left ((add_le_add (ht hi) (hs hρ)).trans_eq he.symm)

/-- Adding an arbitrary constant to each line preserves every path weight. -/
@[simp] theorem pathWeight_add_const (f : Fin (n + 1) → ℝ → ℝ) (c : Fin (n + 1) → ℝ)
    (τ : Fin (n + 2) → ℝ) : pathWeight (fun i t ↦ f i t + c i) τ = pathWeight f τ := by
  simp [pathWeight, add_sub_add_right_eq_sub]

/-- Adding a constant to each line preserves the last passage value. -/
@[simp] theorem value_add_const (f : Fin (n + 1) → ℝ → ℝ) (c : Fin (n + 1) → ℝ)
    (x y : ℝ) : value (fun i t ↦ f i t + c i) x y = value f x y := by
  simp only [value, show pathWeight (fun i t ↦ f i t + c i) = pathWeight f from
    funext (pathWeight_add_const f c)]

/-- If `x ≤ y` and every admissible path has the same weight, that weight is the last
passage value. -/
theorem value_eq_of_forall_pathWeight_eq {f : Fin (n + 1) → ℝ → ℝ} {a : ℝ}
    (hxy : x ≤ y) (hw : ∀ τ ∈ jumpTimes n x y, pathWeight f τ = a) : value f x y = a := by
  obtain ⟨τ, hτ⟩ := (jumpTimes_nonempty_iff (n := n)).mpr hxy
  rw [value_eq_of_isMaxOn hτ (isMaxOn_iff.mpr fun σ hσ ↦ by
    rw [hw σ hσ, hw τ hτ]), hw τ hτ]

/-- The last passage value over a zero-length interval is zero. -/
@[simp] theorem value_self (f : Fin (n + 1) → ℝ → ℝ) (x : ℝ) : value f x x = 0 := by
  apply value_eq_of_forall_pathWeight_eq le_rfl
  intro τ hτ
  have ht (i : Fin (n + 2)) : τ i = x := by
    have h := mem_Icc_of_mem_jumpTimes hτ i
    exact le_antisymm h.2 h.1
  simp [pathWeight_def, ht]

/-- For one line and `x ≤ y`, the last passage value is its endpoint increment. -/
@[simp] theorem value_single (f : Fin 1 → ℝ → ℝ) (hxy : x ≤ y) :
    value f x y = f 0 y - f 0 x := by
  apply value_eq_of_forall_pathWeight_eq hxy
  intro τ hτ
  obtain ⟨hx, hy, _⟩ := mem_jumpTimes.mp hτ
  rw [pathWeight_def, Fin.sum_univ_one]
  simp [← hx, ← hy]

/-- For `x ≤ y` and path weights that are bounded above, the last passage value is at least the
increment of each line, since a path may use a single line. -/
theorem sub_le_value {f : Fin (n + 1) → ℝ → ℝ} (hxy : x ≤ y)
    (hb : BddAbove (pathWeight f '' jumpTimes n x y)) (i : Fin (n + 1)) :
    f i y - f i x ≤ value f x y := by
  refine le_of_eq_of_le ?_ (pathWeight_le_value (ite_le_castSucc_mem_jumpTimes hxy i) hb)
  rw [pathWeight_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rcases hj.lt_or_gt with h | h
    · simp [h.le, Fin.succ_le_castSucc_iff.mpr h]
    · simp [h.not_ge, Fin.succ_le_castSucc_iff, h.not_gt]
  · simp

/-- For `x ≤ y`, the last passage value across lines of constant slopes is the largest slope times
`y - x`. -/
theorem value_linear (c : Fin (n + 1) → ℝ) (hxy : x ≤ y) :
    value (fun i t ↦ c i * t) x y = (⨆ i, c i) * (y - x) := by
  refine le_antisymm (value_le hxy fun τ hτ ↦ ?_) ?_
  · obtain ⟨h0, h1, hm⟩ := mem_jumpTimes.mp hτ
    calc pathWeight (fun i t ↦ c i * t) τ
        = ∑ i : Fin (n + 1), c i * (τ i.succ - τ i.castSucc) := by simp [pathWeight_def, mul_sub]
      _ ≤ ∑ i : Fin (n + 1), (⨆ i, c i) * (τ i.succ - τ i.castSucc) := by
        gcongr with i
        · exact sub_nonneg.mpr (hm i.castSucc_le_succ)
        · exact le_ciSup (finite_range c).bddAbove i
      _ = (⨆ i, c i) * (y - x) := by
        rw [← Finset.mul_sum, Fin.sum_univ_succ_sub_castSucc, h0, h1]
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := c)
    rw [← hi, mul_sub]
    exact sub_le_value (f := fun i t ↦ c i * t) hxy
      (bddAbove_image_pathWeight fun i ↦ by fun_prop) i

/-- The loss relative to optimal linear passage is the sum of the slope gaps weighted by
the times spent on the corresponding lines. -/
theorem value_sub_pathWeight_linear (c : Fin (n + 1) → ℝ) {τ : Fin (n + 2) → ℝ}
    (hτ : τ ∈ jumpTimes n x y) :
    value (fun i t ↦ c i * t) x y - pathWeight (fun i t ↦ c i * t) τ =
      ∑ i, ((⨆ j, c j) - c i) * (τ i.succ - τ i.castSucc) := by
  obtain ⟨hx, hy, _⟩ := mem_jumpTimes.mp hτ
  rw [value_linear c (jumpTimes_nonempty_iff.mp ⟨τ, hτ⟩), pathWeight_def]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Fin.sum_univ_succ_sub_castSucc, hx, hy, mul_sub, Finset.sum_sub_distrib]

/-- A path maximizes linear passage exactly when it skips every line of submaximal slope.
Ties allow arbitrary switching among the fastest lines. -/
theorem isMaxOn_pathWeight_linear_iff (c : Fin (n + 1) → ℝ) {τ : Fin (n + 2) → ℝ}
    (hτ : τ ∈ jumpTimes n x y) :
    IsMaxOn (pathWeight (fun i t ↦ c i * t)) (jumpTimes n x y) τ ↔
      ∀ i, c i < ⨆ j, c j → τ i.succ = τ i.castSucc := by
  obtain ⟨_, _, hm⟩ := mem_jumpTimes.mp hτ
  have hle (i) := le_ciSup (finite_range c).bddAbove i
  have hnonneg (i) (_ : i ∈ Finset.univ) :
      0 ≤ ((⨆ j, c j) - c i) * (τ i.succ - τ i.castSucc) :=
    mul_nonneg (sub_nonneg.mpr (hle i)) (sub_nonneg.mpr (hm i.castSucc_le_succ))
  rw [isMaxOn_pathWeight_iff_value_eq hτ (bddAbove_image_pathWeight fun i ↦ by fun_prop),
    ← sub_eq_zero, value_sub_pathWeight_linear c hτ, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  simp only [Finset.mem_univ, forall_const, mul_eq_zero, sub_eq_zero]
  exact forall_congr' fun i ↦ ⟨fun h hi ↦ h.resolve_left hi.ne',
    fun h ↦ (hle i).eq_or_lt.elim (fun he ↦ Or.inl he.symm) (fun hi ↦ Or.inr (h hi))⟩

/-- If one slope strictly dominates all others, the only optimal schedule enters that
line at the start and leaves it at the end, even when the interval degenerates. -/
theorem isMaxOn_pathWeight_linear_iff_of_forall_lt {c : Fin (n + 1) → ℝ}
    {i : Fin (n + 1)} (hi : ∀ j, j ≠ i → c j < c i) {τ : Fin (n + 2) → ℝ}
    (hτ : τ ∈ jumpTimes n x y) :
    IsMaxOn (pathWeight (fun j t ↦ c j * t)) (jumpTimes n x y) τ ↔
      τ = fun j ↦ if j ≤ i.castSucc then x else y := by
  obtain ⟨hx, hy, hm⟩ := mem_jumpTimes.mp hτ
  rw [isMaxOn_pathWeight_linear_iff c hτ]
  constructor
  · intro h
    have hsum := Fin.sum_univ_succ_sub_castSucc τ
    rw [Finset.sum_eq_single i, hx, hy] at hsum
    · have hx := (mem_Icc_of_mem_jumpTimes hτ i.castSucc).1
      have hy := (mem_Icc_of_mem_jumpTimes hτ i.succ).2
      funext j
      have hj := mem_Icc_of_mem_jumpTimes hτ j
      split
      · next hji => exact le_antisymm ((hm hji).trans (by grind)) hj.1
      · next hji =>
          have hij : i.succ ≤ j := Fin.castSucc_lt_iff_succ_le.mp (lt_of_not_ge hji)
          exact le_antisymm hj.2 (le_trans (by grind) (hm hij))
    · exact fun j _ hj ↦ sub_eq_zero.mpr (h j ((hi j hj).trans_le
        (le_ciSup (finite_range c).bddAbove i)))
    · simp
  · rintro rfl j hj
    have hji : j ≠ i := by
      rintro rfl
      exact hj.not_ge (ciSup_le fun k ↦ by
        by_cases hk : k = j
        · exact hk ▸ le_rfl
        · exact (hi k hk).le)
    simp [Fin.succ_le_castSucc_iff, lt_iff_le_and_ne, hji]

/-- A bound on the change in each line controls the change in every admissible path weight. -/
theorem pathWeight_le_add_of_abs_sub_le {f g : Fin (n + 1) → ℝ → ℝ}
    {c : Fin (n + 1) → ℝ} {τ : Fin (n + 2) → ℝ} (hτ : τ ∈ jumpTimes n x y)
    (h : ∀ i t, t ∈ Icc x y → |f i t - g i t| ≤ c i) :
    pathWeight f τ ≤ pathWeight g τ + 2 * ∑ i, c i := by
  rw [pathWeight_def, pathWeight_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h₁ := (abs_le.mp (h i (τ i.succ) (mem_Icc_of_mem_jumpTimes hτ i.succ))).2
  have h₂ := (abs_le.mp (h i (τ i.castSucc) (mem_Icc_of_mem_jumpTimes hτ i.castSucc))).1
  linarith

/-- A uniform bound on the difference of the lines on `[x, y]`, with `x ≤ y`, gives a
one-sided comparison of their last passage values. -/
theorem value_le_add_of_abs_sub_le {f g : Fin (n + 1) → ℝ → ℝ} {c : Fin (n + 1) → ℝ}
    (hxy : x ≤ y) (h : ∀ i t, t ∈ Icc x y → |f i t - g i t| ≤ c i) :
    value f x y ≤ value g x y + 2 * ∑ i, c i := by
  by_cases hg : BddAbove (pathWeight g '' jumpTimes n x y)
  · apply value_le hxy
    intro τ hτ
    exact (pathWeight_le_add_of_abs_sub_le hτ h).trans
      (add_le_add_left (pathWeight_le_value hτ hg) _)
  · have hf : ¬ BddAbove (pathWeight f '' jumpTimes n x y) := by
      rintro ⟨b, hb⟩
      apply hg
      refine ⟨b + 2 * ∑ i, c i, ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩
      have hw := pathWeight_le_add_of_abs_sub_le hτ (f := g) (g := f)
        (fun i t ht ↦ by rw [abs_sub_comm]; exact h i t ht)
      exact hw.trans (add_le_add_left (hb ⟨τ, hτ, rfl⟩) _)
    rw [value_def, value_def, Real.sSup_of_not_bddAbove hf, Real.sSup_of_not_bddAbove hg,
      zero_add]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
      (abs_nonneg _).trans (h i x ⟨le_rfl, hxy⟩))

/-- For `x ≤ y`, the difference of the last passage values is at most twice the sum of
the individual uniform error bounds on `[x, y]`. -/
theorem abs_value_sub_value_le {f g : Fin (n + 1) → ℝ → ℝ} {c : Fin (n + 1) → ℝ}
    (hxy : x ≤ y) (h : ∀ i t, t ∈ Icc x y → |f i t - g i t| ≤ c i) :
    |value f x y - value g x y| ≤ 2 * ∑ i, c i := by
  have hfg := value_le_add_of_abs_sub_le hxy h
  have hgf := value_le_add_of_abs_sub_le hxy (f := g) (g := f)
    (fun i t ht ↦ by rw [abs_sub_comm]; exact h i t ht)
  rw [abs_le]
  constructor <;> linarith

end TauCeti.LastPassage
