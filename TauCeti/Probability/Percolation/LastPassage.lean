/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Fin

/-!
# Last passage along a finite family of lines

In semidiscrete last passage percolation, a path from time `x` to time `y` traverses
finitely many lines in order, accumulating each line's increment between switching times.
We index the lines in traversal order (the original integer levels in descending order).
Equal switching times are allowed so that paths can skip lines or switch at the endpoints.
The last passage value is the supremum of path weights; for continuous lines it is attained.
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
    change IsClosed ({τ : Fin (n + 2) → ℝ | τ 0 = x} ∩
      ({τ | τ (Fin.last (n + 1)) = y} ∩ {τ | Monotone τ}))
    exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_eq (continuous_apply _) continuous_const).inter isClosed_monotone)
  exact (isCompact_Icc (a := fun _ : Fin (n + 2) ↦ x) (b := fun _ ↦ y)).of_isClosed_subset
    hclosed
    (fun τ hτ ↦ ⟨fun i ↦ (mem_Icc_of_mem_jumpTimes hτ i).1,
      fun i ↦ (mem_Icc_of_mem_jumpTimes hτ i).2⟩)

/-- Switching times exist precisely when the start time does not exceed the end time. -/
theorem jumpTimes_nonempty_iff : (jumpTimes n x y).Nonempty ↔ x ≤ y := by
  constructor
  · rintro ⟨τ, hτ⟩
    have h := mem_Icc_of_mem_jumpTimes hτ 0
    rw [(mem_jumpTimes.mp hτ).1] at h
    exact h.2
  · intro hxy
    refine ⟨fun i ↦ if i = 0 then x else y, mem_jumpTimes.mpr ⟨by simp, by simp, ?_⟩⟩
    intro i j hij
    by_cases hj : j = 0
    · have hi : i = 0 := le_antisymm (hj ▸ hij) (Fin.zero_le i)
      simp [hi, hj]
    · by_cases hi : i = 0 <;> simp [hi, hj, hxy]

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

/-- A maximizing path has weight equal to the last passage value. -/
theorem value_eq_of_isMaxOn {f : Fin (n + 1) → ℝ → ℝ} {τ : Fin (n + 2) → ℝ}
    (hτ : τ ∈ jumpTimes n x y) (hmax : IsMaxOn (pathWeight f) (jumpTimes n x y) τ) :
    value f x y = pathWeight f τ := by
  have hgreat : IsGreatest (pathWeight f '' jumpTimes n x y) (pathWeight f τ) :=
    ⟨⟨τ, hτ, rfl⟩, by rintro _ ⟨σ, hσ, rfl⟩; exact hmax hσ⟩
  exact hgreat.csSup_eq

/-- For continuous lines on a nonempty interval, the last passage supremum is attained. -/
theorem exists_isMaxOn_value {f : Fin (n + 1) → ℝ → ℝ} (hxy : x ≤ y)
    (hf : ∀ i, ContinuousOn (f i) (Icc x y)) :
    ∃ τ ∈ jumpTimes n x y, IsMaxOn (pathWeight f) (jumpTimes n x y) τ ∧
      value f x y = pathWeight f τ := by
  obtain ⟨τ, hτ, hmax⟩ := (isCompact_jumpTimes n x y).exists_isMaxOn
    (jumpTimes_nonempty_iff.mpr hxy) (continuousOn_pathWeight hf)
  exact ⟨τ, hτ, hmax, value_eq_of_isMaxOn hτ hmax⟩

/-- Adding an arbitrary constant to each line preserves every path weight. -/
@[simp] theorem pathWeight_add_const (f : Fin (n + 1) → ℝ → ℝ) (c : Fin (n + 1) → ℝ)
    (τ : Fin (n + 2) → ℝ) : pathWeight (fun i t ↦ f i t + c i) τ = pathWeight f τ := by
  simp [pathWeight, add_sub_add_right_eq_sub]

/-- Adding a constant to each line preserves the last passage value. -/
@[simp] theorem value_add_const (f : Fin (n + 1) → ℝ → ℝ) (c : Fin (n + 1) → ℝ)
    (x y : ℝ) : value (fun i t ↦ f i t + c i) x y = value f x y := by
  simp only [value, show pathWeight (fun i t ↦ f i t + c i) = pathWeight f from
    funext (pathWeight_add_const f c)]

/-- On a zero-length interval all paths have weight zero. -/
@[simp] theorem value_self (f : Fin (n + 1) → ℝ → ℝ) (x : ℝ) : value f x x = 0 := by
  have hw : ∀ τ ∈ jumpTimes n x x, pathWeight f τ = 0 := by
    intro τ hτ
    have ht (i : Fin (n + 2)) : τ i = x := by
      have h := mem_Icc_of_mem_jumpTimes hτ i
      exact le_antisymm h.2 h.1
    simp [pathWeight, ht]
  obtain ⟨τ, hτ⟩ := (jumpTimes_nonempty_iff (n := n)).mpr (le_refl x)
  rw [value_eq_of_isMaxOn hτ (isMaxOn_iff.mpr fun σ hσ ↦ by
    rw [hw σ hσ, hw τ hτ]), hw τ hτ]

/-- For one line the last passage value is its endpoint increment. -/
theorem value_single (f : Fin 1 → ℝ → ℝ) (hxy : x ≤ y) :
    value f x y = f 0 y - f 0 x := by
  have hw : ∀ τ ∈ jumpTimes 0 x y, pathWeight f τ = f 0 y - f 0 x := by
    intro τ hτ
    obtain ⟨hx, hy, _⟩ := mem_jumpTimes.mp hτ
    simpa [pathWeight, Fin.sum_univ_one] using congrArg₂ (fun a b ↦ f 0 a - f 0 b) hy hx
  obtain ⟨τ, hτ⟩ := (jumpTimes_nonempty_iff (n := 0)).mpr hxy
  rw [value_eq_of_isMaxOn hτ (isMaxOn_iff.mpr fun σ hσ ↦ by
    rw [hw σ hσ, hw τ hτ]), hw τ hτ]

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

/-- A uniform bound on the difference of the lines gives a one-sided comparison of their
last passage values. -/
theorem value_le_add_of_abs_sub_le {f g : Fin (n + 1) → ℝ → ℝ} {c : Fin (n + 1) → ℝ}
    (hxy : x ≤ y) (h : ∀ i t, t ∈ Icc x y → |f i t - g i t| ≤ c i) :
    value f x y ≤ value g x y + 2 * ∑ i, c i := by
  by_cases hg : BddAbove (pathWeight g '' jumpTimes n x y)
  · simp only [value_def]
    refine csSup_le ((jumpTimes_nonempty_iff.mpr hxy).image _) ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact (pathWeight_le_add_of_abs_sub_le hτ h).trans
      (add_le_add_left (le_csSup hg ⟨τ, hτ, rfl⟩) _)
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

/-- The last passage value is stable under uniform perturbations of the lines. The error is
at most twice the sum of the individual uniform error bounds. -/
theorem abs_sub_value_le {f g : Fin (n + 1) → ℝ → ℝ} {c : Fin (n + 1) → ℝ}
    (hxy : x ≤ y) (h : ∀ i t, t ∈ Icc x y → |f i t - g i t| ≤ c i) :
    |value f x y - value g x y| ≤ 2 * ∑ i, c i := by
  have hfg := value_le_add_of_abs_sub_le hxy h
  have hgf := value_le_add_of_abs_sub_le hxy (f := g) (g := f)
    (fun i t ht ↦ by rw [abs_sub_comm]; exact h i t ht)
  rw [abs_le]
  constructor <;> linarith

end TauCeti.LastPassage
