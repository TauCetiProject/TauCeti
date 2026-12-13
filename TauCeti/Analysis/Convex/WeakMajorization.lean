/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.HardyLittlewoodPolya
import Mathlib.Topology.Order.IntermediateValue

/-!
# Weak majorization

Weak submajorization `x ≺_w y` (`TauCeti.WeaklyMajorizes`) asks that every largest sum of `k`
coordinates of `x`, and the total of `x`, be at most the corresponding sum for `y`. This file
gives four characterizations of it for real vectors.

* **Stop-loss form.** `x ≺_w y` exactly when `∑ᵢ max (xᵢ - c) 0 ≤ ∑ᵢ max (yᵢ - c) 0` for every
  level `c`.
* **Raising to a majorized vector.** `x ≺_w y` exactly when `x ≤ z ≺ y` for some `z`. A witness
  is `zᵢ = max xᵢ c₀`, the coordinates of `x` raised to a water level `c₀` chosen so that the
  totals of `z` and `y` agree.
* **Tomić–Weyl.** `x ≺_w y` exactly when `∑ᵢ φ (xᵢ) ≤ ∑ᵢ φ (yᵢ)` for every monotone convex `φ`.
* **Doubly substochastic matrices.** For nonnegative `x` and `y`, `x ≺_w y` exactly when
  `x = P y` for a doubly substochastic matrix `P`: nonnegative entries, row and column sums at
  most `1` (`TauCeti.doublySubstochastic`).

## Main definitions

* `TauCeti.doublySubstochastic`: the doubly substochastic real matrices.

## Main results

* `TauCeti.weaklyMajorizes_iff_forall_sum_max_sub_le`: the stop-loss form.
* `TauCeti.weaklyMajorizes_iff_exists_le_majorizes`: `x ≺_w y ↔ ∃ z, x ≤ z ∧ z ≺ y`.
* `TauCeti.WeaklyMajorizes.sum_le_sum_of_convexOn`: the Tomić–Weyl inequality for `φ` convex and
  monotone on a set containing the coordinates.
* `TauCeti.weaklyMajorizes_iff_forall_monotone_convexOn`: the Tomić–Weyl theorem.
* `TauCeti.weaklyMajorizes_iff_exists_doublySubstochastic`: the matrix form.

## References

* A. W. Marshall, I. Olkin and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011, 4.B.2, 5.A.9 and 2.C.4.
-/

public section

open Finset Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### Doubly substochastic matrices -/

/-- The doubly substochastic real matrices: nonnegative entries, row and column sums at most
`1`. -/
def doublySubstochastic (κ : Type*) [Fintype κ] : Set (Matrix κ κ ℝ) :=
  {P | (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j ≤ 1) ∧ ∀ j, ∑ i, P i j ≤ 1}

theorem mem_doublySubstochastic {P : Matrix ι ι ℝ} :
    P ∈ doublySubstochastic ι ↔
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j ≤ 1) ∧ ∀ j, ∑ i, P i j ≤ 1 := by
  rw [doublySubstochastic, Set.mem_ofPred_eq]

/-- A doubly stochastic matrix is doubly substochastic. -/
theorem doublyStochastic_subset_doublySubstochastic [DecidableEq ι] :
    (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) ⊆ doublySubstochastic ι := fun P hP ↦ by
  rw [SetLike.mem_coe, mem_doublyStochastic_iff_sum] at hP
  exact mem_doublySubstochastic.2 ⟨hP.1, fun i ↦ (hP.2.1 i).le, fun j ↦ (hP.2.2 j).le⟩

/-! ### The stop-loss form -/

/-- **The stop-loss form of weak majorization**: `x ≺_w y` exactly when
`∑ᵢ max (xᵢ - c) 0 ≤ ∑ᵢ max (yᵢ - c) 0` for every level `c`. -/
theorem weaklyMajorizes_iff_forall_sum_max_sub_le (x y : ι → ℝ) :
    WeaklyMajorizes x y ↔ ∀ c, ∑ i, max (x i - c) 0 ≤ ∑ i, max (y i - c) 0 := by
  classical
  refine ⟨fun h c ↦ ?_, fun h ↦ ⟨?_, fun k ↦ ?_⟩⟩
  · -- The coordinates of `x` above `c` form one subset whose sum is controlled by `y`.
    set S := univ.filter fun i ↦ c < x i
    have hx : ∑ i, max (x i - c) 0 = ∑ i ∈ S, x i - #S • c := by
      rw [sum_filter, ← sum_const, ← sum_filter, ← sum_sub_distrib, sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · exact max_eq_left (sub_nonneg.2 hi.le)
      · exact max_eq_right (sub_nonpos.2 (not_lt.1 hi))
    have hS : ∑ i ∈ S, x i ≤ ∑ i, max (y i - c) 0 + #S • c := by
      rcases (card_le_univ S).lt_or_eq with hlt | heq
      · calc ∑ i ∈ S, x i ≤ maxSubsetSum ⟨#S, hlt⟩ x := sum_le_maxSubsetSum rfl
          _ ≤ maxSubsetSum ⟨#S, hlt⟩ y := h.sums _
          _ ≤ _ := maxSubsetSum_le_sum_max_sub_add _ y c
      · rw [eq_univ_of_card S heq, ← sum_const, ← sum_add_distrib]
        exact h.sum_le.trans (sum_le_sum fun i _ ↦ by linarith [le_max_left (y i - c) 0])
    rw [hx]
    linarith
  · -- At a level below every coordinate of `y`, the stop-loss sums give the totals.
    set c := -∑ i, |y i|
    have hc (i : ι) : c ≤ y i :=
      (neg_le_neg (single_le_sum (fun j _ ↦ abs_nonneg (y j)) (mem_univ i))).trans
        (neg_abs_le (y i))
    have h1 : ∑ i, (x i - c) ≤ ∑ i, max (x i - c) 0 := sum_le_sum fun i _ ↦ le_max_left _ _
    have h2 : ∑ i, max (y i - c) 0 = ∑ i, (y i - c) :=
      sum_congr rfl fun i _ ↦ max_eq_left (sub_nonneg.2 (hc i))
    have := (h1.trans (h c)).trans_eq h2
    rwa [sum_sub_distrib, sum_sub_distrib, sub_le_sub_iff_right] at this
  · -- The largest sums of `k` coordinates through the attained stop-loss bound.
    obtain ⟨c, hc⟩ := exists_sum_max_sub_add_eq_maxSubsetSum k y
    calc maxSubsetSum k x ≤ ∑ j, max (x j - c) 0 + (k : ℕ) • c :=
          maxSubsetSum_le_sum_max_sub_add k x c
      _ ≤ ∑ j, max (y j - c) 0 + (k : ℕ) • c := add_le_add_left (h c) _
      _ = maxSubsetSum k y := hc

/-! ### Raising to a majorized vector -/

/-- Some water level `c₀` raises the total of `x` to that of `y`:
`∑ᵢ max xᵢ c₀ = ∑ᵢ yᵢ` whenever `∑ᵢ xᵢ ≤ ∑ᵢ yᵢ`. -/
private theorem exists_sum_max_eq {x y : ι → ℝ} (h : ∑ i, x i ≤ ∑ i, y i) :
    ∃ c₀, ∑ i, max (x i) c₀ = ∑ i, y i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, by simp⟩
  set F := fun c ↦ ∑ i, max (x i) c
  have hF : Continuous F := by fun_prop
  set a := -∑ i, |x i|
  set b := ∑ i, |x i| + ∑ i, |y i|
  have hx0 : 0 ≤ ∑ i, |x i| := sum_nonneg fun i _ ↦ abs_nonneg _
  have hy0 : 0 ≤ ∑ i, |y i| := sum_nonneg fun i _ ↦ abs_nonneg _
  have hFa : F a = ∑ i, x i := sum_congr rfl fun i _ ↦ max_eq_left
    ((neg_le_neg (single_le_sum (fun j _ ↦ abs_nonneg (x j)) (mem_univ i))).trans
      (neg_abs_le (x i)))
  have hFb : ∑ i, y i ≤ F b := by
    obtain ⟨i₀⟩ := hι
    calc ∑ i, y i ≤ ∑ i, |y i| := sum_le_sum fun i _ ↦ le_abs_self _
      _ ≤ b := le_add_of_nonneg_left hx0
      _ ≤ max (x i₀) b := le_max_right _ _
      _ ≤ F b := single_le_sum (fun i _ ↦ (by positivity : (0 : ℝ) ≤ b).trans (le_max_right _ _))
          (mem_univ i₀)
  obtain ⟨c₀, -, hc₀⟩ := intermediate_value_Icc (by linarith : a ≤ b) hF.continuousOn
    ⟨hFa ▸ h, hFb⟩
  exact ⟨c₀, hc₀⟩

/-- **Raising to a majorized vector**: `x ≺_w y` exactly when `x ≤ z ≺ y` for some `z`. -/
theorem weaklyMajorizes_iff_exists_le_majorizes (x y : ι → ℝ) :
    WeaklyMajorizes x y ↔ ∃ z, x ≤ z ∧ Majorizes z y := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hxz, hzy⟩ ↦ hzy.weaklyMajorizes.mono_left hxz⟩
  obtain ⟨c₀, hc₀⟩ := exists_sum_max_eq h.sum_le
  refine ⟨fun i ↦ max (x i) c₀, fun i ↦ le_max_left _ _, WeaklyMajorizes.majorizes ?_ hc₀⟩
  rw [weaklyMajorizes_iff_forall_sum_max_sub_le] at h ⊢
  intro c
  rcases le_or_gt c₀ c with hc | hc
  · -- Above the water level, raising changes no stop-loss term.
    refine (sum_congr rfl fun i _ ↦ ?_).trans_le (h c)
    rw [← max_sub_sub_right, max_assoc, max_eq_right (sub_nonpos.2 hc)]
  · -- Below it, every stop-loss term of the raised vector is linear.
    calc ∑ i, max (max (x i) c₀ - c) 0 = ∑ i, (max (x i) c₀ - c) :=
          sum_congr rfl fun i _ ↦ max_eq_left (sub_nonneg.2 (hc.le.trans (le_max_right _ _)))
      _ = ∑ i, (y i - c) := by rw [sum_sub_distrib, sum_sub_distrib, hc₀]
      _ ≤ ∑ i, max (y i - c) 0 := sum_le_sum fun i _ ↦ le_max_left _ _

/-! ### The Tomić–Weyl theorem -/

/-- **The Tomić–Weyl inequality on a convex set**: if `x ≺_w y` and `φ` is convex and monotone on
a set `s` containing the coordinates of `x` and `y`, then `∑ᵢ φ (xᵢ) ≤ ∑ᵢ φ (yᵢ)`. -/
theorem WeaklyMajorizes.sum_le_sum_of_convexOn {x y : ι → ℝ} (h : WeaklyMajorizes x y)
    {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ) (hmono : MonotoneOn φ s) (hx : ∀ i, x i ∈ s)
    (hy : ∀ i, y i ∈ s) : ∑ i, φ (x i) ≤ ∑ i, φ (y i) := by
  classical
  obtain ⟨z, hxz, hzy⟩ := (weaklyMajorizes_iff_exists_le_majorizes x y).1 h
  -- The coordinates of `z = D y` are convex combinations of those of `y`, hence lie in `s`.
  obtain ⟨D, hD, hz⟩ := (majorizes_iff_exists_doublyStochastic z y).1 hzy
  have hzs (i : ι) : z i ∈ s := by
    rw [hz, mulVec, dotProduct]
    exact hφ.1.sum_mem (fun j _ ↦ nonneg_of_mem_doublyStochastic hD)
      (sum_row_of_mem_doublyStochastic hD i) fun j _ ↦ hy j
  exact (sum_le_sum fun i _ ↦ hmono (hx i) (hzs i) (hxz i)).trans
    (hzy.sum_le_sum_of_convexOn hφ hy)

/-- **The Tomić–Weyl theorem**: `x ≺_w y` exactly when `∑ᵢ φ (xᵢ) ≤ ∑ᵢ φ (yᵢ)` for every monotone
convex `φ : ℝ → ℝ`. -/
theorem weaklyMajorizes_iff_forall_monotone_convexOn (x y : ι → ℝ) :
    WeaklyMajorizes x y ↔
      ∀ φ : ℝ → ℝ, Monotone φ → ConvexOn ℝ Set.univ φ → ∑ i, φ (x i) ≤ ∑ i, φ (y i) := by
  refine ⟨fun h φ hmono hφ ↦ h.sum_le_sum_of_convexOn hφ (hmono.monotoneOn _)
    (fun _ ↦ Set.mem_univ _) fun _ ↦ Set.mem_univ _, fun h ↦ ?_⟩
  · -- The stop-loss functions `t ↦ max (t - c) 0` are monotone and convex.
    refine (weaklyMajorizes_iff_forall_sum_max_sub_le x y).2 fun c ↦
      h (fun t ↦ max (t - c) 0) ?_ ?_
    · exact fun s t hst ↦ max_le_max (sub_le_sub_right hst c) le_rfl
    · exact ((convexOn_id convex_univ).sub (concaveOn_const c convex_univ)).sup
        (convexOn_const 0 convex_univ)

/-! ### Doubly substochastic matrices -/

/-- The image of a nonnegative vector under a doubly substochastic matrix is weakly majorized by
it. -/
private theorem weaklyMajorizes_mulVec {P : Matrix ι ι ℝ} (hP : P ∈ doublySubstochastic ι)
    {y : ι → ℝ} (hy : 0 ≤ y) : WeaklyMajorizes (P *ᵥ y) y := by
  obtain ⟨hP0, hrow, hcol⟩ := mem_doublySubstochastic.1 hP
  -- Exchange the order of summation, and bound the column sums by `1`.
  have hswap (f : ι → ℝ) (hf : 0 ≤ f) : ∑ i, ∑ j, P i j * f j ≤ ∑ j, f j := by
    rw [sum_comm]
    refine sum_le_sum fun j _ ↦ ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left (hf j) (hcol j)
  refine (weaklyMajorizes_iff_forall_sum_max_sub_le _ y).2 fun c ↦ ?_
  rcases le_or_gt 0 c with hc | hc
  · -- At a level `c ≥ 0`, each stop-loss term is bounded by the row average of those of `y`.
    refine (sum_le_sum fun i _ ↦ max_le ?_ ?_).trans (hswap _ fun j ↦ le_max_right _ _)
    · calc (P *ᵥ y) i - c ≤ ∑ j, P i j * (y j - c) := by
            simp only [mulVec, dotProduct, mul_sub, sum_sub_distrib, ← sum_mul]
            linarith [mul_le_of_le_one_left hc (hrow i)]
        _ ≤ ∑ j, P i j * max (y j - c) 0 :=
            sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_max_left _ _) (hP0 i j)
    · exact sum_nonneg fun j _ ↦ mul_nonneg (hP0 i j) (le_max_right _ _)
  · -- At a level `c < 0`, every stop-loss term is linear.
    have hPy (i : ι) : 0 ≤ (P *ᵥ y) i := sum_nonneg fun j _ ↦ mul_nonneg (hP0 i j) (hy j)
    calc ∑ i, max ((P *ᵥ y) i - c) 0 = ∑ i, ((P *ᵥ y) i - c) :=
          sum_congr rfl fun i _ ↦ max_eq_left (by linarith [hPy i])
      _ ≤ ∑ j, (y j - c) := by
          simp only [sum_sub_distrib]
          exact sub_le_sub_right (hswap y hy) _
      _ ≤ ∑ j, max (y j - c) 0 := sum_le_sum fun j _ ↦ le_max_left _ _

/-- **Doubly substochastic matrices**: for nonnegative `x` and `y`, `x ≺_w y` exactly when
`x = P y` for a doubly substochastic matrix `P`. -/
theorem weaklyMajorizes_iff_exists_doublySubstochastic {x y : ι → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    WeaklyMajorizes x y ↔ ∃ P ∈ doublySubstochastic ι, x = P *ᵥ y := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨P, hP, hxP⟩ ↦ hxP ▸ weaklyMajorizes_mulVec hP hy⟩
  obtain ⟨z, hxz, hzy⟩ := (weaklyMajorizes_iff_exists_le_majorizes x y).1 h
  obtain ⟨D, hD, rfl⟩ := (majorizes_iff_exists_doublyStochastic _ y).1 hzy
  rw [mem_doublyStochastic_iff_sum] at hD
  -- Scale the rows of `D` by `xᵢ / zᵢ ∈ [0, 1]`.
  have hr (i : ι) : 0 ≤ x i / (D *ᵥ y) i ∧ x i / (D *ᵥ y) i ≤ 1 :=
    ⟨div_nonneg (hx i) ((hx i).trans (hxz i)), div_le_one_of_le₀ (hxz i) ((hx i).trans (hxz i))⟩
  refine ⟨of fun i j ↦ x i / (D *ᵥ y) i * D i j, mem_doublySubstochastic.2 ⟨fun i j ↦ ?_,
    fun i ↦ ?_, fun j ↦ ?_⟩, funext fun i ↦ ?_⟩
  · exact mul_nonneg (hr i).1 (hD.1 i j)
  · simp only [of_apply]
    rw [← mul_sum, hD.2.1 i, mul_one]
    exact (hr i).2
  · calc ∑ i, of (fun i j ↦ x i / (D *ᵥ y) i * D i j) i j ≤ ∑ i, D i j :=
          sum_le_sum fun i _ ↦ mul_le_of_le_one_left (hD.1 i j) (hr i).2
      _ = 1 := hD.2.2 j
  · have hPi : ((of fun i j ↦ x i / (D *ᵥ y) i * D i j) *ᵥ y) i =
        x i / (D *ᵥ y) i * (D *ᵥ y) i := by
      simp only [mulVec, dotProduct, of_apply, mul_assoc, ← mul_sum]
    rw [hPi]
    rcases eq_or_ne ((D *ᵥ y) i) 0 with h0 | h0
    · rw [h0, mul_zero]
      exact le_antisymm (h0 ▸ hxz i) (hx i)
    · rw [div_mul_cancel₀ _ h0]

end TauCeti
