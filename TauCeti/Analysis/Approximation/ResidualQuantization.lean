/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Interpolation
public import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Algebra.Order.Floor.UniformMesh
import TauCeti.Algebra.Order.Round
import TauCeti.Topology.ContinuousMap.Interpolate

/-!
# Quantizing a Lipschitz interpolation residual

Subtract the polygonal interpolant of a `1`-Lipschitz function on the grid with `n` intervals.
On the grid with `n²` intervals the residual, scaled by `n² / 2`, changes by at most one per
step. For even `n`, the resulting integer walk vanishes at the coarse nodes.

This supplies the integer data for bit extraction in R. DeVore, B. Hanin and G. Petrova,
*Neural network approximation*, Theorem 8.11, pp. 414–415. The final estimate applies to
any reconstruction of these data that moves by at most one on each fine interval.
-/

public section

open Set

namespace TauCeti

-- Both the function and its coarse interpolant change by at most one fine mesh width.
private theorem scaled_residual_cell {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    {n i : ℕ} {x : ℝ}
    (hx : x ∈ Icc ((i : ℝ) / n ^ 2) ((i + 1 : ℝ) / n ^ 2)) :
    let g (t : ℝ) := linearInterpolate (fun j ↦ f (j / (n : ℝ))) (n * t)
    let r (t : ℝ) := n ^ 2 * (f t - g t) / 2
    |r x - r (i / (n : ℝ) ^ 2)| ≤ 1 := by
  intro g r
  by_cases hn : n = 0
  · simp [r, hn]
  have hn' : (0 : ℝ) < n := by positivity
  let a := (i : ℝ) / n ^ 2
  have ha : dist x a ≤ 1 / (n : ℝ) ^ 2 := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    rw [sub_le_iff_le_add', ← add_div]
    exact hx.2
  have hfx : |f x - f a| ≤ 1 / (n : ℝ) ^ 2 := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul_of_le ha
  have hg : |g x - g a| ≤ 1 / (n : ℝ) ^ 2 := by
    have h : LipschitzWith (1 / n)
        (linearInterpolate (fun k ↦ f (k / (n : ℝ)))) := by
      refine lipschitzWith_linearInterpolate_iff.2 fun k ↦ ?_
      simpa [Real.dist_eq, ← sub_div, abs_div] using
        hf.dist_le_mul ((k + 1 : ℝ) / n) (k / (n : ℝ))
    refine (h.dist_le_mul (n * x) (n * a)).trans ?_
    simpa [Real.dist_eq, ← mul_sub, abs_mul, ← mul_assoc, hn'.ne'] using ha
  unfold r
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos (pow_pos hn' 2),
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have h : |f x - g x - (f a - g a)| ≤ 1 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add hfx hg)
  have hmul := mul_le_mul_of_nonneg_left h (pow_pos hn' 2).le
  exact (div_le_div_of_nonneg_right hmul two_pos.le).trans_eq (by field_simp; ring)

/-- Let `f` be `1`-Lipschitz on `[0, 1]` and let `n` be positive and even. Write `g` for the
piecewise linear interpolant of `f` at the points `j / n`. There is an integer sequence `y`
with `y (j * n) = 0` for `j ≤ n` and first `n²` steps of size `±1`. If `|S x - y i| ≤ 1`
throughout each interval `[i / n², (i + 1) / n²]` for `i < n²`, then
`|f x - (g x + 2 / n² * S x)| ≤ 6 / n²` on `[0, 1]`. -/
theorem _root_.LipschitzOnWith.exists_int_walk_sub_linearInterpolate {f : ℝ → ℝ}
    (hf : LipschitzOnWith 1 f (Icc 0 1)) {n : ℕ} (hn : Even n) (hn₀ : 0 < n) :
    ∃ y : ℕ → ℤ, (∀ j ≤ n, y (j * n) = 0) ∧ (∀ i < n ^ 2, |y (i + 1) - y i| = 1) ∧
      ∀ S : ℝ → ℝ, (∀ i < n ^ 2, ∀ x ∈ Icc ((i : ℝ) / n ^ 2) ((i + 1 : ℝ) / n ^ 2),
          |S x - y i| ≤ 1) →
        ∀ x ∈ Icc (0 : ℝ) 1,
          |f x - (linearInterpolate (fun i ↦ f (i / (n : ℝ))) (n * x) + 2 / n ^ 2 * S x)| ≤
            6 / (n : ℝ) ^ 2 := by
  obtain ⟨F, hF, hfF⟩ := hf.extend_real
  let g (x : ℝ) := linearInterpolate (fun i ↦ F (i / (n : ℝ))) (n * x)
  let r (t : ℝ) := n ^ 2 * (F t - g t) / 2
  let u (i : ℕ) := r (i / (n : ℝ) ^ 2)
  have hu (i : ℕ) : |u (i + 1) - u i| ≤ 1 := by
    unfold u
    rw [Nat.cast_succ]
    exact scaled_residual_cell hF (n := n) (i := i) (right_mem_Icc.mpr (by gcongr; linarith))
  obtain ⟨y, hzero, hstep, hy⟩ :=
    exists_int_walk_of_abs_sub_le_one (N := n ^ 2) fun i _ ↦ hu i
  refine ⟨y, fun j _ ↦ hzero _ (hn.mul_left j) ?_, hstep, fun S hosc x hx ↦ ?_⟩
  · unfold u r
    rw [Nat.cast_mul, show (j * n : ℝ) / n ^ 2 = j / (n : ℝ) by field_simp]
    simp [g, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
  · have hn' : 0 < (n : ℝ) ^ 2 := by positivity
    obtain ⟨i, hi, hix⟩ := exists_lt_mem_Icc_add_natCast_mul (N := n ^ 2) (a := 0)
      (h := 1 / (n : ℝ) ^ 2) (by positivity) (t := x) (by simpa [mul_one_div, hn'.ne'] using hx)
    simp only [zero_add, mul_one_div] at hix
    have hs := hosc i hi x hix
    rw [abs_sub_comm] at hs
    have hr : |r x - y i| ≤ 2 :=
      (abs_sub_le _ (u i) _).trans
        ((add_le_add (scaled_residual_cell hF hix) (hy i)).trans_eq (by norm_num))
    have h := (abs_sub_le _ (y i : ℝ) _).trans (add_le_add hr hs)
    have he : interpolate n (fun k ↦ f (k / (n : ℝ))) =
        interpolate n (fun k ↦ F (k / (n : ℝ))) :=
      interpolate_congr fun k hk ↦ hfF ⟨by positivity,
        div_le_one_of_le₀ (by exact_mod_cast hk) n.cast_nonneg⟩
    have hg := DFunLike.congr_fun he ⟨x, hx⟩
    rw [interpolate_apply_eq_linearInterpolate, interpolate_apply_eq_linearInterpolate] at hg
    rw [hfF hx, hg]
    calc
      _ = 2 / (n : ℝ) ^ 2 * |n ^ 2 * (F x - g x) / 2 - S x| := by
        conv_rhs => rw [← abs_of_pos (div_pos two_pos hn'), ← abs_mul]
        congr 1
        field_simp
        ring
      _ ≤ 2 / (n : ℝ) ^ 2 * (2 + 1) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring

end TauCeti
