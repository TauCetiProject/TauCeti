/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Interpolation
public import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Algebra.Order.Floor.UniformMesh
import Mathlib.Algebra.Order.Round

/-!
# Quantizing a Lipschitz interpolation residual

Subtract the polygonal interpolant of a `1`-Lipschitz function on the grid with `n` intervals.
On the grid with `n²` intervals the residual, scaled by `n² / 2`, changes by at most one per
step. Rounding to integers of alternating parity gives steps of exactly one in absolute
value while preserving the zeros at the coarse nodes for even `n`.

This supplies the integer data for bit extraction in R. DeVore, B. Hanin and G. Petrova,
*Neural network approximation*, Theorem 8.11, pp. 414–415. The final estimate applies to
any reconstruction of these data that moves by at most one on each fine interval.
-/

public section

open Set

namespace TauCeti

/-- Let `u` be a sequence in a linearly ordered field with a floor function. If its first
`N` increments have absolute value at most one, an integer sequence with first `N` steps
`±1` approximates `u` within one at every index and preserves zeros at even indices. -/
theorem exists_int_walk_of_abs_sub_le_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorRing K] {u : ℕ → K} {N : ℕ}
    (hu : ∀ i < N, |u (i + 1) - u i| ≤ 1) :
    ∃ y : ℕ → ℤ, (∀ i, Even i → u i = 0 → y i = 0) ∧
      (∀ i < N, |y (i + 1) - y i| = 1) ∧ ∀ i, |u i - y i| ≤ 1 := by
  -- After adding the index and halving, the increments lie in [0,1].
  let v (i : ℕ) := (u i + i) / 2
  refine ⟨fun i ↦ 2 * round (v i) - i, ?_, ?_, ?_⟩
  · rintro i ⟨j, rfl⟩ hi
    have hv : v (j + j) = j := by simp [v, hi]
    dsimp only
    rw [hv, round_natCast]
    push_cast
    ring
  · intro i hi
    obtain ⟨hl, hr⟩ := abs_le.mp (hu i hi)
    have h₀ : v i ≤ v (i + 1) := by unfold v; push_cast; linarith
    have h₁ : v (i + 1) ≤ v i + 1 := by unfold v; push_cast; linarith
    have hm : Monotone (round : K → ℤ) := fun x y h ↦ by
      rw [round_eq, round_eq]
      exact Int.floor_mono (by gcongr)
    have hlow := hm h₀
    have hhigh := hm h₁
    rw [round_add_one] at hhigh
    dsimp only
    rw [abs_eq (by decide : (0 : ℤ) ≤ 1)]
    omega
  · intro i
    push_cast
    have h := abs_le.mp (abs_sub_round (v i))
    unfold v at h
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

-- A fine cell lies in the coarse cell indexed by the quotient. On that cell the change
-- of the affine part and that of f each cost at most one fine mesh width.
private theorem scaled_residual_cell {f : ℝ → ℝ} (hf : LipschitzOnWith 1 f (Icc 0 1))
    {n i : ℕ} (hi : i < n ^ 2) {x : ℝ}
    (hx : x ∈ Icc ((i : ℝ) / n ^ 2) ((i + 1 : ℝ) / n ^ 2)) :
    let g (t : ℝ) := linearInterpolate (fun j ↦ f (j / (n : ℝ))) (n * t)
    let r (t : ℝ) := n ^ 2 * (f t - g t) / 2
    |r x - r (i / (n : ℝ) ^ 2)| ≤ 1 := by
  intro g r
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
  have hn' : (0 : ℝ) < n := by positivity
  let k := i / n
  let a := (i : ℝ) / n ^ 2
  have hgrid {t : ℝ} (ht : t ∈ Icc a ((i + 1 : ℝ) / n ^ 2)) :
      (n : ℝ) * t ∈ Icc (k : ℝ) (k + 1) := by
    have hl : (k : ℝ) * n ≤ i := by exact_mod_cast Nat.div_mul_le_self i n
    have hu : (i : ℝ) + 1 ≤ n * (k + 1) := by exact_mod_cast Nat.lt_mul_div_succ i hn
    constructor
    · apply le_of_mul_le_mul_right _ hn'
      linarith [(div_le_iff₀ (pow_pos hn' 2)).mp ht.1]
    · apply le_of_mul_le_mul_left _ hn'
      linarith [(le_div_iff₀' (pow_pos hn' 2)).mp ht.2]
  have hinc {m j : ℕ} (hj : j < m) {t : ℝ} (ht : t ∈ Icc ((j : ℝ) / m) ((j + 1 : ℝ) / m)) :
      |f t - f (j / (m : ℝ))| ≤ 1 / (m : ℝ) ∧ |t - j / (m : ℝ)| ≤ 1 / (m : ℝ) := by
    have h₀ : 0 ≤ (j : ℝ) / m := by positivity
    have h₁ : (j + 1 : ℝ) / m ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) m.cast_nonneg
    have h := hf.dist_le_mul t ⟨h₀.trans ht.1, ht.2.trans h₁⟩ _ ⟨h₀, ht.1.trans (ht.2.trans h₁)⟩
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
    have hd : |t - j / (m : ℝ)| ≤ 1 / (m : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, add_div (j : ℝ) 1 (m : ℝ)]
    exact ⟨h.trans hd, hd⟩
  obtain ⟨hfx, ha⟩ := hinc hi (t := x) (by simpa only [Nat.cast_pow] using hx)
  push_cast at hfx ha
  have hk : k < n := (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [← sq])
  have hkf := (hinc hk (right_mem_Icc.mpr (by gcongr; linarith))).1
  have hg : |g x - g a| ≤ 1 / (n : ℝ) ^ 2 := by
    unfold g
    rw [linearInterpolate_of_mem_Icc _ (hgrid hx), linearInterpolate_of_mem_Icc _
      (hgrid (left_mem_Icc.mpr (hx.1.trans hx.2)))]
    simp only [Nat.cast_succ, add_sub_add_left_eq_sub, ← sub_mul, sub_sub_sub_cancel_right,
      ← mul_sub, abs_mul, abs_of_pos hn']
    calc
      _ ≤ n * |x - a| * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hkf (by positivity)
      _ = |x - a| := by field_simp
      _ ≤ _ := ha
  unfold r
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos (pow_pos hn' 2),
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have h : |f x - g x - (f a - g a)| ≤ 1 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add hfx hg)
  have hmul := mul_le_mul_of_nonneg_left h (pow_pos hn' 2).le
  exact (div_le_div_of_nonneg_right hmul two_pos.le).trans_eq (by field_simp; ring)

/-- For even `n > 0`, the residual of the interpolant on the grid of `n` intervals admits
integer data for bit extraction on the grid of `n²` intervals. Any function `S` within one
of each left endpoint datum throughout the corresponding closed interval gives uniform
error at most `6 / n²` after rescaling and adding the coarse interpolant. -/
theorem _root_.LipschitzOnWith.exists_int_walk_sub_linearInterpolate {f : ℝ → ℝ}
    (hf : LipschitzOnWith 1 f (Icc 0 1)) {n : ℕ} (hn : Even n) (hn₀ : 0 < n) :
    ∃ y : ℕ → ℤ, (∀ j ≤ n, y (j * n) = 0) ∧ (∀ i < n ^ 2, |y (i + 1) - y i| = 1) ∧
      ∀ S : ℝ → ℝ, (∀ i < n ^ 2, ∀ x ∈ Icc ((i : ℝ) / n ^ 2) ((i + 1 : ℝ) / n ^ 2),
          |S x - y i| ≤ 1) →
        ∀ x ∈ Icc (0 : ℝ) 1,
          |f x - (linearInterpolate (fun i ↦ f (i / (n : ℝ))) (n * x) + 2 / n ^ 2 * S x)| ≤
            6 / (n : ℝ) ^ 2 := by
  let g (x : ℝ) := linearInterpolate (fun i ↦ f (i / (n : ℝ))) (n * x)
  let r (t : ℝ) := n ^ 2 * (f t - g t) / 2
  let u (i : ℕ) := r (i / (n : ℝ) ^ 2)
  have hu (i : ℕ) (hi : i < n ^ 2) : |u (i + 1) - u i| ≤ 1 := by
    unfold u
    rw [Nat.cast_succ]
    exact scaled_residual_cell hf hi (right_mem_Icc.mpr (by gcongr; linarith))
  obtain ⟨y, hzero, hstep, hy⟩ := exists_int_walk_of_abs_sub_le_one hu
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
      (abs_sub_le _ (u i) _).trans ((add_le_add (scaled_residual_cell hf hi hix) (hy i)).trans_eq
        (by norm_num))
    have h := (abs_sub_le _ (y i : ℝ) _).trans (add_le_add hr hs)
    calc
      _ = 2 / (n : ℝ) ^ 2 * |n ^ 2 * (f x - g x) / 2 - S x| := by
        conv_rhs => rw [← abs_of_pos (div_pos two_pos hn'), ← abs_mul]
        congr 1
        field_simp
        ring
      _ ≤ 2 / (n : ℝ) ^ 2 * (2 + 1) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring

end TauCeti
