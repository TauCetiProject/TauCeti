/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import TauCeti.NumericalAnalysis.FloatingPoint.KahanSum.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Data.List.TakeDrop
import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.StandardModel

/-!
# The error of Kahan's compensated summation

Let `rnd` round to nearest in a floating-point format with unit roundoff `u`, with any radix, any
tie rule and gradual underflow. This file proves that Kahan's compensated sum of `n` numbers of
the format, with `n u ≤ 1 / 2` and no overflow, is `∑ (1 + μᵢ) xᵢ` with `|μᵢ| ≤ 3u + 36 n u²`.
To first order the bound does not grow with `n`, unlike the bound `(n - 1) u` of recursive
summation.

Three roundings contribute to first order: that of the corrected term `y = ∘(x + e)` of each step,
that of the subtraction `s - t`, and that of the last running sum. When all subtractions `s - t`
are exact, only two remain and the coefficient `3` becomes `2`, the constant usually quoted. In
general `3` cannot be lowered, as `TauCeti.FloatingPointFormat.exists_lt_abs_kahanSum_sub_sum`
shows.

## Main results

* `TauCeti.FloatingPointFormat.abs_kahanSum_sub_sum_le`: the error is at most
  `(3u + 36 n u²) ∑ |xᵢ|`.
* `TauCeti.FloatingPointFormat.abs_kahanSum_sub_sum_le_of_sub_mem_numbers`: it is at most
  `(2u + 36 n u²) ∑ |xᵢ|` when every subtraction `s - t` is exact.
* `TauCeti.FloatingPointFormat.exists_kahanSum_eq_sum_mul`: the backward form of the first bound.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996,
  Algorithm 4.2 and (4.8), p. 93, and (4.9), p. 94.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  Algorithm 5.6, p. 179, and (5.14), p. 180.
* D. E. Knuth, *The Art of Computer Programming*, Vol. 2, *Seminumerical Algorithms*, 3rd ed.,
  Addison-Wesley, 1998, §4.2.2.
-/

public section

namespace TauCeti

namespace FloatingPointFormat

variable {F : FloatingPointFormat} {rnd : ℝ → ℝ}

/-- The growth factor of the running sums stays below `16 / 5` while `k u ≤ 1 / 2`. -/
private theorem one_add_pow_le {u : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : (k : ℝ) * u ≤ 1 / 2) :
    (1 + 17 / 8 * u) ^ k ≤ 16 / 5 := by
  have h₁ : (1 + 17 / 8 * u) ^ k ≤ Real.exp (k * (17 / 8 * u)) := by
    rw [Real.exp_natCast_mul]
    gcongr
    linarith [Real.add_one_le_exp (17 / 8 * u)]
  have h₂ : Real.exp (k * (17 / 8 * u)) ≤ Real.exp (1 + 1 / 16) :=
    Real.exp_le_exp.2 (by linarith)
  have h₃ : Real.exp (1 / 16) * (15 / 16) ≤ 1 := by
    calc Real.exp (1 / 16) * (15 / 16) ≤ Real.exp (1 / 16) * Real.exp (-(1 / 16)) := by
          gcongr
          linarith [Real.add_one_le_exp (-(1 / 16) : ℝ)]
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [Real.exp_add] at h₂
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, Real.exp_pos (1 / 16)]

/-! The next four lemmas are the real-number content of one step. There `y`, `t`, `c`, `e'` are the
rounded values of `x + e`, `s + y`, `s - t`, `c + y`, and `S`, `E` are the sums of the earlier
terms and of their magnitudes. -/

/-- The exact new running sum `s + y`, and the rounding error of `y`. -/
private theorem abs_add_le_of_growth {u E x s e y : ℝ} {k : ℕ} (hu : 0 ≤ u) (hu₄ : u ≤ 1 / 4)
    (hk : (k : ℝ) * u ≤ 1 / 2) (hE : 0 ≤ E) (he : |e| ≤ 10 * u * E)
    (hg : |s + e| + u * |e| ≤ (1 + u) * (1 + 17 / 8 * u) ^ k * E)
    (hη : |y - (x + e)| ≤ u * |x + e|) :
    |s + y| ≤ (1 + u) * (1 + 17 / 8 * u) ^ k * (E + |x|) ∧ |s + y| ≤ 4 * (E + |x|) ∧
      |y - (x + e)| ≤ u * |x| + 10 * u ^ 2 * (E + |x|) := by
  have hX := abs_nonneg x
  have hη' : |y - (x + e)| ≤ u * (|x| + |e|) := hη.trans (by gcongr; exact abs_add_le _ _)
  have hT₁ : |s + y| ≤ (1 + u) * (1 + 17 / 8 * u) ^ k * (E + |x|) := by
    have h₁ := abs_add_three (s + e) x (y - (x + e))
    rw [show s + e + x + (y - (x + e)) = s + y by ring] at h₁
    have h₂ : (1 + u) * |x| * 1 ≤ (1 + u) * |x| * (1 + 17 / 8 * u) ^ k := by
      gcongr
      exact one_le_pow₀ (by linarith)
    linarith
  refine ⟨hT₁, hT₁.trans ?_, hη'.trans ?_⟩
  · have h₁ : (1 + u) * (1 + 17 / 8 * u) ^ k ≤ (1 + 1 / 4) * (16 / 5) := by
      gcongr
      exact one_add_pow_le hu hk
    exact mul_le_mul_of_nonneg_right (h₁.trans_eq (by norm_num)) (by positivity)
  · have h₁ : u * |e| ≤ u * (10 * u * (E + |x|)) := by
      gcongr
      exact he.trans (by gcongr; linarith)
    linarith

/-- One step multiplies the size of the state by at most `1 + 17 u / 8`. -/
private theorem abs_add_add_mul_le {u s y t e' : ℝ} (hu : 0 ≤ u) (hu₄ : u ≤ 1 / 4)
    (hτ : |t - (s + y)| ≤ u * |s + y|)
    (hσ : |t + e' - (s + y)| ≤ (1 + 2 * u) * |t - (s + y)|)
    (he' : |e'| ≤ 2 * (1 + u) * |t - (s + y)|) :
    |t + e'| + u * |e'| ≤ (1 + 17 / 8 * u) * |s + y| := by
  have h₁ := abs_add_le (t + e' - (s + y)) (s + y)
  rw [sub_add_cancel] at h₁
  have h₂ : u * |e'| ≤ u * (2 * (1 + u) * (u * |s + y|)) := by
    gcongr
    exact he'.trans (by gcongr)
  have h₃ : (1 + 2 * u) * |t - (s + y)| ≤ (1 + 2 * u) * (u * |s + y|) := by gcongr
  have h₄ : u * u ≤ u * (1 / 4) := by gcongr
  have h₅ : u * (u * u) ≤ u * (1 / 4 * (1 / 4)) := by gcongr
  calc |t + e'| + u * |e'| ≤ (1 + u + 4 * (u * u) + 2 * (u * (u * u))) * |s + y| := by linarith
    _ ≤ (1 + 17 / 8 * u) * |s + y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- The rounding error of the subtraction `s - t`, with relative error at most `κ u`. -/
private theorem abs_sub_sub_le {κ u E' x s e y t c : ℝ} (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hu : 0 ≤ u)
    (hu₄ : u ≤ 1 / 4) (hx : |x| ≤ E') (he : |e| ≤ 10 * u * E')
    (hη : |y - (x + e)| ≤ u * |x| + 10 * u ^ 2 * E') (hτ : |t - (s + y)| ≤ 4 * u * E')
    (hc : |c - (s - t)| ≤ κ * u * |s - t|) :
    |c - (s - t)| ≤ κ * u * |x| + 35 / 2 * u ^ 2 * E' := by
  have hE' : 0 ≤ E' := (abs_nonneg x).trans hx
  have hst : |s - t| ≤ |x| + 35 / 2 * u * E' := by
    have h₁ := abs_add_three (x + e) (y - (x + e)) (t - (s + y))
    rw [show x + e + (y - (x + e)) + (t - (s + y)) = -(s - t) by ring, abs_neg] at h₁
    have h₂ : u * |x| ≤ u * E' := by gcongr
    have h₃ : u * u * E' ≤ u * (1 / 4) * E' := by gcongr
    linarith [abs_add_le x e]
  have h₁ : κ * u * |s - t| ≤ κ * u * (|x| + 35 / 2 * u * E') := by gcongr
  have h₂ : κ * (35 / 2 * u ^ 2 * E') ≤ 1 * (35 / 2 * u ^ 2 * E') := by gcongr
  linarith

/-- The error of the new running sum, given that of the corrected sum before the step. -/
private theorem abs_sub_add_le {κ u E' S x s e y t : ℝ} {k : ℕ} (hκ₁ : κ ≤ 1) (hu : 0 ≤ u)
    (hu₄ : u ≤ 1 / 4) (hk : (k : ℝ) * u ≤ 1 / 2) (hS : |S| + |x| ≤ E')
    (hA : |s + e - S| ≤ (1 + κ) * u * (E' - |x|) + 36 * k * u ^ 2 * E')
    (hκ₀ : 0 ≤ κ) (hη : |y - (x + e)| ≤ u * |x| + 10 * u ^ 2 * E')
    (hτ : |t - (s + y)| ≤ u * |s + y|) :
    |t - (S + x)| ≤ ((2 + κ) * u + 36 * (k + 1) * u ^ 2) * E' := by
  have hX := abs_nonneg x
  have hxE : |x| ≤ E' := by linarith [abs_nonneg S]
  have hE' : 0 ≤ E' := hX.trans hxE
  have hA' : |s + e - S| ≤ 20 * u * E' := hA.trans <| by
    have h₁ : (1 + κ) * u * (E' - |x|) ≤ 2 * u * E' := by gcongr <;> linarith
    have h₂ : 36 * (k * u) * (u * E') ≤ 36 * (1 / 2) * (u * E') := by gcongr
    linarith
  have hT : |s + y| ≤ E' + 47 / 2 * u * E' := by
    have h₁ := abs_add_three (S + x) (s + e - S) (y - (x + e))
    rw [show S + x + (s + e - S) + (y - (x + e)) = s + y by ring] at h₁
    have h₂ : u * |x| ≤ u * E' := by gcongr
    have h₃ : u * u * E' ≤ u * (1 / 4) * E' := by gcongr
    linarith [abs_add_le S x]
  have h₁ := abs_add_three (t - (s + y)) (s + e - S) (y - (x + e))
  rw [show t - (s + y) + (s + e - S) + (y - (x + e)) = t - (S + x) by ring] at h₁
  have h₂ : u * |s + y| ≤ u * (E' + 47 / 2 * u * E') := by gcongr
  have h₃ : 0 ≤ κ * u * |x| := by positivity
  have h₄ : 0 ≤ u ^ 2 * E' := by positivity
  linarith

/-- What the analysis maintains for the state `p = (s, e)` after `k` steps. Here `S` is the sum of
the terms so far, `E` that of their magnitudes, and `κ u` bounds the relative error of the
subtractions `s - t`. -/
private structure StateBounds (F : FloatingPointFormat) (κ : ℝ) (p : ℝ × ℝ) (k : ℕ) (S E : ℝ) :
    Prop where
  fst_mem : p.1 ∈ F.numbers
  snd_mem : p.2 ∈ F.numbers
  abs_sum_le : |S| ≤ E
  abs_snd_le : |p.2| ≤ 10 * F.unitRoundoff .nearest * E
  growth : |p.1 + p.2| + F.unitRoundoff .nearest * |p.2| ≤
    (1 + F.unitRoundoff .nearest) * (1 + 17 / 8 * F.unitRoundoff .nearest) ^ k * E
  abs_add_sub_le : |p.1 + p.2 - S| ≤
    ((1 + κ) * F.unitRoundoff .nearest + 36 * k * F.unitRoundoff .nearest ^ 2) * E
  abs_fst_sub_le : |p.1 - S| ≤
    ((2 + κ) * F.unitRoundoff .nearest + 36 * k * F.unitRoundoff .nearest ^ 2) * E

/-- One step of Kahan's summation maintains `StateBounds`. -/
private theorem StateBounds.step (h : F.IsRoundToNearest rnd) {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    {p : ℝ × ℝ} {k : ℕ} {S E x : ℝ} (hp : StateBounds F κ p k S E) (hx : x ∈ F.numbers)
    (hk : ((k + 1 : ℕ) : ℝ) * F.unitRoundoff .nearest ≤ 1 / 2)
    (hΩ₁ : |x + p.2| ≤ F.maxFinite) (hΩ₂ : |p.1 + rnd (x + p.2)| ≤ F.maxFinite)
    (hsub : |rnd (p.1 - (kahanStep rnd p x).1) - (p.1 - (kahanStep rnd p x).1)| ≤
      κ * F.unitRoundoff .nearest * |p.1 - (kahanStep rnd p x).1|) :
    StateBounds F κ (kahanStep rnd p x) (k + 1) (S + x) (E + |x|) := by
  have hη := (h.hasRelativeError_add hx hp.snd_mem hΩ₁).1.abs_sub_le
  have hτ := (h.hasRelativeError_add hp.fst_mem (h.mem_numbers (x + p.2)) hΩ₂).1.abs_sub_le
  rw [← kahanStep_fst rnd p x] at hτ
  have hσ := abs_kahanStep_add_sub_le_abs_round_sub_add h hp.fst_mem hΩ₂
  have hσ' := abs_kahanStep_add_sub_le h hp.fst_mem hΩ₂
  have hsnd := abs_kahanStep_snd_le h hp.fst_mem hΩ₂
  have hmem₁ : (kahanStep rnd p x).1 ∈ F.numbers := kahanStep_fst rnd p x ▸ h.mem_numbers _
  have hmem₂ : (kahanStep rnd p x).2 ∈ F.numbers := kahanStep_snd rnd p x ▸ h.mem_numbers _
  have hu := (F.unitRoundoff_pos .nearest).le
  have hu₄ := F.unitRoundoff_nearest_le_one_div_four
  obtain ⟨-, -, hS, he, hg, hA, -⟩ := hp
  generalize hudef : F.unitRoundoff .nearest = u at *
  generalize kahanStep rnd p x = q at *
  generalize rnd (x + p.2) = y at *
  generalize rnd (p.1 - q.1) = c at *
  obtain ⟨s, e⟩ := p
  obtain ⟨t, e'⟩ := q
  dsimp only at *
  push_cast at hk
  have hE : 0 ≤ E := (abs_nonneg S).trans hS
  have hX := abs_nonneg x
  have hku : (k : ℝ) * u ≤ 1 / 2 := by linarith
  obtain ⟨hT₁, hT₂, hη₂⟩ := abs_add_le_of_growth hu hu₄ hku hE he hg hη
  have hxE : |x| ≤ E + |x| := by linarith
  have hτ₂ : |t - (s + y)| ≤ 4 * u * (E + |x|) := by
    have : u * |s + y| ≤ u * (4 * (E + |x|)) := by gcongr
    linarith
  have he₂ : |e| ≤ 10 * u * (E + |x|) := he.trans (by gcongr; linarith)
  -- the error of the corrected sum before the step
  have hB : |s + e - S| ≤ (1 + κ) * u * (E + |x| - |x|) + 36 * k * u ^ 2 * (E + |x|) :=
    hA.trans <| by
      rw [add_mul, add_sub_cancel_right]
      gcongr
      linarith
  refine ⟨hmem₁, hmem₂, (abs_add_le S x).trans (by linarith), ?_, ?_, ?_, ?_⟩ <;>
    rw [hudef]
  · have : 2 * (1 + u) * |t - (s + y)| ≤ 2 * (1 + 1 / 4) * (4 * u * (E + |x|)) := by gcongr
    linarith
  · calc |t + e'| + u * |e'| ≤ (1 + 17 / 8 * u) * |s + y| := abs_add_add_mul_le hu hu₄ hτ hσ' hsnd
      _ ≤ (1 + 17 / 8 * u) * ((1 + u) * (1 + 17 / 8 * u) ^ k * (E + |x|)) := by gcongr
      _ = _ := by rw [pow_succ]; ring
  · have hc := abs_sub_sub_le hκ₀ hκ₁ hu hu₄ hxE he₂ hη₂ hτ₂ hsub
    have h₁ := abs_add_three (t + e' - (s + y)) (s + e - S) (y - (x + e))
    rw [show t + e' - (s + y) + (s + e - S) + (y - (x + e)) = t + e' - (S + x) by ring] at h₁
    have h₂ : u * |t - (s + y)| ≤ u * (4 * u * (E + |x|)) := by gcongr
    have h₃ : 0 ≤ u ^ 2 * (E + |x|) := by positivity
    push_cast
    linarith
  · push_cast
    exact abs_sub_add_le hκ₁ hu hu₄ hku (by gcongr) hB hκ₀ hη₂ hτ

/-- The bounds for the state of Kahan's summation after all terms of `xs`. -/
private theorem stateBounds_foldl (h : F.IsRoundToNearest rnd) {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (xs : List ℝ) (hxs : ∀ x ∈ xs, x ∈ F.numbers)
    (hn : (xs.length : ℝ) * F.unitRoundoff .nearest ≤ 1 / 2)
    (hstep : ∀ (i : ℕ) (hi : i < xs.length),
      let p := (xs.take i).foldl (kahanStep rnd) (0, 0)
      |xs[i] + p.2| ≤ F.maxFinite ∧ |p.1 + rnd (xs[i] + p.2)| ≤ F.maxFinite ∧
        |rnd (p.1 - (kahanStep rnd p xs[i]).1) - (p.1 - (kahanStep rnd p xs[i]).1)| ≤
          κ * F.unitRoundoff .nearest * |p.1 - (kahanStep rnd p xs[i]).1|) :
    StateBounds F κ (xs.foldl (kahanStep rnd) (0, 0)) xs.length xs.sum (xs.map abs).sum := by
  induction xs using List.reverseRecOn with
  | nil => constructor <;> simp
  | append_singleton xs x ih =>
    rw [List.length_append, List.length_singleton] at hn
    obtain ⟨hinit, h₁, h₂, h₃⟩ := (List.forall_take_getElem_append_singleton_iff
      (P := fun l x ↦
        let p := l.foldl (kahanStep rnd) (0, 0)
        |x + p.2| ≤ F.maxFinite ∧ |p.1 + rnd (x + p.2)| ≤ F.maxFinite ∧
        |rnd (p.1 - (kahanStep rnd p x).1) - (p.1 - (kahanStep rnd p x).1)| ≤
          κ * F.unitRoundoff .nearest * |p.1 - (kahanStep rnd p x).1|)).1 hstep
    have hp := ih (fun y hy ↦ hxs y (List.mem_append_left _ hy))
      (le_trans (by have := (F.unitRoundoff_pos .nearest).le; gcongr; simp) hn) hinit
    simpa using hp.step h hκ₀ hκ₁ (hxs x (by simp)) hn h₁ h₂ h₃

/-- **The error of Kahan's compensated summation.** Let `rnd` round to nearest in a format of any
radix, with any tie rule and gradual underflow, let the `n` terms of `xs` be numbers of the
format, and let `n u ≤ 1 / 2`. If no operation overflows, the computed sum differs from the exact
one by at most `(3u + 36 n u²) ∑ |xᵢ|`. -/
theorem abs_kahanSum_sub_sum_le (h : F.IsRoundToNearest rnd) {xs : List ℝ}
    (hxs : ∀ x ∈ xs, x ∈ F.numbers) (hn : (xs.length : ℝ) * F.unitRoundoff .nearest ≤ 1 / 2)
    (hΩ : ∀ (i : ℕ) (hi : i < xs.length),
      ∀ z ∈ kahanStepArgs rnd ((xs.take i).foldl (kahanStep rnd) (0, 0)) xs[i],
        |z| ≤ F.maxFinite) :
    |kahanSum rnd xs - xs.sum| ≤
      (3 * F.unitRoundoff .nearest + 36 * xs.length * F.unitRoundoff .nearest ^ 2) *
        (xs.map abs).sum := by
  have := (stateBounds_foldl h zero_le_one le_rfl xs hxs hn fun i hi ↦ ?_).abs_fst_sub_le
  · rw [kahanSum_def]
    convert this using 3
    norm_num
  · have hmem : ((xs.take i).foldl (kahanStep rnd) (0, 0)).1 ∈ F.numbers := by
      rcases List.eq_nil_or_concat (xs.take i) with h0 | ⟨l, a, hl⟩
      · simp [h0]
      · rw [hl, List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
          kahanStep_fst]
        exact h.mem_numbers _
    have hz := hΩ i hi
    simp only [mem_kahanStepArgs_iff, forall_eq_or_imp, forall_eq] at hz
    refine ⟨hz.1, hz.2.1, ?_⟩
    rw [one_mul, sub_eq_add_neg _ (kahanStep _ _ _).1]
    refine (h.hasRelativeError_add hmem (F.neg_mem_numbers_iff.2 ?_) ?_).1.abs_sub_le
    · rw [kahanStep_fst]
      exact h.mem_numbers _
    · rw [← sub_eq_add_neg, kahanStep_fst]
      exact hz.2.2.1

/-- **Kahan's compensated summation with exact subtractions.** In the situation of
`abs_kahanSum_sub_sum_le`, if the subtraction `s - t` of every step is exact, the computed sum
differs from the exact one by at most `(2u + 36 n u²) ∑ |xᵢ|`. -/
theorem abs_kahanSum_sub_sum_le_of_sub_mem_numbers (h : F.IsRoundToNearest rnd) {xs : List ℝ}
    (hxs : ∀ x ∈ xs, x ∈ F.numbers) (hn : (xs.length : ℝ) * F.unitRoundoff .nearest ≤ 1 / 2)
    (hΩ : ∀ (i : ℕ) (hi : i < xs.length),
      ∀ z ∈ kahanStepArgs rnd ((xs.take i).foldl (kahanStep rnd) (0, 0)) xs[i],
        |z| ≤ F.maxFinite)
    (hsub : ∀ (i : ℕ) (hi : i < xs.length),
      let p := (xs.take i).foldl (kahanStep rnd) (0, 0)
      p.1 - (kahanStep rnd p xs[i]).1 ∈ F.numbers) :
    |kahanSum rnd xs - xs.sum| ≤
      (2 * F.unitRoundoff .nearest + 36 * xs.length * F.unitRoundoff .nearest ^ 2) *
        (xs.map abs).sum := by
  have := (stateBounds_foldl h le_rfl zero_le_one xs hxs hn fun i hi ↦ ?_).abs_fst_sub_le
  · rwa [kahanSum_def, ← add_zero (2 : ℝ)]
  · have hz := hΩ i hi
    simp only [mem_kahanStepArgs_iff, forall_eq_or_imp, forall_eq] at hz
    exact ⟨hz.1, hz.2.1, by rw [h.eq_of_mem (hsub i hi)]; simp⟩

/-- **Backward error of Kahan's compensated summation.** In the situation of
`abs_kahanSum_sub_sum_le`, the computed sum is the exact sum `∑ (1 + μᵢ) xᵢ` of perturbed terms
with `|μᵢ| ≤ 3u + 36 n u²`. -/
theorem exists_kahanSum_eq_sum_mul (h : F.IsRoundToNearest rnd) {xs : List ℝ}
    (hxs : ∀ x ∈ xs, x ∈ F.numbers) (hn : (xs.length : ℝ) * F.unitRoundoff .nearest ≤ 1 / 2)
    (hΩ : ∀ (i : ℕ) (hi : i < xs.length),
      ∀ z ∈ kahanStepArgs rnd ((xs.take i).foldl (kahanStep rnd) (0, 0)) xs[i],
        |z| ≤ F.maxFinite) :
    ∃ μ : Fin xs.length → ℝ, kahanSum rnd xs = ∑ i, (1 + μ i) * xs[i] ∧
      ∀ i, |μ i| ≤ 3 * F.unitRoundoff .nearest +
        36 * xs.length * F.unitRoundoff .nearest ^ 2 := by
  have hu := (F.unitRoundoff_pos .nearest).le
  have hbound := abs_kahanSum_sub_sum_le h hxs hn hΩ
  refine exists_eq_sum_one_add_mul_of_abs_sub_sum_le Finset.univ (by positivity) ?_
  rwa [← Fin.sum_univ_fun_getElem xs abs, ← Fin.sum_univ_getElem xs] at hbound

end FloatingPointFormat

end TauCeti
