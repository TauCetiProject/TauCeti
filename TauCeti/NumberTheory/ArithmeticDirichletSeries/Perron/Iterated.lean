/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.Beta
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator

/-!
# Iterated integrals of partial sums

`TauCeti.iteratedPerronSum` integrates the partial-sum step function repeatedly from zero.
`TauCeti.iteratedPerronSum_eq_weighted_sum` gives the finite-sum side of Landau's iterated
Perron identity, using the kernel computation
`TauCeti.intervalIntegral.integral_indicator_Ici_sub_pow_div_factorial_of_le`.
`TauCeti.integrable_cpow_div_ascPochhammer_and_integral_eq` gives the vertical-line kernel
on the integral side by Mellin inversion of the Beta cutoff
`TauCeti.hasMellin_max_one_sub_pow_div_factorial`.
-/

public section

open MeasureTheory Set
open scoped Interval

namespace TauCeti

section PartialSums

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At order zero, `iteratedPerronSum` sums `a n` over `1 ≤ n ≤ x`. At each successive
order it takes the interval integral of the preceding order from `0` to `x`. -/
noncomputable def iteratedPerronSum (a : ℕ → E) : ℕ → ℝ → E
  | 0, x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n
  | j + 1, x => ∫ t in (0 : ℝ)..x, iteratedPerronSum a j t

/-- At order zero, `iteratedPerronSum` is the ordinary partial sum up to `x`. -/
@[simp] theorem iteratedPerronSum_zero (a : ℕ → E) (x : ℝ) :
    iteratedPerronSum a 0 x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n := by rw [iteratedPerronSum]

/-- At order `j + 1`, integrate `iteratedPerronSum a j` from `0` to `x`. -/
@[simp] theorem iteratedPerronSum_succ (a : ℕ → E) (j : ℕ) (x : ℝ) :
    iteratedPerronSum a (j + 1) x = ∫ t in (0 : ℝ)..x, iteratedPerronSum a j t := by
  rw [iteratedPerronSum]

/-- The `j`-fold integral of the partial sums of `a` is the sum over `1 ≤ n ≤ x` with
weights `(x - n)^j / j!`. Order zero recovers the partial sum, including the endpoint. -/
theorem iteratedPerronSum_eq_weighted_sum [CompleteSpace E] (a : ℕ → E) (j : ℕ) (x : ℝ) :
    iteratedPerronSum a j x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((x - n) ^ j / (j.factorial : ℝ)) • a n := by
  have hle {n : ℕ} (hn : 1 ≤ n) {t : ℝ} : n ≤ ⌊t⌋₊ ↔ (n : ℝ) ≤ t :=
    Nat.le_floor_iff' (Nat.ne_zero_of_lt hn)
  -- A fixed upper cutoff lets the integral pass through the finite sum.
  suffices hsum : ∀ (j : ℕ) {x : ℝ} {N : ℕ}, ⌊x⌋₊ ≤ N →
      iteratedPerronSum a j x = ∑ n ∈ Finset.Icc 1 N,
        (Ici (n : ℝ)).indicator (fun t ↦ ((t - n) ^ j / (j.factorial : ℝ)) • a n) x by
    rw [hsum j le_rfl]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hn, hnx⟩ := Finset.mem_Icc.mp hn
    exact indicator_of_mem (mem_Ici.mpr ((hle hn).mp hnx)) _
  intro j x N hN
  induction j generalizing x with
  | zero =>
    rw [iteratedPerronSum_zero]
    refine (Finset.sum_congr rfl fun n hn ↦ ?_).trans (Finset.sum_subset ?_ ?_)
    · obtain ⟨hn, hnx⟩ := Finset.mem_Icc.mp hn
      have hnx : (n : ℝ) ≤ x := (hle hn).mp hnx
      simp only [indicator_of_mem (mem_Ici.mpr hnx), pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, one_smul]
    · exact Finset.Icc_subset_Icc_right hN
    · intro n hn hnot
      have hh := (Finset.mem_Icc.mp hn).1
      have hnx : ¬ (n : ℝ) ≤ x :=
        fun h ↦ hnot (Finset.mem_Icc.mpr ⟨hh, Nat.le_floor h⟩)
      exact indicator_of_notMem hnx _
  | succ j ih =>
    rw [iteratedPerronSum_succ]
    have hcut (t : ℝ) (ht : t ∈ [[0, x]]) : ⌊t⌋₊ ≤ N := by
      have htmax : t ≤ max 0 x := ht.2
      have hmax : ⌊max 0 x⌋₊ = ⌊x⌋₊ := by
        rw [Nat.floor_mono.map_max, Nat.floor_zero, zero_max]
      exact (Nat.floor_le_floor htmax).trans (hmax.le.trans hN)
    rw [intervalIntegral.integral_congr (fun t ht ↦ ih (hcut t ht)),
      intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [indicator_smul_const, intervalIntegral.integral_smul_const,
        intervalIntegral.integral_indicator_Ici_sub_pow_div_factorial_of_le (Nat.cast_nonneg n)]
    · intro n _
      have hcont : Continuous fun t : ℝ ↦ ((t - n) ^ j / (j.factorial : ℝ)) • a n := by
        fun_prop
      exact intervalIntegrable_iff.mpr
        ((intervalIntegrable_iff.mp (hcont.intervalIntegrable 0 x)).indicator measurableSet_Ici)

end PartialSums

open Complex
open scoped Real

/-- On a vertical line of abscissa `c > 0`, the order-`j` Perron kernel
`y^s / (s(s+1)⋯(s+j))` is absolutely integrable for `j ≥ 1` and `y > 0`. Its normalized
integral is `(max (1 - y⁻¹) 0)^j / j!`: the weight `(1 - y⁻¹)^j / j!` for `y ≥ 1`
and zero for `0 < y ≤ 1`.
See Kedlaya, *Notes on analytic number theory*, Exercise 1.6.6. -/
theorem integrable_cpow_div_ascPochhammer_and_integral_eq (j : ℕ) (hj : 1 ≤ j) {y c : ℝ}
    (hy : 0 < y) (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ (y : ℂ) ^ ((c : ℂ) + t * I) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) ∧
    ((2 * π : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) =
      ((max (1 - y⁻¹) 0 : ℝ) : ℂ) ^ j / (j.factorial : ℂ) := by
  have hmid (k : ℕ) (hk : 0 < k) (_ : k < j) : 1 ≤ |c + k| := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact (by linarith : 1 ≤ c + k).trans (le_abs_self _)
  have hint {z : ℝ} (hz : 0 ≤ z) :=
    (integrable_and_integral_norm_cpow_div_ascPochhammer_le j hj hz hc
      (by positivity : 0 < c + (j : ℝ)) (le_abs_self _) (le_abs_self _) hmid).1
  refine ⟨hint hy.le, ?_⟩
  -- Invert the Mellin transform of the cutoff at the reciprocal input.
  let f : ℝ → ℂ := fun u ↦ ((max (1 - u) 0 : ℝ) : ℂ) ^ j / (j.factorial : ℂ)
  have hm {s : ℂ} (hs : 0 < s.re) := hasMellin_max_one_sub_pow_div_factorial j hj hs
  have htransform (t : ℝ) : mellin f ((c : ℂ) + t * I) =
      ((ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I))⁻¹ :=
    (hm (by simpa using hc)).2
  have hv : VerticalIntegrable (mellin f) c := by
    simpa only [VerticalIntegrable, htransform, ofReal_one, one_cpow, one_div]
      using hint (z := 1) zero_le_one
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have h := mellinInv_mellin_eq c f (inv_pos.mpr hy) (hm (by simpa using hc)).1 hv
    hf.continuousAt
  have hinv := integral_cpow_add_mul_eq_mellinInv (mellin f) c 0 hy
  simp only [ofReal_zero, add_zero, cpow_zero, htransform, Complex.real_smul,
    ofReal_inv, smul_eq_mul, one_mul, ← div_eq_mul_inv] at hinv
  exact hinv.trans h

end TauCeti
