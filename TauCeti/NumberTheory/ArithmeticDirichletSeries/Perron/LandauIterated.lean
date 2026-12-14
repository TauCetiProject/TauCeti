/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Iterated
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator
import TauCeti.NumberTheory.LSeries.Continuity

/-!
# Landau's iterated Perron identity and Cauchy's repeated-integration formula

For an integer `j ≥ 1`, an arithmetic function `a : ℕ → ℂ` whose Dirichlet series `LSeries a`
converges absolutely at `c > 0` (in particular whenever `c > max(abscissaOfAbsConv a, 0)`, by
`LSeriesSummable_of_abscissaOfAbsConv_lt_re`), and any real `x`, Landau's iterated Perron identity
evaluates the absolutely convergent vertical contour integral

`(2π)⁻¹ ∫ t : ℝ, LSeries a (c + it) * x ^ (c + it + j) / (s (s + 1) ⋯ (s + j))`

with `s = c + it` as

`(j!)⁻¹ ∑_{1 ≤ n ≤ x} a n * (x - n) ^ j = TauCeti.iteratedPerronSum a j x`,

and Cauchy's formula for repeated integration identifies `TauCeti.iteratedPerronSum a (j + 1) x`
with the single weighted integral `∫ y in 0..x, ((x - y) ^ j / j!) • iteratedPerronSum a 0 y`.

For `0 ≤ x`, the kernel is integrable on every pole-free line `c ∉ {0, -1, …, -j}`, and for
`0 < c` termwise integration via `MeasureTheory.integral_tsum` reduces the contour integral to the
kernel evaluation `TauCeti.integral_cpow_div_ascPochhammer`. For `x < 0`, any nonzero Dirichlet
series on `Re s = c` fails to be integrable on `(-∞, -T₀]` (by vertical averaging of
`N ^ (c + it) * LSeries a (c + it)` over `[-T₀ - T, -T₀]`), while `‖x ^ (c + it + j)‖` grows like
`e^{-πt}` as `t → -∞`, so the integrand is either identically zero or non-integrable, and both
sides vanish.

## Main results

* `TauCeti.iteratedPerronSum_succ_eq_integral`: Cauchy's formula for repeated integration of
  `TauCeti.iteratedPerronSum`.
* `TauCeti.integrable_cpow_add_natCast_div_ascPochhammer`: absolute integrability of the order-`j`
  Landau kernel `t ↦ x ^ (c + it + j) / (ascPochhammer ℂ (j + 1)).eval (c + it)` on any pole-free
  vertical line `c ∉ {0, -1, …, -j}` for `1 ≤ j` and `0 ≤ x`.
* `TauCeti.integrable_LSeries_mul_cpow_div_ascPochhammer`: absolute integrability of the product
  with `LSeries a (c + it)` on any pole-free line for `1 ≤ j` and `0 ≤ x`.
* `TauCeti.inv_mul_integral_LSeries_mul_cpow_div_ascPochhammer_eq_iteratedPerronSum`:
  Landau's iterated Perron identity matching `TauCeti.iteratedPerronSum a j x`.
* `TauCeti.inv_mul_integral_LSeries_mul_cpow_div_ascPochhammer`:
  the explicit weighted-sum form `(j!)⁻¹ ∑_{1 ≤ n ≤ x} a n * (x - n) ^ j`.
* `TauCeti.inv_mul_integral_LSeries_mul_cpow_div_ascPochhammer_eq_integral`:
  the single-integral Cauchy form at order `j + 1`.

## References

* E. Landau, *Handbuch der Lehre von der Verteilung der Primzahlen*, §17.
* K. S. Kedlaya, *Notes on analytic number theory*, §1.6, Exercise 1.6.6.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Interval Real Topology

namespace TauCeti

/-! ### Cauchy's formula for repeated integration of `iteratedPerronSum` -/

private theorem integral_indicator_Ici_sub_pow_div_factorial_rev {n j : ℕ} {x : ℝ}
    (hnx : (n : ℝ) ≤ x) :
    (∫ y in (0 : ℝ)..x,
      (Ici (n : ℝ)).indicator (fun y ↦ (x - y) ^ j / (j.factorial : ℝ)) y) =
      (x - n) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [TauCeti.intervalIntegral.integral_indicator_Ici_eq_integral_max (hn0.trans hnx) hnx
      (.inr (measure_singleton _)), max_eq_right hn0,
    _root_.intervalIntegral.integral_div,
    _root_.intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ j) x,
    sub_self, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero j), sub_zero, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, div_div, mul_comm ((j : ℝ) + 1)]

/-- **Cauchy's formula for repeated integration** for `TauCeti.iteratedPerronSum`: for every
`j : ℕ` and `x : ℝ`, the `(j + 1)`-fold iterated integral of the partial sums of `a` equals
`∫ y in 0..x, ((x - y) ^ j / j!) • iteratedPerronSum a 0 y`. -/
theorem iteratedPerronSum_succ_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → E) (j : ℕ) (x : ℝ) :
    iteratedPerronSum a (j + 1) x =
      ∫ y in (0 : ℝ)..x, ((x - y) ^ j / (j.factorial : ℝ)) • iteratedPerronSum a 0 y := by
  by_cases hcomp : CompleteSpace E
  · rcases le_or_gt x 0 with hx | hx
    · have hfl : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos hx
      rw [iteratedPerronSum_eq_weighted_sum, hfl]
      have hzero : ∀ y ∈ uIcc (0 : ℝ) x,
          ((x - y) ^ j / (j.factorial : ℝ)) • iteratedPerronSum a 0 y = 0 := fun y hy ↦ by
        have hy0 : y ≤ 0 := by
          rw [uIcc_of_ge hx] at hy
          exact hy.2
        simp [iteratedPerronSum_zero, Nat.floor_of_nonpos hy0]
      rw [_root_.intervalIntegral.integral_congr hzero, _root_.intervalIntegral.integral_zero]
      simp
    · rw [iteratedPerronSum_eq_weighted_sum]
      have hstep : ∀ y ∈ uIcc (0 : ℝ) x,
          ((x - y) ^ j / (j.factorial : ℝ)) • iteratedPerronSum a 0 y =
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              (Ici (n : ℝ)).indicator (fun y ↦ ((x - y) ^ j / (j.factorial : ℝ)) • a n) y := by
        intro y hy
        rw [uIcc_of_le hx.le] at hy
        rw [iteratedPerronSum_zero, Finset.smul_sum]
        refine (Finset.sum_congr rfl fun n hn ↦ ?_).trans
          (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.floor_le_floor hy.2)) ?_)
        · obtain ⟨hn1, hny⟩ := Finset.mem_Icc.mp hn
          have hny' : (n : ℝ) ≤ y := (Nat.le_floor_iff' (by omega)).mp hny
          rw [indicator_of_mem (mem_Ici.mpr hny')]
        · intro n hn hnot
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hny : ¬ (n : ℝ) ≤ y :=
            fun h ↦ hnot (Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor h⟩)
          rw [indicator_of_notMem hny]
      rw [_root_.intervalIntegral.integral_congr hstep, _root_.intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
        have hnx' : (n : ℝ) ≤ x := (Nat.le_floor_iff' (by omega)).mp hnx
        simp only [indicator_smul_const, _root_.intervalIntegral.integral_smul_const,
          integral_indicator_Ici_sub_pow_div_factorial_rev hnx']
      · intro n _
        have hcont : Continuous fun y : ℝ ↦ ((x - y) ^ j / (j.factorial : ℝ)) • a n := by
          fun_prop
        exact intervalIntegrable_iff.mpr
          ((intervalIntegrable_iff.mp (hcont.intervalIntegrable 0 x)).indicator measurableSet_Ici)
  · simp only [iteratedPerronSum_succ, _root_.intervalIntegral,
      integral_of_not_completeSpace hcomp, sub_self]

/-! ### Pole-free vertical integrability of the Landau kernel and `LSeries` product -/

private theorem continuous_ascPochhammer_eval_vertical (n : ℕ) (c : ℝ) :
    Continuous fun t : ℝ ↦ (ascPochhammer ℂ n).eval ((c : ℂ) + t * I) := by
  induction n with
  | zero =>
    simp only [ascPochhammer_zero, Polynomial.eval_one]
    exact continuous_const
  | succ n ih =>
    simp only [ascPochhammer_succ_eval]
    exact ih.mul (by fun_prop)

private theorem norm_ascPochhammer_eval_ge {j : ℕ} (hj : 1 ≤ j) (c t : ℝ) :
    (∏ k ∈ Finset.Ioo 0 j, |c + k|) *
        (Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt ((c + j) ^ 2 + t ^ 2)) ≤
      ‖(ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)‖ := by
  have hprefix : ∀ n : ℕ, 1 ≤ n →
      (∏ k ∈ Finset.Ioo 0 n, |c + k|) * ‖(c : ℂ) + t * I‖ ≤
        ‖(ascPochhammer ℂ n).eval ((c : ℂ) + t * I)‖ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hempty : Finset.Ioo 0 1 = ∅ := by decide
      simp [hempty]
    | succ n hn ih =>
      have hIoo : Finset.Ioo 0 (n + 1) = insert n (Finset.Ioo 0 n) := by
        ext k
        simp only [Finset.mem_Ioo, Finset.mem_insert]
        omega
      have hnot : n ∉ Finset.Ioo 0 n := by simp
      have hfac : |c + n| ≤ ‖(c : ℂ) + t * I + n‖ := by
        simpa using Complex.abs_re_le_norm ((c : ℂ) + t * I + n)
      rw [hIoo, Finset.prod_insert hnot, ascPochhammer_succ_eval, norm_mul]
      calc |c + n| * (∏ k ∈ Finset.Ioo 0 n, |c + k|) * ‖(c : ℂ) + t * I‖
          = (∏ k ∈ Finset.Ioo 0 n, |c + k|) * ‖(c : ℂ) + t * I‖ * |c + n| := by ring
        _ ≤ ‖(ascPochhammer ℂ n).eval ((c : ℂ) + t * I)‖ * ‖(c : ℂ) + t * I + n‖ :=
            mul_le_mul ih hfac (abs_nonneg _) (norm_nonneg _)
  have hn0 : ‖(c : ℂ) + t * I‖ = Real.sqrt (c ^ 2 + t ^ 2) := Complex.norm_add_mul_I c t
  have hnj : ‖(c : ℂ) + t * I + j‖ = Real.sqrt ((c + j) ^ 2 + t ^ 2) := by
    rw [show (c : ℂ) + t * I + j = ((c + j : ℝ) : ℂ) + t * I by push_cast; ring,
      Complex.norm_add_mul_I]
  rw [ascPochhammer_succ_eval, norm_mul, ← hn0, ← hnj, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hprefix j hj) (norm_nonneg _)

private theorem ascPochhammer_eval_add_mul_I_ne_zero {j : ℕ} {c : ℝ}
    (hc : ∀ k : ℕ, k ≤ j → c ≠ -(k : ℝ)) (t : ℝ) :
    (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) ≠ 0 := by
  intro h
  obtain ⟨k, hk, heq⟩ := (ascPochhammer_eval_eq_zero_iff _ _).mp h
  have hre := congrArg Complex.re heq
  simp at hre
  exact hc k (Nat.lt_succ_iff.mp hk) (by linarith)

/-- On any pole-free vertical line `c ∉ {0, -1, …, -j}`, the order-`j` Landau kernel
`t ↦ x ^ (c + it + j) / (ascPochhammer ℂ (j + 1)).eval (c + it)` is integrable on `ℝ` for
`1 ≤ j` and `0 ≤ x`. -/
theorem integrable_cpow_add_natCast_div_ascPochhammer {j : ℕ} (hj : 1 ≤ j) {c x : ℝ}
    (hx : 0 ≤ x) (hc : ∀ k : ℕ, k ≤ j → c ≠ -(k : ℝ)) :
    Integrable fun t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + t * I + j) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · have hzero : ∀ t : ℝ, ((0 : ℝ) : ℂ) ^ ((c : ℂ) + t * I + j) /
        (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) = 0 := fun t ↦ by
      have hne : (c : ℂ) + t * I + j ≠ 0 := fun h ↦
        hc j le_rfl (eq_neg_of_add_eq_zero_left (by simpa using congrArg Complex.re h))
      rw [ofReal_zero, zero_cpow hne, zero_div]
    simp_rw [hzero]
    exact integrable_zero ℝ ℂ volume
  have hc0 : c ≠ 0 := by simpa using hc 0 (Nat.zero_le j)
  have hcj : c + j ≠ 0 := fun h ↦ hc j le_rfl (eq_neg_of_add_eq_zero_left h)
  set m : ℝ := ∏ k ∈ Finset.Ioo 0 j, |c + k|
  have hm : 0 < m := Finset.prod_pos fun k hk ↦ abs_pos.mpr fun h ↦
    hc k (Finset.mem_Ioo.mp hk).2.le (eq_neg_of_add_eq_zero_left h)
  have hcont : Continuous fun t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + t * I + j) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) :=
    (Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hxpos.ne'))).div
      (continuous_ascPochhammer_eval_vertical (j + 1) c) (ascPochhammer_eval_add_mul_I_ne_zero hc)
  have hmajor := (integrable_one_div_sqrt_mul_sqrt (abs_pos.mpr hc0)
    (abs_pos.mpr hcj)).const_mul (x ^ (c + j) / m)
  refine hmajor.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  have hsq : Real.sqrt (|c| ^ 2 + t ^ 2) * Real.sqrt (|c + j| ^ 2 + t ^ 2) =
      Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt ((c + j) ^ 2 + t ^ 2) := by
    simp only [sq_abs]
  have hnum : ‖(x : ℂ) ^ ((c : ℂ) + t * I + j)‖ = x ^ (c + j) := by
    rw [norm_cpow_eq_rpow_re_of_pos hxpos]
    simp
  rw [norm_div, hnum, hsq]
  have hden := norm_ascPochhammer_eval_ge hj c t
  have hpos : 0 < m * (Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt ((c + j) ^ 2 + t ^ 2)) :=
    mul_pos hm (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
  calc x ^ (c + j) / ‖(ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)‖
      ≤ x ^ (c + j) / (m * (Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt ((c + j) ^ 2 + t ^ 2))) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _) hpos hden
    _ = x ^ (c + j) / m * (1 / (Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt ((c + j) ^ 2 + t ^ 2))) := by
        ring

/-- **Absolute integrability in Landau's iterated Perron formula**: for `1 ≤ j` and `0 ≤ x`, on
every pole-free line `c ∉ {0, -1, …, -j}`, `t ↦ LSeries a (c + it) * x ^ (c + it + j) /
(ascPochhammer ℂ (j + 1)).eval (c + it)` is integrable on `ℝ` (when `LSeriesSummable a c` fails,
`LSeries a` vanishes along the line). -/
theorem integrable_LSeries_mul_cpow_div_ascPochhammer (a : ℕ → ℂ) {j : ℕ} (hj : 1 ≤ j)
    {c x : ℝ} (hx : 0 ≤ x) (hc : ∀ k : ℕ, k ≤ j → c ≠ -(k : ℝ)) :
    Integrable fun t : ℝ ↦ LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I + j) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) := by
  simp_rw [mul_div_assoc]
  by_cases h : LSeriesSummable a (c : ℂ)
  · exact (integrable_cpow_add_natCast_div_ascPochhammer hj hx hc).bdd_mul
      (TauCeti.LSeries.continuous_vertical a (c : ℂ)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ h.norm_LSeries_le (by simp))
  · have hzero : (fun t : ℝ ↦ LSeries a ((c : ℂ) + t * I) *
        ((x : ℂ) ^ ((c : ℂ) + t * I + j) /
          (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I))) = 0 := by
      ext t
      have hz : LSeries a ((c : ℂ) + t * I) = 0 :=
        LSeries.eq_zero_of_not_LSeriesSummable _ _ fun hs ↦
          h ((LSeriesSummable_iff_of_re_eq_re (by simp)).mp hs)
      simp [hz]
    rw [hzero]
    exact integrable_zero ℝ ℂ volume

/-! ### Landau's iterated Perron identity for `0 ≤ x` -/

private theorem lintegral_norm_term_mul_cpow_div_ascPochhammer_ne_top {a : ℕ → ℂ} {j : ℕ}
    (hj : 1 ≤ j) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (ha : LSeriesSummable a (c : ℂ)) :
    ∑' n : ℕ, ∫⁻ t : ℝ, ‖LSeries.term a ((c : ℂ) + t * I) n *
      ((x : ℂ) ^ ((c : ℂ) + t * I + j) /
        (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I))‖ₑ ≠ ⊤ := by
  have hcne : ∀ k : ℕ, k ≤ j → c ≠ -(k : ℝ) :=
    fun k _ ↦ ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hk := integrable_cpow_add_natCast_div_ascPochhammer hj hx hcne
  set I0 : ENNReal := ∫⁻ t : ℝ,
    ‖(x : ℂ) ^ ((c : ℂ) + t * I + j) / (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)‖ₑ
  have hI0 : I0 < ⊤ := hk.hasFiniteIntegral
  have hstep : ∀ n : ℕ, ∫⁻ t : ℝ, ‖LSeries.term a ((c : ℂ) + t * I) n *
      ((x : ℂ) ^ ((c : ℂ) + t * I + j) /
        (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I))‖ₑ ≤
      ‖LSeries.term a (c : ℂ) n‖ₑ * I0 := fun n ↦ by
    have hle : ∀ t : ℝ, ‖LSeries.term a ((c : ℂ) + t * I) n *
        ((x : ℂ) ^ ((c : ℂ) + t * I + j) /
          (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I))‖ₑ ≤
        ‖LSeries.term a (c : ℂ) n‖ₑ *
          ‖(x : ℂ) ^ ((c : ℂ) + t * I + j) /
            (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)‖ₑ := fun t ↦ by
      rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
      exact LSeries.norm_term_le_of_re_le_re a (by simp) n
    exact (lintegral_mono hle).trans_eq (lintegral_const_mul'' _ hk.aestronglyMeasurable.eNorm)
  refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hstep) ?_)
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ hI0
  have hfin : ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ₑ =
      ENNReal.ofReal (∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖) := by
    simp_rw [← ofReal_norm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) ha.norm).symm
  rw [hfin]
  exact ENNReal.ofReal_lt_top

private theorem term_mul_cpow_div_ascPochhammer_eval {a : ℕ → ℂ} {j : ℕ} (hj : 1 ≤ j)
    {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (n : ℕ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries.term a ((c : ℂ) + t * I) n *
          ((x : ℂ) ^ ((c : ℂ) + t * I + j) /
            (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) =
      if 1 ≤ n ∧ (n : ℝ) ≤ x then ((x - n) ^ j / (j.factorial : ℝ)) • a n else 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hrew : ∀ t : ℝ, LSeries.term a ((c : ℂ) + t * I) n *
      ((x : ℂ) ^ ((c : ℂ) + t * I + j) / (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) =
      (a n * (x : ℂ) ^ j) * (((x / n : ℝ) : ℂ) ^ ((c : ℂ) + t * I) /
        (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) := fun t ↦ by
    rw [LSeries.term_of_ne_zero hn0, cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_natCast,
      ofReal_div, div_ofReal_cpow hnpos.le, ofReal_natCast]
    ring
  simp_rw [hrew]
  rw [integral_const_mul, integral_cpow_div_ascPochhammer j hj hc (div_nonneg hx.le hnpos.le)]
  have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hxn : x / n ≠ 0 := div_ne_zero hx.ne' hnpos.ne'
  simp only [hxn, ↓reduceIte, hn1, true_and]
  have hcancel : ∀ z : ℂ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (a n * (x : ℂ) ^ j * (((2 * Real.pi : ℝ) : ℂ) * z)) = a n * (x : ℂ) ^ j * z := fun z ↦ by
    field_simp [hπ]
  rw [hcancel]
  by_cases hnx : (n : ℝ) ≤ x
  · have hnn : 0 ≤ 1 - (x / n)⁻¹ := by
      rw [inv_div, sub_nonneg, div_le_one hx]
      exact hnx
    simp only [hnx, ↓reduceIte]
    rw [max_eq_left hnn, Complex.real_smul]
    push_cast
    rw [inv_div, ← mul_div_assoc, mul_assoc (a n), ← mul_pow, mul_sub, mul_one,
      mul_div_cancel₀ _ (ofReal_ne_zero.mpr hx.ne')]
    ring
  · have hle : 1 - (x / n)⁻¹ ≤ 0 := by
      rw [inv_div, sub_nonpos, one_le_div hx]
      exact (not_le.mp hnx).le
    simp only [hnx, ↓reduceIte]
    rw [max_eq_right hle, zero_pow (by omega), zero_div, ofReal_zero, mul_zero]

private theorem inv_mul_integral_LSeries_mul_cpow_div_ascPochhammer_of_nonneg
    {a : ℕ → ℂ} {j : ℕ} (hj : 1 ≤ j) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    (ha : LSeriesSummable a (c : ℂ)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I + j) /
          (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) =
      iteratedPerronSum a j x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · have hzero : ∀ t : ℝ, LSeries a ((c : ℂ) + t * I) * ((0 : ℝ) : ℂ) ^ ((c : ℂ) + t * I + j) /
        (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) = 0 := fun t ↦ by
      have hne : (c : ℂ) + t * I + j ≠ 0 := ne_zero_of_re_pos (by
        simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, natCast_re]
        positivity)
      rw [ofReal_zero, zero_cpow hne, mul_zero, zero_div]
    simp_rw [hzero]
    rw [integral_zero, mul_zero, iteratedPerronSum_eq_weighted_sum]
    simp
  have hcne : ∀ k : ℕ, k ≤ j → c ≠ -(k : ℝ) :=
    fun k _ ↦ ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hcont : Continuous fun t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + t * I + j) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) :=
    (Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hxpos.ne'))).div
      (continuous_ascPochhammer_eval_vertical (j + 1) c) (ascPochhammer_eval_add_mul_I_ne_zero hcne)
  have htsum : ∀ t : ℝ, LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I + j) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) =
      ∑' n : ℕ, LSeries.term a ((c : ℂ) + t * I) n *
        ((x : ℂ) ^ ((c : ℂ) + t * I + j) /
          (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) := fun t ↦ by
    rw [mul_div_assoc, LSeries, ← tsum_mul_right]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun t : ℝ ↦ LSeries.term a ((c : ℂ) + t * I) n *
      ((x : ℂ) ^ ((c : ℂ) + t * I + j) /
        (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I))) := fun n ↦
    ((TauCeti.LSeries.continuous_term_vertical a (c : ℂ) n).mul hcont).aestronglyMeasurable
  simp_rw [htsum]
  rw [MeasureTheory.integral_tsum hmeas
      (lintegral_norm_term_mul_cpow_div_ascPochhammer_ne_top hj hc hxpos.le ha),
    ← tsum_mul_left]
  simp_rw [term_mul_cpow_div_ascPochhammer_eval hj hc hxpos]
  rw [iteratedPerronSum_eq_weighted_sum, tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
    have hnx' : (n : ℝ) ≤ x := (Nat.le_floor_iff' (by omega)).mp hnx
    simp [hn1, hnx']
  · intro n hn
    simp only [Finset.mem_Icc, not_and, not_le] at hn
    split_ifs with h
    · exact False.elim (((Nat.floor_lt' (by omega)).mp (hn h.1)).not_ge h.2)
    · rfl

/-! ### Vanishing for `x < 0` via vertical averaging of `LSeries` -/

private theorem norm_ascPochhammer_eval_le_pow {j : ℕ} {c t : ℝ} (hc : 0 < c) (ht : t ≤ 0) :
    ‖(ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)‖ ≤ (c + (-t) + j) ^ (j + 1) := by
  have ht0 : 0 ≤ -t := by linarith
  have hnorm : ‖(c : ℂ) + t * I‖ ≤ c + (-t) := by
    calc ‖(c : ℂ) + t * I‖ ≤ ‖(c : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = c + (-t) := by
          rw [norm_real, Real.norm_eq_abs, abs_of_pos hc, norm_mul, norm_real, Real.norm_eq_abs,
            norm_I, mul_one, abs_of_nonpos ht]
  have hreal : ∀ n : ℕ, n ≤ j + 1 →
      (ascPochhammer ℝ n).eval (c + (-t)) ≤ (c + (-t) + j) ^ n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [ascPochhammer_succ_eval, pow_succ]
      refine mul_le_mul (ih (by omega)) ?_ (by positivity) (by positivity)
      have : (n : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp hn
      linarith
  exact (norm_ascPochhammer_eval_le_of_norm_le (j + 1) hnorm).trans (hreal (j + 1) le_rfl)

private theorem exists_norm_ascPochhammer_le_norm_cpow_of_neg {j : ℕ} {c x : ℝ}
    (hc : 0 < c) (hx : x < 0) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t ≤ -T₀,
      ‖(ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)‖ ≤
        ‖(x : ℂ) ^ ((c : ℂ) + t * I + j)‖ := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne
  have harg : (x : ℂ).arg = Real.pi := Complex.arg_ofReal_of_neg hx
  have hxpos : 0 < |x| ^ (c + j) := Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) _
  have hpow : ∀ t : ℝ, ‖(x : ℂ) ^ ((c : ℂ) + t * I + j)‖ =
      |x| ^ (c + j) * Real.exp (-(Real.pi * t)) := fun t ↦ by
    rw [norm_cpow_of_ne_zero hx0, harg, norm_real, Real.norm_eq_abs]
    simp [Real.exp_neg, div_eq_mul_inv]
  have hlim : Tendsto (fun u : ℝ ↦ ((c + u + j) ^ (j + 1) / |x| ^ (c + j)) *
      Real.exp (-(Real.pi * u))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (j + 1)
    have h2 : Tendsto (fun u : ℝ ↦ Real.pi * u) atTop atTop :=
      tendsto_id.const_mul_atTop Real.pi_pos
    have h3 := (h1.comp h2).const_mul ((2 / Real.pi) ^ (j + 1) / |x| ^ (c + j))
    rw [mul_zero] at h3
    refine squeeze_zero' ?_ ?_ h3
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      positivity
    · filter_upwards [eventually_ge_atTop (c + j)] with u hu
      have hcu : c + u + j ≤ 2 * u := by linarith
      have hcu0 : 0 ≤ c + u + j := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hpowle : (c + u + j) ^ (j + 1) ≤ (2 * u) ^ (j + 1) := pow_le_pow_left₀ hcu0 hcu _
      calc (c + u + j) ^ (j + 1) / |x| ^ (c + j) * Real.exp (-(Real.pi * u))
          ≤ (2 * u) ^ (j + 1) / |x| ^ (c + j) * Real.exp (-(Real.pi * u)) := by gcongr
        _ = (2 / Real.pi) ^ (j + 1) / |x| ^ (c + j) *
            ((Real.pi * u) ^ (j + 1) * Real.exp (-(Real.pi * u))) := by
            rw [div_pow, mul_pow, mul_pow]
            field_simp [Real.pi_ne_zero, hxpos.ne']
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max T₀ 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have htT : max T₀ 0 ≤ -t := by linarith
  have hlt1 := hT₀ (-t) ((le_max_left T₀ 0).trans htT)
  have hexp := Real.exp_pos (Real.pi * (-t))
  rw [Real.exp_neg] at hlt1
  have hmul := (mul_lt_mul_of_pos_right hlt1 (mul_pos hxpos hexp)).le
  have hsimp : (c + (-t) + j) ^ (j + 1) / |x| ^ (c + j) * (Real.exp (Real.pi * (-t)))⁻¹ *
      (|x| ^ (c + j) * Real.exp (Real.pi * (-t))) = (c + (-t) + j) ^ (j + 1) := by
    field_simp [hxpos.ne', hexp.ne']
  have h1 : (c + (-t) + j) ^ (j + 1) ≤ |x| ^ (c + j) * Real.exp (-(Real.pi * t)) := by
    have h2 : (c + (-t) + j) ^ (j + 1) ≤ |x| ^ (c + j) * Real.exp (Real.pi * (-t)) := by linarith
    simpa only [mul_neg] using h2
  rw [hpow t]
  exact (norm_ascPochhammer_eval_le_pow hc (by linarith [le_max_right T₀ 0])).trans h1

private theorem integrableOn_LSeries_Iic_of_integrable_neg {a : ℕ → ℂ} {j : ℕ} {c x : ℝ}
    (hc : 0 < c) (hx : x < 0)
    (hint : Integrable fun t : ℝ ↦ LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I + j) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ IntegrableOn (fun t : ℝ ↦ LSeries a ((c : ℂ) + t * I)) (Iic (-T₀)) := by
  obtain ⟨T₀, hT₀, hbound⟩ := exists_norm_ascPochhammer_le_norm_cpow_of_neg (j := j) hc hx
  refine ⟨T₀, hT₀, (hint.norm.integrableOn (s := Iic (-T₀))).mono'
    (TauCeti.LSeries.continuous_vertical a (c : ℂ)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iic fun t ht ↦ ?_)⟩
  have hden_pos : 0 < ‖(ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)‖ :=
    norm_pos_iff.mpr (ascPochhammer_eval_add_mul_I_ne_zero
      (fun k _ ↦ ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) k])) t)
  rw [norm_div, norm_mul, le_div_iff₀ hden_pos]
  exact mul_le_mul_of_nonneg_left (hbound t (mem_Iic.mp ht)) (norm_nonneg _)

private theorem norm_integral_exp_mul_I_le {r : ℝ} (hr : r ≠ 0) (u v : ℝ) :
    ‖∫ t in u..v, Complex.exp ((r : ℂ) * I * (t : ℂ))‖ ≤ 2 / |r| := by
  have hrI : (r : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr) I_ne_zero
  have hderiv : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ Complex.exp ((r : ℂ) * I * (y : ℂ)) /
      ((r : ℂ) * I)) (Complex.exp ((r : ℂ) * I * (t : ℂ))) t := fun t ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ (r : ℂ) * I * (y : ℂ)) ((r : ℂ) * I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((r : ℂ) * I)
    exact (h1.cexp.div_const ((r : ℂ) * I)).congr_deriv (mul_div_cancel_right₀ _ hrI)
  have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp ((r : ℂ) * I * (t : ℂ))) volume u v :=
    (Continuous.cexp (continuous_const.mul continuous_ofReal)).intervalIntegrable u v
  rw [_root_.intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint, ← sub_div,
    norm_div, norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg r)
  have hnorm (y : ℝ) : ‖Complex.exp ((r : ℂ) * I * (y : ℂ))‖ = 1 := by
    rw [norm_exp]
    simp
  calc ‖Complex.exp ((r : ℂ) * I * (v : ℂ)) - Complex.exp ((r : ℂ) * I * (u : ℂ))‖
      ≤ ‖Complex.exp ((r : ℂ) * I * (v : ℂ))‖ + ‖Complex.exp ((r : ℂ) * I * (u : ℂ))‖ :=
        norm_sub_le _ _
    _ = 2 := by rw [hnorm, hnorm]; norm_num

private theorem offDiag_average_tendsto_zero {a : ℕ → ℂ} {c T₀ : ℝ} {M N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun T : ℝ ↦ (T : ℂ)⁻¹ * ∫ t in (-T₀ - T)..(-T₀),
      ∑ n ∈ (Finset.Icc 1 M).erase N,
        (N : ℂ) ^ ((c : ℂ) + t * I) * LSeries.term a ((c : ℂ) + t * I) n) atTop (𝓝 0) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set B : ℝ := ∑ n ∈ (Finset.Icc 1 M).erase N,
    ‖a n‖ * ((N : ℝ) / n) ^ c * (2 / |Real.log ((N : ℝ) / n)|)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have htop : Tendsto (fun T : ℝ ↦ B / T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul B)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htop
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hT, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hT.le
  rw [_root_.intervalIntegral.integral_finsetSum]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    have hn_ne : n ≠ N := (Finset.mem_erase.mp hn).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_erase.mp hn).2).1
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hdiv_pos : 0 < (N : ℝ) / n := div_pos hNpos hnpos
    have hdiv_ne : (N : ℝ) / n ≠ 1 := fun h ↦
      hn_ne (by exact_mod_cast ((div_eq_one_iff_eq hnpos.ne').mp h).symm)
    have hlog_ne : Real.log ((N : ℝ) / n) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hdiv_pos hdiv_ne
    have hterm : ∀ t : ℝ, (N : ℂ) ^ ((c : ℂ) + t * I) * LSeries.term a ((c : ℂ) + t * I) n =
        (a n * (((N : ℝ) / n : ℝ) : ℂ) ^ (c : ℂ)) *
          Complex.exp ((Real.log ((N : ℝ) / n) : ℂ) * I * (t : ℂ)) := fun t ↦ by
      rw [LSeries.term_of_ne_zero (by omega),
        show (N : ℂ) ^ ((c : ℂ) + t * I) * (a n / (n : ℂ) ^ ((c : ℂ) + t * I)) =
          a n * (((N : ℝ) : ℂ) ^ ((c : ℂ) + t * I) / ((n : ℝ) : ℂ) ^ ((c : ℂ) + t * I)) by
          push_cast; ring,
        ← div_ofReal_cpow hnpos.le, ← ofReal_div,
        cpow_add _ _ (ofReal_ne_zero.mpr hdiv_pos.ne'), ← mul_assoc]
      congr 1
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hdiv_pos.ne'), ofReal_log hdiv_pos.le]
      congr 1
      ring
    simp_rw [hterm]
    rw [_root_.intervalIntegral.integral_const_mul, norm_mul, norm_mul,
      norm_cpow_eq_rpow_re_of_pos hdiv_pos, ofReal_re]
    exact mul_le_mul_of_nonneg_left (norm_integral_exp_mul_I_le hlog_ne _ _) (by positivity)
  · intro n _
    exact ((Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).mul
      (TauCeti.LSeries.continuous_term_vertical a (c : ℂ) n)).intervalIntegrable _ _

private theorem norm_LSeries_sub_partialSum_le {a : ℕ → ℂ} {c : ℝ}
    (ha : LSeriesSummable a (c : ℂ)) (M : ℕ) (t : ℝ) :
    ‖LSeries a ((c : ℂ) + t * I) - ∑ n ∈ Finset.Icc 1 M, LSeries.term a ((c : ℂ) + t * I) n‖ ≤
      (∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖) -
        ∑ n ∈ Finset.range (M + 1), ‖LSeries.term a (c : ℂ) n‖ := by
  have hst : LSeriesSummable a ((c : ℂ) + t * I) :=
    (LSeriesSummable_iff_of_re_eq_re (by simp)).mpr ha
  have h0 : ∑ n ∈ Finset.range (M + 1), LSeries.term a ((c : ℂ) + t * I) n =
      ∑ n ∈ Finset.Icc 1 M, LSeries.term a ((c : ℂ) + t * I) n := by
    have hset : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M),
      LSeries.term_zero, zero_add, hset]
  have hsub : LSeries a ((c : ℂ) + t * I) -
      ∑ n ∈ Finset.Icc 1 M, LSeries.term a ((c : ℂ) + t * I) n =
      ∑' k : ℕ, LSeries.term a ((c : ℂ) + t * I) (k + (M + 1)) := by
    rw [← h0, LSeries, ← hst.sum_add_tsum_nat_add (M + 1), add_sub_cancel_left]
  rw [hsub, ← eq_sub_of_add_eq' (ha.norm.sum_add_tsum_nat_add (M + 1))]
  exact (norm_tsum_le_tsum_norm (hst.norm.comp_injective (add_left_injective (M + 1)))).trans
    ((hst.norm.comp_injective (add_left_injective (M + 1))).tsum_le_tsum
      (fun k ↦ LSeries.norm_term_le_of_re_le_re a (by simp) (k + (M + 1)))
      (ha.norm.comp_injective (add_left_injective (M + 1))))

private theorem LSeries_diag_average_decomp {a : ℕ → ℂ} {c T₀ T : ℝ} {M N : ℕ}
    (hN : 1 ≤ N) (hNM : N ≤ M) (hT : 0 < T) :
    a N = ((T : ℂ)⁻¹ * ∫ t in (-T₀ - T)..(-T₀),
          (N : ℂ) ^ ((c : ℂ) + t * I) * LSeries a ((c : ℂ) + t * I)) -
        ((T : ℂ)⁻¹ * ∫ t in (-T₀ - T)..(-T₀), (N : ℂ) ^ ((c : ℂ) + t * I) *
          (LSeries a ((c : ℂ) + t * I) -
            ∑ n ∈ Finset.Icc 1 M, LSeries.term a ((c : ℂ) + t * I) n)) -
        ((T : ℂ)⁻¹ * ∫ t in (-T₀ - T)..(-T₀), ∑ n ∈ (Finset.Icc 1 M).erase N,
          (N : ℂ) ^ ((c : ℂ) + t * I) * LSeries.term a ((c : ℂ) + t * I) n) := by
  have hNmem : N ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hN, hNM⟩
  have hdiag : (T : ℂ)⁻¹ * ∫ _t in (-T₀ - T)..(-T₀), a N = a N := by
    rw [_root_.intervalIntegral.integral_const, Complex.real_smul,
      show -T₀ - (-T₀ - T) = T by ring, ← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr hT.ne'),
      one_mul]
  have hpt : ∀ t : ℝ, a N = (N : ℂ) ^ ((c : ℂ) + t * I) * LSeries a ((c : ℂ) + t * I) -
      (N : ℂ) ^ ((c : ℂ) + t * I) * (LSeries a ((c : ℂ) + t * I) -
        ∑ n ∈ Finset.Icc 1 M, LSeries.term a ((c : ℂ) + t * I) n) -
      ∑ n ∈ (Finset.Icc 1 M).erase N,
        (N : ℂ) ^ ((c : ℂ) + t * I) * LSeries.term a ((c : ℂ) + t * I) n := fun t ↦ by
    rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ hNmem, LSeries.term_of_ne_zero (by omega),
      mul_sub, mul_add,
      mul_div_cancel₀ _ (cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega))))]
    ring
  have hI1 : IntervalIntegrable (fun t : ℝ ↦ (N : ℂ) ^ ((c : ℂ) + t * I) *
      LSeries a ((c : ℂ) + t * I)) volume (-T₀ - T) (-T₀) :=
    ((Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).mul
      (TauCeti.LSeries.continuous_vertical a (c : ℂ))).intervalIntegrable _ _
  have hsum_int : ∀ S : Finset ℕ, IntervalIntegrable
      (fun t : ℝ ↦ ∑ n ∈ S, (N : ℂ) ^ ((c : ℂ) + t * I) * LSeries.term a ((c : ℂ) + t * I) n)
      volume (-T₀ - T) (-T₀) := fun S ↦ by
    have h := IntervalIntegrable.sum (μ := volume)
      (f := fun n (t : ℝ) ↦ (N : ℂ) ^ ((c : ℂ) + t * I) * LSeries.term a ((c : ℂ) + t * I) n)
      S fun n _ ↦
        ((Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).mul
          (TauCeti.LSeries.continuous_term_vertical a (c : ℂ) n)).intervalIntegrable (-T₀ - T) (-T₀)
    have heq : (∑ i ∈ S, fun t : ℝ ↦
        (N : ℂ) ^ ((c : ℂ) + t * I) * LSeries.term a ((c : ℂ) + t * I) i) =
        fun t : ℝ ↦ ∑ n ∈ S, (N : ℂ) ^ ((c : ℂ) + t * I) * LSeries.term a ((c : ℂ) + t * I) n :=
      funext fun t ↦ Finset.sum_apply t S _
    exact heq ▸ h
  have hI2 : IntervalIntegrable (fun t : ℝ ↦ (N : ℂ) ^ ((c : ℂ) + t * I) *
      (LSeries a ((c : ℂ) + t * I) -
        ∑ n ∈ Finset.Icc 1 M, LSeries.term a ((c : ℂ) + t * I) n)) volume (-T₀ - T) (-T₀) := by
    convert hI1.sub (hsum_int (Finset.Icc 1 M)) using 1
    ext t
    rw [mul_sub, Finset.mul_sum]
  rw [← hdiag]
  conv_lhs =>
    rw [_root_.intervalIntegral.integral_congr fun t _ ↦ hpt t]
  rw [_root_.intervalIntegral.integral_sub (hI1.sub hI2) (hsum_int _),
    _root_.intervalIntegral.integral_sub hI1 hI2, mul_sub, mul_sub]

private theorem norm_LSeries_weighted_average_le {a : ℕ → ℂ} {c T₀ T : ℝ} {N : ℕ}
    (hint : IntegrableOn (fun t : ℝ ↦ LSeries a ((c : ℂ) + t * I)) (Iic (-T₀)))
    (hN : 1 ≤ N) (hT : 0 < T) :
    ‖(T : ℂ)⁻¹ * ∫ t in (-T₀ - T)..(-T₀),
        (N : ℂ) ^ ((c : ℂ) + t * I) * LSeries a ((c : ℂ) + t * I)‖ ≤
      (N : ℝ) ^ c * (∫ t in Iic (-T₀), ‖LSeries a ((c : ℂ) + t * I)‖) / T := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hT, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hT.le
  rw [_root_.intervalIntegral.integral_of_le (by linarith)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpoint : ∀ t : ℝ, ‖(N : ℂ) ^ ((c : ℂ) + t * I) * LSeries a ((c : ℂ) + t * I)‖ =
      (N : ℝ) ^ c * ‖LSeries a ((c : ℂ) + t * I)‖ := fun t ↦ by
    rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hNpos]
    simp
  simp_rw [hpoint, integral_const_mul]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hint.norm ?_ ?_)
    (Real.rpow_nonneg hNpos.le c)
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · exact Eventually.of_forall fun _ ht ↦ ht.2

private theorem coeff_eq_zero_of_integrableOn_LSeries_Iic {a : ℕ → ℂ} {c T₀ : ℝ}
    (ha : LSeriesSummable a (c : ℂ))
    (hint : IntegrableOn (fun t : ℝ ↦ LSeries a ((c : ℂ) + t * I)) (Iic (-T₀)))
    {N : ℕ} (hN : 1 ≤ N) : a N = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  have hNc : 0 < (N : ℝ) ^ c := Real.rpow_pos_of_pos hNpos c
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp ha.norm.hasSum.tendsto_sum_nat)
    (ε / (3 * (N : ℝ) ^ c)) (by positivity)
  set M : ℕ := max M₀ N
  have htail_bound : ∀ t : ℝ, ‖LSeries a ((c : ℂ) + t * I) -
      ∑ n ∈ Finset.Icc 1 M, LSeries.term a ((c : ℂ) + t * I) n‖ ≤
      ε / (3 * (N : ℝ) ^ c) := fun t ↦ by
    have hrem := eq_sub_of_add_eq' (ha.norm.sum_add_tsum_nat_add (M + 1))
    have hdist := hM₀ (M + 1) (by omega)
    rw [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (by rw [← hrem]; exact tsum_nonneg fun _ ↦ norm_nonneg _)] at hdist
    exact (norm_LSeries_sub_partialSum_le ha M t).trans hdist.le
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp
    (offDiag_average_tendsto_zero (a := a) (c := c) (T₀ := T₀) (M := M) hN) (ε / 3) (by positivity)
  set Iint : ℝ := ∫ t in Iic (-T₀), ‖LSeries a ((c : ℂ) + t * I)‖
  set T : ℝ := max (max T₁ 1) (3 * (N : ℝ) ^ c * Iint / ε + 1)
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right T₁ 1).trans (le_max_left _ _))
  have hT_off : ‖(T : ℂ)⁻¹ * ∫ t in (-T₀ - T)..(-T₀), ∑ n ∈ (Finset.Icc 1 M).erase N,
      (N : ℂ) ^ ((c : ℂ) + t * I) * LSeries.term a ((c : ℂ) + t * I) n‖ ≤ ε / 3 := by
    simpa [dist_zero_right] using (hT₁ T ((le_max_left T₁ 1).trans (le_max_left _ _))).le
  have hT_tot : ‖(T : ℂ)⁻¹ * ∫ t in (-T₀ - T)..(-T₀),
      (N : ℂ) ^ ((c : ℂ) + t * I) * LSeries a ((c : ℂ) + t * I)‖ ≤ ε / 3 := by
    refine (norm_LSeries_weighted_average_le hint hN hT0).trans ?_
    rw [div_le_iff₀ hT0]
    have hTbig : 3 * (N : ℝ) ^ c * Iint / ε < T :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [div_lt_iff₀ hε] at hTbig
    linarith
  have hT_tail : ‖(T : ℂ)⁻¹ * ∫ t in (-T₀ - T)..(-T₀), (N : ℂ) ^ ((c : ℂ) + t * I) *
      (LSeries a ((c : ℂ) + t * I) -
        ∑ n ∈ Finset.Icc 1 M, LSeries.term a ((c : ℂ) + t * I) n)‖ ≤ ε / 3 := by
    rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hT0, inv_mul_eq_div,
      div_le_iff₀ hT0]
    have hb := _root_.intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -T₀ - T) (b := -T₀) (C := ε / 3)
      (f := fun t : ℝ ↦ (N : ℂ) ^ ((c : ℂ) + t * I) * (LSeries a ((c : ℂ) + t * I) -
        ∑ n ∈ Finset.Icc 1 M, LSeries.term a ((c : ℂ) + t * I) n)) fun t _ ↦ by
      rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hNpos, add_re, ofReal_re,
        mul_I_re, ofReal_im, neg_zero, add_zero]
      exact (mul_le_mul_of_nonneg_left (htail_bound t) hNc.le).trans_eq (by field_simp [hNc.ne'])
    have hlen : |-T₀ - (-T₀ - T)| = T := by
      rw [show -T₀ - (-T₀ - T) = T by ring, abs_of_pos hT0]
    rwa [hlen] at hb
  rw [LSeries_diag_average_decomp (a := a) (c := c) (T₀ := T₀) hN (le_max_right M₀ N) hT0]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  linarith

private theorem inv_mul_integral_LSeries_mul_cpow_div_ascPochhammer_of_neg
    {a : ℕ → ℂ} {j : ℕ} {c x : ℝ} (hc : 0 < c) (hx : x < 0) (ha : LSeriesSummable a (c : ℂ)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I + j) /
          (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) =
      iteratedPerronSum a j x := by
  rw [iteratedPerronSum_eq_weighted_sum, Nat.floor_of_nonpos hx.le]
  simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty]
  by_cases hint : Integrable fun t : ℝ ↦ LSeries a ((c : ℂ) + t * I) *
      (x : ℂ) ^ ((c : ℂ) + t * I + j) / (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)
  · obtain ⟨T₀, _, hIic⟩ := integrableOn_LSeries_Iic_of_integrable_neg hc hx hint
    have hL : ∀ t : ℝ, LSeries a ((c : ℂ) + t * I) = 0 := fun t ↦ by
      have hterm : ∀ n : ℕ, LSeries.term a ((c : ℂ) + t * I) n = 0 := fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · rw [LSeries.term_of_ne_zero hn0,
            coeff_eq_zero_of_integrableOn_LSeries_Iic ha hIic (Nat.one_le_iff_ne_zero.mpr hn0),
            zero_div]
      simp_rw [LSeries, hterm, tsum_zero]
    simp [hL]
  · rw [integral_undef hint, mul_zero]

/-! ### Landau's iterated Perron identity -/

/-- **Landau's iterated Perron identity** (`TauCeti.iteratedPerronSum` form): for `1 ≤ j`,
`0 < c`, `LSeriesSummable a (c : ℂ)`, and any real `x`,
`(2π)⁻¹ ∫ t : ℝ, LSeries a (c + it) * x ^ (c + it + j) / (ascPochhammer ℂ (j + 1)).eval (c + it)`
equals `TauCeti.iteratedPerronSum a j x`. -/
theorem inv_mul_integral_LSeries_mul_cpow_div_ascPochhammer_eq_iteratedPerronSum
    {a : ℕ → ℂ} {j : ℕ} (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) (x : ℝ)
    (ha : LSeriesSummable a (c : ℂ)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I + j) /
          (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) =
      iteratedPerronSum a j x := by
  rcases le_or_gt 0 x with hx | hx
  · exact inv_mul_integral_LSeries_mul_cpow_div_ascPochhammer_of_nonneg hj hc hx ha
  · exact inv_mul_integral_LSeries_mul_cpow_div_ascPochhammer_of_neg hc hx ha

/-- **Landau's iterated Perron identity** (weighted-sum form): for `1 ≤ j`, `0 < c`,
`LSeriesSummable a (c : ℂ)`, and any real `x`,
`(2π)⁻¹ ∫ t : ℝ, LSeries a (c + it) * x ^ (c + it + j) / (ascPochhammer ℂ (j + 1)).eval (c + it)`
equals `(j!)⁻¹ ∑_{1 ≤ n ≤ x} a n * (x - n) ^ j`. -/
theorem inv_mul_integral_LSeries_mul_cpow_div_ascPochhammer
    {a : ℕ → ℂ} {j : ℕ} (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) (x : ℝ)
    (ha : LSeriesSummable a (c : ℂ)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I + j) /
          (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) =
      ((j.factorial : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x : ℂ) - n) ^ j := by
  rw [inv_mul_integral_LSeries_mul_cpow_div_ascPochhammer_eq_iteratedPerronSum hj hc x ha,
    iteratedPerronSum_eq_weighted_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.real_smul]
  push_cast
  ring

/-- **Landau's iterated Perron identity** (Cauchy single-integral form): for `j : ℕ`, `0 < c`,
`LSeriesSummable a (c : ℂ)`, and any real `x`, the order-`(j + 1)` Landau contour integral equals
`∫ y in 0..x, ((x - y) ^ j / j!) • iteratedPerronSum a 0 y`. -/
theorem inv_mul_integral_LSeries_mul_cpow_div_ascPochhammer_eq_integral
    {a : ℕ → ℂ} (j : ℕ) {c : ℝ} (hc : 0 < c) (x : ℝ)
    (ha : LSeriesSummable a (c : ℂ)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I + ((j + 1 : ℕ) : ℂ)) /
          (ascPochhammer ℂ (j + 2)).eval ((c : ℂ) + t * I) =
      ∫ y in (0 : ℝ)..x, ((x - y) ^ j / (j.factorial : ℝ)) • iteratedPerronSum a 0 y := by
  rw [inv_mul_integral_LSeries_mul_cpow_div_ascPochhammer_eq_iteratedPerronSum
    (Nat.succ_le_succ (Nat.zero_le j)) hc x ha, iteratedPerronSum_succ_eq_integral]

end TauCeti
