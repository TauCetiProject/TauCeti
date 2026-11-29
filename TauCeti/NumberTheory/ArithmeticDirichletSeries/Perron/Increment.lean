/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.VonMangoldt

/-!
# Variation of the truncated Perron integral

At a fixed height, differentiation in the cutoff cancels the Perron denominator. On the
vertical line the remaining integral of a complex power oscillates at frequency `log x`.
For von Mangoldt coefficients this gives a bound for moving the cutoff from a half-integer to a
nearby real argument, without moving the contour or changing the height. This complements the
sharp Perron truncation argument of Davenport, *Multiplicative Number Theory*, 3rd ed., §17.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Real ArithmeticFunction

namespace TauCeti

private theorem hasDerivAt_perronIntegrand {x c : ℝ} (hx : x ≠ 0) (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun y ↦ perronIntegrand y c t)
      ((x : ℂ) ^ ((c : ℂ) + t * I - 1)) x := by
  have hs : (c : ℂ) + t * I ≠ 0 := fun h ↦ hc (by simpa using congrArg Complex.re h)
  simp_rw [perronIntegrand_def]
  simpa [sub_add_cancel] using
    (hasDerivAt_ofReal_cpow_const' (r := (c : ℂ) + t * I - 1) hx
      (by rwa [ne_eq, sub_eq_neg_self]))

/-- The derivative in the cutoff cancels the denominator `s` of the Perron integrand. -/
theorem hasDerivAt_truncatedPerronKernel {x c : ℝ} (hx : 0 < x) (hc : c ≠ 0) (T : ℝ) :
    HasDerivAt (fun y ↦ truncatedPerronKernel y c T)
      (((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, (x : ℂ) ^ ((c : ℂ) + t * I - 1)) x := by
  let F' (y t : ℝ) := (y : ℂ) ^ ((c : ℂ) + t * I - 1)
  have hF' (y : ℝ) (hy : y ≠ 0) : Continuous (F' y) := by
    exact (continuous_iff_continuousAt.2 fun _ ↦ continuousAt_const_cpow (mod_cast hy)).comp
      ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := x / 2) (b := 2 * x)).exists_bound_of_continuousOn
    (f := fun y : ℝ ↦ y ^ (c - 1)) (fun y hy ↦
      (Real.continuousAt_rpow_const _ _
        (Or.inl ((half_pos hx).trans_le hy.1).ne')).continuousWithinAt)
  simp_rw [truncatedPerronKernel_def]
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t ↦ perronIntegrand y c t) (F' := F') (s := Icc (x / 2) (2 * x))
    (bound := fun _ ↦ M) (Icc_mem_nhds (by linarith)
      (by linarith)) ?_ (intervalIntegrable_perronIntegrand hx.ne' hc _ _)
    (hF' x hx.ne').aestronglyMeasurable ?_ (intervalIntegrable_const) ?_).2.const_mul _
  · filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (continuous_perronIntegrand (mem_Ioi.1 hy).ne' hc).aestronglyMeasurable
  · filter_upwards with t _ y hy
    have hy' : 0 < y := (half_pos hx).trans_le hy.1
    simpa [F', norm_cpow_eq_rpow_re_of_pos hy', Real.norm_of_nonneg (Real.rpow_nonneg hy'.le _)]
      using hM y hy
  · exact .of_forall fun t _ y hy ↦
      hasDerivAt_perronIntegrand ((half_pos hx).trans_le hy.1).ne' hc t

private theorem norm_integral_cpow_vertical_le {x c T : ℝ} (hx : 0 < x) :
    ‖∫ t in -T..T, (x : ℂ) ^ ((c : ℂ) + t * I - 1)‖ ≤ 2 * x ^ (c - 1) * |T| := by
  simpa [mul_assoc, mul_left_comm, ← two_mul, abs_mul] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := x ^ (c - 1))
      (f := fun t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + t * I - 1)) (a := -T) (b := T)
      (fun t _ ↦ by simp [norm_cpow_eq_rpow_re_of_pos hx]))

private theorem norm_integral_cpow_vertical_le_inv_log {x c T : ℝ} (hx : 0 < x) (hx₁ : x ≠ 1) :
    ‖∫ t in -T..T, (x : ℂ) ^ ((c : ℂ) + t * I - 1)‖ ≤ 2 * x ^ (c - 1) * |Real.log x|⁻¹ := by
  have hlog : Real.log x ≠ 0 := (Real.log_ne_zero_of_pos_of_ne_one hx hx₁)
  have hi : I * (Real.log x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hlog)
  have heq (t : ℝ) : (x : ℂ) ^ ((c : ℂ) + t * I - 1) =
      (x : ℂ) ^ ((c : ℂ) - 1) * cexp (I * (Real.log x : ℂ) * t) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← exp_add, ← ofReal_log hx.le]
    congr 1
    ring
  rw [intervalIntegral.integral_congr (fun t _ ↦ heq t), intervalIntegral.integral_const_mul,
    integral_exp_mul_complex hi, norm_mul, norm_div, norm_mul, norm_I, norm_real, one_mul,
    norm_cpow_eq_rpow_re_of_pos hx, sub_re, ofReal_re, one_re]
  have hunit (t : ℝ) : ‖cexp (I * (Real.log x : ℂ) * t)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [Real.norm_eq_abs, div_eq_mul_inv, ← mul_assoc, mul_comm 2]
  gcongr
  exact (norm_sub_le _ _).trans (by rw [hunit, hunit]; norm_num)

/-- A cutoff derivative bound from either the height or the oscillation frequency. The height
bound is available even when `x = 1`. -/
theorem norm_deriv_truncatedPerronKernel_le {x c T D : ℝ} (hx : 0 < x) (hc : c ≠ 0)
    (hD : |T| ≤ D ∨ 1 ≤ D * |Real.log x|) :
    ‖deriv (fun y ↦ truncatedPerronKernel y c T) x‖ ≤ x ^ (c - 1) * D := by
  have hInt : ‖∫ t in -T..T, (x : ℂ) ^ ((c : ℂ) + t * I - 1)‖ ≤ 2 * x ^ (c - 1) * D := by
    rcases hD with hT | hlog
    · exact (norm_integral_cpow_vertical_le hx).trans (by gcongr)
    · have hne : Real.log x ≠ 0 := fun h ↦ (not_le_of_gt zero_lt_one)
        (by simpa only [h, abs_zero, mul_zero] using hlog)
      have hx₁ : x ≠ 1 := fun h ↦ hne (h ▸ Real.log_one)
      exact (norm_integral_cpow_vertical_le_inv_log hx hx₁).trans
        (mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ (abs_pos.2 hne)).mpr hlog)
          (by positivity))
  rw [(hasDerivAt_truncatedPerronKernel hx hc T).deriv, norm_mul, norm_inv, norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * π)]
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < 2 * π)]
  have hpi : (2 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  have hpos : 0 ≤ x ^ (c - 1) * D := by
    nlinarith only [hInt, norm_nonneg (∫ t in -T..T, (x : ℂ) ^ ((c : ℂ) + t * I - 1))]
  calc _ ≤ 2 * x ^ (c - 1) * D := hInt
    _ = (x ^ (c - 1) * D) * 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpi hpos

/-- The norm of a differentiated Perron summand, bounded by a frequency or height budget. -/
private theorem norm_deriv_mul_truncatedPerronKernel_div_le {x c T D : ℝ} {n : ℕ} {a : ℂ}
    (hx : 0 < x) (hn : 0 < n) (hc : c ≠ 0)
    (hD : |T| ≤ D ∨ 1 ≤ D * |Real.log (x / n)|) :
    ‖deriv (fun y : ℝ ↦ a * truncatedPerronKernel (y / n) c T) x‖ ≤
      x ^ (c - 1) * (‖a‖ / (n : ℝ) ^ c) * D := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hK := hasDerivAt_truncatedPerronKernel (div_pos hx hn') hc T
  have hd := (hK.scomp x ((hasDerivAt_id x).div_const (n : ℝ))).const_mul a
  simp only [Function.comp_apply, id_eq] at hd
  rw [hd.deriv, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ← hK.deriv, one_div]
  calc _ ≤ ‖a‖ * ((n : ℝ)⁻¹ * ((x / n) ^ (c - 1) * D)) := by
          gcongr
          exact norm_deriv_truncatedPerronKernel_le (div_pos hx hn') hc hD
    _ = _ := by
      rw [Real.div_rpow hx.le hn'.le, Real.rpow_sub hn', Real.rpow_one]
      field_simp

private theorem cutoff_log_weight {x n d : ℝ} (hx : 0 < x) (hn : 0 < n) (hd : 0 < d)
    (hdist : d ≤ |x - n|) : 1 ≤ (1 + n / d) * |Real.log (x / n)| := by
  have hnz := hn.ne'
  have hxn := (div_pos hx hn)
  rcases le_or_gt x n with h | h
  · have hl := Real.log_le_sub_one_of_pos hxn
    have hs : d / n ≤ |Real.log (x / n)| := by
      rw [abs_of_nonpos (Real.log_nonpos hxn.le ((div_le_one hn).2 h))]
      rw [div_le_iff₀ hn]
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at hdist
      nlinarith [(div_mul_cancel₀ x hnz), mul_le_mul_of_nonneg_right hl hn.le]
    have := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 + n / d)
    have heq : (1 + n / d) * (d / n) = 1 + d / n := by field_simp; ring
    rw [heq] at this
    linarith [div_nonneg hd.le hn.le]
  · have hl := Real.one_sub_inv_le_log_of_pos hxn
    rw [inv_div] at hl
    have hs : d / (n + d) ≤ |Real.log (x / n)| := by
      rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hn).2 h.le))]
      refine le_trans ?_ hl
      rw [abs_of_nonneg (sub_nonneg.mpr h.le)] at hdist
      rw [le_sub_comm]
      have heq : 1 - d / (n + d) = n / (n + d) := by field_simp; ring
      rw [heq]
      exact div_le_div_of_nonneg_left hn.le (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 + n / d)
    have heq : (1 + n / d) * (d / (n + d)) = 1 := by field_simp; ring
    rwa [heq] at this

private theorem norm_perronSummand_sub_le {m n : ℕ} {x y c T D B : ℝ} {a : ℂ}
    (hm : 0 < m) (hn : 0 < n) (hc : c ≠ 0)
    (hx : x ∈ Icc (m : ℝ) (m + 1)) (hy : y ∈ Icc (m : ℝ) (m + 1))
    (hD : ∀ z ∈ Icc (m : ℝ) (m + 1), |T| ≤ D ∨ 1 ≤ D * |Real.log (z / n)|)
    (hB : ∀ z ∈ Icc (m : ℝ) (m + 1), z ^ (c - 1) ≤ B) (hD₀ : 0 ≤ D) :
    ‖a * truncatedPerronKernel (x / n) c T - a * truncatedPerronKernel (y / n) c T‖ ≤
      B * (‖a‖ / (n : ℝ) ^ c) * D * |x - y| := by
  have hdiff z (hz : z ∈ Icc (m : ℝ) (m + 1)) :
      DifferentiableAt ℝ (fun z : ℝ ↦ a * truncatedPerronKernel (z / n) c T) z := by
    have hz' : 0 < z := (Nat.cast_pos.2 hm).trans_le hz.1
    exact ((hasDerivAt_truncatedPerronKernel (div_pos hz' (Nat.cast_pos.2 hn)) hc T).scomp z
      ((hasDerivAt_id z).div_const (n : ℝ))).differentiableAt.const_mul a
  refine (convex_Icc (m : ℝ) (m + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz ↦ (hdiff z hz).hasDerivAt.hasDerivWithinAt) (fun z hz ↦ ?_) hy hx
  exact (norm_deriv_mul_truncatedPerronKernel_div_le ((Nat.cast_pos.2 hm).trans_le hz.1) hn hc
    (hD z hz)).trans (by gcongr; exact hB z hz)

private theorem summable_mul_truncatedPerronKernel_div {f : ℕ → ℂ} {x c T : ℝ}
    (hx : 0 < x) (hc : 0 < c) (hf : LSeriesSummable f (c : ℂ)) :
    Summable (fun n : ℕ ↦ f n * truncatedPerronKernel (x / n) c T) := by
  refine .of_norm (.of_nonneg_of_le (fun n ↦ norm_nonneg _) ?_
    (hf.norm.mul_left ((2 * π)⁻¹ * (x ^ c / c * |T - -T|))))
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hnorm : ∀ t, ‖perronIntegrand (x / n) c t‖ ≤ (x / n) ^ c / c := by
    intro t
    rw [norm_perronIntegrand (div_pos hx hn')]
    gcongr
    exact (Real.sqrt_sq hc.le).ge.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t]))
  calc
    _ ≤ ‖f n‖ * ((2 * π)⁻¹ * ((x / n) ^ c / c * |T - -T|)) := by
      rw [truncatedPerronKernel_def, norm_mul, norm_mul, norm_inv, norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 * π)]
      gcongr
      exact intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ ↦ hnorm t)
    _ = _ := by
      rw [LSeries.term_of_ne_zero hn.ne', norm_div, norm_natCast_cpow_of_pos hn, ofReal_re,
        Real.div_rpow hx.le hn'.le]
      ring

private theorem sum_inv_distance_le {m : ℕ} (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ≤ 2 * (m + 1) ∧ n ≠ m ∧ n ≠ m + 1) :
    (∑ n ∈ s, ((m - n : ℕ) + (n - (m + 1) : ℕ) : ℝ)⁻¹) ≤
      2 * (harmonic (2 * (m + 1)) : ℝ) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not s (fun n : ℕ ↦ n < m)]
  let u := (s.filter (· < m)).image (m - ·)
  let v := (s.filter (fun n ↦ ¬ n < m)).image (· - (m + 1))
  have hu : u ⊆ Finset.Icc 1 (2 * (m + 1)) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_filter] at hn
    exact Finset.mem_Icc.mpr (by omega)
  have hv : v ⊆ Finset.Icc 1 (2 * (m + 1)) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_filter] at hn
    have := hs n hn.1
    exact Finset.mem_Icc.mpr (by omega)
  have hl : (∑ n ∈ s.filter (· < m), ((m - n : ℕ) + (n - (m + 1) : ℕ) : ℝ)⁻¹) =
      ∑ k ∈ u, (k : ℝ)⁻¹ := by
    rw [Finset.sum_image (fun n hn k hk he ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter] at hn hk; omega)]
    exact Finset.sum_congr rfl fun n hn ↦ by
      rw [Finset.mem_filter] at hn
      simp [Nat.sub_eq_zero_of_le (show n ≤ m + 1 by omega)]
  have hr : (∑ n ∈ s.filter (fun n ↦ ¬ n < m), ((m - n : ℕ) + (n - (m + 1) : ℕ) : ℝ)⁻¹) =
      ∑ k ∈ v, (k : ℝ)⁻¹ := by
    rw [Finset.sum_image (fun n hn k hk he ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter] at hn hk
      have := hs n hn.1
      have := hs k hk.1
      omega)]
    exact Finset.sum_congr rfl fun n hn ↦ by
      have h := (Finset.mem_filter.mp hn).2
      simp [Nat.sub_eq_zero_of_le (show m ≤ n by omega)]
  rw [hl, hr, harmonic_eq_sum_Icc, Rat.cast_sum]
  push_cast
  exact (add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hu (by intros; positivity))
    (Finset.sum_le_sum_of_subset_of_nonneg hv (by intros; positivity))).trans_eq (by ring)

private theorem cutoff_distance_le {m n : ℕ} {x : ℝ} (hx : x ∈ Icc (m : ℝ) (m + 1)) :
    ((m - n : ℕ) + (n - (m + 1) : ℕ) : ℝ) ≤ |x - n| := by
  rcases le_or_gt n m with h | h
  · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ m + 1), Nat.cast_zero, add_zero, Nat.cast_sub h]
    have : (n : ℝ) ≤ m := by exact_mod_cast h
    exact (sub_le_sub_right hx.1 _).trans (le_abs_self _)
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, zero_add, Nat.cast_sub (by omega)]
    push_cast
    exact (sub_le_sub_left hx.2 _).trans (by simpa [abs_sub_comm] using le_abs_self ((n : ℝ) - x))

private theorem perron_abscissa_bounds {m : ℕ} (hm : 0 < m) :
    let A := 1 + Real.log (2 * ((m : ℝ) + 1 / 2))
    1 ≤ A ∧ Real.log (2 * (m + 1)) ≤ A := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  dsimp
  constructor
  · linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * ((m : ℝ) + 1 / 2) by linarith)]
  · have h : (0 : ℝ) < 2 * ((m : ℝ) + 1 / 2) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < 2 * (m + 1)) h)
    rw [Real.log_div (by positivity) h.ne'] at hlog
    have hd : (2 * ((m : ℝ) + 1)) / (2 * ((m : ℝ) + 1 / 2)) ≤ 2 :=
      (div_le_iff₀ h).2 (by linarith)
    linarith

private theorem perron_rpow_le_exp_one {m : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : x ∈ Icc (m : ℝ) (m + 1)) :
    let A := 1 + Real.log (2 * ((m : ℝ) + 1 / 2))
    x ^ ((1 + A⁻¹) - 1) ≤ Real.exp 1 := by
  let A := 1 + Real.log (2 * ((m : ℝ) + 1 / 2))
  have hA : 0 < A := zero_lt_one.trans_le (perron_abscissa_bounds hm).1
  have hx' : 0 < x := (Nat.cast_pos.mpr hm).trans_le hx.1
  have hl := (Real.log_le_log hx' (show x ≤ 2 * ((m : ℝ) + 1) by linarith [hx.2])).trans
    (perron_abscissa_bounds hm).2
  dsimp only
  rw [add_sub_cancel_left, Real.rpow_def_of_pos hx', Real.exp_le_exp, ← div_eq_mul_inv]
  exact (div_le_one hA).2 hl

private theorem perron_far_frequency {m n : ℕ} {z : ℝ} (hm : 0 < m) (hn : 2 * (m + 1) < n)
    (hz : z ∈ Icc (m : ℝ) (m + 1)) : 1 ≤ 3 * |Real.log (z / n)| := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h₂ : 2 * ((m : ℝ) + 1) < n := by exact_mod_cast hn
  have hd : (n : ℝ) / 2 ≤ |z - n| := by
    have hh : (n : ℝ) - z ≤ |z - n| := by simpa [abs_sub_comm] using le_abs_self ((n : ℝ) - z)
    linarith [hz.2]
  convert cutoff_log_weight ((Nat.cast_pos.mpr hm).trans_le hz.1) hn' (half_pos hn') hd using 2
  field_simp
  norm_num

private theorem perron_endpoint_height_le {m n : ℕ} {T : ℝ} (hm : 0 < m)
    (hT : |T| ≤ (m : ℝ) + 2) (he : n ∈ ({m, m + 1} : Finset ℕ)) : |T| ≤ 3 * (n : ℝ) := by
  rw [Finset.mem_insert, Finset.mem_singleton] at he
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases he with rfl | h
  · linarith
  · rw [h, Nat.cast_add, Nat.cast_one]; linarith

private theorem perron_increment_term_le {f : ℕ → ℂ} {m n : ℕ} {x y T : ℝ}
    (hm : 0 < m) (hx : x ∈ Icc (m : ℝ) (m + 1)) (hy : y ∈ Icc (m : ℝ) (m + 1))
    (hT : |T| ≤ (m : ℝ) + 2) (hf : 0 < n → ‖f n‖ ≤ Λ n) :
    let A := 1 + Real.log (2 * ((m : ℝ) + 1 / 2))
    let c := 1 + A⁻¹
    let w := ‖LSeries.term f (c : ℂ) n‖
    let d := ((m - n : ℕ) + (n - (m + 1) : ℕ) : ℝ)
    let e := (if n ∈ ({m, m + 1} : Finset ℕ) then 3 * A else 0) +
      (if n ∈ (Finset.Icc 1 (2 * (m + 1)) \ ({m, m + 1} : Finset ℕ)) then A * d⁻¹ else 0)
    ‖f n * truncatedPerronKernel (x / n) c T - f n * truncatedPerronKernel (y / n) c T‖ ≤
      Real.exp 1 * (3 * w + e) * |x - y| := by
  intro A c w d e
  have hA := perron_abscissa_bounds hm
  have hc : 1 < c := lt_add_of_pos_right _ (inv_pos.mpr (zero_lt_one.trans_le hA.1))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [w, e, Finset.mem_insert, Finset.mem_singleton, hm.ne', Ne.symm hm.ne']
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw : w = ‖f n‖ / (n : ℝ) ^ c := by
    simp [w, LSeries.term_of_ne_zero hn.ne', norm_natCast_cpow_of_pos hn]
  have hw₀ : 0 ≤ w := norm_nonneg _
  have ha : (n : ℝ) * w ≤ Real.log n := by
    have hle := LSeries.norm_term_le_of_re_le_re f (s := 1) (s' := (c : ℂ)) (by simpa using hc.le) n
    have hw₁ : w ≤ ‖f n‖ / n := by
      simpa [w, LSeries.term_of_ne_zero hn.ne'] using hle
    rw [mul_comm (n : ℝ)]
    exact ((le_div_iff₀ hn').mp hw₁).trans ((hf hn).trans ArithmeticFunction.vonMangoldt_le_log)
  have hsum (D : ℝ) (hD₀ : 0 ≤ D) (hD : ∀ z ∈ Icc (m : ℝ) (m + 1),
      |T| ≤ D ∨ 1 ≤ D * |Real.log (z / n)|) (hb : w * D ≤ 3 * w + e) :
      ‖f n * truncatedPerronKernel (x / n) c T - f n * truncatedPerronKernel (y / n) c T‖ ≤
        Real.exp 1 * (3 * w + e) * |x - y| := by
    refine (norm_perronSummand_sub_le hm hn (zero_lt_one.trans hc).ne' hx hy hD
      (fun _ hz ↦ perron_rpow_le_exp_one hm hz) hD₀).trans ?_
    rw [← hw, mul_assoc (Real.exp 1)]
    gcongr
  by_cases hnear : n ≤ 2 * (m + 1)
  · have hlog : Real.log n ≤ A := (Real.log_le_log hn' (by exact_mod_cast hnear)).trans hA.2
    by_cases he : n ∈ ({m, m + 1} : Finset ℕ)
    · refine hsum |T| (abs_nonneg _) (fun _ _ ↦ Or.inl le_rfl) ?_
      have h := mul_le_mul_of_nonneg_left (perron_endpoint_height_le hm hT he) hw₀
      dsimp only [e]
      rw [ite_eq_left he, ite_eq_right (fun h ↦ (Finset.mem_sdiff.mp h).2 he), add_zero]
      nlinarith only [h, ha.trans hlog, hw₀]
    · have hd : 0 < d := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
        dsimp only [d]
        exact_mod_cast (show 0 < (m - n) + (n - (m + 1)) by omega)
      refine hsum (1 + n / d) (by positivity) (fun z hz ↦ Or.inr
        (cutoff_log_weight ((Nat.cast_pos.mpr hm).trans_le hz.1) hn' hd (cutoff_distance_le hz))) ?_
      have hh := mul_le_mul_of_nonneg_right (ha.trans hlog) (inv_nonneg.mpr hd.le)
      dsimp only [e]
      rw [ite_eq_right he, ite_eq_left (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hn, hnear⟩, he⟩),
        zero_add, div_eq_mul_inv]
      nlinarith only [hh, hw₀]
  · have he : n ∉ ({m, m + 1} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
    refine hsum 3 (by norm_num)
      (fun _ hz ↦ Or.inr (perron_far_frequency hm (lt_of_not_ge hnear) hz)) ?_
    dsimp only [e]
    rw [ite_eq_right he, ite_eq_right (fun h ↦ hnear (Finset.mem_Icc.mp
      (Finset.mem_sdiff.mp h).1).2), add_zero, add_zero, mul_comm w]

private theorem tsum_cutoff_weights_le {m : ℕ} (hm : 0 < m) :
    let A := 1 + Real.log (2 * ((m : ℝ) + 1 / 2))
    (∑' n : ℕ, if n ∈ ({m, m + 1} : Finset ℕ) then 3 * A else 0) +
      (∑' n : ℕ, if n ∈ Finset.Icc 1 (2 * (m + 1)) \ ({m, m + 1} : Finset ℕ) then
        A * ((m - n : ℕ) + (n - (m + 1) : ℕ) : ℝ)⁻¹ else 0) ≤ 10 * A ^ 2 := by
  intro A
  let s := Finset.Icc 1 (2 * (m + 1)) \ ({m, m + 1} : Finset ℕ)
  have hs (n : ℕ) (hn : n ∈ s) : n ≤ 2 * (m + 1) ∧ n ≠ m ∧ n ≠ m + 1 := by
    obtain ⟨hi, he⟩ := Finset.mem_sdiff.mp hn
    exact ⟨(Finset.mem_Icc.mp hi).2, by simpa using he⟩
  have hb := sum_inv_distance_le s hs
  have ha := perron_abscissa_bounds hm
  have hA : 1 ≤ A := ha.1
  have hH : (harmonic (2 * (m + 1)) : ℝ) ≤ 1 + A := by
    refine (harmonic_le_one_add_log _).trans ?_
    push_cast
    linarith [ha.2]
  rw [tsum_eq_sum (s := {m, m + 1}) (fun n hn ↦ by simp [hn]),
    tsum_eq_sum (s := s) (fun n hn ↦ ite_eq_right hn)]
  rw [Finset.sum_congr rfl (fun n hn ↦ ite_eq_left hn),
    Finset.sum_congr (s₁ := s) rfl (fun n hn ↦ ite_eq_left hn)]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  have hB := mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hH (by norm_num)))
    (show 0 ≤ A by linarith)
  nlinarith only [hB, mul_nonneg (show 0 ≤ A by linarith) (sub_nonneg.mpr hA)]

/-- At a fixed height at most `m + 2`, changing the cutoff within `[m,m+1]` changes the truncated
Perron integral by at most `C |x-y| (1 + log (2m+1))²`. The coefficients are bounded by von
Mangoldt, and the integration line is held fixed at the abscissa for the midpoint of the interval.
In particular, there is no loss from a cutoff coinciding with a prime power. -/
theorem exists_norm_truncatedPerron_LSeries_sub_le_on_unit_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℕ → ℂ}, (∀ n, 0 < n → ‖f n‖ ≤ Λ n) →
      ∀ {m : ℕ}, 0 < m → ∀ {x y T : ℝ}, x ∈ Icc (m : ℝ) (m + 1) →
        y ∈ Icc (m : ℝ) (m + 1) → 0 ≤ T → T ≤ (m : ℝ) + 2 →
        let A := 1 + Real.log (2 * ((m : ℝ) + 1 / 2))
        let c := 1 + A⁻¹
        let P u := ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -T..T,
          LSeries f ((c : ℂ) + t * I) * perronIntegrand u c t
        ‖P x - P y‖ ≤ C * |x - y| * A ^ 2 := by
  obtain ⟨K, hK, hζ⟩ := exists_neg_re_logDeriv_riemannZeta_one_add_le
  refine ⟨Real.exp 1 * (13 + 3 * K), by positivity, ?_⟩
  intro f hf m hm x y T hx hy hT hTm A c P
  have hA : 1 ≤ A := (perron_abscissa_bounds hm).1
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hc : 1 < c := lt_add_of_pos_right _ (inv_pos.mpr hA₀)
  have hcp : 0 < c := zero_lt_one.trans hc
  obtain ⟨B, hB, hB₁⟩ := LSeries.exists_hasSum_norm_term_le_neg_re_logDeriv_riemannZeta f univ
    (s := (c : ℂ)) (by simpa using hc) (fun n _ hn ↦ hf n hn)
  have hw : Summable fun n ↦ ‖LSeries.term f (c : ℂ) n‖ :=
    (Equiv.Set.univ ℕ).summable_iff.mp hB.summable
  have hws : (∑' n, ‖LSeries.term f (c : ℂ) n‖) ≤ A + K := by
    rw [← tsum_univ]
    refine hB.tsum_eq.le.trans (hB₁.trans ?_)
    simp only [ofReal_re] at hB₁ ⊢
    simpa only [ofReal_add, ofReal_one, inv_inv, c] using
      hζ (inv_pos.mpr hA₀) (inv_le_one_of_one_le₀ hA)
  have hsf : LSeriesSummable f (c : ℂ) := .of_norm hw
  have hx' : 0 < x := (Nat.cast_pos.mpr hm).trans_le hx.1
  have hy' : 0 < y := (Nat.cast_pos.mpr hm).trans_le hy.1
  dsimp only [P]
  rw [truncatedPerron_LSeries hx' hcp hT hsf, truncatedPerron_LSeries hy' hcp hT hsf,
    ← Summable.tsum_sub (summable_mul_truncatedPerronKernel_div hx' hcp hsf)
      (summable_mul_truncatedPerronKernel_div hy' hcp hsf)]
  let E (n : ℕ) : ℝ := if n ∈ ({m, m + 1} : Finset ℕ) then 3 * A else 0
  let H (n : ℕ) : ℝ := if n ∈ Finset.Icc 1 (2 * (m + 1)) \ ({m, m + 1} : Finset ℕ) then
    A * ((m - n : ℕ) + (n - (m + 1) : ℕ) : ℝ)⁻¹ else 0
  have hE : Summable E := summable_of_ne_finset_zero (s := {m, m + 1}) (fun n hn ↦ ite_eq_right hn)
  have hH : Summable H := summable_of_ne_finset_zero (fun n hn ↦ ite_eq_right hn)
  have hT' : |T| ≤ (m : ℝ) + 2 := by rwa [abs_of_nonneg hT]
  have hdom (n : ℕ) := perron_increment_term_le (f := f) (n := n) hm hx hy hT' (hf n)
  have hsum := ((hw.mul_left 3).add (hE.add hH)).mul_left (Real.exp 1) |>.mul_right |x - y|
  have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hsum
  refine (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum hdom hsum).trans ?_)
  rw [tsum_mul_right, tsum_mul_left, (hw.mul_left 3).tsum_add (hE.add hH), hE.tsum_add hH,
    tsum_mul_left]
  have hsumE : (∑' n, E n) + ∑' n, H n ≤ 10 * A ^ 2 := tsum_cutoff_weights_le hm
  calc _ ≤ Real.exp 1 * (3 * (A + K) + 10 * A ^ 2) * |x - y| := by gcongr
    _ ≤ _ := by
      have he : 3 * (A + K) + 10 * A ^ 2 ≤ (13 + 3 * K) * A ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hA) hA₀.le,
          mul_nonneg hK (show 0 ≤ A ^ 2 - 1 by nlinarith)]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le) (abs_nonneg _)

end TauCeti
