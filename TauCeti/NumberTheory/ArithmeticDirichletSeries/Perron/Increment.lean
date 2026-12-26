/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.Complex.Coordinates
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.NumberTheory.Harmonic.Bounds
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
      hasDerivAt_perronIntegrand ((half_pos hx).trans_le hy.1).ne'
        (Complex.ofReal_add_mul_I_ne_zero hc t)

private theorem perron_budget_nonneg {T u D : ℝ} (hD : |T| ≤ D ∨ 1 ≤ D * |u|) : 0 ≤ D := by
  rcases hD with hT | hu
  · exact (abs_nonneg T).trans hT
  · exact (pos_of_mul_pos_left (zero_lt_one.trans_le hu) (abs_nonneg u)).le

/-- A cutoff derivative bound from either the height or the oscillation frequency. The height
bound is available even when `x = 1`. -/
theorem norm_deriv_truncatedPerronKernel_le {x c T D : ℝ} (hx : 0 < x) (hc : c ≠ 0)
    (hD : |T| ≤ D ∨ 1 ≤ D * |Real.log x|) :
    ‖deriv (fun y ↦ truncatedPerronKernel y c T) x‖ ≤ x ^ (c - 1) * D := by
  have hphase (t : ℝ) : (x : ℂ) ^ ((c : ℂ) + t * I - 1) =
      (x : ℂ) ^ ((c : ℂ) - 1) * cexp (↑(t * Real.log x) * I) := by
    have hx₀ : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have hsplit : (c : ℂ) + t * I - 1 = ((c : ℂ) - 1) + t * I := by ring
    rw [hsplit, cpow_add _ _ hx₀]
    congr 1
    rw [cpow_def_of_ne_zero hx₀, ← ofReal_log hx.le, ofReal_mul]
    congr 1
    ring
  have hosc : ‖∫ t in -T..T, cexp (↑(t * Real.log x) * I)‖ ≤ 2 * D := by
    rcases hD with hT | hlog
    · have hdiff : T - -T = 2 * T := by ring
      have hlen : |T - -T| = 2 * |T| := by rw [hdiff, abs_mul, abs_of_nonneg (by norm_num)]
      calc _ ≤ |T - -T| := norm_integral_cexp_le _ _ _
        _ = 2 * |T| := hlen
        _ ≤ 2 * D := by gcongr
    · have hne : Real.log x ≠ 0 := fun h ↦ (not_le_of_gt zero_lt_one)
        (by simpa only [h, abs_zero, mul_zero] using hlog)
      exact (norm_integral_cexp_le_of_ne_zero hne (-T) T).trans
        ((div_le_iff₀ (abs_pos.2 hne)).2 (by nlinarith only [hlog]))
  have hInt : ‖∫ t in -T..T, (x : ℂ) ^ ((c : ℂ) + t * I - 1)‖ ≤ 2 * (x ^ (c - 1) * D) := by
    rw [intervalIntegral.integral_congr (fun t _ ↦ hphase t), intervalIntegral.integral_const_mul,
      norm_mul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, ofReal_re, one_re]
    calc _ ≤ x ^ (c - 1) * (2 * D) := by gcongr
      _ = _ := by ring
  rw [(hasDerivAt_truncatedPerronKernel hx hc T).deriv, norm_mul, norm_inv, norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * π)]
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < 2 * π)]
  have hpi : (2 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  have hpos := mul_nonneg (Real.rpow_nonneg hx.le (c - 1)) (perron_budget_nonneg hD)
  calc _ ≤ 2 * (x ^ (c - 1) * D) := hInt
    _ = (x ^ (c - 1) * D) * 2 := mul_comm _ _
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

private theorem norm_perronSummand_sub_le {m n : ℕ} {x y c T D B : ℝ} {a : ℂ}
    (hm : 0 < m) (hn : 0 < n) (hc : c ≠ 0)
    (hx : x ∈ Icc (m : ℝ) (m + 1)) (hy : y ∈ Icc (m : ℝ) (m + 1))
    (hD : ∀ z ∈ Icc (m : ℝ) (m + 1), |T| ≤ D ∨ 1 ≤ D * |Real.log (z / n)|)
    (hB : ∀ z ∈ Icc (m : ℝ) (m + 1), z ^ (c - 1) ≤ B) :
    ‖a * truncatedPerronKernel (x / n) c T - a * truncatedPerronKernel (y / n) c T‖ ≤
      B * (‖a‖ / (n : ℝ) ^ c) * D * |x - y| := by
  have hdiff z (hz : z ∈ Icc (m : ℝ) (m + 1)) :
      DifferentiableAt ℝ (fun z : ℝ ↦ a * truncatedPerronKernel (z / n) c T) z := by
    have hz' : 0 < z := (Nat.cast_pos.2 hm).trans_le hz.1
    exact ((hasDerivAt_truncatedPerronKernel (div_pos hz' (Nat.cast_pos.2 hn)) hc T).scomp z
      ((hasDerivAt_id z).div_const (n : ℝ))).differentiableAt.const_mul a
  refine (convex_Icc (m : ℝ) (m + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz ↦ (hdiff z hz).hasDerivAt.hasDerivWithinAt) (fun z hz ↦ ?_) hy hx
  have hD₀ := perron_budget_nonneg (hD z hz)
  exact (norm_deriv_mul_truncatedPerronKernel_div_le ((Nat.cast_pos.2 hm).trans_le hz.1) hn hc
    (hD z hz)).trans (by gcongr; exact hB z hz)

private noncomputable def cutoffLogScale (m : ℕ) : ℝ :=
  1 + Real.log (2 * ((m : ℝ) + 1 / 2))

private theorem cutoffLogScale_bounds (m : ℕ) :
    1 ≤ cutoffLogScale m ∧ Real.log (2 * (m + 1)) ≤ cutoffLogScale m := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold cutoffLogScale
  constructor
  · have harg : (1 : ℝ) ≤ 2 * ((m : ℝ) + 1 / 2) := by linarith only [hm]
    exact le_add_of_nonneg_right (Real.log_nonneg harg)
  · have h : (0 : ℝ) < 2 * ((m : ℝ) + 1 / 2) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < 2 * (m + 1)) h)
    rw [Real.log_div (by positivity) h.ne'] at hlog
    have hd : (2 * ((m : ℝ) + 1)) / (2 * ((m : ℝ) + 1 / 2)) ≤ 2 :=
      (div_le_iff₀ h).2 (by linarith)
    linarith

private theorem perron_rpow_le_exp_one {m : ℕ} (hm : 0 < m) {x A : ℝ}
    (hx : x ∈ Icc (m : ℝ) (m + 1)) (hlog : Real.log (2 * (m + 1)) ≤ A) :
    x ^ ((1 + A⁻¹) - 1) ≤ Real.exp 1 := by
  have hA := (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).trans_le hlog
  have hx' : 0 < x := (Nat.cast_pos.mpr hm).trans_le hx.1
  have hx₂ : x ≤ 2 * ((m : ℝ) + 1) := by linarith [hx.2]
  have hl := (Real.log_le_log hx' hx₂).trans hlog
  rw [add_sub_cancel_left, Real.rpow_def_of_pos hx', Real.exp_le_exp, ← div_eq_mul_inv]
  exact (div_le_one hA).2 hl

/-- For a real cutoff `x ≥ 2`, the midpoint `⌊x⌋ + 1/2` determines the logarithmic scale
`A` of the Perron line. We have `1 ≤ A ≤ 5 log x`, and on this line the power at the
original cutoff satisfies `x^(1 + 1/A) ≤ e x`. -/
theorem perron_midpoint_bounds {x : ℝ} (hx : 2 ≤ x) :
    let A := 1 + Real.log (2 * ((⌊x⌋₊ : ℝ) + 1 / 2))
    1 ≤ A ∧ A ≤ 5 * Real.log x ∧ x ^ (1 + A⁻¹) ≤ x * Real.exp 1 := by
  intro A
  have hx₀ : 0 < x := by linarith
  let m := ⌊x⌋₊
  have hm : 0 < m := Nat.floor_pos.mpr (by linarith)
  have hxm : x ∈ Icc (m : ℝ) (m + 1) :=
    ⟨Nat.floor_le hx₀.le, (Nat.lt_floor_add_one x).le⟩
  have hs : 1 ≤ A ∧ Real.log (2 * (m + 1)) ≤ A := by
    simpa only [A, m, cutoffLogScale] using cutoffLogScale_bounds m
  refine ⟨hs.1, ?_, ?_⟩
  · -- Twice the midpoint is at most x³, so its logarithm costs at most 3 log x.
    have hu : 2 * ((m : ℝ) + 1 / 2) ≤ x ^ 3 := by
      nlinarith [hxm.1, mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg x)]
    have hlog := Real.log_le_log (by positivity) hu
    rw [Real.log_pow, Nat.cast_ofNat] at hlog
    dsimp only [A]
    dsimp only [m] at hlog
    linarith only [hlog, Real.one_half_le_log_of_two_le hx]
  · rw [Real.rpow_add hx₀, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [add_sub_cancel_left] using perron_rpow_le_exp_one hm hxm hs.2) hx₀.le

private theorem perron_far_frequency {m n : ℕ} {z : ℝ} (hm : 0 < m) (hn : 2 * (m + 1) < n)
    (hz : z ∈ Icc (m : ℝ) (m + 1)) : 1 ≤ 3 * |Real.log (z / n)| := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h₂ : 2 * ((m : ℝ) + 1) < n := by exact_mod_cast hn
  have hd : (n : ℝ) / 2 ≤ |z - n| := by
    have hh : (n : ℝ) - z ≤ |z - n| := by simpa [abs_sub_comm] using le_abs_self ((n : ℝ) - z)
    linarith [hz.2]
  convert one_le_mul_abs_log_div_of_le_abs_sub ((Nat.cast_pos.mpr hm).trans_le hz.1) hn'
    (half_pos hn') hd using 2
  field_simp
  norm_num

private theorem perron_endpoint_height_le {m n : ℕ} {T : ℝ} (hm : 0 < m)
    (hT : |T| ≤ (m : ℝ) + 2) (he : n ∈ ({m, m + 1} : Finset ℕ)) : |T| ≤ 3 * (n : ℝ) := by
  rw [Finset.mem_insert, Finset.mem_singleton] at he
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases he with rfl | h
  · linarith
  · rw [h, Nat.cast_add, Nat.cast_one]; linarith

private noncomputable def perronCutoffWeight (m : ℕ) (A : ℝ) (n : ℕ) : ℝ :=
  (if n ∈ ({m, m + 1} : Finset ℕ) then 3 * A else 0) +
    (if n ∈ Finset.Icc 1 (2 * (m + 1)) \ ({m, m + 1} : Finset ℕ) then
      A * ((m - n : ℕ) + (n - (m + 1) : ℕ) : ℝ)⁻¹ else 0)

private theorem perron_increment_term_le {f : ℕ → ℂ} {m n : ℕ} {x y T A : ℝ}
    (hm : 0 < m) (hx : x ∈ Icc (m : ℝ) (m + 1)) (hy : y ∈ Icc (m : ℝ) (m + 1))
    (hlogA : Real.log (2 * (m + 1)) ≤ A)
    (hT : |T| ≤ (m : ℝ) + 2) (hf : 0 < n → ‖f n‖ ≤ Λ n) :
    let c := 1 + A⁻¹
    let w := ‖LSeries.term f (c : ℂ) n‖
    ‖f n * truncatedPerronKernel (x / n) c T - f n * truncatedPerronKernel (y / n) c T‖ ≤
      Real.exp 1 * (3 * w + perronCutoffWeight m A n) * |x - y| := by
  intro c w
  have hA := (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).trans_le hlogA
  have hc : 1 < c := lt_add_of_pos_right _ (inv_pos.mpr hA)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [w, perronCutoffWeight, Finset.mem_insert, Finset.mem_singleton, hm.ne', Ne.symm hm.ne']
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
  have hsum (D : ℝ) (hD : ∀ z ∈ Icc (m : ℝ) (m + 1),
      |T| ≤ D ∨ 1 ≤ D * |Real.log (z / n)|) (hb : w * D ≤ 3 * w + perronCutoffWeight m A n) :
      ‖f n * truncatedPerronKernel (x / n) c T - f n * truncatedPerronKernel (y / n) c T‖ ≤
        Real.exp 1 * (3 * w + perronCutoffWeight m A n) * |x - y| := by
    refine (norm_perronSummand_sub_le hm hn (zero_lt_one.trans hc).ne' hx hy hD
      (fun _ hz ↦ perron_rpow_le_exp_one hm hz hlogA)).trans ?_
    rw [← hw, mul_assoc (Real.exp 1)]
    gcongr
  by_cases hnear : n ≤ 2 * (m + 1)
  · have hlog : Real.log n ≤ A := (Real.log_le_log hn' (by exact_mod_cast hnear)).trans hlogA
    by_cases he : n ∈ ({m, m + 1} : Finset ℕ)
    · refine hsum |T| (fun _ _ ↦ Or.inl le_rfl) ?_
      have h := mul_le_mul_of_nonneg_left (perron_endpoint_height_le hm hT he) hw₀
      rw [perronCutoffWeight, ite_eq_left he,
        ite_eq_right (fun h ↦ (Finset.mem_sdiff.mp h).2 he), add_zero]
      nlinarith only [h, ha.trans hlog, hw₀]
    · let d : ℝ := ((m - n : ℕ) + (n - (m + 1) : ℕ) : ℝ)
      have hd : 0 < d := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
        have hdist : 0 < (m - n) + (n - (m + 1)) := by omega
        simpa only [d, Nat.cast_add] using (Nat.cast_pos (α := ℝ)).mpr hdist
      refine hsum (1 + n / d) (fun z hz ↦ Or.inr
        (one_le_mul_abs_log_div_of_le_abs_sub ((Nat.cast_pos.mpr hm).trans_le hz.1) hn' hd
          (cast_tsub_add_tsub_le_abs_sub_of_mem_Icc (by push_cast; exact hz)))) ?_
      have hh := mul_le_mul_of_nonneg_right (ha.trans hlog) (inv_nonneg.mpr hd.le)
      rw [perronCutoffWeight, ite_eq_right he,
        ite_eq_left (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hn, hnear⟩, he⟩), zero_add,
        div_eq_mul_inv]
      dsimp only [d] at hh ⊢
      nlinarith only [hh, hw₀]
  · have he : n ∉ ({m, m + 1} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
    refine hsum 3 (fun _ hz ↦ Or.inr (perron_far_frequency hm (lt_of_not_ge hnear) hz)) ?_
    rw [perronCutoffWeight, ite_eq_right he, ite_eq_right (fun h ↦ hnear (Finset.mem_Icc.mp
      (Finset.mem_sdiff.mp h).1).2), add_zero, add_zero, mul_comm w]

private theorem hasSum_perronCutoffWeight (m : ℕ) (A : ℝ) :
    HasSum (perronCutoffWeight m A)
      (6 * A + A * ∑ n ∈ Finset.Icc 1 (2 * (m + 1)) \ ({m, m + 1} : Finset ℕ),
        ((m - n : ℕ) + (n - (m + 1) : ℕ) : ℝ)⁻¹) := by
  set s := Finset.Icc 1 (2 * (m + 1)) \ ({m, m + 1} : Finset ℕ) with hsdef
  have hsum : HasSum (perronCutoffWeight m A)
      (∑ n ∈ ({m, m + 1} : Finset ℕ) ∪ s, perronCutoffWeight m A n) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    simp only [Finset.mem_union, not_or] at hn
    simp [perronCutoffWeight, ← hsdef, hn.1, hn.2]
  convert hsum using 1
  have hne : m ≠ m + 1 := by omega
  simp only [perronCutoffWeight, ← hsdef, Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, Finset.sum_const,
    Finset.card_pair hne, two_nsmul, ← Finset.mul_sum]
  ring

private theorem tsum_cutoff_weights_le {m : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hlogA : Real.log (2 * (m + 1)) ≤ A) :
    ∑' n, perronCutoffWeight m A n ≤ 10 * A ^ 2 := by
  set s := Finset.Icc 1 (2 * (m + 1)) \ ({m, m + 1} : Finset ℕ) with hsdef
  have hs (n : ℕ) (hn : n ∈ s) : m - n + (n - (m + 1)) ≤ 2 * (m + 1) := by
    have hnear := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hn).1).2
    omega
  have hb := s.sum_inv_tsub_add_tsub_le_two_mul_harmonic (Nat.le_succ m) hs
  have hH : (harmonic (2 * (m + 1)) : ℝ) ≤ 1 + A := by
    refine (harmonic_le_one_add_log _).trans ?_
    push_cast
    linarith
  rw [(hasSum_perronCutoffWeight m A).tsum_eq, ← hsdef]
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hB := mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hH (by norm_num))) hA₀
  nlinarith only [hB, mul_nonneg hA₀ (sub_nonneg.mpr hA)]

/-- At a fixed height at most `m + 2`, changing the cutoff within `[m,m+1]` changes the truncated
Perron integral by at most `C |x-y| (1 + log (2m+1))²`. The coefficients are bounded by von
Mangoldt, and the integration line is held fixed at the abscissa for the midpoint of the interval.
In particular, there is no loss from a cutoff coinciding with a prime power. -/
theorem exists_norm_truncatedPerron_LSeries_sub_le_on_Icc_natCast_add_one :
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
  have hscale : A = cutoffLogScale m := by rw [cutoffLogScale]
  have ⟨hA, hlogA⟩ : 1 ≤ A ∧ Real.log (2 * (m + 1)) ≤ A := by
    rw [hscale]
    exact cutoffLogScale_bounds m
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
    ← Summable.tsum_sub (summable_mul_truncatedPerronKernel_div hx'.le hcp hsf)
      (summable_mul_truncatedPerronKernel_div hy'.le hcp hsf)]
  have hT' : |T| ≤ (m : ℝ) + 2 := by rwa [abs_of_nonneg hT]
  have hdom (n : ℕ) := perron_increment_term_le hm hx hy hlogA hT' (hf n)
  have hE := (hasSum_perronCutoffWeight m A).summable
  have hsum := ((hw.mul_left 3).add hE).mul_left (Real.exp 1) |>.mul_right |x - y|
  have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hsum
  refine (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum hdom hsum).trans ?_)
  rw [tsum_mul_right, tsum_mul_left, (hw.mul_left 3).tsum_add hE, tsum_mul_left]
  have hsumE := tsum_cutoff_weights_le hA hlogA
  calc _ ≤ Real.exp 1 * (3 * (A + K) + 10 * A ^ 2) * |x - y| := by gcongr
    _ ≤ Real.exp 1 * ((13 + 3 * K) * A ^ 2) * |x - y| := by
      have he : 3 * (A + K) + 10 * A ^ 2 ≤ (13 + 3 * K) * A ^ 2 := by
        have hA₂ : 0 ≤ A ^ 2 - 1 := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hA) hA₀.le, mul_nonneg hK hA₂]
      gcongr
    _ = _ := by ring

end TauCeti
