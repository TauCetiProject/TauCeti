/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Maximal estimates on an interval for finite families of primitives

An initial mean-square bound and an almost-everywhere mean-square bound on the integrands
control how many primitives can exceed a power threshold anywhere on a window. The points of
exceedance may differ from one function to the next. A decreasing weight lets us integrate the
pointwise `ℓ²` norm over the whole interval rather than decompose it into dyadic blocks.
-/

public section

open MeasureTheory Set
open scoped BigOperators NNReal

namespace TauCeti

/-- A decreasing nonnegative weight at the right endpoint of a primitive is bounded by
putting that weight inside the integral of the norm, on any larger interval with the same
left endpoint. -/
theorem mul_norm_intervalIntegral_le_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Y X y : ℝ} {w : ℝ → ℝ} {g : ℝ → E} (hy : y ∈ Icc Y X)
    (hw : AntitoneOn w (Icc Y X)) (hw₀ : ∀ t ∈ Icc Y X, 0 ≤ w t)
    (hwg : IntegrableOn (fun t ↦ w t * ‖g t‖) (Ioc Y X)) :
    w y * ‖∫ t in Y..y, g t‖ ≤ ∫ t in Ioc Y X, w t * ‖g t‖ := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc Y X)] fun t ↦ w t * ‖g t‖ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      mul_nonneg (hw₀ _ ⟨ht.1.le, ht.2⟩) (norm_nonneg _)
  by_cases hg : IntervalIntegrable g volume Y y
  · refine (mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm hy.1) (hw₀ _ hy)).trans ?_
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hy.1]
    have hsub : Ioc Y y ⊆ Ioc Y X := Ioc_subset_Ioc_right hy.2
    refine (setIntegral_mono_on (hg.norm.1.const_mul _) (hwg.mono_set hsub)
      measurableSet_Ioc fun t ht ↦ ?_).trans
      (setIntegral_mono_set hwg hnn (Filter.Eventually.of_forall hsub))
    exact mul_le_mul_of_nonneg_right
      (hw ⟨ht.1.le, ht.2.trans hy.2⟩ hy ht.2) (norm_nonneg _)
  · simpa [intervalIntegral.integral_undef hg] using integral_nonneg_of_ae hnn

/-- The `ℓ²` norm of a family of weighted primitive values, sampled at possibly different points,
is bounded by the weighted initial norm plus the integral of the weighted `ℓ²` norm of the
integrands. The weight is nonnegative and decreasing on the sampling interval. -/
theorem sqrt_sum_sq_mul_primitive_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Y X : ℝ} {w : ℝ → ℝ} {f g : ι → ℝ → E} {y : ι → ℝ}
    (hy : ∀ i, y i ∈ Icc Y X) (hw : AntitoneOn w (Icc Y X))
    (hw₀ : ∀ t ∈ Icc Y X, 0 ≤ w t)
    (hwg : ∀ i, IntegrableOn (fun t ↦ w t * ‖g i t‖) (Ioc Y X))
    (hf : ∀ i, f i (y i) = f i Y + ∫ t in Y..y i, g i t) :
    √(∑ i, (w (y i) * ‖f i (y i)‖) ^ 2) ≤
      w Y * √(∑ i, ‖f i Y‖ ^ 2) + ∫ t in Ioc Y X, w t * √(∑ i, ‖g i t‖ ^ 2) := by
  cases isEmpty_or_nonempty ι with
  | inl hempty => simp [Finset.univ_eq_empty]
  | inr hne =>
    obtain ⟨i⟩ := hne
    have hYX := (hy i).1.trans (hy i).2
    let v (t : ℝ) : PiLp 2 (fun _ : ι ↦ ℝ) := WithLp.toLp 2 (fun j ↦ w t * ‖g j t‖)
    have hint (j : ι) : (∫ t in Ioc Y X, v t) j = ∫ t in Ioc Y X, w t * ‖g j t‖ :=
      eval_integral_piLp hwg j
    let u : PiLp 2 (fun _ : ι ↦ ℝ) := WithLp.toLp 2 (fun j ↦ ‖f j Y‖)
    let z : PiLp 2 (fun _ : ι ↦ ℝ) := WithLp.toLp 2 (fun j ↦ w (y j) * ‖f j (y j)‖)
    have hz (j : ι) : ‖z j‖ ≤ ‖(w Y • u + ∫ t in Ioc Y X, v t) j‖ := by
      rw [PiLp.add_apply, PiLp.smul_apply, hint, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hw₀ _ (hy j)) (norm_nonneg _))]
      simp only [u, smul_eq_mul]
      refine le_trans ?_ (le_abs_self _)
      calc
        w (y j) * ‖f j (y j)‖ ≤ w (y j) * (‖f j Y‖ + ‖∫ t in Y..y j, g j t‖) := by
          exact mul_le_mul_of_nonneg_left (hf j ▸ norm_add_le _ _) (hw₀ _ (hy j))
        _ ≤ w Y * ‖f j Y‖ + ∫ t in Ioc Y X, w t * ‖g j t‖ := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right (hw ⟨le_rfl, hYX⟩ (hy j) (hy j).1)
            (norm_nonneg _)) (mul_norm_intervalIntegral_le_setIntegral (hy j) hw hw₀ (hwg j))
    calc
      √(∑ j, (w (y j) * ‖f j (y j)‖) ^ 2) = ‖z‖ := by
        simp [PiLp.norm_eq_of_L2, z, abs_of_nonneg (hw₀ _ (hy _))]
      _ ≤ ‖w Y • u + ∫ t in Ioc Y X, v t‖ := by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
        exact Real.sqrt_le_sqrt <| Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hz j) 2
      _ ≤ ‖w Y • u‖ + ‖∫ t in Ioc Y X, v t‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_of_nonneg (hw₀ _ ⟨le_rfl, hYX⟩)]
        refine add_le_add ?_ ((norm_integral_le_integral_norm v).trans_eq ?_)
        · simp [PiLp.norm_eq_of_L2, u]
        · refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          rw [PiLp.norm_eq_of_L2]
          simp only [v, Real.norm_of_nonneg
            (mul_nonneg (hw₀ t ⟨ht.1.le, ht.2⟩) (norm_nonneg _)), mul_pow,
            ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hw₀ t ⟨ht.1.le, ht.2⟩)]

-- The initial and derivative terms use the same square-root calculation.
private theorem rpow_mul_sqrt_le_of_le_rpow {t C B α β : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (hB : B ≤ C * t ^ β) : t ^ α * √B ≤ √C * t ^ (α + β / 2) := by
  calc
    _ ≤ t ^ α * √(C * t ^ β) := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow (t ^ β), ← Real.rpow_mul ht.le, mul_left_comm,
        ← Real.rpow_add ht]
      ring_nf

-- The exponent from the derivative energy combines with the weight to give an integrable tail.
private theorem rpow_mul_sqrt_log_div_le {t τ A B : ℝ} (ht : 0 < t) (hτ : 0 < τ)
    (hA : 0 ≤ A) (hB : B ≤ A * (Real.log t / t)) :
    t ^ (-(1 / 2 + τ)) * √B ≤ √(A / τ) * t ^ (-1 - τ / 2) := by
  have h : B ≤ (A / τ) * t ^ (τ - 1) := by
    rw [Real.rpow_sub_one ht.ne']
    calc
      B ≤ A * (Real.log t / t) := hB
      _ ≤ A * (t ^ τ / τ / t) := by gcongr; exact Real.log_le_rpow_div ht.le hτ
      _ = _ := by ring
  simpa only [show -(1 / 2 + τ) + (τ - 1) / 2 = -1 - τ / 2 by ring] using
    rpow_mul_sqrt_le_of_le_rpow (α := -(1 / 2 + τ)) ht (div_nonneg hA hτ.le) h

-- Integrating the common power majorant is independent of the right endpoint of the window.
private theorem integral_rpow_mul_sqrt_le {Y X τ A : ℝ} (hY : 0 < Y) (hτ : 0 < τ)
    (hA : 0 ≤ A) {B : ℝ → ℝ}
    (hB : ∀ᵐ t ∂volume.restrict (Ioc Y X), B t ≤ A * (Real.log t / t)) :
    (∫ t in Ioc Y X, t ^ (-(1 / 2 + τ)) * √(B t)) ≤
      √(A / τ) * (2 / τ) * Y ^ (-τ / 2) := by
  have hnn : ∀ t ∈ Ioi Y, 0 ≤ √(A / τ) * t ^ (-1 - τ / 2) := fun t ht ↦
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (hY.trans ht).le _)
  have hpow : -1 - τ / 2 < -1 := by linarith
  have hi : IntegrableOn (fun t ↦ √(A / τ) * t ^ (-1 - τ / 2)) (Ioi Y) :=
    (integrableOn_Ioi_rpow_of_lt hpow hY).const_mul _
  have hsub : Ioc Y X ⊆ Ioi Y := fun _ ht ↦ ht.1
  calc
    _ ≤ ∫ t in Ioc Y X, √(A / τ) * t ^ (-1 - τ / 2) := by
      refine integral_mono_of_nonneg ?_ (hi.mono_set hsub) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact mul_nonneg (Real.rpow_nonneg (hY.trans ht.1).le _) (Real.sqrt_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc, hB] with t ht hbt
        exact rpow_mul_sqrt_log_div_le (hY.trans ht.1) hτ hA hbt
    _ ≤ ∫ t in Ioi Y, √(A / τ) * t ^ (-1 - τ / 2) :=
      setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioi).mono hnn)
        (Filter.Eventually.of_forall hsub)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hpow hY,
        show -1 - τ / 2 + 1 = -τ / 2 by ring]
      ring

-- The same weight leaves a factor `Y^(-τ/2)` in the initial term.
private theorem rpow_mul_sqrt_mul_log_le {Y τ A B : ℝ} (hY : 0 < Y) (hτ : 0 < τ)
    (hA : 0 ≤ A) (hB : B ≤ A * Y * Real.log Y) :
    Y ^ (-(1 / 2 + τ)) * √B ≤ √(A / τ) * Y ^ (-τ / 2) := by
  have h : B ≤ (A / τ) * Y ^ (τ + 1) := by
    rw [Real.rpow_add_one hY.ne']
    calc
      B ≤ A * Y * Real.log Y := hB
      _ ≤ A * Y * (Y ^ τ / τ) := by gcongr; exact Real.log_le_rpow_div hY.le hτ
      _ = _ := by ring
  simpa only [show -(1 / 2 + τ) + (τ + 1) / 2 = -τ / 2 by ring] using
    rpow_mul_sqrt_le_of_le_rpow (α := -(1 / 2 + τ)) hY (div_nonneg hA hτ.le) h

-- Each sampled value uses only its own integration interval. Discarding everything outside it
-- preserves the primitive value and can only reduce the energy.
private theorem exists_sample_integrand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y X y τ : ℝ} (hY : 0 < Y) (hy : y ∈ Icc Y X) (g : ℝ → E) :
    ∃ k : ℝ → E, IntegrableOn (fun t ↦ t ^ (-(1 / 2 + τ)) * ‖k t‖) (Ioc Y X) ∧
      (∀ t, ‖k t‖ ≤ ‖g t‖) ∧ (∫ t in Y..y, k t) = ∫ t in Y..y, g t := by
  by_cases hg : IntervalIntegrable g volume Y y
  · let k := (Ioc Y y).indicator g
    have hYX := hy.1.trans hy.2
    have hk : IntervalIntegrable k volume Y X := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hYX]
      exact (hg.1.integrable_indicator measurableSet_Ioc).integrableOn
    have hw : ContinuousOn (fun t : ℝ ↦ t ^ (-(1 / 2 + τ))) (uIcc Y X) := by
      rw [uIcc_of_le hYX]
      exact continuousOn_id.rpow_const fun _ ht ↦ Or.inl (hY.trans_le ht.1).ne'
    refine ⟨k, ?_, fun t ↦ norm_indicator_le_norm_self _ _, ?_⟩
    · simpa only [mul_comm] using (hk.norm.mul_continuousOn hw).1
    · rw [intervalIntegral.integral_of_le hy.1, intervalIntegral.integral_of_le hy.1]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ indicator_of_mem ht _
  · exact ⟨0, by simp, fun t ↦ by simp, by simp [intervalIntegral.integral_undef hg]⟩

/-- A finite family with controlled initial size and derivative energy has a bounded number of
members exceeding `y^(1/2 + τ) / 2` somewhere in `[Y, X]`. The initial and derivative bounds have
budgets `A * Y * log Y` and `A * log t / t` respectively. In particular a per-member budget `M`
is used by taking `A = M * s.card`. -/
theorem card_filter_exists_norm_gt_rpow {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {Y X τ : ℝ} {A : ℝ≥0} {f g : ι → ℝ → E} (hY : 0 < Y) (hτ : 0 < τ)
    (hf : ∀ i ∈ s, ∀ y ∈ Icc Y X, f i y = f i Y + ∫ t in Y..y, g i t)
    (hstart : ∑ i ∈ s, ‖f i Y‖ ^ 2 ≤ (A : ℝ) * Y * Real.log Y)
    (henergy : ∀ᵐ t ∂volume.restrict (Ioc Y X), ∑ i ∈ s, ‖g i t‖ ^ 2 ≤ A * (Real.log t / t)) :
    letI := Classical.propDecidable
    ((s.filter fun i ↦ ∃ y ∈ Icc Y X, y ^ (1 / 2 + τ) / 2 < ‖f i y‖).card : ℝ) ≤
      (4 * (1 + 2 / τ) ^ 2 / τ) * A * Y ^ (-τ) := by
  classical
  let b := s.filter fun i ↦ ∃ y ∈ Icc Y X, y ^ (1 / 2 + τ) / 2 < ‖f i y‖
  have hsub : b ⊆ s := Finset.filter_subset _ _
  choose y hy hlarge using fun i : b ↦ (Finset.mem_filter.mp i.property).2
  let w (t : ℝ) : ℝ := t ^ (-(1 / 2 + τ))
  have hw₀ (t : ℝ) (ht : t ∈ Icc Y X) : 0 ≤ w t := Real.rpow_nonneg (hY.le.trans ht.1) _
  have hw : AntitoneOn w (Icc Y X) := fun t ht _ _ htu ↦
    Real.rpow_le_rpow_of_nonpos (hY.trans_le ht.1) htu (by linarith)
  choose k hwg hk hind using fun i : b ↦ exists_sample_integrand (τ := τ) hY (hy i) (g i)
  have hsample := sqrt_sum_sq_mul_primitive_le hy hw hw₀ hwg fun i ↦
    (hf i (hsub i.property) _ (hy i)).trans (congrArg (f i Y + ·) (hind i).symm)
  have hsum (F : ι → ℝ) : (∑ i : b, (F i) ^ 2) ≤ ∑ i ∈ s, (F i) ^ 2 := by
    rw [Finset.sum_coe_sort b (fun i ↦ (F i) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have hinitial := rpow_mul_sqrt_mul_log_le hY hτ A.coe_nonneg ((hsum _).trans hstart)
  have htail := integral_rpow_mul_sqrt_le hY hτ A.coe_nonneg (B := fun t ↦ ∑ i : b, ‖k i t‖ ^ 2)
    (henergy.mono fun t ht ↦ (Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hk i t) 2).trans ((hsum fun i ↦ ‖g i t‖).trans ht))
  have hcard : √((b.card : ℝ) / 4) ≤ √(∑ i : b, (w (y i) * ‖f i (y i)‖) ^ 2) := by
    apply Real.sqrt_le_sqrt
    calc
      (b.card : ℝ) / 4 = ∑ _i : b, (1 / 2 : ℝ) ^ 2 := by
        simp; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
        apply pow_le_pow_left₀ (by norm_num)
        have hpos := Real.rpow_pos_of_pos (hY.trans_le (hy i).1) (1 / 2 + τ)
        dsimp only [w]
        rw [Real.rpow_neg (hY.le.trans (hy i).1), inv_mul_eq_div, le_div_iff₀ hpos]
        calc
          1 / 2 * y i ^ (1 / 2 + τ) = y i ^ (1 / 2 + τ) / 2 := by ring
          _ ≤ _ := (hlarge i).le
  have h := hcard.trans (hsample.trans (add_le_add hinitial htail))
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (by positivity : 0 ≤ (b.card : ℝ) / 4)] at hsq
  calc
    (b.card : ℝ) ≤ 4 * (√((A : ℝ) / τ) * Y ^ (-τ / 2) +
        √((A : ℝ) / τ) * (2 / τ) * Y ^ (-τ / 2)) ^ 2 := by linarith
    _ = _ := by
      rw [show √((A : ℝ) / τ) * Y ^ (-τ / 2) + √((A : ℝ) / τ) * (2 / τ) * Y ^ (-τ / 2) =
        (1 + 2 / τ) * √((A : ℝ) / τ) * Y ^ (-τ / 2) by ring, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), ← Real.rpow_two (Y ^ (-τ / 2)), ← Real.rpow_mul hY.le,
        show -τ / 2 * 2 = -τ by ring]
      ring

end TauCeti
