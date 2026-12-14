/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Burkholder.Support
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Measurability and growth of the Burkholder supporting vectors

The affine support for the radial Burkholder function has growth of degree `p - 1`.
Consequently its evaluation on two Lᵖ functions belongs to the conjugate Lᵖ space.
This justifies pairing the support with martingale differences using Hölder's inequality,
without finite-range assumptions. Strong measurability is preserved even in nonseparable
Hilbert spaces. The inverse radii in the explicit formulas are harmless for the norm bound,
including at zero radii.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 344–353.
* A. Osękowski, *Sharp Martingale and Semimartingale Inequalities*, Birkhäuser, 2012.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The supporting vectors preserve strong measurability of their two inputs, with no
separability assumption on either Hilbert space. -/
theorem _root_.MeasureTheory.StronglyMeasurable.burkholderSlope
    {Ω : Type*} [MeasurableSpace Ω] {f : Ω → H} {g : Ω → K}
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) {p : ℝ} (hp : 1 < p) :
    StronglyMeasurable (fun ω ↦ TauCeti.burkholderSlope p (f ω) (g ω)) := by
  have hs := hf.norm.add hg.norm
  have hpow (a : ℝ) : StronglyMeasurable (fun ω ↦ (‖f ω‖ + ‖g ω‖) ^ a) :=
    (hs.measurable.pow_const a).stronglyMeasurable
  have hx : StronglyMeasurable (fun ω ↦ (-2 / ‖f ω‖ : ℝ) • f ω) :=
    (stronglyMeasurable_const.div hf.norm).smul hf
  have hy : StronglyMeasurable (fun ω ↦ (2 / ‖g ω‖ : ℝ) • g ω) :=
    (stronglyMeasurable_const.div hg.norm).smul hg
  have hxy : StronglyMeasurable (fun ω ↦ ((-2 : ℝ) • f ω, (2 : ℝ) • g ω)) :=
    (stronglyMeasurable_const.smul hf).prodMk (stronglyMeasurable_const.smul hg)
  have hcoef (a b : ℝ) : StronglyMeasurable (fun ω ↦ (‖f ω‖ + ‖g ω‖) ^ a / b) :=
    (hpow a).div stronglyMeasurable_const
  rcases lt_trichotomy p 2 with h₂ | rfl | h₂
  · simp_rw [TauCeti.burkholderSlope_of_lt_two hp h₂]
    simpa only [Pi.smul_def, Pi.smul_apply, Pi.smul_apply', Pi.add_apply,
      Pi.neg_apply, neg_div] using
      (((hcoef (p - 1) (p - 1)).smul (hx.prodMk stronglyMeasurable_const)).add
        ((hcoef (p - 2) (p - 2)).neg.smul hxy)).const_smul (p ^ (3 - p) * (2 - p) / 2)
  · simpa only [TauCeti.burkholderSlope_two] using hxy
  · simp_rw [TauCeti.burkholderSlope_of_two_lt h₂]
    simpa only [Pi.smul_def, Pi.smul_apply, Pi.smul_apply', Pi.sub_apply] using
      (((hcoef (p - 2) (p - 2)).smul hxy).sub
        ((hcoef (p - 1) (p - 1)).smul (stronglyMeasurable_const.prodMk hy))).const_smul
          (p ^ (3 - p) * (p - 1) ^ p * (p - 2) / 2)

/-- The supporting vectors also preserve almost everywhere strong measurability. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.burkholderSlope
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → H} {g : Ω → K}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {p : ℝ} (hp : 1 < p) :
    AEStronglyMeasurable (fun ω ↦ TauCeti.burkholderSlope p (f ω) (g ω)) μ := by
  apply (hf.stronglyMeasurable_mk.burkholderSlope
    hg.stronglyMeasurable_mk hp).aestronglyMeasurable.congr
  filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with ω hfω hgω
  rw [hfω, hgω]

omit [CompleteSpace H] [CompleteSpace K] in
private theorem norm_slope_pair_le (x : H) (y : K) :
    ‖((-2 : ℝ) • x, (2 : ℝ) • y)‖ ≤ 2 * (‖x‖ + ‖y‖) := by
  simp only [Prod.norm_def, norm_smul, norm_neg, Real.norm_ofNat]
  exact max_le (by nlinarith [norm_nonneg y]) (by nlinarith [norm_nonneg x])

omit [CompleteSpace H] [InnerProductSpace ℝ K] [CompleteSpace K] in
private theorem norm_slope_unit_left_le (x : H) :
    ‖((-2 / ‖x‖ : ℝ) • x, (0 : K))‖ ≤ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [Prod.norm_def, norm_smul, norm_div, norm_ne_zero_iff.mpr hx]

omit [InnerProductSpace ℝ H] [CompleteSpace H] [CompleteSpace K] in
private theorem norm_slope_unit_right_le (y : K) :
    ‖((0 : H), (2 / ‖y‖ : ℝ) • y)‖ ≤ 2 := by
  simpa only [Prod.norm_def, max_comm, neg_div, neg_smul, norm_neg] using
    norm_slope_unit_left_le (K := H) y

private theorem norm_burkholderSlope_le_low {p : ℝ} (hp : 1 < p) (h₂ : p < 2)
    (x : H) (y : K) :
    ‖burkholderSlope p x y‖ ≤
      |p ^ (3 - p) * (2 - p) / 2| * (2 / (p - 1) + 2 / (2 - p)) *
        (‖x‖ + ‖y‖) ^ (p - 1) := by
  by_cases hs : ‖x‖ + ‖y‖ = 0
  · have hx : x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x, norm_nonneg y])
    have hy : y = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x, norm_nonneg y])
    simp [hx, hy, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  have hs : 0 < ‖x‖ + ‖y‖ := lt_of_le_of_ne (by positivity) (Ne.symm hs)
  have hpow : (‖x‖ + ‖y‖) ^ (p - 2) * (‖x‖ + ‖y‖) =
      (‖x‖ + ‖y‖) ^ (p - 1) := by
    rw [← Real.rpow_add_one hs.ne']; congr 1; ring
  rw [burkholderSlope_of_lt_two hp h₂, norm_smul]
  calc
    _ ≤ |p ^ (3 - p) * (2 - p) / 2| *
        (‖((‖x‖ + ‖y‖) ^ (p - 1) / (p - 1)) •
          ((-2 / ‖x‖ : ℝ) • x, (0 : K))‖ +
        ‖(-(‖x‖ + ‖y‖) ^ (p - 2) / (p - 2)) • ((-2 : ℝ) • x, (2 : ℝ) • y)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
    _ ≤ |p ^ (3 - p) * (2 - p) / 2| *
        (|((‖x‖ + ‖y‖) ^ (p - 1) / (p - 1))| * 2 +
        |(-(‖x‖ + ‖y‖) ^ (p - 2) / (p - 2))| * (2 * (‖x‖ + ‖y‖))) := by
      simp only [norm_smul, Real.norm_eq_abs]
      gcongr
      · exact norm_slope_unit_left_le x
      · exact norm_slope_pair_le x y
    _ = _ := by
      simp only [abs_div, abs_neg, abs_of_nonneg (Real.rpow_nonneg hs.le _),
        abs_of_pos (by linarith : 0 < p - 1),
        abs_of_neg (by linarith : p - 2 < 0)]
      rw [show -(p - 2) = 2 - p by ring]
      conv_rhs => rw [mul_assoc]
      congr 1
      field_simp [show p - 1 ≠ 0 by linarith, show p - 2 ≠ 0 by linarith,
        show 2 - p ≠ 0 by linarith]
      nlinarith [hpow]

private theorem norm_burkholderSlope_le_high {p : ℝ} (hp : 2 < p) (x : H) (y : K) :
    ‖burkholderSlope p x y‖ ≤
      |p ^ (3 - p) * (p - 1) ^ p * (p - 2) / 2| * (2 / (p - 2) + 2 / (p - 1)) *
        (‖x‖ + ‖y‖) ^ (p - 1) := by
  have hs : 0 ≤ ‖x‖ + ‖y‖ := by positivity
  have hpow : (‖x‖ + ‖y‖) ^ (p - 2) * (‖x‖ + ‖y‖) =
      (‖x‖ + ‖y‖) ^ (p - 1) := by
    rw [← Real.rpow_add_one' hs (by linarith : p - 2 + 1 ≠ 0)]; congr 1; ring
  rw [burkholderSlope_of_two_lt hp, norm_smul]
  calc
    _ ≤ |p ^ (3 - p) * (p - 1) ^ p * (p - 2) / 2| *
        (‖((‖x‖ + ‖y‖) ^ (p - 2) / (p - 2)) • ((-2 : ℝ) • x, (2 : ℝ) • y)‖ +
        ‖((‖x‖ + ‖y‖) ^ (p - 1) / (p - 1)) • ((0 : H), (2 / ‖y‖ : ℝ) • y)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)
    _ ≤ |p ^ (3 - p) * (p - 1) ^ p * (p - 2) / 2| *
        (|((‖x‖ + ‖y‖) ^ (p - 2) / (p - 2))| * (2 * (‖x‖ + ‖y‖)) +
        |((‖x‖ + ‖y‖) ^ (p - 1) / (p - 1))| * 2) := by
      simp only [norm_smul, Real.norm_eq_abs]
      gcongr
      · exact norm_slope_pair_le x y
      · exact norm_slope_unit_right_le y
    _ = _ := by
      simp only [abs_div, abs_of_nonneg (Real.rpow_nonneg hs _),
        abs_of_pos (by linarith : 0 < p - 2),
        abs_of_pos (by linarith : 0 < p - 1)]
      conv_rhs => rw [mul_assoc]
      congr 1
      field_simp [show p - 1 ≠ 0 by linarith, show p - 2 ≠ 0 by linarith,
        show 2 - p ≠ 0 by linarith]
      nlinarith [hpow]

/-- The affine supporting vectors have growth of degree `p - 1`, uniformly in the two
Hilbert spaces and including zero radii. -/
theorem exists_norm_burkholderSlope_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : H) (y : K),
      ‖burkholderSlope p x y‖ ≤ C * (‖x‖ + ‖y‖) ^ (p - 1) := by
  rcases lt_trichotomy p 2 with h₂ | rfl | h₂
  · exact ⟨_, by positivity, norm_burkholderSlope_le_low hp h₂⟩
  · refine ⟨2, by norm_num, fun x y ↦ ?_⟩
    simpa only [burkholderSlope_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
      norm_slope_pair_le x y
  · exact ⟨_, by positivity, norm_burkholderSlope_le_high h₂⟩

/-- Evaluating the affine supporting vectors on two Lᵖ functions gives an element of
Lᵖ′. The measure is arbitrary, and the two Hilbert spaces may differ. -/
theorem _root_.MeasureTheory.MemLp.burkholderSlope
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → H} {g : Ω → K}
    {p : ℝ} (hf : MemLp f (.ofReal p) μ) (hg : MemLp g (.ofReal p) μ) (hp : 1 < p) :
    MemLp (fun ω ↦ TauCeti.burkholderSlope p (f ω) (g ω))
      (.ofReal (Real.conjExponent p)) μ := by
  obtain ⟨C, _, hbound⟩ := TauCeti.exists_norm_burkholderSlope_le (H := H) (K := K) hp
  have hS := hf.norm.add hg.norm
  have hpow := hS.norm_rpow_div (q := ENNReal.ofReal (p - 1))
    (Or.inl (ENNReal.ofReal_pos.mpr (by linarith : 0 < p)).ne') ENNReal.ofReal_ne_top
  have hpow : MemLp (fun ω ↦ (‖f ω‖ + ‖g ω‖) ^ (p - 1))
      (.ofReal (Real.conjExponent p)) μ := by
    simpa only [Real.conjExponent, ENNReal.ofReal_div_of_pos (by linarith : 0 < p - 1),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ p - 1), Pi.add_apply,
      Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using hpow
  apply hpow.of_le_mul (hf.aestronglyMeasurable.burkholderSlope hg.aestronglyMeasurable hp)
  exact Filter.Eventually.of_forall fun ω ↦ by
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)] using
      hbound (f ω) (g ω)

end TauCeti
