/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.EchelonWronskianCuspOrder.AnalyticSerreExpansion

/-!
# Analytic closure of changing-weight Serre expansions

Absolute convergence of a shifted expansion at every point of the upper half-plane, for a
positive real cusp width, forces radius of convergence at least one for its residual power
series. This file proves that this radius bound is preserved by the native formal Serre iterate
and supplies the pointwise and locally uniform convergence required by the analytic bridge.
-/

public noncomputable section

open Complex Filter Set UpperHalfPlane
open TauCeti.EchelonWronskian

namespace TauCeti.EchelonWronskian

private lemma summable_norm_natCast_mul_of_radius (c : ℕ → ℂ) {y : ℂ}
    (hy : ‖y‖ₑ < (FormalMultilinearSeries.ofScalars ℂ c).radius) :
    Summable fun n : ℕ ↦ ‖(n : ℂ) * c n * y ^ n‖ := by
  obtain ⟨a, ha, C, -, hC⟩ :=
    (FormalMultilinearSeries.ofScalars ℂ c).norm_mul_pow_le_mul_pow_of_lt_radius hy
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_pow_mul_geometric_of_norm_lt_one 1 (r := a)
      (by rw [Real.norm_of_nonneg ha.1.le]; exact ha.2)).mul_left C)
  have hn := hC n
  rw [FormalMultilinearSeries.ofScalars_norm, coe_nnNorm] at hn
  calc
    ‖(n : ℂ) * c n * y ^ n‖ = ‖(n : ℂ)‖ * (‖c n‖ * ‖y‖ ^ n) := by
      rw [norm_mul, norm_mul, norm_pow, mul_assoc]
    _ ≤ n * (C * a ^ n) := by
      gcongr
      exact (Nat.norm_cast_le n).trans_eq (by rw [norm_one, mul_one])
    _ = C * (n ^ 1 * a ^ n) := by ring

private lemma one_le_radius_of_shifted_summable (w : ℝ) (hw : 0 < w) (alpha : ℂ)
    (B : PowerSeries ℂ)
    (hB : ∀ z ∈ upperHalfPlaneSet, Summable fun m ↦
      ‖shiftedExponentialTerm w alpha (fun r ↦ B.coeff r) m z‖) :
    (1 : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ B.coeff m)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  by_cases hr0 : r = 0
  · simp [hr0]
  have hrpos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
  have hrone : (r : ℝ) < 1 := by exact_mod_cast hr
  let y : ℝ := -(w * Real.log r) / (2 * Real.pi)
  have hy : 0 < y := by
    dsimp [y]
    exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hw (Real.log_neg hrpos hrone)))
      (mul_pos two_pos Real.pi_pos)
  let z : ℂ := Complex.I * y
  have hz : z ∈ upperHalfPlaneSet := by
    change 0 < z.im
    simp [z, hy]
  have hpow := summable_norm_powerSeriesTerm_of_shifted (w : ℂ) alpha B z (hB z hz)
  have hq : ‖complexCuspParameter (w : ℂ) z‖ = (r : ℝ) := by
    have hexp : (2 * Real.pi * Complex.I / (w : ℂ)) * z = (Real.log r : ℂ) := by
      simp only [z, y]
      push_cast
      field_simp [ne_of_gt hw, Real.pi_ne_zero]
      rw [pow_two, Complex.I_mul_I]
      ring
    rw [complexCuspParameter, hexp, Complex.norm_exp]
    simpa using Real.exp_log hrpos
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  simpa [FormalMultilinearSeries.ofScalars_norm, powerSeriesTerm, norm_mul, norm_pow, hq]
    using hpow

private lemma one_le_radius_formalShiftedDeriv (width alpha : ℂ) (B : PowerSeries ℂ)
    (hB : (1 : ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ B.coeff m)).radius) :
    (1 : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ
      (fun m ↦ (formalShiftedDeriv width alpha B).coeff m)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  let q : ℂ := r
  have hqr : ‖q‖ₑ <
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ B.coeff m)).radius := by
    have hqnorm : ‖q‖₊ = r := by
      ext
      simp [q]
    rw [eNorm_eq_nnNorm, hqnorm]
    exact hr.trans_le hB
  have hzero' := (FormalMultilinearSeries.ofScalars ℂ
    (fun m ↦ B.coeff m)).summable_norm_mul_pow hqr
  have hzero : Summable fun m ↦ ‖B.coeff m * q ^ m‖ := by
    apply hzero'.congr
    intro m
    rw [FormalMultilinearSeries.ofScalars_norm, coe_nnNorm, norm_mul, norm_pow]
  have heuler : Summable fun m : ℕ ↦ ‖(m : ℂ) * B.coeff m * q ^ m‖ :=
    summable_norm_natCast_mul_of_radius (fun m ↦ B.coeff m) hqr
  have hmajor : Summable fun m : ℕ ↦
      ‖alpha / width‖ * ‖B.coeff m * q ^ m‖ +
        ‖width⁻¹‖ * ‖(m : ℂ) * B.coeff m * q ^ m‖ :=
    (hzero.mul_left _).add (heuler.mul_left _)
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  refine Summable.of_norm_bounded
    (f := fun m : ℕ ↦ ‖FormalMultilinearSeries.ofScalars ℂ
      (fun k ↦ (formalShiftedDeriv width alpha B).coeff k) m‖ * (r : ℝ) ^ m)
    (g := fun m : ℕ ↦ ‖alpha / width‖ * ‖B.coeff m * q ^ m‖ +
      ‖width⁻¹‖ * ‖(m : ℂ) * B.coeff m * q ^ m‖) hmajor ?_
  intro m
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [FormalMultilinearSeries.ofScalars_norm, coeff_formalShiftedDeriv]
  simp only [q, Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq, norm_mul, norm_pow]
  calc
    ‖(alpha + (m : ℂ)) / width‖ * ‖B.coeff m‖ * (r : ℝ) ^ m =
        ‖alpha / width + (m : ℂ) * width⁻¹‖ *
          (‖B.coeff m‖ * (r : ℝ) ^ m) := by
      rw [div_eq_mul_inv, add_mul]
      ring_nf
    _ ≤ (‖alpha / width‖ + ‖(m : ℂ) * width⁻¹‖) *
          (‖B.coeff m‖ * (r : ℝ) ^ m) := by
      gcongr
      exact norm_add_le _ _
    _ = ‖alpha / width‖ * (‖B.coeff m‖ * (r : ℝ) ^ m) +
          ‖width⁻¹‖ * (‖(m : ℂ)‖ * ‖B.coeff m‖ * (r : ℝ) ^ m) := by
      simp only [norm_mul]
      ring

private lemma summable_powerSeriesTerm_of_one_le_radius (B : PowerSeries ℂ) (q : ℂ)
    (hB : (1 : ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ B.coeff m)).radius)
    (hq : ‖q‖ₑ < 1) : Summable fun m ↦ ‖powerSeriesTerm B q m‖ := by
  have hqr : ‖q‖ₑ <
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ B.coeff m)).radius :=
    hq.trans_le hB
  have hs := (FormalMultilinearSeries.ofScalars ℂ
    (fun m ↦ B.coeff m)).summable_norm_mul_pow hqr
  apply hs.congr
  intro m
  rw [FormalMultilinearSeries.ofScalars_norm, coe_nnNorm]
  simp [powerSeriesTerm, norm_pow]

private lemma one_le_radius_mul (E B : PowerSeries ℂ)
    (hE : (1 : ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ E.coeff m)).radius)
    (hB : (1 : ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ B.coeff m)).radius) :
    (1 : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ
      (fun m ↦ (E * B).coeff m)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  let q : ℂ := r
  have hq : ‖q‖ₑ < 1 := by
    have hqnorm : ‖q‖₊ = r := by
      ext
      simp [q]
    rw [eNorm_eq_nnNorm, hqnorm]
    exact hr
  have hprod := summable_norm_powerSeriesTerm_mul E B q
    (summable_powerSeriesTerm_of_one_le_radius E q hE hq)
    (summable_powerSeriesTerm_of_one_le_radius B q hB hq)
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  apply hprod.congr
  intro m
  rw [FormalMultilinearSeries.ofScalars_norm]
  simp [powerSeriesTerm, q, norm_pow]

private lemma one_le_radius_formalSerreStep (width currentWeight alpha : ℂ)
    (E B : PowerSeries ℂ)
    (hE : (1 : ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ E.coeff m)).radius)
    (hB : (1 : ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ B.coeff m)).radius) :
    (1 : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ
      (fun m ↦ (formalSerreStep width currentWeight alpha E B).coeff m)).radius := by
  let D := FormalMultilinearSeries.ofScalars ℂ
    (fun m ↦ (formalShiftedDeriv width alpha B).coeff m)
  let P := FormalMultilinearSeries.ofScalars ℂ (fun m ↦ (E * B).coeff m)
  have hD : (1 : ENNReal) ≤ D.radius :=
    one_le_radius_formalShiftedDeriv width alpha B hB
  have hP : (1 : ENNReal) ≤ P.radius := one_le_radius_mul E B hE hB
  have hscaled : (1 : ENNReal) ≤ ((currentWeight / 12) • P).radius :=
    hP.trans FormalMultilinearSeries.radius_le_smul
  have hneg : (1 : ENNReal) ≤ (-((currentWeight / 12) • P)).radius := by
    simpa using hscaled
  have hadd : (1 : ENNReal) ≤ (D + -((currentWeight / 12) • P)).radius :=
    (le_min hD hneg).trans (D.min_radius_le_radius_add (-((currentWeight / 12) • P)))
  have heq : FormalMultilinearSeries.ofScalars ℂ
      (fun m ↦ (formalSerreStep width currentWeight alpha E B).coeff m) =
      D + -((currentWeight / 12) • P) := by
    ext m
    simp [D, P, formalSerreStep_eq_formalShiftedDeriv, sub_eq_add_neg]
  rw [heq]
  exact hadd

private lemma one_le_radius_formalSerreIterate (width weight alpha : ℂ)
    (E B : PowerSeries ℂ)
    (hE : (1 : ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ E.coeff m)).radius)
    (hB : (1 : ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ B.coeff m)).radius) (j : ℕ) :
    (1 : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ
      (fun m ↦ (formalSerreIterate width weight alpha E j B).coeff m)).radius := by
  induction j with
  | zero => simpa
  | succ j ih =>
      rw [formalSerreIterate_succ]
      exact one_le_radius_formalSerreStep width (weight + 2 * j) alpha E
        (formalSerreIterate width weight alpha E j B) hE ih

private lemma norm_complexCuspParameter_lt_one (w : ℝ) (hw : 0 < w) (z : ℂ)
    (hz : z ∈ upperHalfPlaneSet) : ‖complexCuspParameter (w : ℂ) z‖ₑ < 1 := by
  rw [eNorm_eq_nnNorm, ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_one, coe_nnNorm]
  simp only [complexCuspParameter, Complex.norm_exp]
  have hre : ((2 * Real.pi * Complex.I / (w : ℂ)) * z).re =
      -(2 * Real.pi * z.im / w) := by
    field_simp [ne_of_gt hw, Real.pi_ne_zero]
    simp
    ring_nf
    have hwinv : w * w⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hw)
    calc
      -(Real.pi * z.im * w * w⁻¹ * 2) =
          -(Real.pi * z.im * (w * w⁻¹) * 2) := by ring
      _ = -(Real.pi * z.im * 2) := by rw [hwinv]; ring
  rw [hre, Real.exp_lt_one_iff]
  exact neg_neg_of_pos (div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hz) hw)

private lemma summable_shifted_of_one_le_radius (w : ℝ) (hw : 0 < w) (alpha : ℂ)
    (B : PowerSeries ℂ)
    (hB : (1 : ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ B.coeff m)).radius)
    (z : ℂ) (hz : z ∈ upperHalfPlaneSet) :
    Summable fun m ↦ ‖shiftedExponentialTerm (w : ℂ) alpha
      (fun r ↦ B.coeff r) m z‖ := by
  have hp := summable_powerSeriesTerm_of_one_le_radius B
    (complexCuspParameter (w : ℂ) z) hB
    (norm_complexCuspParameter_lt_one w hw z hz)
  have hs := hp.mul_left ‖shiftExponential (w : ℂ) alpha z‖
  apply hs.congr
  intro m
  rw [shiftedExponentialTerm_eq_shift_mul_powerSeriesTerm, norm_mul]

private def derivativeMajorant (w : ℝ) (alpha : ℂ) (B : PowerSeries ℂ)
    (zq zs : ℂ) (m : ℕ) : ℝ :=
  ‖2 * Real.pi * Complex.I / (w : ℂ)‖ * ‖shiftExponential (w : ℂ) alpha zs‖ *
    (‖alpha‖ * ‖powerSeriesTerm B (complexCuspParameter (w : ℂ) zq) m‖ +
      ‖(m : ℂ) * B.coeff m * complexCuspParameter (w : ℂ) zq ^ m‖)

private lemma derivativeMajorant_summable (w : ℝ) (hw : 0 < w) (alpha : ℂ)
    (B : PowerSeries ℂ)
    (hB : (1 : ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ B.coeff m)).radius)
    (zq zs : ℂ) (hzq : zq ∈ upperHalfPlaneSet) :
    Summable (derivativeMajorant w alpha B zq zs) := by
  have hqrad := norm_complexCuspParameter_lt_one w hw zq hzq
  have hqr : ‖complexCuspParameter (w : ℂ) zq‖ₑ <
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ B.coeff m)).radius :=
    hqrad.trans_le hB
  have hzero := summable_powerSeriesTerm_of_one_le_radius B
    (complexCuspParameter (w : ℂ) zq) hB hqrad
  have heuler := summable_norm_natCast_mul_of_radius (fun m ↦ B.coeff m) hqr
  unfold derivativeMajorant
  apply Summable.mul_left
  apply (hzero.mul_left ‖alpha‖).add
  simpa [powerSeriesTerm, mul_assoc] using heuler

private lemma norm_derivativeCoefficient_le (w : ℝ) (alpha : ℂ) (m : ℕ) :
    ‖2 * Real.pi * Complex.I * ((alpha + (m : ℂ)) / (w : ℂ))‖ ≤
      ‖2 * Real.pi * Complex.I / (w : ℂ)‖ * (‖alpha‖ + ‖(m : ℂ)‖) := by
  rw [show 2 * Real.pi * Complex.I * ((alpha + (m : ℂ)) / (w : ℂ)) =
    (2 * Real.pi * Complex.I / (w : ℂ)) * (alpha + (m : ℂ)) by ring, norm_mul]
  gcongr
  exact norm_add_le _ _

private lemma norm_derivativeShiftedTerm_le_derivativeMajorant (w : ℝ) (alpha : ℂ)
    (B : PowerSeries ℂ) (zq zs z : ℂ) (m : ℕ)
    (hqle : ‖complexCuspParameter (w : ℂ) z‖ ≤
      ‖complexCuspParameter (w : ℂ) zq‖)
    (hsle : ‖shiftExponential (w : ℂ) alpha z‖ ≤
      ‖shiftExponential (w : ℂ) alpha zs‖) :
    ‖(2 * Real.pi * Complex.I * ((alpha + (m : ℂ)) / (w : ℂ))) *
      shiftedExponentialTerm (w : ℂ) alpha (fun r ↦ B.coeff r) m z‖ ≤
      derivativeMajorant w alpha B zq zs m := by
  have hpoule : ‖powerSeriesTerm B (complexCuspParameter (w : ℂ) z) m‖ ≤
      ‖B.coeff m‖ * ‖complexCuspParameter (w : ℂ) zq‖ ^ m := by
    simp only [powerSeriesTerm, norm_mul, norm_pow]
    gcongr
  rw [shiftedExponentialTerm_eq_shift_mul_powerSeriesTerm]
  have hnorm :
      ‖(2 * Real.pi * Complex.I * ((alpha + (m : ℂ)) / (w : ℂ))) *
        (shiftExponential (w : ℂ) alpha z *
          powerSeriesTerm B (complexCuspParameter (w : ℂ) z) m)‖ =
        ‖2 * Real.pi * Complex.I * ((alpha + (m : ℂ)) / (w : ℂ))‖ *
          (‖shiftExponential (w : ℂ) alpha z‖ *
            ‖powerSeriesTerm B (complexCuspParameter (w : ℂ) z) m‖) := by
    simp only [norm_mul]
  rw [hnorm]
  unfold derivativeMajorant
  calc
    ‖2 * Real.pi * Complex.I * ((alpha + (m : ℂ)) / (w : ℂ))‖ *
          (‖shiftExponential (w : ℂ) alpha z‖ *
            ‖powerSeriesTerm B (complexCuspParameter (w : ℂ) z) m‖) ≤
        ‖2 * Real.pi * Complex.I * ((alpha + (m : ℂ)) / (w : ℂ))‖ *
          (‖shiftExponential (w : ℂ) alpha zs‖ *
            ‖powerSeriesTerm B (complexCuspParameter (w : ℂ) z) m‖) := by gcongr
    _ ≤ ‖2 * Real.pi * Complex.I * ((alpha + (m : ℂ)) / (w : ℂ))‖ *
          (‖shiftExponential (w : ℂ) alpha zs‖ *
            (‖B.coeff m‖ * ‖complexCuspParameter (w : ℂ) zq‖ ^ m)) := by gcongr
    _ ≤ ‖2 * Real.pi * Complex.I / (w : ℂ)‖ * (‖alpha‖ + ‖(m : ℂ)‖) *
          (‖shiftExponential (w : ℂ) alpha zs‖ *
            (‖B.coeff m‖ * ‖complexCuspParameter (w : ℂ) zq‖ ^ m)) := by
      gcongr
      exact norm_derivativeCoefficient_le w alpha m
    _ = ‖2 * Real.pi * Complex.I / (w : ℂ)‖ *
        ‖shiftExponential (w : ℂ) alpha zs‖ *
          (‖alpha‖ * ‖powerSeriesTerm B (complexCuspParameter (w : ℂ) zq) m‖ +
            ‖(m : ℂ) * B.coeff m * complexCuspParameter (w : ℂ) zq ^ m‖) := by
      simp only [powerSeriesTerm, norm_mul, norm_pow]
      ring

private lemma derivative_normal_of_one_le_radius (w : ℝ) (hw : 0 < w) (alpha : ℂ)
    (B : PowerSeries ℂ)
    (hB : (1 : ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ B.coeff m)).radius) :
    SummableLocallyUniformlyOn
      (fun m z ↦ (2 * Real.pi * Complex.I * ((alpha + m) / (w : ℂ))) *
        shiftedExponentialTerm (w : ℂ) alpha (fun r ↦ B.coeff r) m z)
      upperHalfPlaneSet := by
  apply SummableLocallyUniformlyOn_of_locally_bounded isOpen_upperHalfPlaneSet
  intro K hK hKc
  by_cases hKn : K.Nonempty
  · obtain ⟨zq, hzqK, hzq⟩ := hKc.exists_isMaxOn hKn
      (by simp only [complexCuspParameter]; fun_prop :
        ContinuousOn (fun z ↦ ‖complexCuspParameter (w : ℂ) z‖) K)
    obtain ⟨zs, hzsK, hzs⟩ := hKc.exists_isMaxOn hKn
      (by simp only [shiftExponential]; fun_prop :
        ContinuousOn (fun z ↦ ‖shiftExponential (w : ℂ) alpha z‖) K)
    have hzqU : zq ∈ upperHalfPlaneSet := hK hzqK
    refine ⟨derivativeMajorant w alpha B zq zs,
      derivativeMajorant_summable w hw alpha B hB zq zs hzqU, fun m z hz ↦ ?_⟩
    have hqle : ‖complexCuspParameter (w : ℂ) z‖ ≤
        ‖complexCuspParameter (w : ℂ) zq‖ := hzq hz
    have hsle : ‖shiftExponential (w : ℂ) alpha z‖ ≤
        ‖shiftExponential (w : ℂ) alpha zs‖ := hzs hz
    exact norm_derivativeShiftedTerm_le_derivativeMajorant w alpha B zq zs z m hqle hsle
  · refine ⟨0, summable_zero, fun m z hz ↦ ?_⟩
    exact False.elim (hKn ⟨z, hz⟩)

/-- For positive real cusp width, pointwise absolute convergence of the original residual
expansions derives both kinds of convergence needed for every native formal Serre iterate. -/
public theorem serreIterate_convergence_of_positive_width (w : ℝ) (hw : 0 < w)
    (weight alpha : ℂ) (E B : PowerSeries ℂ)
    (hE : ∀ z ∈ upperHalfPlaneSet, Summable fun m ↦
      ‖shiftedExponentialTerm (w : ℂ) 0 (fun r ↦ E.coeff r) m z‖)
    (hB : ∀ z ∈ upperHalfPlaneSet, Summable fun m ↦
      ‖shiftedExponentialTerm (w : ℂ) alpha (fun r ↦ B.coeff r) m z‖) :
    (∀ j z, z ∈ upperHalfPlaneSet → Summable fun m ↦
      ‖shiftedExponentialTerm (w : ℂ) alpha
        (fun r ↦ (formalSerreIterate (w : ℂ) weight alpha E j B).coeff r) m z‖) ∧
    (∀ j, SummableLocallyUniformlyOn
      (fun m z ↦ (2 * Real.pi * Complex.I * ((alpha + m) / (w : ℂ))) *
        shiftedExponentialTerm (w : ℂ) alpha
          (fun r ↦ (formalSerreIterate (w : ℂ) weight alpha E j B).coeff r) m z)
      upperHalfPlaneSet) := by
  have hErad := one_le_radius_of_shifted_summable w hw 0 E hE
  have hBrad := one_le_radius_of_shifted_summable w hw alpha B hB
  have hiter (j : ℕ) := one_le_radius_formalSerreIterate
    (w : ℂ) weight alpha E B hErad hBrad j
  constructor
  · intro j z hz
    exact summable_shifted_of_one_le_radius w hw alpha
      (formalSerreIterate (w : ℂ) weight alpha E j B) (hiter j) z hz
  · intro j
    exact derivative_normal_of_one_le_radius w hw alpha
      (formalSerreIterate (w : ℂ) weight alpha E j B) (hiter j)

end TauCeti.EchelonWronskian

end
