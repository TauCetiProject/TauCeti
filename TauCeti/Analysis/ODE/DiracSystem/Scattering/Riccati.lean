/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Bound
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Convolution.CausalExponential
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Exp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The Riccati representation of Dirac scattering

The phased reflection of the upper-right scattering entry, divided by transmission, satisfies a
Riccati equation. Absolute continuity gives the time law for locally integrable coefficients.

In the closed upper half-plane the real part of the Riccati primitive is nonnegative. For
`Im z > 0`, the forward exponential envelope bounds the Riccati variable in `L²` by the potential.
This bounds the norm of the finite Riccati primitive, hence its real part and the logarithm of the
finite transmission coefficient, by the squared `L²` norm of the potential divided by `Im z`. For a
potential square-integrable on the positive half-line, it also makes the potential times the
Riccati variable absolutely integrable there, with a common integrable majorant above each positive
imaginary height. The full and tail Riccati primitives are then bounded by the product of the
corresponding `L²` norm of the potential and its half-line `L²` norm, divided by `Im z`.
Multiplied by `Im z`, the difference between the half-line and cutoff Riccati primitives is
bounded by the product of the potential's tail and half-line `L²` norms.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

noncomputable section

open Complex ComplexConjugate MeasureTheory Set Matrix
open scoped Interval InnerProductSpace

namespace TauCeti

/-- The ratio `r(t,z) = e^{2izt} conj b(t, conj z) / a(t,z)` for the Dirac scattering system. -/
def diracScatteringRiccati (q : ℝ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  exp (2 * I * (t * z)) * conj (diracScatteringB q t (conj z)) / diracScatteringA q t z

/-- The phased ratio defining the Riccati variable. -/
theorem diracScatteringRiccati_def (q : ℝ → ℂ) (t : ℝ) (z : ℂ) :
    diracScatteringRiccati q t z =
      exp (2 * I * (t * z)) * conj (diracScatteringB q t (conj z)) / diracScatteringA q t z :=
  (rfl)

/-- The reflection coefficient `ρ(t,z) = b(t,z)/a(t,z)` for the Dirac scattering system. -/
def diracScatteringRho (q : ℝ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  diracScatteringB q t z / diracScatteringA q t z

/-- The ratio defining the reflection coefficient. -/
theorem diracScatteringRho_def (q : ℝ → ℂ) (t : ℝ) (z : ℂ) :
    diracScatteringRho q t z = diracScatteringB q t z / diracScatteringA q t z :=
  (rfl)

/-- The initial Riccati variable vanishes. -/
@[simp] theorem diracScatteringRiccati_zero (q : ℝ → ℂ) (z : ℂ) :
    diracScatteringRiccati q 0 z = 0 := by simp [diracScatteringRiccati_def]

/-- The initial reflection coefficient vanishes. -/
@[simp] theorem diracScatteringRho_zero (q : ℝ → ℂ) (z : ℂ) :
    diracScatteringRho q 0 z = 0 := by simp [diracScatteringRho_def]

/-- The Riccati variable of the zero potential vanishes at every time. -/
@[simp] theorem diracScatteringRiccati_zero_potential (t : ℝ) (z : ℂ) :
    diracScatteringRiccati 0 t z = 0 := by
  simp [diracScatteringRiccati_def, diracScatteringB_zero_potential]

/-- The reflection coefficient of the zero potential vanishes at every time. -/
@[simp] theorem diracScatteringRho_zero_potential (t : ℝ) (z : ℂ) :
    diracScatteringRho 0 t z = 0 := by
  simp [diracScatteringRho_def, diracScatteringB_zero_potential]

private def phase (z : ℂ) (s : ℝ) : ℂ := exp (2 * I * (s * z))
private def forwardBeta (q : ℝ → ℂ) (z : ℂ) (s : ℝ) : ℂ :=
  phase z s * diracScatteringMatrix q s z 0 1

variable {q : ℝ → ℂ} {t : ℝ} {z : ℂ}

private theorem exp_phase_mul_exp_neg_phase (z : ℂ) (s : ℝ) :
    exp (2 * I * (s * z)) * exp (-2 * I * (s * z)) = 1 := by
  have hneg : -2 * I * ((s : ℂ) * z) = -(2 * I * (s * z)) := by ring
  rw [hneg, ← exp_add, add_neg_cancel, exp_zero]

private theorem phase_eq_exp_mul_ofReal (z : ℂ) :
    phase z = fun s : ℝ ↦ exp ((2 * I * z) * s) := by
  funext s
  unfold phase
  congr 1
  ring

private theorem absContinuous_beta (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) :
    AbsolutelyContinuousOnInterval (forwardBeta q z) 0 t := by
  have hp : AbsolutelyContinuousOnInterval (phase z) 0 t :=
    (phase_eq_exp_mul_ofReal z).symm ▸
      Complex.absolutelyContinuousOnInterval_exp_mul_ofReal (2 * I * z) 0 t
  exact hp.fun_mul' (absolutelyContinuousOnInterval_diracScatteringMatrix_apply hq ht 0 1)

private theorem ae_hasDerivAt_a_beta_b (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) :
    ∀ᵐ s, s ∈ Ioo 0 t →
      HasDerivAt (fun r ↦ diracScatteringA q r z) (q s * forwardBeta q z s) s ∧
      HasDerivAt (forwardBeta q z)
        (2 * I * z * forwardBeta q z s + conj (q s) * diracScatteringA q s z) s ∧
      HasDerivAt (fun r ↦ diracScatteringB q r z)
        (q s * phase z s * diracScatteringMatrix q s z 0 0) s := by
  filter_upwards [ae_hasDerivAt_diracScatteringMatrix_apply (z := z) hq ht] with s hd hs
  have h := hd hs
  simp only [diracScatteringA_def, diracScatteringB_def]
  have hp : HasDerivAt (phase z) (2 * I * z * phase z s) s := by
    rw [phase_eq_exp_mul_ofReal]
    exact Complex.hasDerivAt_exp_mul_ofReal (2 * I * z) s
  refine ⟨(h 1 1).congr_deriv ?_, (hp.mul
    (h 0 1)).congr_deriv ?_, (h 1 0).congr_deriv ?_⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, diracScatteringCoeff_apply_one_zero,
      diracScatteringCoeff_apply_one_one, zero_mul, add_zero, forwardBeta, phase]
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, diracScatteringCoeff_apply_zero_zero,
      diracScatteringCoeff_apply_zero_one, zero_mul, zero_add, forwardBeta, phase]
    calc
      _ = 2 * I * z * (exp (2 * I * (s * z)) * diracScatteringMatrix q s z 0 1) +
          (exp (2 * I * (s * z)) * exp (-2 * I * (s * z))) *
            (conj (q s) * diracScatteringMatrix q s z 1 1) := by ring
      _ = _ := by rw [exp_phase_mul_exp_neg_phase, one_mul]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, diracScatteringCoeff_apply_one_zero,
      diracScatteringCoeff_apply_one_one, zero_mul, add_zero, phase]
    ring

private theorem forwardBeta_zero :
    forwardBeta q z 0 = 0 := by
  simp [forwardBeta, diracScatteringMatrix_zero, Matrix.one_apply_ne]

private theorem riccati_eq_beta_div (hq : IntegrableOn q (Icc 0 t)) {s : ℝ} (hs : s ∈ Icc 0 t) :
    diracScatteringRiccati q s z = forwardBeta q z s / diracScatteringA q s z := by
  rw [diracScatteringRiccati_def, forwardBeta, phase,
    diracScatteringMatrix_apply_zero_one (hq.mono_set (Icc_subset_Icc_right hs.2)) hs.1]

private theorem scatteringA_ne_zero (hq : IntegrableOn q (Icc 0 t)) (hz : 0 ≤ z.im)
    {s : ℝ} (hs : s ∈ Icc 0 t) : diracScatteringA q s z ≠ 0 :=
  diracScatteringA_ne_zero_of_im_nonneg (hq.mono_set (Icc_subset_Icc_right hs.2)) hs.1 hz

private theorem one_le_forwardEnergy (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t)
    (hz : 0 ≤ z.im) : 1 ≤ ‖diracScatteringA q t z‖ ^ 2 - ‖forwardBeta q z t‖ ^ 2 := by
  have ha' := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval
    (absolutelyContinuousOnInterval_diracScatteringA (z := z) hq ht)
  have hb' := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval
    (absContinuous_beta (z := z) hq ht)
  have hac : AbsolutelyContinuousOnInterval
      (fun s ↦ ‖diracScatteringA q s z‖ ^ 2 - ‖forwardBeta q z s‖ ^ 2) 0 t := by
    simpa only [sq, Pi.sub_def, Function.comp_apply] using (ha'.fun_mul ha').sub (hb'.fun_mul hb')
  have hd : ∀ᵐ s, s ∈ uIoc 0 t →
      HasDerivAt (fun r ↦ ‖diracScatteringA q r z‖ ^ 2 - ‖forwardBeta q z r‖ ^ 2)
        (4 * z.im * ‖forwardBeta q z s‖ ^ 2) s := by
    filter_upwards [ae_hasDerivAt_a_beta_b (z := z) hq ht,
      Measure.ae_ne volume t]
      with s hs hst hmem
    rw [uIoc_of_le ht] at hmem
    obtain ⟨hda, hdb, _⟩ := hs ⟨hmem.1, lt_of_le_of_ne hmem.2 hst⟩
    refine (hda.norm_sq.sub hdb.norm_sq).congr_deriv ?_
    rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, RCLike.inner_apply,
      RCLike.inner_apply, ← normSq_eq_norm_sq]
    -- In the real inner product on `ℂ` the off-diagonal terms have equal real parts.
    change 2 * ((q s * forwardBeta q z s) * conj (diracScatteringA q s z)).re -
      2 * ((2 * I * z * forwardBeta q z s + conj (q s) * diracScatteringA q s z) *
        conj (forwardBeta q z s)).re = 4 * z.im * normSq (forwardBeta q z s)
    simp only [normSq_apply, mul_re, mul_im, add_re, add_im, conj_re, conj_im,
      re_ofNat, im_ofNat, I_re, I_im]
    ring
  have hFTC := hac.integral_eq_sub_of_ae_hasDerivAt hd
  rw [diracScatteringA_zero, forwardBeta_zero, norm_one, norm_zero] at hFTC
  have hi : 0 ≤ ∫ s in (0 : ℝ)..t, 4 * z.im * ‖forwardBeta q z s‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ by positivity
  linarith

/-- The Riccati variable lies in the open unit disk in the closed upper half-plane. -/
theorem norm_diracScatteringRiccati_lt_one (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t)
    (hz : 0 ≤ z.im) : ‖diracScatteringRiccati q t z‖ < 1 := by
  rw [riccati_eq_beta_div hq ⟨ht, le_rfl⟩, norm_div]
  have h := one_le_forwardEnergy hq ht hz
  have ha := one_le_norm_diracScatteringA (z := z) hq ht hz
  have hb : ‖forwardBeta q z t‖ < ‖diracScatteringA q t z‖ := by
    by_contra! hle
    exact (not_le_of_gt zero_lt_one) (h.trans (sub_nonpos.mpr (by gcongr)))
  exact (div_lt_one (zero_lt_one.trans_le ha)).2 hb

/-- The Riccati ratio is absolutely continuous in time for integrable potentials. -/
theorem absolutelyContinuousOnInterval_diracScatteringRiccati_of_ne_zero
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hn : ∀ s ∈ Icc 0 t, diracScatteringA q s z ≠ 0) :
    AbsolutelyContinuousOnInterval (fun s ↦ diracScatteringRiccati q s z) 0 t := by
  refine ((absContinuous_beta (z := z) hq ht).fun_div
    (absolutelyContinuousOnInterval_diracScatteringA hq ht)
    (fun s hs ↦ hn s (uIcc_of_le ht ▸ hs))).congr ?_
  intro s hs
  exact (riccati_eq_beta_div hq (uIcc_of_le ht ▸ hs)).symm

/-- The Riccati ratio is absolutely continuous in time in the closed upper half-plane. -/
theorem absolutelyContinuousOnInterval_diracScatteringRiccati
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    AbsolutelyContinuousOnInterval (fun s ↦ diracScatteringRiccati q s z) 0 t :=
  absolutelyContinuousOnInterval_diracScatteringRiccati_of_ne_zero hq ht
    (fun _ ↦ scatteringA_ne_zero hq hz)

/-- The time derivative of the Riccati ratio satisfies the Dirac Riccati law almost everywhere. -/
theorem ae_hasDerivAt_diracScatteringRiccati_of_ne_zero
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) :
    ∀ᵐ s, s ∈ Ioo 0 t → diracScatteringA q s z ≠ 0 →
      HasDerivAt (fun r ↦ diracScatteringRiccati q r z)
        (2 * I * z * diracScatteringRiccati q s z + conj (q s) -
          q s * diracScatteringRiccati q s z ^ 2) s := by
  filter_upwards [ae_hasDerivAt_a_beta_b (z := z) hq ht] with s h hs hn
  obtain ⟨ha, hb, _⟩ := h hs
  have hmem : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
  rw [riccati_eq_beta_div hq hmem]
  refine ((hb.div ha hn).congr_deriv ?_).congr_of_eventuallyEq ?_
  · field_simp [hn]
  · filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
    exact riccati_eq_beta_div hq hr

/-- The Riccati ratio satisfies the Dirac Riccati equation almost everywhere in time in the
closed upper half-plane. -/
theorem ae_hasDerivAt_diracScatteringRiccati
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    ∀ᵐ s, s ∈ Ioo 0 t →
      HasDerivAt (fun r ↦ diracScatteringRiccati q r z)
        (2 * I * z * diracScatteringRiccati q s z + conj (q s) -
          q s * diracScatteringRiccati q s z ^ 2) s := by
  filter_upwards [ae_hasDerivAt_diracScatteringRiccati_of_ne_zero (z := z) hq ht] with s hd hs
  exact hd hs (scatteringA_ne_zero hq hz (Ioo_subset_Icc_self hs))

private theorem absContinuous_b (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) :
    AbsolutelyContinuousOnInterval (fun s ↦ diracScatteringB q s z) 0 t := by
  simpa only [diracScatteringB_def] using
    absolutelyContinuousOnInterval_diracScatteringMatrix_apply hq ht 1 0

/-- The unphased reflection ratio has the indicated time derivative almost everywhere. -/
theorem ae_hasDerivAt_diracScatteringRho_of_ne_zero
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) :
    ∀ᵐ s, s ∈ Ioo 0 t → diracScatteringA q s z ≠ 0 →
      HasDerivAt (fun r ↦ diracScatteringRho q r z)
        (q s * exp (2 * I * (s * z)) / diracScatteringA q s z ^ 2) s := by
  filter_upwards [ae_hasDerivAt_a_beta_b (z := z) hq ht] with s h hs hn
  obtain ⟨ha, _, hb⟩ := h hs
  have hq' := hq.mono_set (Icc_subset_Icc_right hs.2.le)
  simp only [diracScatteringRho_def]
  refine (hb.div ha hn).congr_deriv ?_
  congr 1
  have hdet := det_diracScatteringMatrix ((uIcc_of_le hs.1.le).symm ▸ hq') z
  rw [Matrix.det_fin_two, ← diracScatteringA_def, ← diracScatteringB_def] at hdet
  simp only [forwardBeta, phase]
  calc
    _ = q s * exp (2 * I * (s * z)) *
        (diracScatteringMatrix q s z 0 0 * diracScatteringA q s z -
          diracScatteringMatrix q s z 0 1 * diracScatteringB q s z) := by ring
    _ = _ := by rw [hdet, mul_one]

/-- In the closed upper half-plane, the time derivative of the reflection ratio is the
phased potential divided by the square of transmission, almost everywhere. -/
theorem ae_hasDerivAt_diracScatteringRho
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    ∀ᵐ s, s ∈ Ioo 0 t →
      HasDerivAt (fun r ↦ diracScatteringRho q r z)
        (q s * exp (2 * I * (s * z)) / diracScatteringA q s z ^ 2) s := by
  filter_upwards [ae_hasDerivAt_diracScatteringRho_of_ne_zero (z := z) hq ht] with s hd hs
  exact hd hs (scatteringA_ne_zero hq hz (Ioo_subset_Icc_self hs))

/-- The reflection ratio is the time integral of the phased potential divided by transmission
squared. -/
theorem diracScatteringRho_eq_integral_of_ne_zero
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hn : ∀ s ∈ Icc 0 t, diracScatteringA q s z ≠ 0) :
    diracScatteringRho q t z =
      ∫ s in (0 : ℝ)..t, q s * exp (2 * I * (s * z)) / diracScatteringA q s z ^ 2 := by
  have hac : AbsolutelyContinuousOnInterval (fun s ↦ diracScatteringRho q s z) 0 t := by
    simp only [diracScatteringRho_def]
    exact (absContinuous_b hq ht).fun_div
      (absolutelyContinuousOnInterval_diracScatteringA hq ht) (fun s hs ↦ hn s (uIcc_of_le ht ▸ hs))
  have h := hac.integral_eq_sub_of_ae_hasDerivAt
    (V := fun s ↦ q s * exp (2 * I * (s * z)) / diracScatteringA q s z ^ 2) ?_
  · simpa only [diracScatteringRho_zero, sub_zero] using h.symm
  · filter_upwards [ae_hasDerivAt_diracScatteringRho_of_ne_zero (z := z) hq ht,
      Measure.ae_ne volume t]
      with s hs hst hmem
    rw [uIoc_of_le ht] at hmem
    exact hs ⟨hmem.1, lt_of_le_of_ne hmem.2 hst⟩ (hn s ⟨hmem.1.le, hmem.2⟩)

/-- In the closed upper half-plane, the reflection ratio equals the time integral of the
phased potential divided by transmission squared. -/
theorem diracScatteringRho_eq_integral
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    diracScatteringRho q t z =
      ∫ s in (0 : ℝ)..t, q s * exp (2 * I * (s * z)) / diracScatteringA q s z ^ 2 :=
  diracScatteringRho_eq_integral_of_ne_zero hq ht (fun _ ↦ scatteringA_ne_zero hq hz)

/-- The transmission coefficient is the exponential of the primitive of the potential times
the Riccati ratio. -/
theorem diracScatteringA_eq_exp_integral_mul_riccati_of_ne_zero
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hn : ∀ s ∈ Icc 0 t, diracScatteringA q s z ≠ 0) :
    diracScatteringA q t z = exp (∫ s in (0 : ℝ)..t, q s * diracScatteringRiccati q s z) := by
  let F := fun u ↦ ∫ s in (0 : ℝ)..u, q s * diracScatteringRiccati q s z
  have hI : IntervalIntegrable (fun s ↦ q s * diracScatteringRiccati q s z) volume 0 t :=
    ((uIcc_of_le ht ▸ hq : IntegrableOn q (uIcc 0 t))).intervalIntegrable.mul_continuousOn
      (absolutelyContinuousOnInterval_diracScatteringRiccati_of_ne_zero hq ht hn).continuousOn
  have hF : AbsolutelyContinuousOnInterval F 0 t :=
    hI.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hE : AbsolutelyContinuousOnInterval (fun s ↦ exp (-F s)) 0 t :=
    hF.neg.cexp
  have hac := (absolutelyContinuousOnInterval_diracScatteringA (z := z) hq ht).fun_mul' hE
  have hd : ∀ᵐ s, s ∈ uIoc 0 t →
      HasDerivAt (fun r ↦ diracScatteringA q r z * exp (-F r)) 0 s := by
    filter_upwards [hI.ae_hasDerivAt_integral, ae_hasDerivAt_a_beta_b (z := z) hq ht,
      Measure.ae_ne volume t] with s hF' hs hst hmem
    have hmem' := uIoc_subset_uIcc hmem
    rw [uIoc_of_le ht] at hmem
    have ha := (hs ⟨hmem.1, lt_of_le_of_ne hmem.2 hst⟩).1
    have hdf : HasDerivAt F (q s * diracScatteringRiccati q s z) s :=
      hF' hmem' _ left_mem_uIcc
    refine (ha.mul hdf.neg.cexp).congr_deriv ?_
    have hr := riccati_eq_beta_div (z := z) hq (uIcc_of_le ht ▸ hmem')
    have hsne := hn s (uIcc_of_le ht ▸ hmem')
    rw [hr]
    field_simp [hsne]
    ring
  have hend := hac.integral_eq_sub_of_ae_hasDerivAt hd
  have hprod : diracScatteringA q t z * exp (-F t) = 1 := by
    apply sub_eq_zero.mp
    simpa only [intervalIntegral.integral_zero, F, intervalIntegral.integral_same, neg_zero,
      exp_zero, diracScatteringA_zero, mul_one] using hend.symm
  rw [exp_neg, mul_inv_eq_iff_eq_mul₀ (exp_ne_zero _), one_mul] at hprod
  exact hprod

/-- In the closed upper half-plane, transmission equals the exponential of the time integral
of the product of the potential and the Riccati ratio. -/
theorem diracScatteringA_eq_exp_integral_mul_riccati
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    diracScatteringA q t z = exp (∫ s in (0 : ℝ)..t, q s * diracScatteringRiccati q s z) :=
  diracScatteringA_eq_exp_integral_mul_riccati_of_ne_zero hq ht (fun _ ↦ scatteringA_ne_zero hq hz)

private def riccatiForcing (q : ℝ → ℂ) (z : ℂ) (s : ℝ) : ℂ :=
  conj (q s) - q s * diracScatteringRiccati q s z ^ 2

/-- The integrating-factor formula for the Riccati variable on a zero-free interval. -/
private theorem diracScatteringRiccati_eq_integral_of_ne_zero
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t)
    (hn : ∀ s ∈ Icc 0 t, diracScatteringA q s z ≠ 0) :
    diracScatteringRiccati q t z =
      ∫ s in (0 : ℝ)..t, exp (2 * I * ((t - s) * z)) * riccatiForcing q z s := by
  let W := fun s : ℝ ↦ exp (-2 * I * (s * z)) * diracScatteringRiccati q s z
  have hp : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ exp (-2 * I * (s * z))) 0 t := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      Complex.absolutelyContinuousOnInterval_exp_mul_ofReal (-2 * I * z) 0 t
  have hac : AbsolutelyContinuousOnInterval W 0 t :=
    hp.fun_mul' (absolutelyContinuousOnInterval_diracScatteringRiccati_of_ne_zero hq ht hn)
  have hd : ∀ᵐ s, s ∈ uIoc 0 t →
      HasDerivAt W (exp (-2 * I * (s * z)) * riccatiForcing q z s) s := by
    filter_upwards [ae_hasDerivAt_diracScatteringRiccati_of_ne_zero (z := z) hq ht,
      Measure.ae_ne volume t]
      with s hs hst hmem
    rw [uIoc_of_le ht] at hmem
    have hphase : HasDerivAt (fun r : ℝ ↦ exp (-2 * I * (r * z)))
        (-2 * I * z * exp (-2 * I * (s * z))) s := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        Complex.hasDerivAt_exp_mul_ofReal (-2 * I * z) s
    refine (hphase.mul
      (hs ⟨hmem.1, lt_of_le_of_ne hmem.2 hst⟩ (hn s ⟨hmem.1.le, hmem.2⟩))).congr_deriv ?_
    simp only [riccatiForcing]
    ring
  have h := hac.integral_eq_sub_of_ae_hasDerivAt hd
  simp only [W, diracScatteringRiccati_zero, mul_zero, sub_zero] at h
  calc
    _ = exp (2 * I * (t * z)) * (exp (-2 * I * (t * z)) * diracScatteringRiccati q t z) := by
      rw [← mul_assoc, exp_phase_mul_exp_neg_phase, one_mul]
    _ = _ := by
      rw [← h, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [← mul_assoc, ← exp_add]
      congr 2
      ring

private theorem norm_riccatiForcing_le (hq : IntegrableOn q (Icc 0 t)) (hz : 0 ≤ z.im)
    {s : ℝ} (hs : s ∈ Icc 0 t) :
    ‖riccatiForcing q z s‖ ≤ 2 * ‖q s‖ := by
  have hr := (norm_diracScatteringRiccati_lt_one
    (hq.mono_set (Icc_subset_Icc_right hs.2)) hs.1 hz).le
  calc
    _ ≤ ‖conj (q s)‖ + ‖q s * diracScatteringRiccati q s z ^ 2‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_conj, norm_mul, norm_pow, two_mul]
      exact add_le_add_right
        (mul_le_of_le_one_right (norm_nonneg (q s))
          (pow_le_one₀ (norm_nonneg (diracScatteringRiccati q s z)) hr)) _

/-- The Riccati variable is bounded by twice the potential convolved with the forward
exponential kernel of decay rate `2 Im z`. -/
theorem norm_diracScatteringRiccati_le_integral
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    ‖diracScatteringRiccati q t z‖ ≤
      2 * ∫ s in (0 : ℝ)..t, Real.exp (-2 * z.im * (t - s)) * ‖q s‖ := by
  rw [diracScatteringRiccati_eq_integral_of_ne_zero hq ht (fun _ ↦ scatteringA_ne_zero hq hz),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun s hs ↦ ?_) ?_
  · rw [norm_mul, Complex.norm_exp]
    have he : (2 * I * (((t : ℂ) - s) * z)).re = -2 * z.im * (t - s) := by
      simp only [mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat,
        I_re, I_im]
      ring
    rw [he]
    calc
      _ ≤ Real.exp (-2 * z.im * (t - s)) * (2 * ‖q s‖) :=
        mul_le_mul_of_nonneg_left (norm_riccatiForcing_le hq hz ⟨hs.1.le, hs.2⟩)
          (Real.exp_pos _).le
      _ = _ := by ring
  · have hi : IntervalIntegrable q volume 0 t :=
      (uIcc_of_le ht ▸ hq : IntegrableOn q (uIcc 0 t)).intervalIntegrable
    have he : Continuous (fun s : ℝ ↦ Real.exp (-2 * z.im * (t - s))) := by fun_prop
    exact (hi.norm.continuousOn_mul he.continuousOn).const_mul _

/-- In the closed upper half-plane, the Riccati variable is continuous on `[0, t]` for a potential
integrable there. -/
theorem continuousOn_diracScatteringRiccati_Icc (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    ContinuousOn (fun s ↦ diracScatteringRiccati q s z) (Icc 0 t) := by
  rw [← uIcc_of_le ht]
  exact (absolutelyContinuousOnInterval_diracScatteringRiccati hq ht hz).continuousOn

/-- In the closed upper half-plane, the Riccati variable is continuous on the positive half-line
for a potential locally integrable there. -/
theorem continuousOn_diracScatteringRiccati_Ici (hq : LocallyIntegrableOn q (Ici 0))
    (hz : 0 ≤ z.im) :
    ContinuousOn (fun s ↦ diracScatteringRiccati q s z) (Ici 0) :=
  continuousOn_Ici_of_forall_Icc fun _ hT ↦ continuousOn_diracScatteringRiccati_Icc
    (hq.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc) hT hz

/-- In the closed upper half-plane, the real part of the Riccati primitive on `[0, t]` is
nonnegative. -/
theorem re_intervalIntegral_mul_diracScatteringRiccati_nonneg (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    0 ≤ (∫ s in (0 : ℝ)..t, q s * diracScatteringRiccati q s z).re := by
  have ha := one_le_norm_diracScatteringA hq ht hz
  rwa [diracScatteringA_eq_exp_integral_mul_riccati hq ht hz, Complex.norm_exp,
    Real.one_le_exp_iff] at ha

/-- For `t ≥ 0` and `Im z > 0`, the norm of the Riccati primitive on `[0, t]` is at most the
squared `L²` norm of the potential on `[0, t]` divided by `Im z`. -/
theorem norm_intervalIntegral_mul_diracScatteringRiccati_le
    (hq : MemLp q 2 (volume.restrict (Icc 0 t))) (ht : 0 ≤ t) (hz : 0 < z.im) :
    ‖∫ s in (0 : ℝ)..t, q s * diracScatteringRiccati q s z‖ ≤
      lpNorm q 2 (volume.restrict (Icc 0 t)) ^ 2 / z.im := by
  have hi : IntegrableOn q (Icc 0 t) := hq.integrable (by norm_num)
  have hp := integral_mul_norm_le_of_causalExpVolterra_bound (rate := 2 * z.im) (c := 2)
    (by positivity) (by norm_num) hq
    ((continuousOn_diracScatteringRiccati_Icc hi ht hz.le).aestronglyMeasurable measurableSet_Icc)
    (by
      filter_upwards [ae_restrict_mem (μ := volume) (s := Icc 0 t) measurableSet_Icc] with s hs
      simpa only [neg_mul] using norm_diracScatteringRiccati_le_integral
        (hi.mono_set (Icc_subset_Icc_right (mem_Icc.mp hs).2)) (mem_Icc.mp hs).1 hz.le)
  refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
  simp only [norm_mul]
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  have hz' := hz.ne'
  exact hp.trans_eq (by field_simp)

/-- The real part of the finite Riccati primitive satisfies the same quadratic bound. -/
theorem re_intervalIntegral_mul_diracScatteringRiccati_le
    (hq : MemLp q 2 (volume.restrict (Icc 0 t))) (ht : 0 ≤ t) (hz : 0 < z.im) :
    (∫ s in (0 : ℝ)..t, q s * diracScatteringRiccati q s z).re ≤
      lpNorm q 2 (volume.restrict (Icc 0 t)) ^ 2 / z.im :=
  (Complex.re_le_norm _).trans (norm_intervalIntegral_mul_diracScatteringRiccati_le hq ht hz)

/-- For `t ≥ 0` and `Im z > 0`, the logarithm of the norm of the finite transmission coefficient
is at most the squared `L²` norm of the potential on `[0, t]` divided by `Im z`. -/
theorem log_norm_diracScatteringA_le_lpNorm_sq_div (hq : MemLp q 2 (volume.restrict (Icc 0 t)))
    (ht : 0 ≤ t) (hz : 0 < z.im) :
    Real.log ‖diracScatteringA q t z‖ ≤ lpNorm q 2 (volume.restrict (Icc 0 t)) ^ 2 / z.im := by
  rw [diracScatteringA_eq_exp_integral_mul_riccati (hq.integrable (by norm_num)) ht hz.le,
    Complex.norm_exp, Real.log_exp]
  exact re_intervalIntegral_mul_diracScatteringRiccati_le hq ht hz

/-- Above height `η ≥ 0`, the Riccati variable is dominated by twice the forward exponential
integral of rate `2η` of the potential's norm on the positive half-line. -/
private theorem norm_diracScatteringRiccati_le_causalExpVolterra (hq : IntegrableOn q (Icc 0 t))
    {η : ℝ} (hη : 0 ≤ η) (hz : η ≤ z.im) (ht : 0 ≤ t) :
    ‖diracScatteringRiccati q t z‖ ≤
      2 * causalExpVolterra (2 * η) ((Ici 0).indicator (fun s ↦ ‖q s‖)) t := by
  rw [causalExpVolterra_indicator_Ici ht]
  simp only [smul_eq_mul, neg_mul]
  refine (norm_diracScatteringRiccati_le_integral hq ht (hη.trans hz)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hq
  have he (u : ℝ) : Continuous (fun s : ℝ ↦ Real.exp (-2 * u * (t - s))) := by fun_prop
  have hcmp := intervalIntegral.integral_mono_on ht
    (hi.norm.continuousOn_mul (he z.im).continuousOn)
    (hi.norm.continuousOn_mul (he η).continuousOn) (by
      intro s hs
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (mem_Icc.mp hs).2)
      linarith)
  simpa only [← neg_mul] using hcmp

private theorem memLp_and_lpNorm_le_diracScatteringRiccati
    (hq : MemLp q 2 (volume.restrict (Ici 0))) (hz : 0 < z.im) :
    MemLp (fun s ↦ diracScatteringRiccati q s z) 2 (volume.restrict (Ici 0)) ∧
      lpNorm (fun s ↦ diracScatteringRiccati q s z) 2 (volume.restrict (Ici 0)) ≤
        lpNorm q 2 (volume.restrict (Ici 0)) / z.im := by
  have hl : LocallyIntegrableOn q (Ici 0) := hq.locallyIntegrableOn one_le_two
  obtain ⟨hm, hn⟩ := memLp_and_lpNorm_le_of_causalExpVolterra_indicator_bound
    (rate := 2 * z.im) (c := 2) (by positivity) (by norm_num) (by norm_num) measurableSet_Ici hq
    ((continuousOn_diracScatteringRiccati_Ici hl hz.le).aestronglyMeasurable measurableSet_Ici)
    (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with s hs
      exact norm_diracScatteringRiccati_le_causalExpVolterra
        (hq.integrableOn_Icc_of_Ici one_le_two) hz.le le_rfl hs)
  refine ⟨hm, hn.trans_eq ?_⟩
  have hz' := hz.ne'
  field_simp

/-- For a potential square-integrable on the positive half-line and `Im z > 0`, the Riccati
variable is square-integrable on the positive half-line. -/
theorem memLp_diracScatteringRiccati (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hz : 0 < z.im) :
    MemLp (fun s ↦ diracScatteringRiccati q s z) 2 (volume.restrict (Ici 0)) :=
  (memLp_and_lpNorm_le_diracScatteringRiccati hq hz).1

/-- For a potential square-integrable on the positive half-line and `Im z > 0`, the `L²` norm of
the Riccati variable on the positive half-line is at most `‖q‖₂ / Im z`. -/
theorem lpNorm_diracScatteringRiccati_le (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hz : 0 < z.im) :
    lpNorm (fun s ↦ diracScatteringRiccati q s z) 2 (volume.restrict (Ici 0)) ≤
      lpNorm q 2 (volume.restrict (Ici 0)) / z.im :=
  (memLp_and_lpNorm_le_diracScatteringRiccati hq hz).2

/-- For a potential square-integrable on the positive half-line and a height `η > 0`, one
integrable function on the positive half-line dominates the potential times the Riccati variable
for every `z` with `Im z ≥ η`; each such product is integrable there. -/
theorem exists_integrableOn_majorant_mul_diracScatteringRiccati
    (hq : MemLp q 2 (volume.restrict (Ici 0))) {η : ℝ} (hη : 0 < η) :
    ∃ H : ℝ → ℝ, IntegrableOn H (Ioi 0) ∧
      ∀ z : ℂ, η ≤ z.im →
        IntegrableOn (fun s ↦ q s * diracScatteringRiccati q s z) (Ioi 0) ∧
        ∀ s ∈ Ioi (0 : ℝ), ‖q s * diracScatteringRiccati q s z‖ ≤ H s := by
  have hl : LocallyIntegrableOn q (Ici 0) := hq.locallyIntegrableOn one_le_two
  let u := (Ici (0 : ℝ)).indicator (fun s ↦ ‖q s‖)
  let v := (2 : ℝ) • causalExpVolterra (2 * η) u
  have hu : MemLp u 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet).2 hq.norm
  have hv : MemLp v 2 volume :=
    (memLp_causalExpVolterra (by positivity : 0 < 2 * η) (by norm_num) hu).const_smul (2 : ℝ)
  have hH : IntegrableOn (fun s ↦ u s * v s) (Ioi 0) :=
    (hu.integrable_mul hv).integrableOn.congr_fun (fun s _ ↦ Pi.mul_apply _ _ s) measurableSet_Ioi
  refine ⟨fun s ↦ u s * v s, hH, fun z hz ↦ ?_⟩
  have hpoint (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      ‖q s * diracScatteringRiccati q s z‖ ≤ u s * v s := by
    have hs' : s ∈ Ici (0 : ℝ) := Ioi_subset_Ici_self hs
    rw [norm_mul]
    simp only [u, v, indicator_of_mem hs', Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_diracScatteringRiccati_le_causalExpVolterra
      (hq.integrableOn_Icc_of_Ici one_le_two) hη.le hz (mem_Ici.mp hs')) (norm_nonneg _)
  refine ⟨hH.mono' ?_ ?_, hpoint⟩
  · have hq' := (hq.mono_measure
      (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)).aestronglyMeasurable
    have hr := ((continuousOn_diracScatteringRiccati_Ici hl (hη.le.trans hz)).mono
      Ioi_subset_Ici_self).aestronglyMeasurable (μ := volume) measurableSet_Ioi
    exact (hq'.mul hr).congr (Filter.Eventually.of_forall fun s ↦ Pi.mul_apply _ _ s)
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
      with s hs
    exact hpoint s hs

/-- For a potential square-integrable on the positive half-line and `Im z > 0`, the potential
times the Riccati variable is absolutely integrable on the positive half-line. -/
theorem integrableOn_mul_diracScatteringRiccati (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hz : 0 < z.im) :
    IntegrableOn (fun s ↦ q s * diracScatteringRiccati q s z) (Ioi 0) := by
  obtain ⟨_, _, h⟩ := exists_integrableOn_majorant_mul_diracScatteringRiccati hq hz
  exact (h z le_rfl).1

/-- The norm of the Riccati primitive integrated against a measure dominated by
half-line Lebesgue measure is bounded by the product of the quadratic norm of the
potential for that measure and its full half-line quadratic norm, divided by `Im z`. -/
theorem norm_integral_mul_diracScatteringRiccati_le
    (hq : MemLp q 2 (volume.restrict (Ici 0))) (hz : 0 < z.im)
    {ν : Measure ℝ} (hν : ν ≤ volume.restrict (Ici 0)) :
    ‖∫ s, q s * diracScatteringRiccati q s z ∂ν‖ ≤
      lpNorm q 2 ν * (lpNorm q 2 (volume.restrict (Ici 0)) / z.im) := by
  have hr := memLp_diracScatteringRiccati hq hz
  exact ((hq.mono_measure hν).norm_integral_mul_le_lpNorm_mul_lpNorm (hr.mono_measure hν)).trans
    (mul_le_mul_of_nonneg_left
      ((lpNorm_mono_measure hr hν).trans (lpNorm_diracScatteringRiccati_le hq hz)) lpNorm_nonneg)

/-- For `t ≥ 0` and `Im z > 0`, the Riccati primitive tail is bounded by the product
of the potential's `L²` norms on `(t, ∞)` and `[0, ∞)`, divided by `Im z`. -/
theorem norm_setIntegral_Ioi_mul_diracScatteringRiccati_le
    (hq : MemLp q 2 (volume.restrict (Ici 0))) (ht : 0 ≤ t) (hz : 0 < z.im) :
    ‖∫ s in Ioi t, q s * diracScatteringRiccati q s z‖ ≤
      lpNorm q 2 (volume.restrict (Ioi t)) * (lpNorm q 2 (volume.restrict (Ici 0)) / z.im) :=
  norm_integral_mul_diracScatteringRiccati_le hq hz
    (Measure.restrict_mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht)) le_rfl)

/-- For `Im z > 0`, multiplying the difference between the infinite and cutoff Riccati
primitives by `Im z` bounds its norm by the product of the potential's tail and full
half-line quadratic norms. -/
theorem norm_ofReal_im_mul_setIntegral_Ioi_sub_intervalIntegral_mul_diracScatteringRiccati_le
    (hq : MemLp q 2 (volume.restrict (Ici 0))) (ht : 0 ≤ t) (hz : 0 < z.im) :
    ‖(z.im : ℂ) * (∫ s in Ioi 0, q s * diracScatteringRiccati q s z) -
      (z.im : ℂ) * ∫ s in (0 : ℝ)..t, q s * diracScatteringRiccati q s z‖ ≤
        lpNorm q 2 (volume.restrict (Ioi t)) * lpNorm q 2 (volume.restrict (Ici 0)) := by
  have hi := integrableOn_mul_diracScatteringRiccati hq hz
  have hsplit := intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi ht))
  rw [← mul_sub, ← hsplit, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hz.le]
  have hb := norm_setIntegral_Ioi_mul_diracScatteringRiccati_le hq ht hz
  exact (mul_le_mul_of_nonneg_left hb hz.le).trans_eq (by field_simp)

end TauCeti
