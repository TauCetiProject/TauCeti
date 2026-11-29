/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.ODE.Gronwall.CoshSinh
import TauCeti.Analysis.ODE.Propagator
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Norm bounds for the scattering functions

Let `q` be integrable on `[0, t]` with `t ≥ 0`, let `L = ∫₀ᵗ |q|`, and let `z` be in the closed
upper half-plane. The scattering functions `a = (G_q)₂₂` and `b = (G_q)₂₁`
(`TauCeti.diracScatteringA`, `TauCeti.diracScatteringB`) satisfy

* `|a(t, z)| ≤ cosh L` and `|a(t, z) - 1| ≤ cosh L - 1`
  (`TauCeti.norm_diracScatteringA_le`, `TauCeti.norm_diracScatteringA_sub_one_le`);
* `|b(t, z)| ≤ sinh L` and `|b(t, z) - ∫₀ᵗ q(s) e^{2isz} ds| ≤ sinh L - L`
  (`TauCeti.norm_diracScatteringB_le`, `TauCeti.norm_diracScatteringB_sub_integral_le`).

The rescaled backward row also gives the lower bound
`1 ≤ |a(t, z)|² - |b(t, z)|²` in the closed upper half-plane. In particular `a` has no zeros
there, and the quotient `b/a` has norm strictly less than one.

## Implementation notes

The bottom row of `N(t, s)`, the propagator of the scattering coefficient from `s` to `t`, solves
the backward integral equation (`TauCeti.propagator_eq_one_add_integral_right`). With
`m(s) = N(t, s)₂₂` and `n(s) = e^{-2isz} N(t, s)₂₁` it reads
`n(s) = ∫ₛᵗ e^{2i(r - s)z} q(r) m(r) dr` and `m(s) = 1 + ∫ₛᵗ conj q(r) n(r) dr`. For `Im z ≥ 0` the
factor `e^{2i(r - s)z}` has modulus at most `1`, so `|n| ≤ ∫ₛᵗ |q| |m|` and
`|m| ≤ 1 + ∫ₛᵗ |q| |n|`, and the comparison with `cosh` and `sinh`
(`TauCeti.le_cosh_and_le_sinh_of_le_integral`) bounds them. At `s = 0`, `m(0) = a(t, z)` and
`n(0) = b(t, z)`. This avoids expanding the Dyson series.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open MeasureTheory Set Matrix Complex ComplexConjugate intervalIntegral
open scoped Interval

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ} {z : ℂ}

/-- `|e^{2i u z}| ≤ 1` for `u ≥ 0` and `Im z ≥ 0`. -/
private theorem norm_exp_two_I_mul_le_one (hz : 0 ≤ z.im) {u : ℝ} (hu : 0 ≤ u) :
    ‖exp (2 * I * (u * z))‖ ≤ 1 := by
  rw [norm_exp, Real.exp_le_one_iff]
  simp only [mul_re, re_ofNat, I_re, im_ofNat, I_im, ofReal_re, ofReal_im, mul_im]
  nlinarith

/-- The bottom-right entry `m(s) = N(t, s)₂₂` of the propagator from `s` to `t`. -/
private noncomputable def bm (q : ℝ → ℂ) (z : ℂ) (t s : ℝ) : ℂ :=
  euclideanEntryCLM ℂ 1 1 (propagator (fun r ↦ toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
    (diracScatteringCoeff q z r)) t s)

/-- The rescaled bottom-left entry `n(s) = e^{-2isz} N(t, s)₂₁`. -/
private noncomputable def bn (q : ℝ → ℂ) (z : ℂ) (t s : ℝ) : ℂ :=
  exp (-2 * I * (s * z)) * euclideanEntryCLM ℂ 1 0
    (propagator (fun r ↦ toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracScatteringCoeff q z r)) t s)

/-- `m` and `n` are continuous on `[0, t]`. -/
private theorem continuousOn_bm_bn (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) :
    ContinuousOn (bm q z t) (Icc 0 t) ∧ ContinuousOn (bn q z t) (Icc 0 t) := by
  have hNc := continuousOn_propagator_right
    (integrableOn_toEuclideanCLM_diracScatteringCoeff hq z) (⟨ht, le_rfl⟩ : t ∈ Icc 0 t)
  exact ⟨(euclideanEntryCLM ℂ 1 1).continuous.comp_continuousOn hNc,
    (by fun_prop : Continuous fun s : ℝ ↦ exp (-2 * I * (s * z))).continuousOn.mul
      ((euclideanEntryCLM ℂ 1 0).continuous.comp_continuousOn hNc)⟩

/-- **The backward equations of the bottom row.** For `s ∈ [0, t]`,
`m(s) = 1 + ∫ₛᵗ conj q(r) n(r) dr` and `n(s) = ∫ₛᵗ e^{2i(r - s)z} q(r) m(r) dr`. -/
private theorem bm_bn_eq (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) {s : ℝ}
    (hs : s ∈ Icc 0 t) :
    bm q z t s = 1 + ∫ r in s..t, conj (q r) * bn q z t r ∧
      bn q z t s = ∫ r in s..t, exp (2 * I * ((r - s) * z)) * q r * bm q z t r := by
  set P := fun r ↦ toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracScatteringCoeff q z r)
    with hPdef
  have hP : IntegrableOn P (Icc 0 t) := integrableOn_toEuclideanCLM_diracScatteringCoeff hq z
  have htt : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hNP := intervalIntegrable_propagator_comp_right hP hs htt
  -- The entries of the backward integral equation.
  have hback (i j : Fin 2) : euclideanEntryCLM ℂ i j (propagator P t s) =
      euclideanEntryCLM ℂ i j 1 + ∫ r in s..t,
        ∑ k, euclideanEntryCLM ℂ i k (propagator P t r) * diracScatteringCoeff q z r k j := by
    rw [propagator_eq_one_add_integral_right hP hs htt, map_add,
      ← (euclideanEntryCLM ℂ i j).intervalIntegral_comp_comm hNP]
    simp only [P, euclideanEntryCLM_comp_toEuclideanCLM]
  simp only [bm, bn, ← hPdef]
  constructor
  · rw [hback 1 1]
    congr 1
    · simp
    refine integral_congr fun r _ ↦ ?_
    rw [Fin.sum_univ_two, diracScatteringCoeff_apply_zero_one, diracScatteringCoeff_apply_one_one]
    ring
  · rw [hback 1 0, (by simp : euclideanEntryCLM ℂ (1 : Fin 2) 0 1 = 0), zero_add,
      ← intervalIntegral.integral_const_mul]
    refine integral_congr fun r _ ↦ ?_
    have he : exp (2 * I * ((r - s) * z)) = exp (-2 * I * (s * z)) * exp (2 * I * (r * z)) := by
      rw [← exp_add]; ring_nf
    rw [Fin.sum_univ_two, diracScatteringCoeff_apply_one_zero, diracScatteringCoeff_apply_zero_zero,
      he]
    ring

/-- The core estimate: for every `s ∈ [0, t]`, `|m(s)| ≤ cosh Lₛ`, `|n(s)| ≤ sinh Lₛ` and
`|m(s) - 1| ≤ cosh Lₛ - 1`, where `Lₛ = ∫ₛᵗ |q|`. -/
private theorem bounds_aux (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) {s : ℝ}
    (hs : s ∈ Icc 0 t) :
    ‖bm q z t s‖ ≤ Real.cosh (∫ r in s..t, ‖q r‖) ∧ ‖bn q z t s‖ ≤ Real.sinh (∫ r in s..t, ‖q r‖) ∧
      ‖bm q z t s - 1‖ ≤ Real.cosh (∫ r in s..t, ‖q r‖) - 1 := by
  obtain ⟨hmc, hnc⟩ := continuousOn_bm_bn (z := z) hq ht
  have hqn : IntegrableOn (fun r ↦ ‖q r‖) (Icc 0 t) := hq.norm
  have hsub {s : ℝ} (hs : s ∈ Icc 0 t) : uIcc s t ⊆ Icc 0 t := uIcc_subset_Icc hs ⟨ht, le_rfl⟩
  have hqi {s : ℝ} (hs : s ∈ Icc 0 t) : IntervalIntegrable (fun r ↦ ‖q r‖) volume s t :=
    (hqn.mono_set (hsub hs)).intervalIntegrable
  have hnle (s : ℝ) (hs : s ∈ Icc 0 t) : ‖bn q z t s‖ ≤ ∫ r in s..t, ‖q r‖ * ‖bm q z t r‖ := by
    rw [(bm_bn_eq hq ht hs).2]
    refine norm_integral_le_of_norm_le hs.2 (ae_of_all _ fun r hr ↦ ?_)
      ((hqi hs).mul_continuousOn (hmc.norm.mono (hsub hs)))
    rw [norm_mul, norm_mul]
    calc ‖exp (2 * I * ((r - s) * z))‖ * ‖q r‖ * ‖bm q z t r‖ ≤ 1 * ‖q r‖ * ‖bm q z t r‖ := by
          gcongr
          simpa using norm_exp_two_I_mul_le_one hz (sub_nonneg.2 hr.1.le)
      _ = ‖q r‖ * ‖bm q z t r‖ := by rw [one_mul]
  have hm1le (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖bm q z t s - 1‖ ≤ ∫ r in s..t, ‖q r‖ * ‖bn q z t r‖ := by
    rw [(bm_bn_eq hq ht hs).1, add_sub_cancel_left]
    refine norm_integral_le_of_norm_le hs.2 (ae_of_all _ fun r _ ↦ ?_)
      ((hqi hs).mul_continuousOn (hnc.norm.mono (hsub hs)))
    rw [norm_mul, RCLike.norm_conj]
  have hmle (s : ℝ) (hs : s ∈ Icc 0 t) : ‖bm q z t s‖ ≤ 1 + ∫ r in s..t, ‖q r‖ * ‖bn q z t r‖ := by
    calc ‖bm q z t s‖ = ‖1 + (bm q z t s - 1)‖ := by rw [add_sub_cancel]
      _ ≤ 1 + ‖bm q z t s - 1‖ := (norm_add_le _ _).trans_eq (by rw [norm_one])
      _ ≤ _ := add_le_add le_rfl (hm1le s hs)
  have hcmp (s : ℝ) (hs : s ∈ Icc 0 t) := le_cosh_and_le_sinh_of_le_integral hqn
    (ae_of_all _ fun r ↦ norm_nonneg _) hmc.norm hnc.norm hmle hnle hs
  refine ⟨(hcmp s hs).1, (hcmp s hs).2, (hm1le s hs).trans ?_⟩
  -- `∫ₛᵗ |q| |n| ≤ ∫ₛᵗ |q| sinh L = cosh Lₛ - 1`.
  rw [cosh_integral_eq_one_add_integral hqn hs, add_sub_cancel_left]
  refine integral_mono_on hs.2 ((hqi hs).mul_continuousOn (hnc.norm.mono (hsub hs)))
    ((hqi hs).mul_continuousOn ((Real.continuous_sinh.comp_continuousOn
      hqn.continuousOn_intervalIntegral_left).mono (hsub hs)))
    fun r hr ↦ mul_le_mul_of_nonneg_left (hcmp r ⟨hs.1.trans hr.1, hr.2⟩).2 (norm_nonneg _)

/-- At `s = 0` the bottom row of `N(t, s)` is `(b(t, z), a(t, z))`. -/
private theorem bm_bn_zero (q : ℝ → ℂ) (t : ℝ) (z : ℂ) :
    bm q z t 0 = diracScatteringA q t z ∧ bn q z t 0 = diracScatteringB q t z := by
  rw [bm, bn, ← toEuclideanCLM_diracScatteringMatrix, euclideanEntryCLM_toEuclideanCLM,
    euclideanEntryCLM_toEuclideanCLM]
  simp [diracScatteringA_def, diracScatteringB_def]

/-- **The Dyson bound for `a`.** For `q` integrable on `[0, t]` with `t ≥ 0` and `Im z ≥ 0`,
`|a(t, z)| ≤ cosh ∫₀ᵗ |q|`. -/
theorem norm_diracScatteringA_le (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    ‖diracScatteringA q t z‖ ≤ Real.cosh (∫ s in (0 : ℝ)..t, ‖q s‖) := by
  rw [← (bm_bn_zero q t z).1]
  exact (bounds_aux hq ht hz ⟨le_rfl, ht⟩).1

/-- **The Dyson bound for `a - 1`.** For `q` integrable on `[0, t]` with `t ≥ 0` and `Im z ≥ 0`,
`|a(t, z) - 1| ≤ cosh (∫₀ᵗ |q|) - 1`. -/
theorem norm_diracScatteringA_sub_one_le (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t)
    (hz : 0 ≤ z.im) :
    ‖diracScatteringA q t z - 1‖ ≤ Real.cosh (∫ s in (0 : ℝ)..t, ‖q s‖) - 1 := by
  rw [← (bm_bn_zero q t z).1]
  exact (bounds_aux hq ht hz ⟨le_rfl, ht⟩).2.2

/-- **The Dyson bound for `b`.** For `q` integrable on `[0, t]` with `t ≥ 0` and `Im z ≥ 0`,
`|b(t, z)| ≤ sinh ∫₀ᵗ |q|`. -/
theorem norm_diracScatteringB_le (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    ‖diracScatteringB q t z‖ ≤ Real.sinh (∫ s in (0 : ℝ)..t, ‖q s‖) := by
  rw [← (bm_bn_zero q t z).2]
  exact (bounds_aux hq ht hz ⟨le_rfl, ht⟩).2.1

/-- **The first-order Dyson bound for `b`.** For `q` integrable on `[0, t]` with `t ≥ 0` and
`Im z ≥ 0`, `|b(t, z) - ∫₀ᵗ q(s) e^{2isz} ds| ≤ sinh L - L` with `L = ∫₀ᵗ |q|`. -/
theorem norm_diracScatteringB_sub_integral_le (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t)
    (hz : 0 ≤ z.im) :
    ‖diracScatteringB q t z - ∫ s in (0 : ℝ)..t, q s * exp (2 * I * (s * z))‖ ≤
      Real.sinh (∫ s in (0 : ℝ)..t, ‖q s‖) - ∫ s in (0 : ℝ)..t, ‖q s‖ := by
  set m := bm q z t
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hqn : IntegrableOn (fun r ↦ ‖q r‖) (Icc 0 t) := hq.norm
  have hsub : uIcc 0 t ⊆ Icc 0 t := uIcc_subset_Icc h0 ⟨ht, le_rfl⟩
  have hqi : IntervalIntegrable q volume 0 t := (hq.mono_set hsub).intervalIntegrable
  have hqni : IntervalIntegrable (fun r ↦ ‖q r‖) volume 0 t :=
    (hqn.mono_set hsub).intervalIntegrable
  have hmc : ContinuousOn m (uIcc 0 t) := (continuousOn_bm_bn hq ht).1.mono hsub
  have hLc := hqn.continuousOn_intervalIntegral_left.mono hsub
  have he : ContinuousOn (fun r : ℝ ↦ exp (2 * I * (r * z))) (uIcc 0 t) := by fun_prop
  -- `b - ∫ q e^{2isz} = ∫ e^{2isz} q (m - 1)`.
  have hb : diracScatteringB q t z - ∫ s in (0 : ℝ)..t, q s * exp (2 * I * (s * z)) =
      ∫ r in (0 : ℝ)..t, exp (2 * I * (r * z)) * q r * (m r - 1) := by
    rw [← (bm_bn_zero q t z).2, (bm_bn_eq hq ht h0).2]
    simp only [ofReal_zero, sub_zero]
    rw [← intervalIntegral.integral_sub]
    · refine integral_congr fun r _ ↦ ?_
      simp only [m]
      ring
    · exact (hqi.continuousOn_mul he).mul_continuousOn hmc
    · exact hqi.mul_continuousOn he
  rw [hb, sinh_integral_eq_integral hqn h0]
  calc ‖∫ r in (0 : ℝ)..t, exp (2 * I * (r * z)) * q r * (m r - 1)‖
      ≤ ∫ r in (0 : ℝ)..t, ‖q r‖ * (Real.cosh (∫ u in r..t, ‖q u‖) - 1) := by
        refine norm_integral_le_of_norm_le ht (ae_of_all _ fun r hr ↦ ?_)
          (hqni.mul_continuousOn ((Real.continuous_cosh.comp_continuousOn hLc).sub
            continuousOn_const))
        have hr' : r ∈ Icc 0 t := Ioc_subset_Icc_self hr
        rw [norm_mul, norm_mul]
        calc ‖exp (2 * I * (r * z))‖ * ‖q r‖ * ‖m r - 1‖ ≤ 1 * ‖q r‖ * ‖m r - 1‖ := by
              gcongr; exact norm_exp_two_I_mul_le_one hz hr'.1
          _ ≤ ‖q r‖ * (Real.cosh (∫ u in r..t, ‖q u‖) - 1) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left (bounds_aux hq ht hz hr').2.2 (norm_nonneg _)
    _ = (∫ r in (0 : ℝ)..t, ‖q r‖ * Real.cosh (∫ u in r..t, ‖q u‖)) - ∫ r in (0 : ℝ)..t, ‖q r‖ := by
        simp_rw [mul_sub, mul_one]
        exact intervalIntegral.integral_sub
          (hqni.mul_continuousOn (Real.continuous_cosh.comp_continuousOn hLc)) hqni

/-- Almost-everywhere derivatives of the rescaled backward row. -/
private theorem ae_hasDerivAt_bm_bn (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) :
    ∀ᵐ s, s ∈ Ioo 0 t →
      HasDerivAt (bm q z t) (-(conj (q s) * bn q z t s)) s ∧
      HasDerivAt (bn q z t) (-(q s * bm q z t s) - 2 * I * z * bn q z t s) s := by
  let P := fun r ↦ toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracScatteringCoeff q z r)
  filter_upwards [ae_hasDerivAt_propagator_right
    (integrableOn_toEuclideanCLM_diracScatteringCoeff hq z) (⟨ht, le_rfl⟩ : t ∈ Icc 0 t)]
    with s hds hs
  have hentry (i j : Fin 2) :
      HasDerivAt (fun r ↦ euclideanEntryCLM ℂ i j (propagator P t r))
        (-(∑ k, euclideanEntryCLM ℂ i k (propagator P t s) * diracScatteringCoeff q z s k j))
        s := by
    have hd := (((euclideanEntryCLM ℂ i j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (hds hs))
    simp only [ContinuousLinearMap.coe_restrictScalars', map_neg,
      euclideanEntryCLM_comp_toEuclideanCLM] at hd
    exact hd
  constructor
  · refine (hentry 1 1).congr_deriv ?_
    simp only [Fin.sum_univ_two, diracScatteringCoeff_apply_zero_one,
      diracScatteringCoeff_apply_one_one, mul_zero, add_zero, bn, P]
    ring
  · have he : HasDerivAt (fun r : ℝ ↦ exp (-2 * I * (r * z)))
        (-2 * I * z * exp (-2 * I * (s * z))) s := by
      have h := (((hasDerivAt_id (s : ℂ)).mul_const z).const_mul (-2 * I)).cexp.comp_ofReal
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    refine (he.mul (hentry 1 0)).congr_deriv ?_
    simp only [Fin.sum_univ_two, diracScatteringCoeff_apply_zero_zero,
      diracScatteringCoeff_apply_one_zero, mul_zero, zero_add, bm, bn, P]
    have heq : exp (-2 * I * (s * z)) * exp (2 * I * (s * z)) = 1 := by
      rw [← exp_add, show -2 * I * ((s : ℂ) * z) + 2 * I * (s * z) = 0 by ring, exp_zero]
    calc
      _ = -2 * I * z * (exp (-2 * I * (s * z)) *
            euclideanEntryCLM ℂ (1 : Fin 2) 0 (propagator P t s)) -
          (exp (-2 * I * (s * z)) * exp (2 * I * (s * z))) *
            (q s * euclideanEntryCLM ℂ (1 : Fin 2) 1 (propagator P t s)) := by ring
      _ = _ := by rw [heq, one_mul]; ring

/-- The squared norm difference of the rescaled backward row is absolutely continuous. -/
private theorem absolutelyContinuousOnInterval_rowEnergy (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) :
    AbsolutelyContinuousOnInterval (fun s ↦ ‖bm q z t s‖ ^ 2 - ‖bn q z t s‖ ^ 2) 0 t := by
  have hN := absolutelyContinuousOnInterval_propagator_right
    (integrableOn_toEuclideanCLM_diracScatteringCoeff hq z) (⟨ht, le_rfl⟩ : t ∈ Icc 0 t)
  have hm : AbsolutelyContinuousOnInterval (bm q z t) 0 t :=
    (euclideanEntryCLM ℂ (1 : Fin 2) 1).lipschitzWith.comp_absolutelyContinuousOnInterval hN
  have he : ContDiff ℝ 1 (fun s : ℝ ↦ exp (-2 * I * (s * z))) := by
    have hof : ContDiff ℝ 1 (fun s : ℝ ↦ (s : ℂ)) := ofRealCLM.contDiff
    fun_prop
  have heac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ exp (-2 * I * (s * z))) 0 t :=
    he.contDiffOn.absolutelyContinuousOnInterval
  have hn : AbsolutelyContinuousOnInterval (bn q z t) 0 t :=
    heac.fun_mul'
      ((euclideanEntryCLM ℂ (1 : Fin 2) 0).lipschitzWith.comp_absolutelyContinuousOnInterval hN)
  have hm' := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hm
  have hn' := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hn
  simpa only [sq, Pi.sub_def, Function.comp_apply] using (hm'.fun_mul hm').sub (hn'.fun_mul hn')

/-- The off-diagonal terms cancel in the derivative of the squared norm difference. -/
private theorem ae_hasDerivAt_rowEnergy (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) :
    ∀ᵐ s, s ∈ uIoc 0 t →
      HasDerivAt (fun r ↦ ‖bm q z t r‖ ^ 2 - ‖bn q z t r‖ ^ 2)
        (-(4 * z.im * ‖bn q z t s‖ ^ 2)) s := by
  filter_upwards [ae_hasDerivAt_bm_bn (z := z) hq ht, Measure.ae_ne volume t] with s hs hst hmem
  rw [uIoc_of_le ht] at hmem
  obtain ⟨hm, hn⟩ := hs ⟨hmem.1, lt_of_le_of_ne hmem.2 hst⟩
  refine (hm.norm_sq.sub hn.norm_sq).congr_deriv ?_
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, RCLike.inner_apply,
    RCLike.inner_apply, ← normSq_eq_norm_sq]
  -- The real component of the complex scalar inner product is `Complex.re`.
  change 2 * (-(conj (q s) * bn q z t s) * conj (bm q z t s)).re -
    2 * ((-(q s * bm q z t s) - 2 * I * z * bn q z t s) * conj (bn q z t s)).re =
      -(4 * z.im * normSq (bn q z t s))
  simp only [normSq_apply, neg_re, neg_im, sub_re, sub_im, mul_re, mul_im, conj_re,
    conj_im, re_ofNat, im_ofNat, I_re, I_im]
  ring

/-- In the closed upper half-plane the scattering functions satisfy
`1 ≤ |a(t,z)|² - |b(t,z)|²`. The backward row energy is nonincreasing in the initial time and
equals one at the final time. -/
theorem one_le_norm_diracScatteringA_sq_sub_norm_diracScatteringB_sq
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    1 ≤ ‖diracScatteringA q t z‖ ^ 2 - ‖diracScatteringB q t z‖ ^ 2 := by
  have hac := absolutelyContinuousOnInterval_rowEnergy (z := z) hq ht
  have hFTC := hac.integral_eq_sub_of_ae_hasDerivAt (ae_hasDerivAt_rowEnergy hq ht)
  have hi : 0 ≤ ∫ s in (0 : ℝ)..t, 4 * z.im * ‖bn q z t s‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ by positivity
  rw [intervalIntegral.integral_neg, (bm_bn_zero q t z).1, (bm_bn_zero q t z).2] at hFTC
  have hm : bm q z t t = 1 := by simp [bm, propagator_self]
  have hn : bn q z t t = 0 := by simp [bn, propagator_self]
  rw [hm, hn, norm_one, norm_zero] at hFTC
  linarith

/-- The transmission scattering function has norm at least one in the closed upper half-plane. -/
theorem one_le_norm_diracScatteringA (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    1 ≤ ‖diracScatteringA q t z‖ := by
  have h := one_le_norm_diracScatteringA_sq_sub_norm_diracScatteringB_sq hq ht hz
  nlinarith [sq_nonneg ‖diracScatteringB q t z‖, norm_nonneg (diracScatteringA q t z)]

/-- The reflection numerator has strictly smaller norm than the transmission function. -/
theorem norm_diracScatteringB_lt_norm_diracScatteringA
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    ‖diracScatteringB q t z‖ < ‖diracScatteringA q t z‖ := by
  have h := one_le_norm_diracScatteringA_sq_sub_norm_diracScatteringB_sq hq ht hz
  nlinarith [norm_nonneg (diracScatteringB q t z), norm_nonneg (diracScatteringA q t z)]

/-- The transmission function has no zeros in the closed upper half-plane. -/
theorem diracScatteringA_ne_zero_of_im_nonneg
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    diracScatteringA q t z ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (one_le_norm_diracScatteringA hq ht hz))

/-- The Schur bound for the reflection quotient, including its quantitative gap from one. -/
theorem inv_norm_diracScatteringA_sq_le_one_sub_norm_div_sq
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    1 / ‖diracScatteringA q t z‖ ^ 2 ≤
      1 - ‖diracScatteringB q t z / diracScatteringA q t z‖ ^ 2 := by
  have h := one_le_norm_diracScatteringA_sq_sub_norm_diracScatteringB_sq hq ht hz
  have ha := norm_pos_iff.mpr (diracScatteringA_ne_zero_of_im_nonneg hq ht hz)
  rw [norm_div, div_pow, le_sub_iff_add_le, ← add_div]
  exact (div_le_iff₀ (pow_pos ha 2)).mpr (by linarith)

/-- The reflection quotient is holomorphic on an open neighbourhood of the closed upper
half-plane, namely the nonvanishing locus of the transmission function. -/
theorem exists_isOpen_differentiableOn_diracScatteringB_div_diracScatteringA
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) :
    ∃ U : Set ℂ, IsOpen U ∧ {z : ℂ | 0 ≤ z.im} ⊆ U ∧
      DifferentiableOn ℂ (fun z ↦ diracScatteringB q t z / diracScatteringA q t z) U := by
  have hqi : IntegrableOn q (uIcc 0 t) := uIcc_of_le ht ▸ hq
  have ha := differentiable_diracScatteringA hqi
  have hb := differentiable_diracScatteringB hqi
  exact ⟨{z | diracScatteringA q t z ≠ 0}, isOpen_ne_fun ha.continuous continuous_const,
    fun _ hz ↦ diracScatteringA_ne_zero_of_im_nonneg hq ht hz,
    hb.differentiableOn.div ha.differentiableOn fun _ hz ↦ hz⟩


/-! ### Quantitative estimates between truncation times -/

private theorem intervalIntegrable_conj_potential {a b : ℝ}
    (hq : IntervalIntegrable q volume a b) :
    IntervalIntegrable (fun s ↦ conj (q s)) volume a b :=
  ⟨conjCLE.toContinuousLinearMap.integrable_comp hq.1,
    conjCLE.toContinuousLinearMap.integrable_comp hq.2⟩

private theorem bm_bn_eq_from_cutoff {T : ℝ} (hq : IntegrableOn q (Icc 0 T))
    {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    bm q z T s = bm q z T t + ∫ r in s..t, conj (q r) * bn q z T r ∧
      bn q z T s = exp (2 * I * ((t - s) * z)) * bn q z T t +
        ∫ r in s..t, exp (2 * I * ((r - s) * z)) * q r * bm q z T r := by
  have hT : 0 ≤ T := hs.trans (hst.trans htT)
  have hsT : s ∈ Icc 0 T := ⟨hs, hst.trans htT⟩
  have htT' : t ∈ Icc 0 T := ⟨hs.trans hst, htT⟩
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  obtain ⟨hmc, hnc⟩ := continuousOn_bm_bn (z := z) hq hT
  have hi {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
      IntervalIntegrable q volume a b :=
    (hq.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hm {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
      IntervalIntegrable (fun r ↦ conj (q r) * bn q z T r) volume a b :=
    (intervalIntegrable_conj_potential (hi ha hb)).mul_continuousOn
      (hnc.mono (uIcc_subset_Icc ha hb))
  have hn {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
      IntervalIntegrable (fun r : ℝ ↦ exp (2 * I * ((r - s) * z)) * q r * bm q z T r)
        volume a b := by
    have he : Continuous (fun r : ℝ ↦ exp (2 * I * ((r - s) * z))) := by fun_prop
    exact ((hi ha hb).continuousOn_mul he.continuousOn).mul_continuousOn
      (hmc.mono (uIcc_subset_Icc ha hb))
  constructor
  · rw [(bm_bn_eq hq hT hsT).1, (bm_bn_eq hq hT htT').1,
      ← integral_add_adjacent_intervals (hm hsT htT') (hm htT' hTT)]
    abel
  · rw [(bm_bn_eq hq hT hsT).2, (bm_bn_eq hq hT htT').2,
      ← integral_add_adjacent_intervals (hn hsT htT') (hn htT' hTT),
      ← intervalIntegral.integral_const_mul, add_comm]
    congr 1
    refine integral_congr fun r _ ↦ ?_
    have he : exp (2 * I * ((r - s) * z)) =
        exp (2 * I * ((t - s) * z)) * exp (2 * I * ((r - t) * z)) := by
      rw [← exp_add]
      congr 1
      ring
    rw [he]
    ring

private theorem norm_bm_sub_le_cutoff {T : ℝ} (hq : IntegrableOn q (Icc 0 T))
    (ht : 0 ≤ t) (htT : t ≤ T) {s : ℝ} (hs : s ∈ Icc 0 t) :
    ‖bm q z T s - bm q z t s‖ ≤
      ‖bm q z T t - 1‖ + ∫ r in s..t, ‖q r‖ * ‖bn q z T r - bn q z t r‖ := by
  have hqt := hq.mono_set (Icc_subset_Icc_right htT)
  have hsub := uIcc_subset_Icc hs (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  have hncT := (continuousOn_bm_bn (z := z) hq (ht.trans htT)).2.mono
    (hsub.trans (Icc_subset_Icc_right htT))
  have hnct := (continuousOn_bm_bn (z := z) hqt ht).2.mono hsub
  have hi : IntervalIntegrable q volume s t := (hqt.mono_set hsub).intervalIntegrable
  have heq : bm q z T s - bm q z t s =
      (bm q z T t - 1) + ∫ r in s..t, conj (q r) * (bn q z T r - bn q z t r) := by
    rw [(bm_bn_eq_from_cutoff hq hs.1 hs.2 htT).1, (bm_bn_eq hqt ht hs).1]
    simp_rw [mul_sub]
    have hic := intervalIntegrable_conj_potential hi
    rw [integral_sub (hic.mul_continuousOn hncT) (hic.mul_continuousOn hnct)]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine norm_integral_le_of_norm_le hs.2 (ae_of_all _ fun r _ ↦ ?_)
    (hi.norm.mul_continuousOn (hncT.sub hnct).norm)
  rw [norm_mul, RCLike.norm_conj]

private theorem norm_bn_sub_le_cutoff {T : ℝ} (hq : IntegrableOn q (Icc 0 T))
    (ht : 0 ≤ t) (htT : t ≤ T) (hz : 0 ≤ z.im) {s : ℝ} (hs : s ∈ Icc 0 t) :
    ‖bn q z T s - bn q z t s‖ ≤ ‖bn q z T t‖ +
      ∫ r in s..t, ‖q r‖ * ‖bm q z T r - bm q z t r‖ := by
  have hqt := hq.mono_set (Icc_subset_Icc_right htT)
  have hsub := uIcc_subset_Icc hs (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  have hmcT := (continuousOn_bm_bn (z := z) hq (ht.trans htT)).1.mono
    (hsub.trans (Icc_subset_Icc_right htT))
  have hmct := (continuousOn_bm_bn (z := z) hqt ht).1.mono hsub
  have hi : IntervalIntegrable q volume s t := (hqt.mono_set hsub).intervalIntegrable
  let k : ℝ → ℂ := fun r ↦ exp (2 * I * ((r - s) * z)) * q r
  have he : Continuous (fun r : ℝ ↦ exp (2 * I * ((r - s) * z))) := by fun_prop
  have hki : IntervalIntegrable k volume s t := hi.continuousOn_mul he.continuousOn
  have heq : bn q z T s - bn q z t s = exp (2 * I * ((t - s) * z)) * bn q z T t +
      ∫ r in s..t, k r * (bm q z T r - bm q z t r) := by
    rw [(bm_bn_eq_from_cutoff hq hs.1 hs.2 htT).2, (bm_bn_eq hqt ht hs).2, add_sub_assoc]
    simp_rw [mul_sub]
    exact congrArg (_ + ·) (integral_sub
      (hki.mul_continuousOn hmcT) (hki.mul_continuousOn hmct)).symm
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    simpa only [ofReal_sub] using norm_exp_two_I_mul_le_one hz (sub_nonneg.mpr hs.2)
  · refine norm_integral_le_of_norm_le hs.2 (ae_of_all _ fun r hr ↦ ?_)
      (hi.norm.mul_continuousOn (hmcT.sub hmct).norm)
    simp only [k, norm_mul]
    have hk := norm_exp_two_I_mul_le_one hz (sub_nonneg.mpr hr.1.le)
    rw [ofReal_sub] at hk
    calc
      _ ≤ (1 * ‖q r‖) * ‖bm q z T r - bm q z t r‖ := by gcongr
      _ = _ := by rw [one_mul]

/-- The sum of the changes in the transmission and reflection coefficients between two forward
truncation times is bounded by the difference of the exponentials of their accumulated masses.
The bound is uniform on the closed upper half-plane. -/
theorem norm_diracScatteringA_sub_add_norm_diracScatteringB_sub_le {T : ℝ}
    (hq : IntegrableOn q (Icc 0 T)) (ht : 0 ≤ t) (htT : t ≤ T) (hz : 0 ≤ z.im) :
    ‖diracScatteringA q T z - diracScatteringA q t z‖ +
        ‖diracScatteringB q T z - diracScatteringB q t z‖ ≤
      Real.exp (∫ r in (0 : ℝ)..T, ‖q r‖) - Real.exp (∫ r in (0 : ℝ)..t, ‖q r‖) := by
  have hT := ht.trans htT
  have hqt := hq.mono_set (Icc_subset_Icc_right htT)
  obtain ⟨hmcT, hncT⟩ := continuousOn_bm_bn (z := z) hq hT
  obtain ⟨hmct, hnct⟩ := continuousOn_bm_bn (z := z) hqt ht
  let M (s : ℝ) := ‖bm q z T s - bm q z t s‖
  let N (s : ℝ) := ‖bn q z T s - bn q z t s‖
  have hM : ContinuousOn M (Icc 0 t) := ((hmcT.mono (Icc_subset_Icc_right htT)).sub hmct).norm
  have hN : ContinuousOn N (Icc 0 t) := ((hncT.mono (Icc_subset_Icc_right htT)).sub hnct).norm
  have hqn : IntegrableOn (fun r ↦ ‖q r‖) (Icc 0 t) := hqt.norm
  let c := ‖bm q z T t - 1‖ + ‖bn q z T t‖
  have hineq (s : ℝ) (hs : s ∈ Icc 0 t) :
      M s + N s ≤ c + ∫ r in s..t, ‖q r‖ * (M r + N r) := by
    have hsub := uIcc_subset_Icc hs (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
    have hi : IntervalIntegrable (fun r ↦ ‖q r‖) volume s t :=
      (hqn.mono_set hsub).intervalIntegrable
    simp_rw [mul_add]
    rw [integral_add (hi.mul_continuousOn (hM.mono hsub)) (hi.mul_continuousOn (hN.mono hsub))]
    have hm := norm_bm_sub_le_cutoff (z := z) hq ht htT hs
    have hn := norm_bn_sub_le_cutoff hq ht htT hz hs
    dsimp only [M, N, c] at *
    linarith
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hgr := le_mul_exp_integral_of_le_add_integral_mul_rev hqn
    (ae_of_all _ fun r ↦ norm_nonneg _) (hqn.mul_continuousOn (hM.add hN) isCompact_Icc)
    ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hineq)) h0 (hineq 0 h0)
  rw [← (bm_bn_zero q T z).1, ← (bm_bn_zero q t z).1,
    ← (bm_bn_zero q T z).2, ← (bm_bn_zero q t z).2]
  refine hgr.trans ?_
  have htail := bounds_aux (z := z) hq hT hz (s := t) ⟨ht, htT⟩
  have hc : c ≤ Real.exp (∫ r in t..T, ‖q r‖) - 1 := by
    rw [← Real.cosh_add_sinh]
    dsimp only [c]
    linarith [htail.2.1, htail.2.2]
  have hqnt : IntegrableOn (fun r ↦ ‖q r‖) (Icc 0 T) := hq.norm
  have hadj := integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hqn)
    ((hqnt.mono_set (uIcc_subset_Icc ⟨ht, htT⟩ ⟨hT, le_rfl⟩)).intervalIntegrable)
  calc
    _ ≤ (Real.exp (∫ r in t..T, ‖q r‖) - 1) * Real.exp (∫ r in (0 : ℝ)..t, ‖q r‖) :=
      mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
    _ = _ := by rw [sub_mul, one_mul, ← Real.exp_add, add_comm, hadj]

end TauCeti
