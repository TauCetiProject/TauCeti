/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Interval
import TauCeti.Analysis.Fourier.NonstationaryPhase.FirstDerivative

/-!
# Paired Fourier modes of a half-integer cutoff

An integration by parts and the first-derivative test give a bound for one
nonstationary Fourier mode of the cutoff of `x ↦ x^(-s)`. Pairing opposite
integer frequencies expresses the boundary contribution in terms of the
paired cotangent summand.

## References

* J. Arias de Reyna, *On the approximation of the zeta function by Dirichlet polynomials*.
* Axiom Math, [the single-mode estimate and the paired Fourier
  bound](https://github.com/AxiomMath/PrimeNumberTheoremAnd/blob/d71f7b41560c1487cc6b9fbbe6914b55fd8aac13/PrimeNumberTheoremAnd/IEANTN/ZetaAppendix.lean#L1239-L1773)
  (statement and integration-by-parts proof reference).
-/

public section

open Complex Filter MeasureTheory Set
open scoped FourierTransform Topology

namespace TauCeti

private noncomputable def cutoffPhase (ν d x : ℝ) : ℝ :=
  ν * x - d * Real.log x

private theorem hasDerivAt_cutoffPhase (ν d : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (cutoffPhase ν d) ((ν * x - d) / x) x := by
  have h := ((hasDerivAt_id x).const_mul ν).sub ((Real.hasDerivAt_log hx).const_mul d)
  convert h using 1
  · rfl
  · simp only [mul_one]
    field_simp [hx]

private theorem abs_linear_eq {ν d x : ℝ} (h : |d| ≤ |ν| * x) :
    |ν * x - d| = |ν| * x - (if 0 < ν then d else -d) := by
  split_ifs with hν
  · rw [abs_of_pos hν] at h ⊢
    exact abs_of_nonneg (sub_nonneg.mpr ((le_abs_self d).trans h))
  · rw [abs_of_nonpos (le_of_not_gt hν)] at h ⊢
    have hh : ν * x ≤ d := by nlinarith only [h, neg_abs_le d]
    rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    ring

private theorem linear_ne {ν d x : ℝ} (h : |d| < |ν| * x) : ν * x - d ≠ 0 := by
  rw [← abs_pos, abs_linear_eq h.le]
  split_ifs <;> linarith only [h, le_abs_self d, neg_abs_le d]

private theorem antitoneOn_div_linear_sq {c d : ℝ} :
    AntitoneOn (fun x : ℝ ↦ x / (c * x - d) ^ 2) {x | |d| < c * x} := by
  intro x hx y hy hxy
  change |d| < c * x at hx
  change |d| < c * y at hy
  have hxD : 0 < c * x - d := sub_pos.mpr ((le_abs_self d).trans_lt hx)
  have hyD : 0 < c * y - d := sub_pos.mpr ((le_abs_self d).trans_lt hy)
  have habs : d ^ 2 ≤ (c * x) * (c * y) := by
    rw [← sq_abs d, pow_two]
    exact mul_le_mul hx.le hy.le (abs_nonneg _) ((abs_nonneg _).trans hx.le)
  apply (div_le_div_iff₀ (sq_pos_of_pos hyD) (sq_pos_of_pos hxD)).mpr
  calc
    y * (c * x - d) ^ 2 ≤ y * (c * x - d) ^ 2 + (y - x) * ((c * x) * (c * y) - d ^ 2) :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr habs))
    _ = x * (c * y - d) ^ 2 := by ring

private theorem abs_cutoffRatio (σ : ℝ) (j : ℕ) {ν d x : ℝ} (hx : 0 ≤ x) :
    |x ^ (-σ) / (ν * x - d) ^ (j + 1) / ((ν * x - d) / x)| =
      x ^ (-σ) * (x / |ν * x - d| ^ 2) * (1 / |ν * x - d|) ^ j := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hD : ν * x - d = 0
  · simp [hD]
  simp only [abs_div, abs_pow, abs_of_nonneg (Real.rpow_nonneg hx _), abs_of_nonneg hx]
  rw [div_pow, one_pow, pow_succ]
  field_simp [hx0, abs_ne_zero.mpr hD]

private theorem antitoneOn_abs_cutoffRatio {σ : ℝ} (hσ : 0 ≤ σ) (j : ℕ) {ν d : ℝ} :
    AntitoneOn (fun x : ℝ ↦ |x ^ (-σ) / (ν * x - d) ^ (j + 1) / ((ν * x - d) / x)|)
      {x | |d| < |ν| * x} := by
  intro x hx y hy hxy
  change |d| < |ν| * x at hx
  change |d| < |ν| * y at hy
  have hxpos : 0 < x := pos_of_mul_pos_right ((abs_nonneg d).trans_lt hx) (abs_nonneg ν)
  have hypos := hxpos.trans_le hxy
  dsimp only
  rw [abs_cutoffRatio σ j hypos.le, abs_cutoffRatio σ j hxpos.le,
    abs_linear_eq hx.le, abs_linear_eq hy.le]
  let d' := if 0 < ν then d else -d
  have hd' : d' ≤ |d| := by dsimp [d']; split_ifs <;> linarith [neg_abs_le d, le_abs_self d]
  have hxD : 0 < |ν| * x - d' := sub_pos.mpr (hd'.trans_lt hx)
  have hyD : 0 < |ν| * y - d' := sub_pos.mpr (hd'.trans_lt hy)
  have hD : |ν| * x - d' ≤ |ν| * y - d' := by gcongr
  change y ^ (-σ) * (y / (|ν| * y - d') ^ 2) * (1 / (|ν| * y - d')) ^ j ≤
    x ^ (-σ) * (x / (|ν| * x - d') ^ 2) * (1 / (|ν| * x - d')) ^ j
  have hrpow := Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (neg_nonpos.mpr hσ)
    hxpos hypos hxy
  have hsquare := antitoneOn_div_linear_sq (d := d')
    (show |d'| < |ν| * x by simpa [d', apply_ite abs, abs_neg] using hx)
    (show |d'| < |ν| * y by simpa [d', apply_ite abs, abs_neg] using hy) hxy
  have hinv := one_div_le_one_div_of_le hxD hD
  gcongr

private theorem continuousOn_cutoffAmp (σ : ℝ) (j : ℕ) {ν d : ℝ} {S : Set ℝ}
    (hx : ∀ x ∈ S, x ≠ 0) (hD : ∀ x ∈ S, ν * x - d ≠ 0) :
    ContinuousOn (fun x : ℝ ↦ x ^ (-σ) / (ν * x - d) ^ (j + 1)) S :=
  (continuousOn_id.rpow_const (fun x hx' ↦ Or.inl (hx x hx'))).div (by fun_prop)
    (fun x hx' ↦ pow_ne_zero _ (hD x hx'))

private theorem norm_integral_cutoffAmp_le {σ : ℝ} (hσ : 0 ≤ σ) (j : ℕ) {ν d a b : ℝ}
    (ha : |d| < |ν| * a) (hab : a ≤ b) :
    ‖∫ x in a..b, (x ^ (-σ) / (ν * x - d) ^ (j + 1)) •
        (Real.fourierChar (cutoffPhase ν d x) : ℂ)‖ ≤
      |a ^ (-σ) / (ν * a - d) ^ (j + 1) / ((ν * a - d) / a)| / Real.pi := by
  have hp (x : ℝ) (hx : x ∈ Icc a b) : |d| < |ν| * x :=
    ha.trans_le (mul_le_mul_of_nonneg_left hx.1 (abs_nonneg _))
  have hxpos (x : ℝ) (hx : x ∈ Icc a b) : 0 < x :=
    pos_of_mul_pos_right ((abs_nonneg d).trans_lt (hp x hx)) (abs_nonneg ν)
  have hd : ContinuousOn (fun x : ℝ ↦ (ν * x - d) / x) (Icc a b) :=
    (by fun_prop : ContinuousOn (fun x : ℝ ↦ ν * x - d) (Icc a b)).div continuousOn_id
      (fun x hx ↦ (hxpos x hx).ne')
  exact norm_intervalIntegral_smul_fourierChar_le_of_antitoneOn_abs_div hab
    (φ' := fun x ↦ (ν * x - d) / x) (h := fun x ↦ x ^ (-σ) / (ν * x - d) ^ (j + 1))
    (fun x hx ↦ (hasDerivAt_cutoffPhase ν d (hxpos x hx).ne').hasDerivWithinAt)
    hd (fun x hx ↦ div_ne_zero (linear_ne (hp x hx)) (hxpos x hx).ne')
    ((continuousOn_cutoffAmp σ j (fun x hx ↦ (hxpos x hx).ne')
      (fun x hx ↦ linear_ne (hp x hx))).div hd
      (fun x hx ↦ div_ne_zero (linear_ne (hp x hx)) (hxpos x hx).ne'))
    ((antitoneOn_abs_cutoffRatio hσ j).mono (fun x hx ↦ hp x hx))

private noncomputable def cutoffK : ℂ := 2 * (Real.pi : ℂ) * I

private theorem cutoffK_ne : cutoffK ≠ 0 := by
  simp [cutoffK, Real.pi_ne_zero]

private theorem norm_cutoffK_inv : ‖cutoffK⁻¹‖ = 1 / (2 * Real.pi) := by
  rw [cutoffK, norm_inv, norm_mul, norm_mul]
  simp [one_div]

private theorem rpow_one_sub (σ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    x ^ (1 - σ) = x ^ (-σ) * x := by
  rw [show 1 - σ = -σ + 1 by ring, Real.rpow_add_one hx]

private theorem hasDerivAt_cutoffAmplitude {σ ν d x : ℝ} (hx : x ≠ 0)
    (hD : ν * x - d ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ y ^ (1 - σ) / (ν * y - d))
      (-(σ * (x ^ (-σ) / (ν * x - d))) - d * (x ^ (-σ) / (ν * x - d) ^ 2)) x := by
  have hp := (hasDerivAt_id x).rpow_const (p := 1 - σ) (Or.inl hx)
  have hD' := ((hasDerivAt_id x).const_mul ν).sub_const d
  convert hp.div hD' hD using 1
  · rfl
  · simp only [id_eq, one_mul, mul_one]
    rw [show 1 - σ - 1 = -σ by ring, rpow_one_sub σ hx]
    field_simp [hD]
    ring

private theorem hasDerivAt_cutoffPrimitive (ν d : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y ↦ cutoffK⁻¹ * (Real.fourierChar (cutoffPhase ν d y) : ℂ))
      (((ν * x - d) / x) • (Real.fourierChar (cutoffPhase ν d x) : ℂ)) x := by
  let t := (ν * x - d) / x
  let z : ℂ := Real.fourierChar (cutoffPhase ν d x)
  have h := ((Real.hasDerivAt_fourierChar (cutoffPhase ν d x)).scomp x
    (hasDerivAt_cutoffPhase ν d hx)).const_mul cutoffK⁻¹
  have hval : cutoffK⁻¹ * (t • (cutoffK * z)) = t • z := by
    simp only [Complex.real_smul]
    field_simp [cutoffK_ne]
  exact hval ▸ h

private theorem cutoffPhase_cpow (s : ℂ) (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (x ^ (-s.re) : ℝ) • (Real.fourierChar (cutoffPhase ν (s.im / (2 * Real.pi)) x) : ℂ) =
      (x : ℂ) ^ (-s) * (Real.fourierChar (ν * x) : ℂ) := by
  have harg : cutoffPhase ν (s.im / (2 * Real.pi)) x =
      ν * x + (-s.im) * Real.log x / (2 * Real.pi) := by
    unfold cutoffPhase
    ring
  have hexp : -s = ((-s.re : ℝ) : ℂ) + ((-s.im : ℝ) : ℂ) * I := by
    calc
      -s = -(↑s.re + ↑s.im * I) := congrArg Neg.neg (Complex.re_add_im s).symm
      _ = _ := by push_cast; ring
  rw [harg, Complex.real_smul, AddChar.map_add_eq_mul, Circle.coe_mul,
    Real.fourierChar_mul_log_div_two_pi hx, hexp, cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'),
    ← ofReal_cpow hx.le]
  ring

private noncomputable def cutoffBoundary (s : ℂ) (ν x : ℝ) : ℂ :=
  (x : ℂ) ^ (-s) * (Real.fourierChar (ν * x) : ℂ) *
    (cutoffK * ((ν * x - s.im / (2 * Real.pi)) / x : ℝ))⁻¹

private theorem cutoffAmplitude_mul_primitive (s : ℂ) (ν : ℝ) {x : ℝ}
    (hx : 0 < x) :
    ((x ^ (1 - s.re) / (ν * x - s.im / (2 * Real.pi)) : ℝ) : ℂ) *
      (cutoffK⁻¹ * (Real.fourierChar (cutoffPhase ν (s.im / (2 * Real.pi)) x) : ℂ)) =
      cutoffBoundary s ν x := by
  rw [cutoffBoundary, ← cutoffPhase_cpow s ν hx, Complex.real_smul, rpow_one_sub s.re hx.ne']
  push_cast
  field_simp [cutoffK_ne, ofReal_ne_zero.mpr hx.ne']

private theorem cutoffAmplitude_mul_phaseDeriv (s : ℂ) (ν : ℝ) {x : ℝ}
    (hx : 0 < x) (hD : ν * x - s.im / (2 * Real.pi) ≠ 0) :
    let d := s.im / (2 * Real.pi)
    ((x ^ (1 - s.re) / (ν * x - d) : ℝ) : ℂ) *
      (((ν * x - d) / x) • (Real.fourierChar (cutoffPhase ν d x) : ℂ)) =
        (x : ℂ) ^ (-s) * (Real.fourierChar (ν * x) : ℂ) := by
  dsimp only
  set d := s.im / (2 * Real.pi)
  rw [← cutoffPhase_cpow s ν hx, Complex.real_smul, Complex.real_smul, rpow_one_sub s.re hx.ne']
  push_cast
  have hD' : ((ν : ℂ) * x - d) ≠ 0 := by exact_mod_cast hD
  change _ = (↑(x ^ (-s.re)) : ℂ) * (Real.fourierChar (cutoffPhase ν d x) : ℂ)
  field_simp [ofReal_ne_zero.mpr hx.ne', hD', mul_comm (x : ℂ) (ν : ℂ)]

private theorem cutoffMode_sub_boundary (s : ℂ) {ν a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hD : ∀ x ∈ Icc a b, ν * x - s.im / (2 * Real.pi) ≠ 0) :
    let d := s.im / (2 * Real.pi)
    (∫ x in a..b, (x : ℂ) ^ (-s) * (Real.fourierChar (ν * x) : ℂ)) -
        (cutoffBoundary s ν b - cutoffBoundary s ν a) =
      cutoffK⁻¹ * ((s.re : ℂ) *
        (∫ x in a..b, (x ^ (-s.re) / (ν * x - d)) • (Real.fourierChar (cutoffPhase ν d x) : ℂ)) +
        (d : ℂ) *
        (∫ x in a..b, (x ^ (-s.re) / (ν * x - d) ^ 2) •
          (Real.fourierChar (cutoffPhase ν d x) : ℂ))) := by
  dsimp only
  set d := s.im / (2 * Real.pi)
  have hxpos (x : ℝ) (hx : x ∈ Icc a b) : 0 < x := ha.trans_le hx.1
  let A (j : ℕ) (x : ℝ) := x ^ (-s.re) / (ν * x - d) ^ j
  let e (x : ℝ) : ℂ := Real.fourierChar (cutoffPhase ν d x)
  have he : ContinuousOn e (Icc a b) := Real.differentiable_fourierChar.continuous.comp_continuousOn
    (fun x hx ↦ (hasDerivAt_cutoffPhase ν d (hxpos x hx).ne').continuousAt.continuousWithinAt)
  have hA (j : ℕ) : ContinuousOn (A (j + 1)) (Icc a b) :=
    continuousOn_cutoffAmp s.re j (fun x hx ↦ (hxpos x hx).ne') hD
  have hu (x : ℝ) (hx : x ∈ Icc a b) :=
    (hasDerivAt_cutoffAmplitude (σ := s.re) (hxpos x hx).ne' (hD x hx)).ofReal_comp
  have hd : ContinuousOn (fun x ↦ (ν * x - d) / x) (Icc a b) :=
    (by fun_prop : ContinuousOn (fun x : ℝ ↦ ν * x - d) (Icc a b)).div continuousOn_id
      (fun x hx ↦ (hxpos x hx).ne')
  have hucont : ContinuousOn (fun x ↦ ((-(s.re * (x ^ (-s.re) / (ν * x - d))) -
      d * (x ^ (-s.re) / (ν * x - d) ^ 2) : ℝ) : ℂ)) (Icc a b) :=
    continuous_ofReal.comp_continuousOn <| ((continuousOn_const.mul
      (by simpa only [A, zero_add, pow_one] using hA 0)).neg).sub (continuousOn_const.mul (hA 1))
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun x hx ↦ (hu x (uIcc_of_le hab ▸ hx)).hasDerivWithinAt)
    (fun x hx ↦ (hasDerivAt_cutoffPrimitive ν d
      (hxpos x (uIcc_of_le hab ▸ hx)).ne').hasDerivWithinAt)
    (hucont.intervalIntegrable_of_Icc hab) ((hd.smul he).intervalIntegrable_of_Icc hab)
  have hI : ∫ x in a..b, ((x ^ (1 - s.re) / (ν * x - d) : ℝ) : ℂ) *
      (((ν * x - d) / x) • e x) =
        ∫ x in a..b, (x : ℂ) ^ (-s) * (Real.fourierChar (ν * x) : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hxcc := uIcc_of_le hab ▸ hx
    exact cutoffAmplitude_mul_phaseDeriv s ν (hxpos x hxcc) (hD x hxcc)
  rw [hI, cutoffAmplitude_mul_primitive s ν (hxpos b (right_mem_Icc.mpr hab)),
    cutoffAmplitude_mul_primitive s ν (hxpos a (left_mem_Icc.mpr hab))] at hparts
  rw [hparts]
  have hcongr : (fun x : ℝ ↦ ((-(s.re * (x ^ (-s.re) / (ν * x - d))) -
      d * (x ^ (-s.re) / (ν * x - d) ^ 2) : ℝ) : ℂ) * (cutoffK⁻¹ * e x)) =
      fun x ↦ -(cutoffK⁻¹ * ((s.re : ℂ) * (A 1 x • e x) + (d : ℂ) * (A 2 x • e x))) := by
    funext x
    simp only [A, pow_one, Complex.real_smul]
    push_cast
    ring
  have h₁ : IntervalIntegrable (fun x ↦ (s.re : ℂ) * (A 1 x • e x)) volume a b :=
    ((hA 0).smul he |>.const_mul _).intervalIntegrable_of_Icc hab
  have h₂ : IntervalIntegrable (fun x ↦ (d : ℂ) * (A 2 x • e x)) volume a b :=
    ((hA 1).smul he |>.const_mul _).intervalIntegrable_of_Icc hab
  rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp only [A, pow_one]
  ring

private theorem abs_ratio_eq (σ : ℝ) (j : ℕ) {ν d a : ℝ} (ha : 0 < a) :
    |a ^ (-σ) / (ν * a - d) ^ (j + 1) / ((ν * a - d) / a)| =
      a ^ (-σ - 1) / a ^ j / |ν - d / a| ^ (j + 2) := by
  have he : ν * a - d = a * (ν - d / a) := by field_simp [ha.ne']
  by_cases hn : ν - d / a = 0
  · have hD : ν * a - d = 0 := by rw [he, hn, mul_zero]
    simp [hD, hn]
  have hr : a ^ (-σ - 1) = a ^ (-σ) / a := by rw [Real.rpow_sub ha, Real.rpow_one]
  rw [abs_cutoffRatio σ j ha.le, he, abs_mul, abs_of_pos ha, div_pow, one_pow, hr]
  simp only [mul_pow, pow_add _ j 2, pow_two]
  field_simp [ha.ne', abs_ne_zero.mpr hn]

private theorem norm_cutoffMode_sub_boundary_le {s : ℂ} {ν a b : ℝ} (hσ : 0 ≤ s.re)
    (ha : |s.im / (2 * Real.pi)| < |ν| * a) (hab : a ≤ b) :
    let θ := (s.im / (2 * Real.pi)) / a
    ‖(∫ x in a..b, (x : ℂ) ^ (-s) * (Real.fourierChar (ν * x) : ℂ)) -
        (cutoffBoundary s ν b - cutoffBoundary s ν a)‖ ≤
      a ^ (-s.re - 1) / (2 * Real.pi ^ 2) *
        (s.re / |ν - θ| ^ 2 + |θ| / |ν - θ| ^ 3) := by
  dsimp only
  set d := s.im / (2 * Real.pi)
  have ha0 : 0 < a := pos_of_mul_pos_right ((abs_nonneg d).trans_lt ha) (abs_nonneg ν)
  rw [cutoffMode_sub_boundary s ha0 hab fun x hx ↦
    linear_ne (ha.trans_le (mul_le_mul_of_nonneg_left hx.1 (abs_nonneg ν)))]
  have h₁ := norm_integral_cutoffAmp_le hσ 0 ha hab
  have h₂ := norm_integral_cutoffAmp_le hσ 1 ha hab
  rw [abs_ratio_eq _ _ ha0] at h₁ h₂
  norm_num only [zero_add, pow_zero, div_one, one_add_one_eq_two, pow_one] at h₁ h₂
  rw [norm_mul, norm_cutoffK_inv]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hσ]
  calc
    _ ≤ 1 / (2 * Real.pi) *
      (s.re * (a ^ (-s.re - 1) / |ν - d / a| ^ 2 / Real.pi) +
        |d| * (a ^ (-s.re - 1) / a / |ν - d / a| ^ 3 / Real.pi)) := by gcongr
    _ = _ := by
      rw [show |d / a| = |d| / a by rw [abs_div, abs_of_pos ha0]]
      field_simp [Real.pi_ne_zero, ha0.ne']

private theorem fourier_cutoff_eq_mode (s : ℂ) {a b : ℝ} (hab : a ≤ b) (ν : ℝ) :
    𝓕 ((Icc a b).indicator (fun x : ℝ ↦ (x : ℂ) ^ (-s))) ν =
      ∫ x in a..b, (x : ℂ) ^ (-s) * (Real.fourierChar (-ν * x) : ℂ) := by
  rw [fourier_indicator_Icc_eq_intervalIntegral hab]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [Real.fourierChar_apply, smul_eq_mul, mul_comm ((x : ℂ) ^ (-s))]
  congr 2
  push_cast
  ring

private theorem fourierChar_halfInteger (n : ℤ) {x : ℝ}
    (hx : ∃ k : ℤ, x = (k : ℝ) + 1 / 2) :
    (Real.fourierChar ((n : ℝ) * x) : ℂ) = (-1 : ℂ) ^ n := by
  obtain ⟨k, rfl⟩ := hx
  have hk : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [show (k : ℝ) = k • (1 : ℝ) by simp, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]
  have hcoe : (((k : ℝ) + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_add, hk, zero_add]
  calc
    _ = AddCircle.fourier n (((k : ℝ) + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [Real.fourierChar_apply, AddCircle.fourier_coe_apply]
      push_cast
      congr 1
      ring
    _ = _ := hcoe ▸ (fourier_coe_half_period (T := (1 : ℝ)) one_ne_zero n)

private theorem paired_boundary_eq (s : ℂ) (n : ℕ) {x : ℝ}
    (hx : ∃ k : ℤ, x = (k : ℝ) + 1 / 2) :
    cutoffBoundary s ((n : ℝ) + 1) x + cutoffBoundary s (-((n : ℝ) + 1)) x =
      -((x : ℂ) ^ (-s) / cutoffK) * ((-1 : ℂ) ^ (n + 1) *
        cotTerm (((s.im / (2 * Real.pi)) / x : ℝ) : ℂ) n) := by
  have hx0 : x ≠ 0 := by
    intro hz
    obtain ⟨k, hk⟩ := hx
    rw [hz] at hk
    have hr : 2 * (k : ℝ) + 1 = 0 := by linarith
    have hi : 2 * k + 1 = 0 := by exact_mod_cast hr
    omega
  have hcast : (((n + 1 : ℕ) : ℤ) : ℝ) = (n : ℝ) + 1 := by simp
  have hpos := fourierChar_halfInteger ((n + 1 : ℕ) : ℤ) hx
  have hneg := fourierChar_halfInteger (-((n + 1 : ℕ) : ℤ)) hx
  rw [hcast, zpow_natCast] at hpos
  rw [Int.cast_neg, hcast, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one] at hneg
  rw [cutoffBoundary, cutoffBoundary, hpos, hneg]
  set d := s.im / (2 * Real.pi)
  set θ := d / x
  have he (v : ℝ) : (v * x - d) / x = v - θ := by dsimp [θ]; field_simp [hx0]
  rw [he, he]
  change _ = -((x : ℂ) ^ (-s) / cutoffK) * ((-1 : ℂ) ^ (n + 1) *
    (1 / ((θ : ℂ) - (n + 1)) + 1 / ((θ : ℂ) + (n + 1))))
  push_cast
  rw [show ((n : ℂ) + 1 - θ) = -((θ : ℂ) - (↑n + 1)) by ring,
    show (-((n : ℂ) + 1) - θ) = -((θ : ℂ) + (↑n + 1)) by ring]
  simp only [mul_inv_rev, inv_neg, div_eq_mul_inv, one_mul]
  ring

/-- Subtracting the half-integer boundary terms from the paired Fourier integral leaves
an error bounded by the two shifted inverse squares and inverse cubes. The nonstationarity
condition is required only at the given frequency. -/
theorem norm_cutoffFourier_pair_sub_boundary_le {s : ℂ} {a b : ℝ}
    (hσ : 0 ≤ s.re) (hab : a ≤ b)
    (haHalf : ∃ k : ℤ, a = (k : ℝ) + 1 / 2) (hbHalf : ∃ k : ℤ, b = (k : ℝ) + 1 / 2)
    (n : ℕ) (ha : |s.im / (2 * Real.pi)| < ((n : ℝ) + 1) * a) :
    let θ := fun y : ℝ ↦ (s.im / (2 * Real.pi)) / y
    let f := (Icc a b).indicator (fun x : ℝ ↦ (x : ℂ) ^ (-s))
    let B := fun y : ℝ ↦ -((y : ℂ) ^ (-s) / (2 * (Real.pi : ℂ) * I)) *
      ((-1 : ℂ) ^ (n + 1) * cotTerm (θ y : ℂ) n)
    ‖(𝓕 f ((n : ℝ) + 1) + 𝓕 f (-((n : ℝ) + 1))) - (B b - B a)‖ ≤
      a ^ (-s.re - 1) / (2 * Real.pi ^ 2) *
        (s.re * (1 / ((n : ℝ) + 1 - θ a) ^ 2 + 1 / ((n : ℝ) + 1 + θ a) ^ 2) +
          |θ a| * (1 / ((n : ℝ) + 1 - θ a) ^ 3 + 1 / ((n : ℝ) + 1 + θ a) ^ 3)) := by
  dsimp only
  set w : ℝ := (n : ℝ) + 1
  set θ := (s.im / (2 * Real.pi)) / a
  have hw : 0 < w := by positivity
  have ha0 : 0 < a := pos_of_mul_pos_right ((abs_nonneg _).trans_lt ha) hw.le
  have hθ : |θ| < w := by
    change |(s.im / (2 * Real.pi)) / a| < w
    rw [abs_div, abs_of_pos ha0, div_lt_iff₀ ha0]
    exact ha
  have hm : 0 < w - θ := sub_pos.mpr ((le_abs_self θ).trans_lt hθ)
  have hp : 0 < w + θ := by linarith [neg_abs_le θ]
  have hpa := paired_boundary_eq s n haHalf
  have hpb := paired_boundary_eq s n hbHalf
  have hpos := norm_cutoffMode_sub_boundary_le hσ (ν := w)
    (by simpa only [abs_of_pos hw] using ha) hab
  have hneg := norm_cutoffMode_sub_boundary_le hσ (ν := -w)
    (by simpa only [abs_neg, abs_of_pos hw] using ha) hab
  dsimp only at hpos hneg
  have hFourierPos := fourier_cutoff_eq_mode s hab (-w)
  rw [neg_neg] at hFourierPos
  rw [← hFourierPos] at hpos
  rw [← fourier_cutoff_eq_mode s hab w] at hneg
  change _ ≤ a ^ (-s.re - 1) / (2 * Real.pi ^ 2) *
    (s.re / |-w - θ| ^ 2 + |θ| / |-w - θ| ^ 3) at hneg
  change _ ≤ a ^ (-s.re - 1) / (2 * Real.pi ^ 2) *
    (s.re / |w - θ| ^ 2 + |θ| / |w - θ| ^ 3) at hpos
  rw [show -w - θ = -(w + θ) by ring, abs_neg, abs_of_pos hp] at hneg
  rw [abs_of_pos hm] at hpos
  simp only [cutoffK] at hpa hpb
  rw [← hpb, ← hpa]
  set f := (Icc a b).indicator (fun x : ℝ ↦ (x : ℂ) ^ (-s))
  calc
    _ = ‖(𝓕 f w - (cutoffBoundary s (-w) b - cutoffBoundary s (-w) a)) +
        (𝓕 f (-w) - (cutoffBoundary s w b - cutoffBoundary s w a))‖ := by
      congr 1
      ring
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add hneg hpos).trans_eq (by ring))

end TauCeti
