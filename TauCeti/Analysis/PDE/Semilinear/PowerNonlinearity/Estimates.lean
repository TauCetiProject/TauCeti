/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Semilinear.PowerNonlinearity.Basic
public import TauCeti.Analysis.InnerProductSpace.NormPow
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Estimates for the power nonlinearity

The function `TauCeti.NLW.powerNonlinearity μ p`, `N(z) = μ |z|^{p-1} z`, occurs in both
semilinear wave equations and nonlinear Schrödinger equations (with `p = α + 1`).
For `p ≥ 1` we prove continuous real differentiability, compute the derivative and establish
the pointwise estimate
`|N(z) - N(w)| ≤ |μ| p max(|z|, |w|)^{p-1} |z-w|`.
Hölder's inequality controls `N(f) - N(g)` in `L^{r/p}` by `f - g` in `L^r`, for `r ≥ 1`.
In particular, `r = p + 1` gives the dual-space estimate used in the Duhamel contraction.
These estimates allow the nonlinear term in Duhamel's formula to be treated by contraction.
The exact norm formula `TauCeti.NLW.eLpNorm_powerNonlinearity` also gives the mapping property
`L^{sp} → L^s` (`TauCeti.NLW.memLp_powerNonlinearity`).

The existing definition uses the wave-equation exponent `p`; the Schrödinger power `α > 0`
corresponds to `p > 1`. All Lebesgue estimates below hold on an arbitrary measure space.

## References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics 10,
  AMS, 2003, Proposition 3.2.5 and the estimates (4.6.6)–(4.6.7).
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

namespace TauCeti.NLW

variable {μ p : ℝ}

/-- The real derivative of `μ |z|^{p-1} z`, including at the origin. -/
theorem hasFDerivAt_powerNonlinearity (μ : ℝ) (hp : 1 ≤ p) (z : ℂ) :
    HasFDerivAt (powerNonlinearity μ p)
      (μ • (‖z‖ ^ (p - 1) • ContinuousLinearMap.id ℝ ℂ +
        (((p - 1) * ‖z‖ ^ (p - 1 - 2)) • innerSL ℝ z).smulRight z)) z := by
  simpa only [Pi.smul_def, ← powerNonlinearity_eq_smul] using
    (TauCeti.hasFDerivAt_norm_rpow_smul_self (E := ℂ) (sub_nonneg.2 hp) z).const_smul μ

/-- The derivative is bounded by `|μ| p |z|^{p-1}`. -/
theorem norm_fderiv_powerNonlinearity_le (μ : ℝ) (hp : 1 ≤ p) (z : ℂ) :
    ‖fderiv ℝ (powerNonlinearity μ p) z‖ ≤ |μ| * p * ‖z‖ ^ (p - 1) := by
  rw [(hasFDerivAt_powerNonlinearity μ hp z).fderiv, norm_smul, Real.norm_eq_abs]
  have h := TauCeti.norm_rpow_smul_id_add_smulRight_le (p - 1) z
  rw [abs_of_nonneg (sub_nonneg.2 hp)] at h
  convert mul_le_mul_of_nonneg_left h (abs_nonneg μ) using 1
  ring

/-- The pointwise Lipschitz estimate, with the maximum of the two amplitudes. -/
theorem norm_powerNonlinearity_sub_le (μ : ℝ) (hp : 1 ≤ p) (z w : ℂ) :
    ‖powerNonlinearity μ p z - powerNonlinearity μ p w‖ ≤
      |μ| * p * max ‖z‖ ‖w‖ ^ (p - 1) * ‖z - w‖ := by
  have hbound (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) (max ‖z‖ ‖w‖)) :
      ‖fderiv ℝ (powerNonlinearity μ p) x‖ ≤ |μ| * p * max ‖z‖ ‖w‖ ^ (p - 1) := by
    refine (norm_fderiv_powerNonlinearity_le μ hp x).trans ?_
    gcongr
    simpa using hx
  exact (convex_closedBall (0 : ℂ) (max ‖z‖ ‖w‖)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (hasFDerivAt_powerNonlinearity μ hp x).differentiableAt)
    hbound (by simp) (by simp)

/-- A version adapted to Hölder's inequality, with the sum of the two amplitudes. -/
theorem norm_powerNonlinearity_sub_le_add (μ : ℝ) (hp : 1 ≤ p) (z w : ℂ) :
    ‖powerNonlinearity μ p z - powerNonlinearity μ p w‖ ≤
      |μ| * p * (‖z‖ + ‖w‖) ^ (p - 1) * ‖z - w‖ := by
  refine (norm_powerNonlinearity_sub_le μ hp z w).trans ?_
  gcongr
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))

/-- The power nonlinearity is continuous for every positive power `p`. -/
theorem continuous_powerNonlinearity (μ : ℝ) (hp : 0 < p) :
    Continuous (powerNonlinearity μ p) := by
  simpa only [Pi.smul_def, ← powerNonlinearity_eq_smul] using
    (TauCeti.continuous_norm_rpow_smul_self (E := ℂ) (p := p - 1) (by linarith)).const_smul μ

/-- For `p ≥ 1` the nonlinearity is continuously differentiable as a map of the real plane. -/
theorem contDiff_powerNonlinearity (μ : ℝ) (hp : 1 ≤ p) :
    ContDiff ℝ 1 (powerNonlinearity μ p) := by
  rcases hp.eq_or_lt with hp | hp
  · subst p
    rw [funext (powerNonlinearity_one μ)]
    exact contDiff_id.const_smul μ
  have hm : 0 < p - 1 := by linarith
  refine contDiff_one_iff_fderiv.2
    ⟨fun z ↦ (hasFDerivAt_powerNonlinearity μ hp.le z).differentiableAt,
      continuous_iff_continuousAt.2 fun z ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · have hzero : fderiv ℝ (powerNonlinearity μ p) 0 = 0 := by
      rw [(hasFDerivAt_powerNonlinearity μ hp.le 0).fderiv]
      simp [Real.zero_rpow hm.ne']
    rw [ContinuousAt, hzero]
    refine squeeze_zero_norm (norm_fderiv_powerNonlinearity_le μ hp.le) ?_
    simpa [Real.zero_rpow hm.ne'] using
      ((continuous_norm.rpow_const (fun _ ↦ Or.inr hm.le)).const_mul (|μ| * p)).tendsto (0 : ℂ)
  · have hcd : ContDiffAt ℝ 2 (powerNonlinearity μ p) z := by
      simpa only [Pi.smul_def, Pi.smul_apply', id_eq, ← powerNonlinearity_eq_smul] using
        ((TauCeti.contDiffAt_norm_rpow_of_ne (n := 2) (p - 1) hz).smul contDiffAt_id).const_smul μ
    exact hcd.continuousAt_fderiv (by norm_num)

/-- The product of the nonlinearity with the conjugate of its argument is real. -/
theorem im_powerNonlinearity_mul_conj (μ p : ℝ) (z : ℂ) :
    (powerNonlinearity μ p z * star z).im = 0 := by
  rw [powerNonlinearity_def, mul_assoc, Complex.star_def, Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_im]

section Lebesgue

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {f g : X → ℂ}

/-- The exact Lebesgue norm of the power nonlinearity. In particular the natural domain
for its `L^s` norm is `L^{sp}`. -/
theorem eLpNorm_powerNonlinearity (μ : ℝ) (hp : 0 < p)
    (hf : AEStronglyMeasurable f ν) (s : ℝ≥0∞) :
    eLpNorm (fun x ↦ powerNonlinearity μ p (f x)) s ν =
      ENNReal.ofReal |μ| * eLpNorm f (s * ENNReal.ofReal p) ν ^ p := by
  have hN := (continuous_powerNonlinearity μ hp).comp_aestronglyMeasurable hf
  have hpow := (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable hf.norm
  calc
    _ = eLpNorm (fun x ↦ |μ| * ‖f x‖ ^ p) s ν := by
      refine eLpNorm_congr_norm_ae hN (hpow.const_mul _) (.of_forall fun x ↦ ?_)
      rw [norm_powerNonlinearity μ hp.ne', Real.norm_of_nonneg (by positivity)]
    _ = _ := by
      have h := eLpNorm_const_smul |μ| (fun x ↦ ‖f x‖ ^ p) s ν
      simpa only [Pi.smul_def, Pi.smul_apply, smul_eq_mul, Real.eNorm_eq_ofReal (abs_nonneg μ),
        eLpNorm_norm_rpow _ hf hp] using h

/-- Applying the power nonlinearity sends `L^{sp}` into `L^s`. -/
theorem memLp_powerNonlinearity (μ : ℝ) (hp : 0 < p) {s : ℝ≥0∞}
    (hf : MemLp f (s * ENNReal.ofReal p) ν) :
    MemLp (fun x ↦ powerNonlinearity μ p (f x)) s ν := by
  rw [memLp_iff]
  rw [eLpNorm_powerNonlinearity μ hp hf.aestronglyMeasurable]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hp.le hf.eLpNorm_lt_top.ne)

/-- Dominate the nonlinear difference by the scalar amplitude times the input difference. -/
private theorem eLpNorm_powerNonlinearity_sub_le_smul (μ : ℝ) (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν) (s : ℝ≥0∞) :
    eLpNorm (fun x ↦ powerNonlinearity μ p (f x) - powerNonlinearity μ p (g x)) s ν ≤
      ENNReal.ofReal (|μ| * p) *
        eLpNorm ((fun x ↦ (‖f x‖ + ‖g x‖) ^ (p - 1)) • (f - g)) s ν := by
  have hp0 : 0 < p := by linarith
  have hN := ((continuous_powerNonlinearity μ hp0).comp_aestronglyMeasurable hf).sub
    ((continuous_powerNonlinearity μ hp0).comp_aestronglyMeasurable hg)
  calc
    _ ≤ eLpNorm (fun x ↦ (|μ| * p) • ((‖f x‖ + ‖g x‖) ^ (p - 1) • (f x - g x))) s ν := by
      refine eLpNorm_mono hN fun x ↦ ?_
      simpa only [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ |μ| * p),
        Real.norm_of_nonneg (by positivity : 0 ≤ (‖f x‖ + ‖g x‖) ^ (p - 1)), mul_assoc]
        using norm_powerNonlinearity_sub_le_add μ hp (f x) (g x)
    _ = _ := by
      simpa only [Pi.smul_def, Pi.smul_apply, Pi.smul_apply', Pi.sub_apply,
        Real.eNorm_eq_ofReal (by positivity : 0 ≤ |μ| * p)] using
        eLpNorm_const_smul (|μ| * p)
          ((fun x ↦ (‖f x‖ + ‖g x‖) ^ (p - 1)) • (f - g)) s ν

/-- The `L^{r/p}` norm of `N(f) - N(g)` is bounded by the `L^r` norm of `f - g`
times a factor depending on the `L^r` norms of `f` and `g`, for finite real `r ≥ 1`. -/
theorem eLpNorm_powerNonlinearity_sub_le (μ : ℝ) (hp : 1 ≤ p) {r : ℝ} (hr : 1 ≤ r)
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun x ↦ powerNonlinearity μ p (f x) - powerNonlinearity μ p (g x))
        (ENNReal.ofReal (r / p)) ν ≤
      ENNReal.ofReal (|μ| * p) *
        (eLpNorm f (ENNReal.ofReal r) ν + eLpNorm g (ENNReal.ofReal r) ν) ^
          (p - 1) * eLpNorm (f - g) (ENNReal.ofReal r) ν := by
  rcases hp.eq_or_lt with hp | hp
  · subst p
    simpa [← Pi.one_def] using
      eLpNorm_powerNonlinearity_sub_le_smul μ le_rfl hf hg (ENNReal.ofReal r)
  have : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hm : 0 < p - 1 := by linarith
  have hsum : AEStronglyMeasurable (fun x ↦ ‖f x‖ + ‖g x‖) ν := hf.norm.add hg.norm
  have hpow : AEStronglyMeasurable (fun x ↦ (‖f x‖ + ‖g x‖) ^ (p - 1)) ν :=
    (Real.continuous_rpow_const hm.le).comp_aestronglyMeasurable hsum
  have hH : Real.HolderTriple (r / (p - 1)) r (r / p) :=
    ⟨by field_simp; ring, by positivity, by positivity⟩
  have := hH.ennrealOfReal
  have hexp : ENNReal.ofReal (r / (p - 1)) * ENNReal.ofReal (p - 1) =
      ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hm.ne']
  have hR := eLpNorm_norm_rpow (p := ENNReal.ofReal (r / (p - 1))) _ hsum hm
  simp only [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), hexp] at hR
  calc
    _ ≤ _ := eLpNorm_powerNonlinearity_sub_le_smul μ hp.le hf hg _
    _ ≤ ENNReal.ofReal (|μ| * p) *
        eLpNorm (fun x ↦ (‖f x‖ + ‖g x‖) ^ (p - 1))
          (ENNReal.ofReal (r / (p - 1))) ν *
          eLpNorm (f - g) (ENNReal.ofReal r) ν := by
      have h := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (r / (p - 1)))
        (q := ENNReal.ofReal r) (r := ENNReal.ofReal (r / p)) hpow (hf.sub hg)
      rw [mul_assoc]
      gcongr
    _ ≤ _ := by
      rw [hR]
      gcongr
      exact (eLpNorm_add_le (by simpa using hr : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r)).trans_eq
        (by rw [eLpNorm_norm f hf, eLpNorm_norm g hg])

/-- The spatial estimate for the Duhamel contraction: the dual `L^{(p+1)/p}` norm of
`N(f) - N(g)` is bounded by the `L^{p+1}` norm of `f - g` times a factor depending on the
`L^{p+1}` norms of `f` and `g`. -/
theorem eLpNorm_powerNonlinearity_sub_le_dual (μ : ℝ) (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun x ↦ powerNonlinearity μ p (f x) - powerNonlinearity μ p (g x))
        (ENNReal.ofReal ((p + 1) / p)) ν ≤
      ENNReal.ofReal (|μ| * p) *
        (eLpNorm f (ENNReal.ofReal (p + 1)) ν + eLpNorm g (ENNReal.ofReal (p + 1)) ν) ^
          (p - 1) * eLpNorm (f - g) (ENNReal.ofReal (p + 1)) ν :=
  eLpNorm_powerNonlinearity_sub_le μ hp (by linarith) hf hg

end Lebesgue

end TauCeti.NLW
