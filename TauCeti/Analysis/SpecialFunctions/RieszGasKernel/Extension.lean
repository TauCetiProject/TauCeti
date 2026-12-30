/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Calculus.Gradient.WeightedPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Normed.Group.Prod
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# The Caffarelli–Silvestre extension of the Riesz gas kernel

The real extension of the Riesz gas kernel uses the squared radius `‖x‖ ^ 2 + y ^ 2`
over a finite-dimensional real inner product space of dimension `d`. Its trace
equals the real representative of `gasKernel` everywhere. With weight `|y| ^ (s + 1 - d)`, the
pairing with a compactly supported `C¹` test function is integrable for `d - 2 < s`.
The negative weighted divergence has mass `gasKernelExtensionConstant d s` at the
origin. Each open half-space contributes half of this mass.

Off the pole, `hasGradientAt_gasKernelExtension` and `hasDerivAt_gasKernelExtension`
give the unweighted horizontal gradient and vertical derivative, including on the
trace plane. The corresponding `gradient` and `deriv` formulas hold everywhere
with Lean's totalized derivatives.

The gas convention in Serfaty uses `d ≥ 1` and `d - 2 < s < d` for the extension
and uses no extra coordinate in the Coulomb case. Here the identity also holds
for a zero-dimensional base when `-2 < s < 0`, with whole-line coefficient `2`.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases*, arXiv:2407.21194v1, (2.2.5), p. 40.
* L. Caffarelli and L. Silvestre, *An extension problem related to the fractional Laplacian*,
  §2.2, 2007.
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Module Set

namespace TauCeti

/-- The real gas kernel at coordinate radius squared `‖p.1‖ ^ 2 + p.2 ^ 2`,
with total real logarithms and powers at the pole. -/
def gasKernelExtension {E : Type*} [SeminormedAddGroup E] (s : ℝ) (p : E × ℝ) : ℝ :=
  if s = 0 then -Real.log (‖p.1‖ ^ 2 + p.2 ^ 2) / 2
  else (‖p.1‖ ^ 2 + p.2 ^ 2) ^ (-s / 2) / s

/-- Evaluate the extension in terms of the squared coordinate radius. -/
theorem gasKernelExtension_apply {E : Type*} [SeminormedAddGroup E] (s : ℝ) (p : E × ℝ) :
    gasKernelExtension s p =
      if s = 0 then -Real.log (‖p.1‖ ^ 2 + p.2 ^ 2) / 2
      else (‖p.1‖ ^ 2 + p.2 ^ 2) ^ (-s / 2) / s := (rfl)

/-- At exponent zero the extension is the negative logarithm of the radius. -/
@[simp] theorem gasKernelExtension_zero {E : Type*} [SeminormedAddGroup E] (p : E × ℝ) :
    gasKernelExtension 0 p = -Real.log (‖p.1‖ ^ 2 + p.2 ^ 2) / 2 := by
  rw [gasKernelExtension_apply, ite_eq_left rfl]

/-- At a nonzero exponent the extension is a power of the radius divided by the exponent. -/
@[simp] theorem gasKernelExtension_of_ne_zero {E : Type*} [SeminormedAddGroup E] {s : ℝ}
    (hs : s ≠ 0) (p : E × ℝ) :
    gasKernelExtension s p = (‖p.1‖ ^ 2 + p.2 ^ 2) ^ (-s / 2) / s := by
  rw [gasKernelExtension_apply, ite_eq_right hs]

/-- The real extension has value zero at the pole for every exponent. -/
@[simp] theorem gasKernelExtension_apply_zero {E : Type*} [SeminormedAddGroup E] (s : ℝ) :
    gasKernelExtension s (0 : E × ℝ) = 0 := by
  by_cases hs : s = 0
  · simp [hs]
  · simp [hs, Real.zero_rpow (div_ne_zero (neg_ne_zero.mpr hs) two_ne_zero)]

/-- Negating the base point preserves the kernel. -/
@[simp] theorem gasKernelExtension_neg_fst {E : Type*} [SeminormedAddGroup E]
    (s : ℝ) (x : E) (y : ℝ) : gasKernelExtension s (-x, y) = gasKernelExtension s (x, y) := by
  simp only [gasKernelExtension_apply, norm_neg]

/-- Reflection in the extra coordinate preserves the kernel. -/
@[simp] theorem gasKernelExtension_neg_snd {E : Type*} [SeminormedAddGroup E]
    (s : ℝ) (x : E) (y : ℝ) : gasKernelExtension s (x, -y) = gasKernelExtension s (x, y) := by
  simp only [gasKernelExtension_apply, neg_sq]

/-- Restriction to the trace plane agrees with the interaction kernel off the pole.
Simplify the trace before applying the logarithm rule to the extension. -/
@[simp, simp↓] theorem coe_gasKernelExtension_zero_snd {E : Type*} [SeminormedAddGroup E]
    (s : ℝ) {x : E} (hx : x ≠ 0) : (gasKernelExtension s (x, 0) : EReal) = gasKernel s x := by
  by_cases hs : s = 0
  · subst s
    rw [gasKernel_zero_apply_of_ne_zero hx]
    apply congrArg (fun r : ℝ ↦ (r : EReal))
    norm_num [gasKernelExtension_zero, Real.log_pow]
    ring
  · rw [gasKernel_of_ne_zero hs hx]
    simp only [gasKernelExtension_of_ne_zero hs, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg x)]
    rw [show (2 : ℝ) * (-s / 2) = -s by ring]

/-- The trace of the extension is the real representative of the kernel,
including at the pole where both sides vanish. -/
@[simp, simp↓] theorem gasKernelExtension_zero_snd {E : Type*} [SeminormedAddGroup E]
    (s : ℝ) (x : E) : gasKernelExtension s (x, 0) = (gasKernel s x).toReal := by
  by_cases hx : x = 0
  · rw [hx, Prod.mk_zero_zero, gasKernelExtension_apply_zero, toReal_gasKernel_apply_zero]
  · rw [← coe_gasKernelExtension_zero_snd s hx, EReal.toReal_coe]

private theorem hasDerivAt_gasProfile {E : Type*} [NormedAddGroup E] (s : ℝ) {x : E} {y : ℝ}
    (hp : (x, y) ≠ 0) :
    HasDerivAt (fun w : ℝ ↦ if s = 0 then -Real.log w / 2 else w ^ (-s / 2) / s)
      (-((‖x‖ ^ 2 + y ^ 2) ^ (-s / 2 - 1)) / 2) (‖x‖ ^ 2 + y ^ 2) := by
  set b := ‖x‖ ^ 2 + y ^ 2
  have hb : 0 < b := by
    simpa only [b, Real.norm_eq_abs, sq_abs] using Prod.norm_fst_pow_add_norm_snd_pow_pos hp 2
  by_cases hs : s = 0
  · simp only [hs, ite_true, neg_zero, zero_div, zero_sub, Real.rpow_neg_one]
    exact (Real.hasDerivAt_log hb.ne').neg.div_const 2
  · simp only [ite_eq_right hs]
    convert ((hasDerivAt_id' b).rpow_const (p := -s / 2) (Or.inl hb.ne')).div_const s using 1
    field_simp

/-- The horizontal gradient of the extension away from the pole. -/
theorem hasGradientAt_gasKernelExtension {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (s : ℝ) {x : E} {y : ℝ} (hp : (x, y) ≠ 0) :
    HasGradientAt (fun u ↦ gasKernelExtension s (u, y))
      (-((‖x‖ ^ 2 + y ^ 2) ^ (-s / 2 - 1)) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simp only [gasKernelExtension_apply]
  refine ((hasDerivAt_gasProfile s hp).comp_hasFDerivAt (𝕜 := ℝ)
    (f := fun u : E ↦ ‖u‖ ^ 2 + y ^ 2) x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (y ^ 2))).congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, _root_.smul_apply, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, real_inner_smul_left]
  ring

/-- The vertical derivative of the extension away from the pole. -/
theorem hasDerivAt_gasKernelExtension {E : Type*} [NormedAddGroup E] (s : ℝ)
    {x : E} {y : ℝ} (hp : (x, y) ≠ 0) :
    HasDerivAt (fun t ↦ gasKernelExtension s (x, t))
      (-((‖x‖ ^ 2 + y ^ 2) ^ (-s / 2 - 1)) * y) y := by
  simp only [gasKernelExtension_apply]
  convert (hasDerivAt_gasProfile s hp).comp (h := fun t : ℝ ↦ ‖x‖ ^ 2 + t ^ 2) y
    (((hasDerivAt_id' y).fun_pow 2).const_add (‖x‖ ^ 2)) using 1
  · rfl
  norm_num
  ring

/-- The horizontal gradient formula, with the totalized gradient at the pole. -/
theorem gradient_gasKernelExtension {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (s : ℝ) (x : E) (y : ℝ) :
    gradient (fun u ↦ gasKernelExtension s (u, y)) x =
      -((‖x‖ ^ 2 + y ^ 2) ^ (-s / 2 - 1)) • x := by
  by_cases hp : (x, y) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    rw [smul_zero]
    have he := gradient_neg_of_even (f := fun u : E ↦ gasKernelExtension s (u, 0))
      (fun u ↦ gasKernelExtension_neg_fst s u 0) 0
    rw [neg_zero] at he
    have : HasUniqueDiv E := .of_isTorsionFree ℝ _
    exact self_eq_neg.mp he
  exact (hasGradientAt_gasKernelExtension s hp).gradient

/-- The vertical derivative formula, with the totalized derivative at the pole. -/
theorem deriv_gasKernelExtension {E : Type*} [NormedAddGroup E] (s : ℝ) (x : E) (y : ℝ) :
    deriv (fun t ↦ gasKernelExtension s (x, t)) y =
      -((‖x‖ ^ 2 + y ^ 2) ^ (-s / 2 - 1)) * y := by
  by_cases hp : (x, y) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    rw [mul_zero]
    have he : Function.Even (fun t ↦ gasKernelExtension s ((0 : E), t)) :=
      fun t ↦ gasKernelExtension_neg_snd _ _ _
    exact he.deriv_zero
  exact (hasDerivAt_gasKernelExtension s hp).deriv

/-- The positive point-source coefficient of the negative weighted divergence in the
extension range. This is the sum of the contributions of the two half-spaces. -/
def gasKernelExtensionConstant (d : ℕ) (s : ℝ) : ℝ :=
  2 * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ((s + 2 - d) / 2) / Real.Gamma (s / 2 + 1)

/-- The flux normalization in terms of the real Gamma function. -/
theorem gasKernelExtensionConstant_def (d : ℕ) (s : ℝ) :
    gasKernelExtensionConstant d s =
      2 * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ((s + 2 - d) / 2) / Real.Gamma (s / 2 + 1) := (rfl)

/-- The point-source coefficient is strictly positive throughout the extension range. -/
theorem gasKernelExtensionConstant_pos {d : ℕ} {s : ℝ} (hs : (d : ℝ) - 2 < s) :
    0 < gasKernelExtensionConstant d s := by
  rw [gasKernelExtensionConstant_def]
  exact div_pos (mul_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) d]))

/-- The flux of the planar logarithmic potential is `2π`. -/
@[simp] theorem gasKernelExtensionConstant_one_zero :
    gasKernelExtensionConstant 1 0 = 2 * Real.pi := by
  norm_num [gasKernelExtensionConstant_def, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
    mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The weighted gradient pairing for the kernel, with the exponent fixed by the
base dimension and the parameter `s`. -/
def gasKernelExtensionPairing (s : ℝ) (φ : E × ℝ → ℝ) : E × ℝ → ℝ :=
  weightedGradientPairing (s + 1 - (finrank ℝ E : ℝ)) (gasKernelExtension s) φ

/-- With the gas exponent, the pairing of the extended kernel is the point-source pairing. -/
@[simp]
theorem weightedGradientPairing_gasKernelExtension (s : ℝ) (φ : E × ℝ → ℝ) :
    weightedGradientPairing (s + 1 - (finrank ℝ E : ℝ)) (gasKernelExtension s) φ =
      gasKernelExtensionPairing s φ := (rfl)

/-- Expand the pairing into its horizontal and vertical components. -/
theorem gasKernelExtensionPairing_apply (s : ℝ)
    (φ : E × ℝ → ℝ) (p : E × ℝ) :
    gasKernelExtensionPairing s φ p =
      |p.2| ^ (s + 1 - (finrank ℝ E : ℝ)) *
        (inner ℝ (gradient (fun x ↦ gasKernelExtension s (x, p.2)) p.1)
            (gradient (fun x ↦ φ (x, p.2)) p.1) +
          deriv (fun y ↦ gasKernelExtension s (p.1, y)) p.2 *
            deriv (fun y ↦ φ (p.1, y)) p.2) :=
  weightedGradientPairing_apply _ _ _ _

/-- The pairing vanishes at the pole for every test function. -/
@[simp] theorem gasKernelExtensionPairing_zero (s : ℝ) (φ : E × ℝ → ℝ) :
    gasKernelExtensionPairing s φ 0 = 0 := by
  rw [gasKernelExtensionPairing_apply, gradient_gasKernelExtension, deriv_gasKernelExtension]
  simp

/-- The weighted gradient pairing is a scalar multiple of the derivative of the test function
at `p` in the direction `p`. At the pole both sides vanish with Lean's totalized derivatives. -/
theorem gasKernelExtensionPairing_eq_fderiv (s : ℝ)
    {φ : E × ℝ → ℝ} {p : E × ℝ}
    (hφ : DifferentiableAt ℝ φ p) :
    gasKernelExtensionPairing s φ p =
      -(|p.2| ^ (s + 1 - (finrank ℝ E : ℝ)) *
        ((‖p.1‖ ^ 2 + p.2 ^ 2) ^ (-s / 2 - 1) * fderiv ℝ φ p p)) := by
  rw [← weightedGradientPairing_gasKernelExtension, weightedGradientPairing_eq_fderiv _ _ hφ,
    gradient_gasKernelExtension, deriv_gasKernelExtension]
  generalize (‖p.1‖ ^ 2 + p.2 ^ 2) ^ (-s / 2 - 1) = c
  rw [← smul_eq_mul (-c) p.2, ← Prod.smul_mk, Prod.mk.eta]
  rw [map_smul, smul_eq_mul, neg_mul, mul_neg]

private def verticalGaussian (γ y : ℝ) : ℝ := |y| ^ γ * Real.exp (-(y ^ 2))

private theorem integral_verticalGaussian_Ioi {γ : ℝ} (hγ : -1 < γ) :
    (∫ y in Ioi (0 : ℝ), verticalGaussian γ y) = (1 / 2 : ℝ) * Real.Gamma ((γ + 1) / 2) := by
  calc
    _ = ∫ y in Ioi (0 : ℝ), y ^ γ * Real.exp (-(y ^ (2 : ℝ))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      simp only [verticalGaussian, abs_of_pos hy, Real.rpow_two]
    _ = _ := integral_rpow_mul_exp_neg_rpow (by norm_num : (0 : ℝ) < 2) hγ

private theorem integral_verticalGaussian_Iic (γ : ℝ) :
    (∫ y in Iic (0 : ℝ), verticalGaussian γ y) = ∫ y in Ioi (0 : ℝ), verticalGaussian γ y := by
  simpa only [verticalGaussian, abs_neg, neg_sq, neg_zero] using
    (integral_comp_neg_Ioi 0 (verticalGaussian γ)).symm

private theorem integral_dilate_gaussian_indicator {s : ℝ} (hs : -2 < s)
    {S : Set ℝ} (hS : ∀ (a : ℝ), 0 < a → ∀ y, a * y ∈ S ↔ y ∈ S)
    {φ : E × ℝ → ℝ} {p : E × ℝ}
    (hp : p ≠ 0) (hφ : DifferentiableAt ℝ φ p) :
    (∫ t in Ioi (0 : ℝ), (t ^ (finrank ℝ E + 1))⁻¹ *
      ((Real.exp (-(‖t⁻¹ • p.1‖ ^ 2)) *
        S.indicator (verticalGaussian (s + 1 - (finrank ℝ E : ℝ))) (t⁻¹ * p.2)) *
        fderiv ℝ φ p (t⁻¹ • p))) =
      -(Real.Gamma (s / 2 + 1) / 2) *
        (Prod.snd ⁻¹' S).indicator (gasKernelExtensionPairing s φ) p := by
  by_cases hm : p.2 ∈ S
  · rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' S from hm),
      gasKernelExtensionPairing_eq_fderiv s hφ]
    let γ := s + 1 - (finrank ℝ E : ℝ)
    let b := ‖p.1‖ ^ 2 + p.2 ^ 2
    have hb : 0 < b := by
      simpa only [b, Real.norm_eq_abs, sq_abs] using Prod.norm_fst_pow_add_norm_snd_pow_pos hp 2
    calc
      _ = ∫ t in Ioi (0 : ℝ), (|p.2| ^ γ * fderiv ℝ φ p p) *
          (t ^ (-(s + 3)) * Real.exp (-b / t ^ 2)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t (ht : 0 < t)
        dsimp only
        have hi := inv_pos.mpr ht
        have hex : -(‖t⁻¹ • p.1‖ ^ 2) + -((t⁻¹ * p.2) ^ 2) = -b / t ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg hi.le, div_eq_mul_inv, ← inv_pow]
          unfold b
          ring
        have hpows : (t ^ (finrank ℝ E + 1))⁻¹ * (t⁻¹) ^ γ * t⁻¹ = t ^ (-(s + 3)) := by
          rw [← inv_pow, ← Real.rpow_natCast, ← Real.rpow_add hi, ← Real.rpow_add_one hi.ne',
            Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
          unfold γ
          push_cast
          ring_nf
        rw [indicator_of_mem ((hS _ hi _).2 hm), verticalGaussian, map_smul, smul_eq_mul,
          abs_mul, abs_of_pos hi, Real.mul_rpow hi.le (abs_nonneg p.2), ← hpows, ← hex,
          Real.exp_add]
        unfold γ
        ring
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_mul_exp_neg_div_sq hs hb]
        unfold b γ
        ring
  · rw [indicator_of_notMem (show p ∉ Prod.snd ⁻¹' S from hm), mul_zero]
    calc
      _ = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t (ht : 0 < t)
        simp [indicator_of_notMem fun h ↦ hm ((hS _ (inv_pos.mpr ht) _).1 h)]
      _ = _ := integral_zero _ _

variable [MeasurableSpace E] [BorelSpace E]

private theorem pairing_on {s : ℝ} (hs : (finrank ℝ E : ℝ) - 2 < s)
    {S : Set ℝ} (hmS : MeasurableSet S) (hS : ∀ (a : ℝ), 0 < a → ∀ y, a * y ∈ S ↔ y ∈ S)
    {φ : E × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    IntegrableOn (gasKernelExtensionPairing s φ) (Prod.snd ⁻¹' S) ∧
    (∫ p in Prod.snd ⁻¹' S, gasKernelExtensionPairing s φ p) =
      2 * Real.pi ^ ((finrank ℝ E : ℝ) / 2) *
        (∫ y in S, verticalGaussian (s + 1 - (finrank ℝ E : ℝ)) y) /
        Real.Gamma (s / 2 + 1) * φ 0 := by
  let γ := s + 1 - (finrank ℝ E : ℝ)
  let f (x : E) := Real.exp (-(‖x‖ ^ 2))
  have hgauss : (∫ x, f x) = Real.pi ^ ((finrank ℝ E : ℝ) / 2) := by
    simpa [f] using GaussianFourier.integral_rexp_neg_mul_sq_norm
      (V := E) (by norm_num : (0 : ℝ) < 1)
  let H (p : E × ℝ) := f p.1 * S.indicator (verticalGaussian γ) p.2
  let A : Set (E × ℝ) := Prod.snd ⁻¹' S
  let K := -(Real.Gamma (s / 2 + 1) / 2)
  have hA : MeasurableSet A := measurable_snd hmS
  have hi : Integrable H := by
    have hx : Integrable f := Integrable.of_integral_ne_zero (by rw [hgauss]; positivity)
    have hy : Integrable (verticalGaussian γ) := by
      unfold verticalGaussian
      simpa only [neg_mul, one_mul] using
        (integrable_abs_rpow_mul_exp_neg_mul_sq_iff.mpr
          ⟨(by dsimp [γ]; linarith : -1 < γ), zero_lt_one⟩)
    exact hx.mul_prod (hy.indicator hmS)
  have hΓ : 0 < Real.Gamma (s / 2 + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
  have hK : K ≠ 0 := neg_ne_zero.mpr (div_pos hΓ (by norm_num)).ne'
  have hdim : finrank ℝ (E × ℝ) = (finrank ℝ E) + 1 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have : (volume : Measure (E × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨hiG, hG⟩ :=
    volume.integrable_and_integral_Ioi_inv_pow_finrank_mul_fderiv_comp_inv_smul hi hφ hc
  rw [hdim] at hiG hG
  have hz : ∀ᵐ p : E × ℝ, p ≠ 0 := by simp [ae_iff]
  have he : (fun p ↦ ∫ t in Ioi (0 : ℝ), (t ^ (finrank ℝ E + 1))⁻¹ *
      (H (t⁻¹ • p) * fderiv ℝ φ p (t⁻¹ • p))) =ᵐ[volume]
      fun p ↦ K * A.indicator (gasKernelExtensionPairing s φ) p := by
    filter_upwards [hz] with p hp
    simpa only [H, f, γ, A, K, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using
      integral_dilate_gaussian_indicator (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
        hS hp
        (hφ.differentiable (by decide) p)
  have hiA := (hiG.integral_prod_left.congr he).const_mul K⁻¹
  have hmass : (∫ p, H p) =
      Real.pi ^ ((finrank ℝ E : ℝ) / 2) * (∫ y in S, verticalGaussian γ y) := by
    refine (integral_prod_mul f (S.indicator (verticalGaussian γ))).trans ?_
    rw [hgauss, integral_indicator hmS]
  refine ⟨(integrable_indicator_iff hA).mp ?_, mul_left_cancel₀ hK ?_⟩
  · simpa only [← mul_assoc, inv_mul_cancel₀ hK, one_mul] using hiA
  · rw [← integral_indicator hA, ← integral_const_mul, ← integral_congr_ae he, hG, hmass]
    dsimp [K, γ]
    generalize Real.Gamma (s / 2 + 1) = a at hΓ ⊢
    field_simp

private theorem pairing_univ {s : ℝ} (hs : (finrank ℝ E : ℝ) - 2 < s)
    {φ : E × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (gasKernelExtensionPairing s φ) ∧
    (∫ p, gasKernelExtensionPairing s φ p) = gasKernelExtensionConstant (finrank ℝ E) s * φ 0 := by
  have h := pairing_on hs (S := univ) MeasurableSet.univ (by simp) hφ hc
  have hγ : -1 < s + 1 - (finrank ℝ E : ℝ) := by linarith
  have hi : (∫ y, verticalGaussian (s + 1 - (finrank ℝ E : ℝ)) y) =
      Real.Gamma ((s + 1 - (finrank ℝ E : ℝ) + 1) / 2) := by
    simpa [verticalGaussian] using integral_abs_rpow_mul_exp_neg_mul_sq hγ zero_lt_one
  rw [setIntegral_univ, hi] at h
  rw [show (s + 1 - (finrank ℝ E : ℝ) + 1) / 2 = (s + 2 - (finrank ℝ E)) / 2 by ring] at h
  simpa only [preimage_univ, integrableOn_univ, Measure.restrict_univ,
    gasKernelExtensionConstant_def] using h

/-- The weighted pairing is absolutely integrable for compactly supported `C¹` tests. -/
theorem integrable_gasKernelExtensionPairing {s : ℝ} (hs : (finrank ℝ E : ℝ) - 2 < s)
    {φ : E × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (gasKernelExtensionPairing s φ) := (pairing_univ hs hφ hc).1

/-- **Caffarelli–Silvestre identity for the Riesz gas kernel.** For `d - 2 < s`, where
`d = finrank ℝ E`, the negative weighted divergence of the kernel extension is a point source
at the origin of mass `gasKernelExtensionConstant d s`, tested on compactly supported `C¹`
functions. -/
theorem div_weight_grad_gasKernel {s : ℝ} (hs : (finrank ℝ E : ℝ) - 2 < s)
    {φ : E × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ p, gasKernelExtensionPairing s φ p) = gasKernelExtensionConstant (finrank ℝ E) s * φ 0 :=
  (pairing_univ hs hφ hc).2

/-- The weighted pairing on the open upper half-space carries half the point-source mass. -/
theorem div_weight_grad_gasKernel_upper {s : ℝ} (hs : (finrank ℝ E : ℝ) - 2 < s)
    {φ : E × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ p in {p | 0 < p.2}, gasKernelExtensionPairing s φ p) =
      gasKernelExtensionConstant (finrank ℝ E) s / 2 * φ 0 := by
  have h := (pairing_on hs (S := Ioi 0) measurableSet_Ioi
    (fun _ ha _ ↦ mul_pos_iff_of_pos_left ha) hφ hc).2
  rw [integral_verticalGaussian_Ioi (by linarith : -1 < s + 1 - (finrank ℝ E : ℝ)),
    show (s + 1 - (finrank ℝ E : ℝ) + 1) / 2 = (s + 2 - (finrank ℝ E)) / 2 by ring] at h
  refine h.trans ?_
  rw [gasKernelExtensionConstant_def]
  ring

/-- The weighted pairing on the open lower half-space carries half the point-source mass. -/
theorem div_weight_grad_gasKernel_lower {s : ℝ} (hs : (finrank ℝ E : ℝ) - 2 < s)
    {φ : E × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ p in {p | p.2 < 0}, gasKernelExtensionPairing s φ p) =
      gasKernelExtensionConstant (finrank ℝ E) s / 2 * φ 0 := by
  have h := (pairing_on hs (S := Iio 0) measurableSet_Iio
    (fun _ ha _ ↦ lt_iff_lt_of_le_iff_le (mul_nonneg_iff_of_pos_left ha)) hφ hc).2
  rw [Measure.restrict_congr_set (Iio_ae_eq_Iic (μ := volume)), integral_verticalGaussian_Iic,
    integral_verticalGaussian_Ioi (by linarith : -1 < s + 1 - (finrank ℝ E : ℝ)),
    show (s + 1 - (finrank ℝ E : ℝ) + 1) / 2 = (s + 2 - (finrank ℝ E)) / 2 by ring] at h
  refine h.trans ?_
  rw [gasKernelExtensionConstant_def]
  ring

end TauCeti
