/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Algebra.Algebra.Spectrum
import TauCeti.Analysis.Complex.Annulus.Cut
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Resolvent

/-!
# Seeley's contour integral for the real powers between `0` and `1`

Let `b` be a nonnegative element of a complex Banach algebra with a real continuous functional
calculus, such as a positive operator on a Hilbert space, and think of `b` as the inverse of a
positive operator `A = b⁻¹`. For `λ` with `1 - λ b` invertible, the resolvent of `A` is
`(A - λ)⁻¹ = b (1 - λ b)⁻¹`. Seeley's formula writes the negative powers of `A`, that is the
positive powers of `b`, as a contour integral of this resolvent:

`b ^ σ = (i / 2π) ∫_Γ λ ^ (-σ) b (1 - λ b)⁻¹ dλ`

for `0 < σ < 1`, with the principal branch of `λ ^ (-σ)`. The contour `Γ` comes in from `-∞` along
the upper edge of the negative real axis, goes clockwise around the circle `|λ| = r`, and returns
to `-∞` along the lower edge. It encloses the spectrum of `A` as soon as `1 - λ b` is invertible
for `|λ| ≤ r`, for instance when `r ‖b‖ < 1`. Its two edges contribute
`(sin (π σ) / π) ∫_r^∞ t ^ (-σ) b (1 + t b)⁻¹ dt`, and the circle contributes
`-(i / 2π) ∮_{|λ| = r} λ ^ (-σ) b (1 - λ b)⁻¹ dλ`, written with Mathlib's counterclockwise circle
integral. So for every such `r ≥ 0`, `b ^ σ` is

`(sin (π σ) / π) ∫_r^∞ t ^ (-σ) b (1 + t b)⁻¹ dt - (i / 2π) ∮_{|λ| = r} λ ^ (-σ) b (1 - λ b)⁻¹ dλ`

(`CFC.rpow_eq_integral_Ioi_sub_circleIntegral`). For `r = 0` this is Balakrishnan's real-axis
formula `CFC.rpow_eq_integral_cfc_div_one_add_mul`, and the contour form is its deformation: by
Cauchy's theorem on the cut annulus `ε ≤ |λ| ≤ r`
(`TauCeti.Complex.circleIntegral_cpow_smul_sub_circleIntegral_cpow_smul`), the right side does
not depend on `r`, and as `r → 0` the circle integral vanishes like `r ^ (1 - σ)`.

The contour form is the one in which a parametrix of `A - λ` along `Γ`, a symbol depending on the
spectral parameter, describes the powers of an elliptic operator as pseudodifferential operators.
`LinearPMap.negPow_eq_integral_Ioi_add_circleIntegral_resolvent` states it for the negative powers
of a strictly positive unbounded operator.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §10.
-/

public section

open MeasureTheory Set Metric Complex Filter Topology
open scoped Real ENNReal NNReal

namespace spectrum

/-- For a nonnegative `b` and `t ≥ 0`, the element `1 + t b` is invertible: `1 + t x` does not
vanish on the spectrum of `b`. -/
theorem isUnit_one_add_smul_of_nonneg {A : Type*} [Ring A] [PartialOrder A] [Algebra ℝ A]
    [NonnegSpectrumClass ℝ A] {b : A} (hb : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t) : IsUnit (1 + t • b) :=
  isUnit_one_add_smul_iff.2 fun x hx ↦
    (by have := spectrum_nonneg_of_nonneg hb hx; positivity : (0 : ℝ) < 1 + t * x).ne'

end spectrum

namespace CFC

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [PartialOrder A]
  [StarRing A] [StarOrderedRing A] [NonnegSpectrumClass ℝ A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] {b : A} {σ : ℝ}

/-- Balakrishnan's formula `CFC.rpow_eq_integral_cfc_div_one_add_mul` with the integrand written
as `t ^ (-σ) b (1 + t b)⁻¹`, together with the integrability of that integrand on `(0, ∞)`. -/
private theorem integrableOn_and_rpow_eq_integral_mul_ringInverse (hb : 0 ≤ b) (hσ : 0 < σ)
    (hσ1 : σ < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-σ) • (b * Ring.inverse (1 + t • b))) (Ioi 0) ∧
      b ^ σ = (Real.sin (π * σ) / π) •
        ∫ t in Ioi (0 : ℝ), t ^ (-σ) • (b * Ring.inverse (1 + t • b)) := by
  have hcfc (t : ℝ) (ht : t ∈ Ioi 0) :
      t ^ (-σ) • cfc (fun x : ℝ ↦ x / (1 + t * x)) b =
        t ^ (-σ) • (b * Ring.inverse (1 + t • b)) := by
    rw [(IsSelfAdjoint.of_nonneg hb).cfc_div_one_add_mul
      (spectrum.isUnit_one_add_smul_of_nonneg hb (le_of_lt ht))]
  refine ⟨(integrableOn_rpow_neg_smul_cfc_div_one_add_mul hb hσ hσ1).congr_fun hcfc
    measurableSet_Ioi, ?_⟩
  rw [rpow_eq_integral_cfc_div_one_add_mul hb hσ hσ1, setIntegral_congr_fun measurableSet_Ioi hcfc]

/-- **Deformation of the contour.** For `0 < ε ≤ r`, the difference between `b ^ σ` and the
contour integral over the circle of radius `r` is Balakrishnan's integral over `(0, ε]` plus the
circle integral over `|z| = ε`. This is Cauchy's theorem on the annulus `ε ≤ |z| ≤ r` cut along the
negative real axis. -/
private theorem rpow_sub_integral_Ioi_sub_circleIntegral_eq (hb : 0 ≤ b) (hσ : 0 < σ)
    (hσ1 : σ < 1) {ε r : ℝ} (hε : 0 < ε) (hεr : ε ≤ r)
    (hrb : ∀ z ∈ closedBall (0 : ℂ) r, IsUnit (1 - z • b)) :
    b ^ σ - ((Real.sin (π * σ) / π) • (∫ t in Ioi r, t ^ (-σ) • (b * Ring.inverse (1 + t • b))) -
        (I / (2 * π)) • ∮ z in C(0, r), z ^ (-(σ : ℂ)) • (b * Ring.inverse (1 - z • b))) =
      (Real.sin (π * σ) / π) • (∫ t in 0..ε, t ^ (-σ) • (b * Ring.inverse (1 + t • b))) +
        (I / (2 * π)) • ∮ z in C(0, ε), z ^ (-(σ : ℂ)) • (b * Ring.inverse (1 - z • b)) := by
  obtain ⟨hint, hbal⟩ := integrableOn_and_rpow_eq_integral_mul_ringInverse hb hσ hσ1
  have hFd : DifferentiableOn ℂ (fun z : ℂ ↦ b * Ring.inverse (1 - z • b)) (closedBall 0 r) :=
    ((differentiableOn_const _).sub (differentiableOn_id.smul_const b)).inverse hrb |>.const_mul b
  have hcut := TauCeti.Complex.circleIntegral_cpow_smul_sub_circleIntegral_cpow_smul hε hεr
    (hFd.mono sdiff_subset) (-(σ : ℂ))
  -- On the cut, `(-t) ^ (-σ)` and `1 - (-t) b` are the real power `t ^ (-σ)` and `1 + t b`.
  have hJ : (∫ t in ε..r, (t : ℂ) ^ (-(σ : ℂ)) • (b * Ring.inverse (1 - (-(t : ℂ)) • b))) =
      ∫ t in ε..r, t ^ (-σ) • (b * Ring.inverse (1 + t • b)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hεr] at ht
    rw [neg_smul, sub_neg_eq_add, Complex.coe_smul, ← Complex.coe_smul (t ^ (-σ)),
      ofReal_cpow (hε.trans_le ht.1).le, ofReal_neg]
  rw [hJ, sub_eq_iff_eq_add] at hcut
  -- The jump `-2 i sin (-π σ)` across the cut, times `i / 2π`, is `-sin (π σ) / π`.
  have hsin : -2 * I * sin (π * -(σ : ℂ)) = (2 * Real.sin (π * σ) : ℝ) • I := by
    rw [mul_neg, sin_neg, Complex.real_smul]
    push_cast
    ring
  have hcoef : (I / (2 * π)) * ((2 * Real.sin (π * σ) : ℝ) • I) =
      -(((Real.sin (π * σ) / π : ℝ)) : ℂ) := by
    rw [Complex.real_smul]
    push_cast
    field_simp
    rw [I_sq]
    ring
  rw [hbal, ← intervalIntegral.integral_interval_add_Ioi hint (hint.mono_set (Ioi_subset_Ioi
    hε.le)), ← intervalIntegral.integral_interval_add_Ioi (hint.mono_set (Ioi_subset_Ioi hε.le))
    (hint.mono_set (Ioi_subset_Ioi (hε.le.trans hεr))), hcut, hsin]
  generalize (∫ t in 0..ε, t ^ (-σ) • (b * Ring.inverse (1 + t • b))) = P,
    (∫ t in ε..r, t ^ (-σ) • (b * Ring.inverse (1 + t • b))) = J,
    (∫ t in Ioi r, t ^ (-σ) • (b * Ring.inverse (1 + t • b))) = Q,
    (∮ z in C(0, ε), z ^ (-(σ : ℂ)) • (b * Ring.inverse (1 - z • b))) = K
  rw [smul_add (I / (2 * π)), smul_smul, hcoef, neg_smul, Complex.coe_smul]
  simp only [smul_add]
  abel

omit [CompleteSpace A] [PartialOrder A] [StarRing A] [StarOrderedRing A] [NonnegSpectrumClass ℝ A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] in
/-- If `‖b (1 - z b)⁻¹‖ ≤ C` for `|z| ≤ r`, then for `0 < ε ≤ r` the part of Balakrishnan's
integral over `(0, ε]` and the circle integral over `|z| = ε` are `O(ε ^ (1 - σ))`. -/
private theorem norm_smul_intervalIntegral_add_smul_circleIntegral_le (hσ : 0 < σ) (hσ1 : σ < 1)
    {C ε r : ℝ} (hε : 0 < ε) (hεr : ε ≤ r)
    (hC : ∀ z ∈ closedBall (0 : ℂ) r, ‖b * Ring.inverse (1 - z • b)‖ ≤ C) :
    ‖(Real.sin (π * σ) / π) • (∫ t in 0..ε, t ^ (-σ) • (b * Ring.inverse (1 + t • b))) +
        (I / (2 * π)) • ∮ z in C(0, ε), z ^ (-(σ : ℂ)) • (b * Ring.inverse (1 - z • b))‖ ≤
      (Real.sin (π * σ) / π * C / (1 - σ) + C) * ε ^ (1 - σ) := by
  have hsin : 0 ≤ Real.sin (π * σ) / π :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos])) Real.pi_pos.le
  have hCt {t : ℝ} (ht : t ∈ Ioc 0 ε) : ‖b * Ring.inverse (1 + t • b)‖ ≤ C := by
    have := hC (-(t : ℂ)) (by simpa [abs_of_pos ht.1] using ht.2.trans hεr)
    rwa [neg_smul, sub_neg_eq_add, Complex.coe_smul] at this
  have hray : ‖∫ t in 0..ε, t ^ (-σ) • (b * Ring.inverse (1 + t • b))‖ ≤
      C * (ε ^ (1 - σ) / (1 - σ)) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t ↦ C * t ^ (-σ)) hε.le
      (Eventually.of_forall fun t ht ↦ ?_)
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C)).trans_eq ?_
    · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hCt ht) (Real.rpow_nonneg ht.1.le _)
    · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), sub_zero, show -σ + 1 = 1 - σ by ring]
  have hcirc : ‖∮ z in C(0, ε), z ^ (-(σ : ℂ)) • (b * Ring.inverse (1 - z • b))‖ ≤
      2 * π * ε * (ε ^ (-σ) * C) :=
    circleIntegral.norm_integral_le_of_norm_le_const hε.le fun z hz ↦ by
      rw [norm_smul, ← ofReal_neg, norm_cpow_real, mem_sphere_zero_iff_norm.1 hz]
      exact mul_le_mul_of_nonneg_left
        (hC z (mem_closedBall_zero_iff.2 ((mem_sphere_zero_iff_norm.1 hz).le.trans hεr)))
        (Real.rpow_nonneg hε.le _)
  have hI : ‖I / (2 * π)‖ = 1 / (2 * π) := by
    rw [norm_div, norm_I, norm_mul, Complex.norm_two, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hε1 : ε * ε ^ (-σ) = ε ^ (1 - σ) := by
    rw [sub_eq_add_neg, Real.rpow_add hε, Real.rpow_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hsin, hI]
  calc _ ≤ Real.sin (π * σ) / π * (C * (ε ^ (1 - σ) / (1 - σ))) +
        1 / (2 * π) * (2 * π * ε * (ε ^ (-σ) * C)) := by gcongr
    _ = (Real.sin (π * σ) / π * C / (1 - σ) + C) * ε ^ (1 - σ) := by
      rw [← hε1]
      field_simp

/-- **Seeley's contour integral for the real powers.** For a nonnegative element `b`,
`0 < σ < 1` and `r ≥ 0` such that `1 - z b` is invertible for `|z| ≤ r`, `b ^ σ` is

`(sin (π σ) / π) ∫_r^∞ t ^ (-σ) b (1 + t b)⁻¹ dt - (i / 2π) ∮_{|z| = r} z ^ (-σ) b (1 - z b)⁻¹ dz`.

With `A = b⁻¹`, the integrands are the resolvents `(A + t)⁻¹ = b (1 + t b)⁻¹` and
`(A - z)⁻¹ = b (1 - z b)⁻¹`, and the right side is `(i / 2π) ∫_Γ λ ^ (-σ) (A - λ)⁻¹ dλ` over the
contour `Γ` that runs in along the upper edge of `(-∞, -r]`, clockwise around `|λ| = r` and out
along the lower edge. For `r = 0` it is `CFC.rpow_eq_integral_cfc_div_one_add_mul`. The bound
`σ < 1` is the strip in which the contour can be collapsed onto the cut; the higher powers follow
from `b ^ (k + σ) = b ^ k b ^ σ`. -/
theorem rpow_eq_integral_Ioi_sub_circleIntegral (hb : 0 ≤ b) (hσ : 0 < σ) (hσ1 : σ < 1) {r : ℝ}
    (hr : 0 ≤ r) (hrb : ∀ z ∈ closedBall (0 : ℂ) r, IsUnit (1 - z • b)) :
    b ^ σ = (Real.sin (π * σ) / π) • (∫ t in Ioi r, t ^ (-σ) • (b * Ring.inverse (1 + t • b))) -
      (I / (2 * π)) • ∮ z in C(0, r), z ^ (-(σ : ℂ)) • (b * Ring.inverse (1 - z • b)) := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [circleIntegral.integral_radius_zero, smul_zero, sub_zero]
    exact (integrableOn_and_rpow_eq_integral_mul_ringInverse hb hσ hσ1).2
  -- `z ↦ b (1 - z b)⁻¹` is continuous, hence bounded, on the closed disc of radius `r`.
  have hFd : DifferentiableOn ℂ (fun z : ℂ ↦ b * Ring.inverse (1 - z • b)) (closedBall 0 r) :=
    ((differentiableOn_const (1 : A)).sub (differentiableOn_id.smul_const b)).inverse hrb
      |>.const_mul b
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hFd.continuousOn
  -- The difference of the two sides is `O(ε ^ (1 - σ))` as `ε → 0`, so it vanishes.
  have hlim : Tendsto (fun ε : ℝ ↦ (Real.sin (π * σ) / π * C / (1 - σ) + C) * ε ^ (1 - σ))
      (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (1 - σ) (Or.inr (by linarith))).const_mul
      (Real.sin (π * σ) / π * C / (1 - σ) + C)).tendsto
    rw [Real.zero_rpow (by linarith), mul_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto hlim
    (eventually_of_mem (Ioo_mem_nhdsGT hr) fun ε hε ↦ ?_)))
  rw [rpow_sub_integral_Ioi_sub_circleIntegral_eq hb hσ hσ1 hε.1 hε.2.le hrb]
  exact norm_smul_intervalIntegral_add_smul_circleIntegral_le hσ hσ1 hε.1 hε.2.le hC

end CFC
