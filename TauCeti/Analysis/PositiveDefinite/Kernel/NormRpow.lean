/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TauCeti.LinearAlgebra.Matrix.CondNegSemidef
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.PositiveDefinite.Kernel.Schoenberg
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Powers of distances are conditionally negative semidefinite

For `0 ≤ α ≤ 2` and a map `f` into a real inner product space, the kernel
`(a, b) ↦ ‖f a - f b‖ ^ α` is conditionally negative semidefinite. For `α = 0` the kernel is
constant, and for `α = 2` this is the real form of `Matrix.condNegSemidef_sq_norm_sub`. For
`0 < α < 2` it follows from the integral representation

  `∫_{u > 0} (1 - exp (-(u x)²)) u^(-1-α) du = C_α |x| ^ α`,  `C_α > 0`,

which writes `‖f a - f b‖ ^ α` as an average, with positive weights, of the kernels
`1 - exp (-u² ‖f a - f b‖²)`; each of these is conditionally negative semidefinite because the
Gaussian kernel `exp (-u² ‖f a - f b‖²)` is positive semidefinite.

Through the increments of a centred process with stationary increments, this is the fact that
the covariance `(|s| ^ α + |t| ^ α - |s - t| ^ α) / 2` of fractional Brownian motion with Hurst
index `α / 2` is positive semidefinite.

## Main statements

* `TauCeti.integrableOn_one_sub_exp_neg_mul_sq_mul_rpow`: the integrand above is integrable on
  `(0, ∞)` for `0 < α < 2`.
* `TauCeti.integral_one_sub_exp_neg_sq_mul_rpow_pos`: the constant `C_α` is positive.
* `TauCeti.integral_one_sub_exp_neg_mul_sq_mul_rpow`: the integral representation of `|x| ^ α`.
* `Matrix.condNegSemidef_norm_sub_rpow`: `‖f a - f b‖ ^ α` is conditionally negative
  semidefinite for `0 ≤ α ≤ 2`.

## References

* I. J. Schoenberg, *Metric spaces and positive definite functions*, Trans. Amer. Math. Soc. 44
  (1938), 522–536.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge Tracts in
  Mathematics 192, Cambridge University Press, 2012, proof of Proposition D.1.3, p. 216.
-/

public section

open MeasureTheory Real Set
open scoped ComplexOrder

namespace TauCeti

variable {α : ℝ}

/-- For `0 < α < 2`, the function `u ↦ (1 - exp (-(u x)²)) u^(-1-α)` is integrable on `(0, ∞)`:
it is at most `x² u^(1-α)` on `(0, 1]` and at most `u^(-1-α)` on `(1, ∞)`. -/
theorem integrableOn_one_sub_exp_neg_mul_sq_mul_rpow (hα0 : 0 < α) (hα2 : α < 2) (x : ℝ) :
    IntegrableOn (fun u : ℝ => (1 - exp (-(u * x) ^ 2)) * u ^ (-1 - α)) (Ioi 0) := by
  have hcont : ContinuousOn (fun u : ℝ => (1 - exp (-(u * x) ^ 2)) * u ^ (-1 - α)) (Ioi 0) :=
    fun u hu => ((by fun_prop : Continuous fun u : ℝ => 1 - exp (-(u * x) ^ 2)).continuousAt.mul
      (continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hu)))).continuousWithinAt
  have hle (u : ℝ) : 0 ≤ 1 - exp (-(u * x) ^ 2) :=
    sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _)))
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - α)).1.const_mul
      (x ^ 2)).mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun u hu => ?_))
    have hu : 0 < u := hu.1
    rw [norm_mul, Real.norm_of_nonneg (hle u), Real.norm_of_nonneg (rpow_nonneg hu.le _)]
    calc (1 - exp (-(u * x) ^ 2)) * u ^ (-1 - α) ≤ (u * x) ^ 2 * u ^ (-1 - α) :=
          mul_le_mul_of_nonneg_right (by linarith [one_sub_le_exp_neg ((u * x) ^ 2)])
            (rpow_nonneg hu.le _)
      _ = x ^ 2 * u ^ (1 - α) := by
          rw [show 1 - α = (2 : ℕ) + (-1 - α) by push_cast; ring, rpow_add hu, rpow_natCast]
          ring
  · refine (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - α < -1) one_pos).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu => ?_))
    have hu : (0 : ℝ) < u := zero_lt_one.trans hu
    rw [norm_mul, Real.norm_of_nonneg (hle u), Real.norm_of_nonneg (rpow_nonneg hu.le _)]
    exact mul_le_of_le_one_left (rpow_nonneg hu.le _) (by linarith [exp_pos (-(u * x) ^ 2)])

/-- For `0 < α < 2`, the constant `C_α = ∫_{u > 0} (1 - exp (-u²)) u^(-1-α) du` is positive. -/
theorem integral_one_sub_exp_neg_sq_mul_rpow_pos (hα0 : 0 < α) (hα2 : α < 2) :
    0 < ∫ u in Ioi 0, (1 - exp (-u ^ 2)) * u ^ (-1 - α) := by
  have hint := integrableOn_one_sub_exp_neg_mul_sq_mul_rpow hα0 hα2 1
  simp only [mul_one] at hint
  have hpos : ∀ u ∈ Ioi (0 : ℝ), 0 < (1 - exp (-u ^ 2)) * u ^ (-1 - α) := fun u hu =>
    mul_pos (sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos (pow_pos hu 2)))) (rpow_pos_of_pos hu _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu =>
      (hpos u hu).le)) hint]
  rw [inter_eq_right.2 fun u hu => (hpos u hu).ne', volume_Ioi]
  exact ENNReal.zero_lt_top

/-- **Integral representation of `|x| ^ α`.** For `α ≠ 0` and every real `x`,
`∫_{u > 0} (1 - exp (-(u x)²)) u^(-1-α) du = C_α |x| ^ α` with
`C_α = ∫_{u > 0} (1 - exp (-u²)) u^(-1-α) du`. For `0 < α < 2` both integrals converge
(`integrableOn_one_sub_exp_neg_mul_sq_mul_rpow`) and `C_α > 0`
(`integral_one_sub_exp_neg_sq_mul_rpow_pos`). -/
theorem integral_one_sub_exp_neg_mul_sq_mul_rpow (hα : α ≠ 0) (x : ℝ) :
    ∫ u in Ioi 0, (1 - exp (-(u * x) ^ 2)) * u ^ (-1 - α) =
      (∫ u in Ioi 0, (1 - exp (-u ^ 2)) * u ^ (-1 - α)) * |x| ^ α := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [zero_rpow hα]
  have hb : 0 < |x| := abs_pos.2 hx
  have h := integral_comp_mul_left_Ioi (fun s : ℝ => (1 - exp (-s ^ 2)) * s ^ (-1 - α)) 0 hb
  rw [mul_zero, smul_eq_mul] at h
  have hscale : |x| ^ (1 + α) * |x| ^ (-1 - α) = 1 := by
    rw [← rpow_add hb]
    simp
  calc ∫ u in Ioi 0, (1 - exp (-(u * x) ^ 2)) * u ^ (-1 - α)
      = ∫ u in Ioi 0, |x| ^ (1 + α) * ((1 - exp (-(|x| * u) ^ 2)) * (|x| * u) ^ (-1 - α)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        rw [mul_rpow hb.le (le_of_lt hu), mul_pow, mul_pow, sq_abs, mul_comm (x ^ 2)]
        linear_combination -(1 - exp (-(u ^ 2 * x ^ 2))) * u ^ (-1 - α) * hscale
    _ = (∫ u in Ioi 0, (1 - exp (-u ^ 2)) * u ^ (-1 - α)) * |x| ^ α := by
        rw [integral_const_mul, h, rpow_add hb, rpow_one]
        field_simp

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `0 < α < 2`, the quadratic form of `‖pᵢ - pⱼ‖ ^ α` is nonpositive on coefficients summing
to zero: it is an average, against `u^(-1-α) du / C_α`, of the quadratic forms of
`1 - exp (-u² ‖pᵢ - pⱼ‖²)`, which are nonpositive since the Gaussian kernel is positive
semidefinite. -/
private theorem sum_sum_mul_norm_sub_rpow_mul_nonpos_of_lt_two (p : ι → E) {x : ι → ℝ}
    (hx : ∑ i, x i = 0) (hα0 : 0 < α) (hα2 : α < 2) :
    ∑ i, ∑ j, x i * ‖p i - p j‖ ^ α * x j ≤ 0 := by
  have hxx : ∑ i, ∑ j, x i * x j = 0 := by
    simp [← Finset.mul_sum, hx]
  set C := ∫ u in Ioi 0, (1 - exp (-u ^ 2)) * u ^ (-1 - α) with hC_def
  have hC : 0 < C := integral_one_sub_exp_neg_sq_mul_rpow_pos hα0 hα2
  set g : ι → ι → ℝ → ℝ := fun i j u =>
    x i * ((1 - exp (-(u * ‖p i - p j‖) ^ 2)) * u ^ (-1 - α)) * x j
  have hg (i j : ι) : IntegrableOn (g i j) (Ioi 0) :=
    ((integrableOn_one_sub_exp_neg_mul_sq_mul_rpow hα0 hα2 _).const_mul (x i)).mul_const (x j)
  have hrep (i j : ι) : x i * ‖p i - p j‖ ^ α * x j = C⁻¹ * ∫ u in Ioi 0, g i j u := by
    simp only [g, integral_mul_const, integral_const_mul,
      integral_one_sub_exp_neg_mul_sq_mul_rpow hα0.ne', abs_norm, ← hC_def]
    field_simp
  have hpt (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : ∑ i, ∑ j, g i j u ≤ 0 := by
    have hQ := ((posSemidef_iff_finite_sum).1
      (posSemidef_exp_neg_mul_sq_norm (V := E) (sq_nonneg u))).2 p x
    simp only [star_trivial] at hQ
    have hsum : ∑ i, ∑ j, g i j u = u ^ (-1 - α) * ((∑ i, ∑ j, x i * x j) -
        ∑ i, ∑ j, x i * exp (-(u ^ 2 * ‖p i - p j‖ ^ 2)) * x j) := by
      simp only [g, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow]
      ring
    rw [hsum, hxx, zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (rpow_nonneg (le_of_lt hu) _) (neg_nonpos.2 hQ)
  calc ∑ i, ∑ j, x i * ‖p i - p j‖ ^ α * x j
      = C⁻¹ * ∫ u in Ioi 0, ∑ i, ∑ j, g i j u := by
        simp only [hrep, ← Finset.mul_sum]
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hg i j]
        simp only [integral_finsetSum _ fun j _ => hg _ j]
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hC.le)
        (setIntegral_nonpos measurableSet_Ioi hpt)

/-- The real form, for `α = 2`, of `Matrix.condNegSemidef_sq_norm_sub`. -/
private theorem sum_sum_mul_norm_sub_rpow_two_mul_nonpos (p : ι → E) {x : ι → ℝ}
    (hx : ∑ i, x i = 0) : ∑ i, ∑ j, x i * ‖p i - p j‖ ^ (2 : ℝ) * x j ≤ 0 := by
  have h := (Matrix.condNegSemidef_iff_finite_sum.1 (Matrix.condNegSemidef_sq_norm_sub p)).2 id
    (fun i => (x i : ℂ)) (by exact_mod_cast hx)
  simp only [Matrix.of_apply, id, Complex.star_def, Complex.conj_ofReal] at h
  simp only [rpow_two]
  exact_mod_cast h

end TauCeti

namespace Matrix

open TauCeti

/-- For `0 ≤ α ≤ 2` and a map `f` into a real inner product space, the kernel
`(a, b) ↦ ‖f a - f b‖ ^ α` is conditionally negative semidefinite: for every finite family of
points `aᵢ` and real coefficients `xᵢ` with `∑ᵢ xᵢ = 0`,
`∑ᵢ ∑ⱼ xᵢ xⱼ ‖f aᵢ - f aⱼ‖ ^ α ≤ 0`. -/
theorem condNegSemidef_norm_sub_rpow {n E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : n → E) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) :
    CondNegSemidef (of fun a b => ‖f a - f b‖ ^ α) := by
  refine condNegSemidef_iff_finite_sum.2
    ⟨fun a b => by simp [norm_sub_rev], fun {ι : Type} _ v x hx => ?_⟩
  simp only [of_apply, star_trivial]
  rcases hα0.eq_or_lt with rfl | hα0
  · simp [← Finset.mul_sum, hx]
  rcases hα2.lt_or_eq with hα2 | rfl
  · exact sum_sum_mul_norm_sub_rpow_mul_nonpos_of_lt_two _ hx hα0 hα2
  · exact sum_sum_mul_norm_sub_rpow_two_mul_nonpos _ hx

end Matrix
