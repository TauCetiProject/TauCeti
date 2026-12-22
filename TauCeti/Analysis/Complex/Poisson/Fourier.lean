/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Dilation
public import TauCeti.Analysis.Complex.Poisson.Moments
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Fourier multipliers of Poisson dilation

The Poisson kernel on the circle has Fourier moments given by powers of its pole.
Consequently, Poisson dilation multiplies the integer character of frequency `n` by
`ρ ^ n.natAbs`, and acts termwise on absolutely convergent Fourier series.
On finite trigonometric polynomials, time parametrization by `ρ = exp (-t)`
therefore has pointwise time derivative with Fourier symbol `-|n|`. These identities connect
the integral operator with its Fourier generator, as used in logarithmic Sobolev and
hypercontractive estimates on the circle.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. **37** (1980), 218–234.
-/

public noncomputable section

open Complex MeasureTheory Filter
open scoped Topology ComplexConjugate

namespace TauCeti

/-- An integer character is an eigenfunction of Poisson dilation with eigenvalue
`ρ ^ |n|`, including the identity endpoint `ρ = 1`. -/
@[simp] theorem poissonDilation_fourier {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (n : ℤ) :
    poissonDilation ρ (AddCircle.fourier n : UnitAddCircle → ℂ) =
      fun x ↦ (ρ : ℂ) ^ n.natAbs * AddCircle.fourier n x := by
  by_cases hρ : ρ = 1
  · ext x
    simp [hρ]
  have hr : ‖(ρ : ℂ)‖ < 1 :=
    (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  ext x
  rw [poissonDilation_apply hρ]
  have heq (t : UnitAddCircle) :
      poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t) • AddCircle.fourier n (x - t) =
        AddCircle.fourier n x *
          (poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t) • AddCircle.fourier (-n) t) := by
    rw [fourier_apply_sub, mul_smul_comm]
  simp_rw [heq]
  rw [integral_const_mul, integral_poissonKernel_toCircle_smul_fourier hr]
  simp only [conj_ofReal, ite_self, Int.natAbs_neg]
  exact mul_comm _ _

/-- Poisson dilation acts on a finite trigonometric polynomial by multiplying its
coefficient of frequency `n` by `ρ ^ |n|`. -/
theorem poissonDilation_sum_fourier {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (s : Finset ℤ) (a : ℤ → ℂ) :
    poissonDilation ρ (fun x : UnitAddCircle ↦ ∑ n ∈ s, a n * AddCircle.fourier n x) =
      fun x ↦ ∑ n ∈ s, a n * (ρ : ℂ) ^ n.natAbs * AddCircle.fourier n x := by
  by_cases hρ : ρ = 1
  · ext x
    simp [hρ]
  have hr : ‖(ρ : ℂ)‖ < 1 :=
    (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  ext x
  rw [poissonDilation_apply hρ]
  simp_rw [Finset.smul_sum]
  have hk : Continuous (fun t : UnitAddCircle ↦
      poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t)) := continuous_poissonKernel_toCircle hr
  rw [integral_finsetSum s fun n _ ↦
    hk.integrable_smul_sub_haarAddCircle (f := fun y ↦ a n * AddCircle.fourier n y) (by fun_prop) x]
  apply Finset.sum_congr rfl
  intro n _
  refine ((ContinuousLinearMap.mul ℝ ℂ (a n)).integral_smul_sub_haarAddCircle_comp hk
    (AddCircle.fourier n).continuous x).trans ?_
  rw [ContinuousLinearMap.mul_apply', ← poissonDilation_apply hρ,
    poissonDilation_fourier hρ0 hρ1]
  exact (mul_assoc _ _ _).symm

/-- Poisson dilation acts termwise on an absolutely convergent Fourier series,
including at the identity radius. -/
theorem poissonDilation_tsum_fourier {a : ℤ → ℂ} (ha : Summable (fun n ↦ ‖a n‖))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x : UnitAddCircle) :
    poissonDilation ρ (fun y ↦ ∑' n, a n * AddCircle.fourier n y) x =
      ∑' n, a n * (ρ : ℂ) ^ n.natAbs * AddCircle.fourier n x := by
  by_cases hρ : ρ = 1
  · simp [hρ]
  have hr : ‖(ρ : ℂ)‖ < 1 :=
    (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  let k (t : UnitAddCircle) := poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t)
  have hk : Continuous k := continuous_poissonKernel_toCircle hr
  have hs (t : UnitAddCircle) : Summable (fun n ↦ a n * AddCircle.fourier n (x - t)) :=
    ha.of_norm_bounded fun n ↦ by simp [AddCircle.fourier_apply, Circle.norm_coe]
  rw [poissonDilation_apply hρ]
  simp_rw [← (hs _).tsum_const_smul]
  rw [← integral_tsum_of_summable_integral_norm]
  · apply tsum_congr
    intro n
    calc
      _ = a n * poissonDilation ρ (AddCircle.fourier n) x := by
        rw [poissonDilation_apply hρ, ← integral_const_mul]
        apply integral_congr_ae
        exact .of_forall fun t ↦ by simp [Complex.real_smul, mul_left_comm]
      _ = _ := by rw [poissonDilation_fourier hρ0 hρ1]; ring
  · intro n
    exact (hk.smul (show Continuous (fun t : UnitAddCircle ↦
      a n * AddCircle.fourier n (x - t)) by fun_prop)).integrable_of_compactSpace
  · have heq (n : ℤ) :
        (∫ t : UnitAddCircle, ‖k t • (a n * AddCircle.fourier n (x - t))‖
          ∂AddCircle.haarAddCircle) = ‖a n‖ := by
      simp only [norm_smul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one,
        Real.norm_eq_abs]
      simp_rw [show ∀ t, |k t| = k t from fun t ↦ by
        simpa only [k, Real.norm_eq_abs] using norm_poissonKernel_toCircle hr.le t]
      rw [integral_mul_const]
      dsimp only [k]
      rw [integral_poissonKernel_toCircle hr, one_mul]
    simpa only [← heq] using ha

/-- In the time parametrization `ρ = exp (-t)`, the Poisson generator on a finite
trigonometric polynomial multiplies its coefficient of frequency `n` by `-|n|`.
The derivative is taken within nonnegative times, so the formula includes time zero. -/
theorem _root_.Finset.hasDerivWithinAt_poissonDilation_sum_fourier (s : Finset ℤ) (a : ℤ → ℂ)
    (x : UnitAddCircle) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun u : ℝ ↦ poissonDilation (Real.exp (-u))
        (fun y : UnitAddCircle ↦ ∑ n ∈ s, a n * AddCircle.fourier n y) x)
      (-∑ n ∈ s, (n.natAbs : ℂ) * a n * (Real.exp (-t) : ℂ) ^ n.natAbs *
        AddCircle.fourier n x) (Set.Ici 0) t := by
  have hd (n : ℤ) : HasDerivAt
      (fun u : ℝ ↦ Real.exp ((n.natAbs : ℝ) * -u) • (a n * AddCircle.fourier n x))
      ((-(n.natAbs : ℝ) * Real.exp ((n.natAbs : ℝ) * -t)) •
        (a n * AddCircle.fourier n x)) t := by
    simpa only [mul_neg, neg_mul] using
      (Real.hasDerivAt_exp_mul (-(n.natAbs : ℝ)) t).smul_const (a n * AddCircle.fourier n x)
  have h := (HasDerivAt.fun_sum (u := s) fun n _ ↦ hd n).hasDerivWithinAt (s := Set.Ici 0)
  have heq (u : ℝ) (hu : 0 ≤ u) :
      poissonDilation (Real.exp (-u))
        (fun y : UnitAddCircle ↦ ∑ n ∈ s, a n * AddCircle.fourier n y) x =
      ∑ n ∈ s, Real.exp ((n.natAbs : ℝ) * -u) • (a n * AddCircle.fourier n x) := by
    rw [poissonDilation_sum_fourier (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))]
    apply Finset.sum_congr rfl
    intro n _
    rw [Real.exp_natCast_mul, Complex.real_smul, ofReal_pow]
    ring
  convert h.congr_of_mem (fun u hu ↦ heq u hu) ht using 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [Real.exp_natCast_mul, Complex.real_smul]
  push_cast
  ring

end TauCeti
