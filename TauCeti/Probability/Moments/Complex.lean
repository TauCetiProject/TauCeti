/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Complex moments through degree two

A finite second absolute moment gives all mixed moments of degree at most two. For
probability measures, the complex mean, complex second moment and second absolute moment
determine these mixed moments.

For a finite measure `ρ` on `ℂ` with finite second moment and mean `m`, the integral of the square
`Re(z x - w)²` of the real part of an affine image splits into the centred part
`(‖z‖² ∫ ‖x - m‖² + Re(z² ∫ (x - m)²)) / 2` and `ρ(ℂ) Re(z m - w)²`
(`TauCeti.Probability.integral_re_mul_sub_sq`). Choosing the phase `exp(i θ)` that makes
`exp(2 i θ) ∫ (x - m)²` a nonnegative real puts at least half of the centred second moment
`S = ∫ ‖x - m‖²` into the real direction: `Re(z)² S / 2 ≤ ∫ Re(z exp(i θ) x - w)²` for all
`z w : ℂ` (`TauCeti.Probability.exists_forall_sq_re_mul_le_integral`).
-/

public section

open MeasureTheory
open scoped ComplexConjugate

namespace TauCeti.Probability

/-- A finite second absolute moment makes every mixed monomial of total degree at most two
integrable under a finite measure on `ℂ`. -/
theorem integrable_pow_mul_conj_pow {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun w : ℂ ↦ ‖w‖ ^ 2) μ) {p q : ℕ} (h : p + q ≤ 2) :
    Integrable (fun w : ℂ ↦ w ^ p * conj w ^ q) μ := by
  apply (integrable_norm_iff (by fun_prop)).mp
  simpa only [id_eq, norm_mul, norm_pow, Complex.norm_conj, ← pow_add] using
    integrable_norm_pow_of_le (f := id) aestronglyMeasurable_id h hμ

/-- Probability laws on `ℂ` with the same mean, second moment and second absolute moment
have the same mixed moments of total degree at most two. -/
theorem integral_pow_mul_conj_pow_eq {μ ν : Measure ℂ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmean : (∫ w : ℂ, w ∂μ) = ∫ w : ℂ, w ∂ν)
    (hsq : (∫ w : ℂ, w ^ 2 ∂μ) = ∫ w : ℂ, w ^ 2 ∂ν)
    (habs : (∫ w : ℂ, ‖w‖ ^ 2 ∂μ) = ∫ w : ℂ, ‖w‖ ^ 2 ∂ν)
    {p q : ℕ} (h : p + q ≤ 2) :
    (∫ w : ℂ, w ^ p * conj w ^ q ∂μ) = ∫ w : ℂ, w ^ p * conj w ^ q ∂ν := by
  have hp : p ≤ 2 := by omega
  have hq : q ≤ 2 := by omega
  interval_cases p <;> interval_cases q <;> try omega
  · simp
  · have hc : (∫ w : ℂ, conj w ∂μ) = ∫ w : ℂ, conj w ∂ν :=
      (integral_conj (f := id)).trans ((congrArg conj hmean).trans (integral_conj (f := id)).symm)
    simpa only [pow_zero, one_mul, pow_one] using hc
  · simpa [← map_pow, integral_conj] using congrArg conj hsq
  · simpa using hmean
  · simpa [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] using
      congrArg Complex.ofReal habs
  · simpa using hsq

open Complex in
/-- For a finite measure `ρ` on `ℂ` with finite second moment and mean `m = ⨍ x ∂ρ`, the integral
of `Re(z x - w)²` is the centred part `(‖z‖² ∫ ‖x - m‖² + Re(z² ∫ (x - m)²)) / 2` plus
`ρ(ℂ) Re(z m - w)²`. -/
theorem integral_re_mul_sub_sq {ρ : Measure ℂ} [IsFiniteMeasure ρ] (hρ : MemLp id 2 ρ)
    (z w : ℂ) :
    ∫ x, (z * x - w).re ^ 2 ∂ρ =
      (‖z‖ ^ 2 * ∫ x, ‖x - ⨍ y, y ∂ρ‖ ^ 2 ∂ρ + (z ^ 2 * ∫ x, (x - ⨍ y, y ∂ρ) ^ 2 ∂ρ).re) / 2 +
        ρ.real Set.univ * (z * ⨍ y, y ∂ρ - w).re ^ 2 := by
  set m := ⨍ y, y ∂ρ
  have h1 : Integrable (fun x : ℂ ↦ z * (x - m)) ρ :=
    ((hρ.integrable one_le_two).sub (integrable_const m)).const_mul z
  have h2 : Integrable (fun x : ℂ ↦ ‖x - m‖ ^ 2) ρ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 (hρ.sub (memLp_const m))
  have h2' : Integrable (fun x : ℂ ↦ z ^ 2 * (x - m) ^ 2) ρ :=
    (h2.mono' (by fun_prop) (ae_of_all _ fun x ↦ by simp [norm_pow])).const_mul _
  have h1re : Integrable (fun x : ℂ ↦ (z * (x - m)).re) ρ := by simpa using h1.re
  have h2re : Integrable (fun x : ℂ ↦ (z ^ 2 * (x - m) ^ 2).re) ρ := by simpa using h2'.re
  -- The centred variable has mean zero.
  have hmean : ∫ x, (z * (x - m)).re ∂ρ = 0 := by
    have := integral_re h1
    simp only [RCLike.re_to_complex] at this
    have h0 : ∫ x, x - m ∂ρ = 0 := integral_sub_average ρ id
    rw [this, integral_const_mul, h0, mul_zero, zero_re]
  -- Pointwise, `Re(z x - w)²` splits through `z x - w = z (x - m) + (z m - w)`.
  have hpt : ∀ x : ℂ, (z * x - w).re ^ 2 =
      (‖z‖ ^ 2 * ‖x - m‖ ^ 2 + (z ^ 2 * (x - m) ^ 2).re) / 2 +
        (2 * (z * m - w).re * (z * (x - m)).re + (z * m - w).re ^ 2) := fun x ↦ by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [normSq_apply, mul_re, mul_im, sub_re, sub_im, sq]
    ring
  -- Integrate the two parts separately.
  have hA : ∫ x, (‖z‖ ^ 2 * ‖x - m‖ ^ 2 + (z ^ 2 * (x - m) ^ 2).re) / 2 ∂ρ =
      (‖z‖ ^ 2 * ∫ x, ‖x - m‖ ^ 2 ∂ρ + (z ^ 2 * ∫ x, (x - m) ^ 2 ∂ρ).re) / 2 := by
    have hre := integral_re h2'
    simp only [RCLike.re_to_complex, integral_const_mul] at hre
    rw [integral_div, integral_add (h2.const_mul _) h2re, integral_const_mul, hre]
  have hB : ∫ x, (2 * (z * m - w).re * (z * (x - m)).re + (z * m - w).re ^ 2) ∂ρ =
      ρ.real Set.univ * (z * m - w).re ^ 2 := by
    rw [integral_add (h1re.const_mul _) (integrable_const _), integral_const_mul, hmean]
    simp
  have i1 : Integrable (fun x ↦ (‖z‖ ^ 2 * ‖x - m‖ ^ 2 + (z ^ 2 * (x - m) ^ 2).re) / 2) ρ :=
    ((h2.const_mul _).add h2re).div_const _
  have i2 : Integrable (fun x ↦ 2 * (z * m - w).re * (z * (x - m)).re + (z * m - w).re ^ 2) ρ :=
    (h1re.const_mul _).add (integrable_const _)
  rw [integral_congr_ae (ae_of_all ρ hpt), integral_add i1 i2, hA, hB]

open Complex in
/-- **A phase carrying half of the variance into the real direction.** For a finite measure `ρ`
on `ℂ` with mean `m = ⨍ x ∂ρ` and centred second moment `S = ∫ ‖x - m‖² dρ`, some `θ : ℝ` gives
`Re(z)² S / 2 ≤ ∫ Re(z exp(i θ) x - w)² dρ` for all `z w : ℂ`. When `ρ` has finite second moment
one may take `θ = -arg(T) / 2` with `T = ∫ (x - m)² dρ`, which turns `exp(2 i θ) T` into
`‖T‖ ≤ S`; otherwise `S` is the junk value `0`. -/
theorem exists_forall_sq_re_mul_le_integral (ρ : Measure ℂ) [IsFiniteMeasure ρ] :
    ∃ θ : ℝ, ∀ z w : ℂ, z.re ^ 2 * (∫ x, ‖x - ⨍ y, y ∂ρ‖ ^ 2 ∂ρ) / 2 ≤
      ∫ x, (z * (cexp (θ * I) * x) - w).re ^ 2 ∂ρ := by
  set m := ⨍ y, y ∂ρ
  set S := ∫ x, ‖x - m‖ ^ 2 ∂ρ
  by_cases hS : Integrable (fun x ↦ ‖x - m‖ ^ 2) ρ
  swap
  · refine ⟨0, fun z w ↦ ?_⟩
    rw [show S = 0 from integral_undef hS, mul_zero, zero_div]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hρ : MemLp id 2 ρ := by
    convert ((memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hS).add (memLp_const m) using 1
    ext x
    simp
  set T := ∫ x, (x - m) ^ 2 ∂ρ
  have hTS : ‖T‖ ≤ S := (norm_integral_le_integral_norm _).trans_eq (by simp [S, norm_pow])
  -- The phase `θ = -arg T / 2` turns `exp(2 i θ) T` into the nonnegative real `‖T‖`.
  set θ := -(arg T / 2)
  set u := cexp (θ * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
  have hu2 : u ^ 2 * cexp (arg T * I) = 1 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_zero]
    push_cast [θ]
    ring_nf
  have hθ : u ^ 2 * T = ‖T‖ := by
    linear_combination (-u ^ 2) * norm_mul_exp_arg_mul_I T + (‖T‖ : ℂ) * hu2
  refine ⟨θ, fun z w ↦ ?_⟩
  -- With `z = a + b i`, the centred part of `∫ Re(z u x - w)²` is
  -- `((a² + b²) S + (a² - b²) ‖T‖) / 2 ≥ a² S / 2`, as `‖T‖ ≤ S`.
  have e1 : ‖z * u‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [norm_mul, hu, mul_one, Complex.sq_norm, normSq_apply]
    ring
  have e2 : ((z * u) ^ 2 * T).re = (z.re ^ 2 - z.im ^ 2) * ‖T‖ := by
    rw [mul_pow, mul_assoc, hθ]
    simp [sq]
  calc z.re ^ 2 * S / 2 ≤ (‖z * u‖ ^ 2 * S + ((z * u) ^ 2 * T).re) / 2 := by
        rw [e1, e2]
        nlinarith [sq_nonneg z.im, sq_nonneg z.re, norm_nonneg T]
    _ ≤ ∫ x, (z * u * x - w).re ^ 2 ∂ρ := by
        rw [integral_re_mul_sub_sq hρ]
        exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (sq_nonneg _))
    _ = ∫ x, (z * (u * x) - w).re ^ 2 ∂ρ := by simp only [mul_assoc]

end TauCeti.Probability
