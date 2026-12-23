/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Bochner.CharFun.Inversion
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter
import TauCeti.Probability.Distributions.Affine

/-!
# The characteristic function of a measure on the integers

A finite measure `μ` on `ℤ` is read on the line through its image `μ.map (Int.cast : ℤ → ℝ)`.
The characteristic function `φ(t) = ∫ exp(i t k) dμ(k)` of that image is a Fourier series in `t`:
it has period `2π`, and the masses of `μ` are its Fourier coefficients,

`μ {k} = (2π)⁻¹ ∫_{-π}^{π} exp(-i t k) φ(t) dt`.

This inversion formula on the integers expresses the local probabilities `P(S = k)` of an
integer-valued random variable `S` through its characteristic function. Its forms for sums of
independent integer random variables are in `TauCeti.Probability.Independence.IntInversion`.

If `μ` is carried by a coset `c + dℤ`, then `|φ|` has period `2π / d`, and at the points `k` of the
coset the integral over `[-π / d, π / d]` already determines the mass:
`μ {k} = d (2π)⁻¹ ∫_{-π/d}^{π/d} exp(-i t k) φ(t) dt`. After the change of variable
`l ↦ (l - b) / a`, with `a > 0`, the integral runs over `|t| ≤ π a / d` and is compared with the
Fourier inversion formula for a law `ν` on the line. This bounds
`(a / d) μ {k} - f_ν((k - b) / a)`, where `f_ν` is the density of `ν`, uniformly in `k`: it is the
Fourier-analytic step of the local limit theorems for lattice laws.

## Main results

* `MeasureTheory.periodic_charFun_map_intCast`: the characteristic function of an integer law has
  period `2π`.
* `MeasureTheory.measureReal_singleton_eq_integral_charFun_map_intCast`: inversion on the
  integers.
* `MeasureTheory.measureReal_singleton_eq_integral_charFun_map_intCast_of_dvd`: inversion for a
  measure carried by a coset of `dℤ`.
* `MeasureTheory.div_mul_measureReal_singleton_eq_integral_charFun`: the same after an affine change
  of scale.
* `MeasureTheory.abs_div_mul_measureReal_singleton_sub_charFunDensity_le`: the distance between the
  rescaled masses and the density of a law on the line.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Exercise 3.3.2 (ii).
-/

public section

open Complex Real

namespace MeasureTheory

variable (μ : Measure ℤ)

/-- The characteristic function of the image on the line of a measure `μ` on `ℤ`, as an integral
over `ℤ`. -/
theorem charFun_map_intCast_apply (t : ℝ) :
    charFun (μ.map (Int.cast : ℤ → ℝ)) t = ∫ k, cexp (t * k * I) ∂μ := by
  rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [ofReal_intCast]

/-- The characteristic function of a measure on `ℤ`, read on the line, has period `2π`. -/
theorem periodic_charFun_map_intCast :
    Function.Periodic (charFun (μ.map (Int.cast : ℤ → ℝ))) (2 * π) := by
  intro t
  rw [charFun_map_intCast_apply, charFun_map_intCast_apply]
  congr 1 with k
  rw [exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩

/-- **Inversion on the integers.** The mass of a finite measure `μ` on `ℤ` at `k` is the `k`-th
Fourier coefficient of the characteristic function `φ` of its image on the line:
`μ {k} = (2π)⁻¹ ∫_{-π}^{π} exp(-i t k) φ(t) dt`. -/
theorem measureReal_singleton_eq_integral_charFun_map_intCast [IsFiniteMeasure μ] (k : ℤ) :
    (μ.real {k} : ℂ) = (2 * π : ℂ)⁻¹ *
      ∫ t in -π..π, cexp (-(t * k * I)) * charFun (μ.map (Int.cast : ℤ → ℝ)) t := by
  have hint : Integrable (Function.uncurry fun (t : ℝ) (l : ℤ) ↦ cexp ((l - k : ℤ) * t * I))
      ((volume.restrict (Set.uIoc (-π) π)).prod μ) := by
    rw [Set.uIoc_of_le (by linarith [pi_pos])]
    refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable ?_)
      (ae_of_all _ fun ⟨t, l⟩ ↦ ?_)
    · have hl : Continuous fun p : ℝ × ℤ ↦ ((p.2 - k : ℤ) : ℂ) :=
        (continuous_of_discreteTopology (f := fun l : ℤ ↦ ((l - k : ℤ) : ℂ))).comp continuous_snd
      exact (hl.mul (continuous_ofReal.comp continuous_fst) |>.mul continuous_const).cexp
    · simp only [Function.uncurry_apply_pair]
      norm_cast
      rw [norm_exp_ofReal_mul_I]
  calc (μ.real {k} : ℂ)
      = (2 * π : ℂ)⁻¹ * ∫ l, (if l - k = 0 then (2 * π : ℂ) else 0) ∂μ := by
        have hind : (fun l : ℤ ↦ if l - k = 0 then (2 * π : ℂ) else 0) =
            Set.indicator {k} fun _ ↦ (2 * π : ℂ) := by
          ext l
          simp [Set.indicator_apply, sub_eq_zero]
        rw [hind, integral_indicator_const _ (measurableSet_singleton k), real_smul]
        field_simp
    _ = (2 * π : ℂ)⁻¹ * ∫ l, (∫ t in -π..π, cexp ((l - k : ℤ) * t * I)) ∂μ := by
        simp_rw [TauCeti.integral_cexp_intCast_mul_mul_I]
    _ = (2 * π : ℂ)⁻¹ *
        ∫ t in -π..π, cexp (-(t * k * I)) * charFun (μ.map (Int.cast : ℤ → ℝ)) t := by
        rw [← intervalIntegral_integral_swap hint]
        congr 1
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [charFun_map_intCast_apply, ← integral_const_mul, ← Complex.exp_add]
        congr 1 with l
        congr 1
        push_cast
        ring

variable {μ}

/-- If the measure `μ` on `ℤ` is carried by `c + dℤ`, then its characteristic function at `t` is
`exp(i t c)` times that of its image under `l ↦ (l - c) / d` at `d t`. -/
theorem charFun_map_intCast_eq_cexp_mul_of_ae_dvd {c : ℤ} {d : ℕ}
    (hμ : ∀ᵐ l ∂μ, (d : ℤ) ∣ l - c) (t : ℝ) :
    charFun (μ.map (Int.cast : ℤ → ℝ)) t = cexp (t * c * I) *
      charFun ((μ.map fun l ↦ (l - c) / (d : ℤ)).map (Int.cast : ℤ → ℝ)) (d * t) := by
  rw [charFun_map_intCast_apply, charFun_map_intCast_apply,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (hμ.mono fun l hl ↦ ?_)
  have hl' : (l : ℂ) = c + d * ((l - c) / (d : ℤ) : ℤ) := by
    exact_mod_cast (by rw [Int.mul_ediv_cancel' hl]; ring : l = c + d * ((l - c) / (d : ℤ)))
  simp only [← Complex.exp_add]
  congr 1
  rw [hl']
  push_cast
  ring

/-- If the measure `μ` on `ℤ` is carried by `c + dℤ`, then its characteristic function at `t` has
the modulus of that of its image under `l ↦ (l - c) / d` at `d t`. -/
theorem norm_charFun_map_intCast_eq_of_ae_dvd {c : ℤ} {d : ℕ}
    (hμ : ∀ᵐ l ∂μ, (d : ℤ) ∣ l - c) (t : ℝ) :
    ‖charFun (μ.map (Int.cast : ℤ → ℝ)) t‖ =
      ‖charFun ((μ.map fun l ↦ (l - c) / (d : ℤ)).map (Int.cast : ℤ → ℝ)) (d * t)‖ := by
  rw [charFun_map_intCast_eq_cexp_mul_of_ae_dvd hμ, norm_mul]
  simp [Complex.norm_exp]

/-- **Inversion on a coset of `dℤ`.** If the finite measure `μ` on `ℤ` is carried by `c + dℤ`, with
`d ≥ 1`, then its mass at a point `k` of `c + dℤ` is an integral over `|t| ≤ π / d`:
`μ {k} = d (2π)⁻¹ ∫_{-π/d}^{π/d} exp(-i t k) φ(t) dt`. -/
theorem measureReal_singleton_eq_integral_charFun_map_intCast_of_dvd [IsFiniteMeasure μ]
    {c : ℤ} {d : ℕ} (hd : d ≠ 0) (hμ : ∀ᵐ l ∂μ, (d : ℤ) ∣ l - c) {k : ℤ} (hk : (d : ℤ) ∣ k - c) :
    (μ.real {k} : ℂ) = d * (2 * π : ℂ)⁻¹ *
      ∫ t in -(π / d)..π / d, cexp (-(t * k * I)) * charFun (μ.map (Int.cast : ℤ → ℝ)) t := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  obtain ⟨j, hj⟩ := hk
  obtain rfl : k = c + d * j := by linarith
  -- The mass at `j` of the image `μ'` of `μ` under `l ↦ (l - c) / d` is that of `μ` at `c + d j`.
  set μ' : Measure ℤ := μ.map fun l ↦ (l - c) / (d : ℤ)
  have hmass : μ'.real {j} = μ.real {c + d * j} := by
    rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton j)]
    have hdz : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hd
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 (hμ.mono fun l ⟨i, hi⟩ ↦ ?_))
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hi, Int.mul_ediv_cancel_left _ hdz,
      ← sub_eq_iff_eq_add', mul_right_inj' hdz]
  have hsub := intervalIntegral.integral_comp_mul_left (a := -(π / d)) (b := π / d)
    (fun t : ℝ ↦ cexp (-(t * j * I)) * charFun (μ'.map (Int.cast : ℤ → ℝ)) t) hd'
  rw [mul_neg, mul_div_cancel₀ _ hd'] at hsub
  have hint : (∫ t in -(π / d)..π / d, cexp (-(t * (c + d * j : ℤ) * I)) *
      charFun (μ.map (Int.cast : ℤ → ℝ)) t) = ∫ t in -(π / d)..π / d,
        cexp (-((d * t : ℝ) * j * I)) * charFun (μ'.map (Int.cast : ℤ → ℝ)) (d * t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [charFun_map_intCast_eq_cexp_mul_of_ae_dvd hμ, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd
  have hsub' := hint.trans hsub
  rw [real_smul, ofReal_inv, ofReal_natCast, eq_inv_mul_iff_mul_eq₀ hdc] at hsub'
  rw [← hmass, measureReal_singleton_eq_integral_charFun_map_intCast, ← hsub']
  ring

/-- **Inversion on a coset of `dℤ` after an affine change of scale.** Let the finite measure `μ` on
`ℤ` be carried by `c + dℤ`, and let `ψ` be the characteristic function of the image of `μ` under
`l ↦ (l - b) / a`. Then for every `k` in `c + dℤ`, with `x = (k - b) / a`,
`(a / d) μ {k} = (2π)⁻¹ ∫_{-π a / d}^{π a / d} exp(-i t x) ψ(t) dt`. -/
theorem div_mul_measureReal_singleton_eq_integral_charFun [IsFiniteMeasure μ]
    {c : ℤ} {d : ℕ} (hμ : ∀ᵐ l ∂μ, (d : ℤ) ∣ l - c) {k : ℤ} (hk : (d : ℤ) ∣ k - c) (a b : ℝ) :
    ((a / d * μ.real {k} : ℝ) : ℂ) = (2 * π : ℂ)⁻¹ *
      ∫ t in -(π / d * a)..π / d * a, cexp (-(t * ((k - b) / a : ℝ) * I)) *
        charFun (μ.map fun l : ℤ ↦ ((l : ℝ) - b) / a) t := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hψ (t : ℝ) : charFun (μ.map fun l : ℤ ↦ ((l : ℝ) - b) / a) t =
      cexp (-(b / a * t) * I) * charFun (μ.map (Int.cast : ℤ → ℝ)) (t / a) := by
    rw [← TauCeti.Probability.charFun_map_sub_div,
      Measure.map_map (by fun_prop) (measurable_of_countable _), Function.comp_def]
  have hsub := intervalIntegral.integral_comp_div (a := -(π / d * a)) (b := π / d * a)
    (fun t : ℝ ↦ cexp (-(t * k * I)) * charFun (μ.map (Int.cast : ℤ → ℝ)) t) ha
  rw [neg_div, mul_div_cancel_right₀ _ ha] at hsub
  have hint : (∫ t in -(π / d * a)..π / d * a, cexp (-(t * ((k - b) / a : ℝ) * I)) *
      charFun (μ.map fun l : ℤ ↦ ((l : ℝ) - b) / a) t) = ∫ t in -(π / d * a)..π / d * a,
        cexp (-((t / a : ℝ) * k * I)) * charFun (μ.map (Int.cast : ℤ → ℝ)) (t / a) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [hψ, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd
  rw [hint, hsub, real_smul, ofReal_mul,
    measureReal_singleton_eq_integral_charFun_map_intCast_of_dvd hd hμ hk, ofReal_div,
    ofReal_natCast]
  generalize (∫ t in -(π / d)..π / d, cexp (-(t * k * I)) *
    charFun (μ.map (Int.cast : ℤ → ℝ)) t) = J
  field_simp

/-- **The error in approximating the masses of an integer measure by a density.** Let the finite
measure `μ` on `ℤ` be carried by `c + dℤ`, let `a ≥ 0`, and let `ψ` be the characteristic function
of the image of `μ` under `l ↦ (l - b) / a`. If the characteristic function of `ν` is integrable,
then for every `k` in `c + dℤ` the distance between `(a / d) μ {k}` and the inversion density of `ν`
at `(k - b) / a` is at most
`(2π)⁻¹ ∫ ‖1_{|t| ≤ π a / d} ψ(t) - charFun ν t‖ dt`, a bound that does not depend on `k`. -/
theorem abs_div_mul_measureReal_singleton_sub_charFunDensity_le [IsFiniteMeasure μ]
    {c : ℤ} {d : ℕ} (hμ : ∀ᵐ l ∂μ, (d : ℤ) ∣ l - c) {k : ℤ} (hk : (d : ℤ) ∣ k - c)
    {ν : Measure ℝ} (hν : Integrable (charFun ν)) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    |a / d * μ.real {k} - ν.charFunDensity ((k - b) / a)| ≤
      (2 * π)⁻¹ * ∫ t, ‖(Set.Ioc (-(π / d * a)) (π / d * a)).indicator
        (charFun (μ.map fun l : ℤ ↦ ((l : ℝ) - b) / a)) t - charFun ν t‖ := by
  set x : ℝ := (k - b) / a
  set ψ := charFun (μ.map fun l : ℤ ↦ ((l : ℝ) - b) / a)
  set T := Set.Ioc (-(π / d * a)) (π / d * a)
  have hψ : Continuous ψ := TauCeti.continuous_charFun_of_opensMeasurableSpace
  have hT : Integrable (T.indicator fun t : ℝ ↦ cexp (-(t * x * I)) * ψ t) :=
    (Continuous.integrableOn_Ioc (by fun_prop)).integrable_indicator measurableSet_Ioc
  have h := congrArg re (div_mul_measureReal_singleton_eq_integral_charFun hμ hk a b)
  rw [intervalIntegral.integral_of_le (neg_le_self (by positivity)),
    ← integral_indicator measurableSet_Ioc, ofReal_re,
    show (2 * π : ℂ)⁻¹ = ((2 * π)⁻¹ : ℝ) by simp, re_ofReal_mul] at h
  have hdiff : a / d * μ.real {k} - ν.charFunDensity x = (2 * π)⁻¹ *
      (∫ t, (T.indicator (fun t : ℝ ↦ cexp (-(t * x * I)) * ψ t) t -
        cexp (-(t * x * I)) * charFun ν t)).re := by
    rw [integral_sub hT ((Measure.integrable_cexp_mul_charFun_iff x).2 hν), sub_re, mul_sub, ← h,
      Measure.charFunDensity_def]
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < (2 * π)⁻¹)]
  gcongr
  refine (abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (.of_forall fun t ↦ ?_)))
  simp only [Set.indicator_mul_right T (fun t : ℝ ↦ cexp (-(t * x * I))), ← mul_sub, norm_mul]
  simp [Complex.norm_exp]

end MeasureTheory
