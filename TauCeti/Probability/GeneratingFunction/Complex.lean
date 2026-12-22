/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Generating functions on the closed complex unit disc

For a finite measure `ν` on `ℕ`, the generating function `w ↦ ∫ k, w ^ k ∂ν` is defined, as a
Bochner integral of a bounded function, on the whole closed unit disc `‖w‖ ≤ 1` of `ℂ`. On the
unit circle it is a characteristic function: at `w = exp (i t)` it is the characteristic function
at `t` of the real cast of `ν`. This is why limit laws of integer-valued processes rescaled by
`n`, such as Yaglom's exponential limit for a critical Galton–Watson process, are computed with
the generating function at complex arguments `exp (i t / n)`, while the real-variable theory of
`TauCeti.Probability.pgf` covers only `[-1, 1]`.

This file proves the facts that make the complex generating function compose under convolution
and iteration:

* at `w = exp (i t)` it is the characteristic function at `t` of the real cast of `ν`
  (`MeasureTheory.Measure.charFun_map_natCast`);
* it is bounded by the total mass on the closed disc
  (`MeasureTheory.Measure.norm_integral_pow_le`), so a probability law maps the closed disc into
  itself (`MeasureTheory.Measure.norm_integral_pow_le_one`), and so do the iterates of its
  generating function (`MeasureTheory.Measure.norm_iterate_integral_pow_le_one`);
* it sends convolution to multiplication (`MeasureTheory.Measure.integral_pow_conv`) and
  convolution powers to powers (`MeasureTheory.Measure.integral_pow_convolutionPower`);
* for a probability law of mean `m ∈ [0, ∞]`, it moves points of the closed disc away from `1` by
  at most the factor `m`: `‖1 - f w‖ₑ ≤ m ‖1 - w‖ₑ`
  (`MeasureTheory.Measure.eNorm_one_sub_integral_pow_le`), and hence
  `‖1 - f^[n] w‖ₑ ≤ m ^ n ‖1 - w‖ₑ` for its iterates
  (`MeasureTheory.Measure.eNorm_one_sub_iterate_integral_pow_le`).

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Theorem 12.7 and its proof.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {w : ℂ}

/-- On the closed unit disc, the integrand `k ↦ w ^ k` of the generating function is integrable
against a finite measure on `ℕ`. -/
theorem integrable_pow_of_norm_le_one (ν : Measure ℕ) [IsFiniteMeasure ν] (hw : ‖w‖ ≤ 1) :
    Integrable (fun k : ℕ => w ^ k) ν :=
  Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    (ae_of_all _ fun k => by simpa only [norm_pow] using pow_le_one₀ (norm_nonneg w) hw)

/-- On the closed unit disc, the generating function of a finite measure on `ℕ` is bounded in norm
by the total mass. -/
theorem norm_integral_pow_le (ν : Measure ℕ) [IsFiniteMeasure ν] (hw : ‖w‖ ≤ 1) :
    ‖∫ k, w ^ k ∂ν‖ ≤ ν.real Set.univ := by
  rw [← one_mul (ν.real Set.univ)]
  exact norm_integral_le_of_norm_le_const
    (ae_of_all _ fun k => by simpa only [norm_pow] using pow_le_one₀ (norm_nonneg w) hw)

/-- The generating function of a probability law on `ℕ` maps the closed unit disc into itself. -/
theorem norm_integral_pow_le_one (ν : Measure ℕ) [IsProbabilityMeasure ν] (hw : ‖w‖ ≤ 1) :
    ‖∫ k, w ^ k ∂ν‖ ≤ 1 := by
  simpa only [probReal_univ] using norm_integral_pow_le ν hw

/-- The iterates of the generating function of a probability law on `ℕ` map the closed unit disc
into itself. -/
theorem norm_iterate_integral_pow_le_one (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ)
    (hw : ‖w‖ ≤ 1) : ‖(fun z : ℂ => ∫ k, z ^ k ∂ν)^[n] w‖ ≤ 1 := by
  induction n generalizing w with
  | zero => simpa only [Function.iterate_zero, id_eq] using hw
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (norm_integral_pow_le_one ν hw)

/-- On the unit circle, the generating function of a measure `ν` on `ℕ` is the characteristic
function of its real cast: `charFun (ν.map (↑)) t = ∫ k, exp (t i) ^ k ∂ν`. -/
theorem charFun_map_natCast (ν : Measure ℕ) (t : ℝ) :
    charFun (ν.map (Nat.cast : ℕ → ℝ)) t = ∫ k, Complex.exp (t * Complex.I) ^ k ∂ν := by
  rw [charFun_apply_real, (MeasurableEmbedding.natCast (α := ℝ)).integral_map]
  congr 1 with k
  rw [← Complex.exp_natCast_mul]
  push_cast
  ring_nf

/-- On the closed unit disc, the generating function of finite measures on `ℕ` sends convolution
to multiplication. -/
theorem integral_pow_conv (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hw : ‖w‖ ≤ 1) : ∫ k, w ^ k ∂(μ ∗ ν) = (∫ k, w ^ k ∂μ) * ∫ k, w ^ k ∂ν := by
  rw [integral_conv (integrable_pow_of_norm_le_one (μ ∗ ν) hw)]
  simp_rw [pow_add, integral_const_mul]
  exact integral_mul_const _ _

/-- On the closed unit disc, the generating function of the `n`-fold convolution power of a finite
measure on `ℕ` is the `n`th power of its generating function. -/
theorem integral_pow_convolutionPower (ν : Measure ℕ) [IsFiniteMeasure ν] (n : ℕ)
    (hw : ‖w‖ ≤ 1) : ∫ k, w ^ k ∂(ν.convolutionPower n) = (∫ k, w ^ k ∂ν) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [convolutionPower_succ, integral_pow_conv _ _ hw, ih, pow_succ]

/-- For a probability law on `ℕ` with mean `m = ∫⁻ k, k ∈ [0, ∞]`, the generating function `f`
satisfies `‖1 - f w‖ₑ ≤ m ‖1 - w‖ₑ` on the closed unit disc. -/
theorem eNorm_one_sub_integral_pow_le (ν : Measure ℕ) [IsProbabilityMeasure ν] (hw : ‖w‖ ≤ 1) :
    ‖1 - ∫ k, w ^ k ∂ν‖ₑ ≤ (∫⁻ k, (k : ℝ≥0∞) ∂ν) * ‖1 - w‖ₑ := by
  have hsub : 1 - ∫ k, w ^ k ∂ν = ∫ k, (1 - w ^ k) ∂ν := by
    rw [integral_sub (integrable_const 1) (integrable_pow_of_norm_le_one ν hw), integral_const,
      probReal_univ, one_smul]
  rw [hsub, ← lintegral_mul_const _ (measurable_of_countable _)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun k => ?_)
  have h := TauCeti.norm_pow_sub_pow_le (x := (1 : ℂ)) (y := w) (M := 1) (by simp) hw k
  rw [one_pow, one_pow, mul_one] at h
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
  exact ENNReal.ofReal_le_ofReal h

/-- For a probability law on `ℕ` with mean `m = ∫⁻ k, k ∈ [0, ∞]`, the iterates of its generating
function `f` satisfy `‖1 - f^[n] w‖ₑ ≤ m ^ n ‖1 - w‖ₑ` on the closed unit disc. -/
theorem eNorm_one_sub_iterate_integral_pow_le (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ)
    (hw : ‖w‖ ≤ 1) :
    ‖1 - (fun z : ℂ => ∫ k, z ^ k ∂ν)^[n] w‖ₑ ≤ (∫⁻ k, (k : ℝ≥0∞) ∂ν) ^ n * ‖1 - w‖ₑ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (eNorm_one_sub_integral_pow_le ν (norm_iterate_integral_pow_le_one ν n hw)).trans
      (by gcongr)

end MeasureTheory.Measure
