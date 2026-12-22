/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Probability.GeneratingFunction
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Generating functions on the closed unit disc

For a finite measure `ν` on `ℕ`, the generating function `f w = ∫ k, w ^ k ∂ν` is defined, as a
Bochner integral of a bounded function, on the whole closed unit disc `‖w‖ ≤ 1` of `𝕜 = ℝ` or `ℂ`.
On the unit circle of `ℂ` it is a characteristic function: at `w = exp (i t)` it is the
characteristic function at `t` of the real cast of `ν`. This is why limit laws of integer-valued
processes rescaled by `n`, such as Yaglom's exponential limit for a critical Galton–Watson
process, are computed with the generating function at complex arguments `exp (i t / n)`, while
the real-variable theory of `TauCeti.Probability.pgf` covers only `[-1, 1]`.

The closed-disc bounds and the identities for convolutions are in
`TauCeti.Probability.GeneratingFunction`, stated over `𝕜` so that the real `pgf` lemmas are their
case `𝕜 = ℝ`. This file adds the facts that control the generating function of a probability law
under iteration and on the unit circle:

* at `w = exp (i t)` it is the characteristic function at `t` of the real cast of `ν`
  (`MeasureTheory.Measure.charFun_map_natCast`);
* its iterates map the closed disc into itself
  (`MeasureTheory.Measure.norm_iterate_integral_pow_le_one`);
* for a probability law of mean `m ∈ [0, ∞]`, it moves points of the closed disc away from `1` by
  at most the factor `m`: `‖1 - f w‖ₑ ≤ m ‖1 - w‖ₑ`
  (`MeasureTheory.Measure.eNorm_one_sub_integral_pow_le`), and hence
  `‖1 - f^[n] w‖ₑ ≤ m ^ n ‖1 - w‖ₑ` for its iterates
  (`MeasureTheory.Measure.eNorm_one_sub_iterate_integral_pow_le`).

## References

These lemmas are the generating-function inputs of the characteristic-function proof of Yaglom's
limit law for critical Galton–Watson processes, which is stated in

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Theorem 12.7 (ii), p. 420.

Lyons and Peres prove that theorem with trees, not with this argument.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜}

/-- The iterates of the generating function `f w = ∫ k, w ^ k ∂ν` of a probability law on `ℕ` map
the closed unit disc of `𝕜 = ℝ` or `ℂ` into itself. -/
theorem norm_iterate_integral_pow_le_one (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ)
    (hw : ‖w‖ ≤ 1) : ‖(fun z : 𝕜 => ∫ k, z ^ k ∂ν)^[n] w‖ ≤ 1 := by
  induction n generalizing w with
  | zero => simpa only [Function.iterate_zero, id_eq] using hw
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (TauCeti.Probability.norm_integral_pow_le_one (μ := ν) (fun k => k) hw)

/-- On the unit circle, the generating function of a measure `ν` on `ℕ` is the characteristic
function of its real cast: `charFun (ν.map (↑)) t = ∫ k, exp (t i) ^ k ∂ν`. -/
theorem charFun_map_natCast (ν : Measure ℕ) (t : ℝ) :
    charFun (ν.map (Nat.cast : ℕ → ℝ)) t = ∫ k, Complex.exp (t * Complex.I) ^ k ∂ν := by
  rw [charFun_apply_real, (MeasurableEmbedding.natCast (α := ℝ)).integral_map]
  congr 1 with k
  rw [← Complex.exp_natCast_mul]
  push_cast
  ring_nf

/-- For a probability law on `ℕ` with mean `m = ∫⁻ k, k ∈ [0, ∞]`, the generating function `f`
satisfies `‖1 - f w‖ₑ ≤ m ‖1 - w‖ₑ` on the closed unit disc of `𝕜 = ℝ` or `ℂ`. -/
theorem eNorm_one_sub_integral_pow_le (ν : Measure ℕ) [IsProbabilityMeasure ν] (hw : ‖w‖ ≤ 1) :
    ‖1 - ∫ k, w ^ k ∂ν‖ₑ ≤ (∫⁻ k, (k : ℝ≥0∞) ∂ν) * ‖1 - w‖ₑ := by
  have hsub : 1 - ∫ k, w ^ k ∂ν = ∫ k, (1 - w ^ k) ∂ν := by
    rw [integral_sub (integrable_const 1)
      (TauCeti.Probability.integrable_pow_of_norm_le_one aemeasurable_id' hw), integral_const,
      probReal_univ, one_smul]
  rw [hsub, ← lintegral_mul_const _ (measurable_of_countable _)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun k => ?_)
  have h := TauCeti.norm_pow_sub_pow_le (x := (1 : 𝕜)) (y := w) (M := 1) (by simp) hw k
  rw [one_pow, one_pow, mul_one] at h
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
  exact ENNReal.ofReal_le_ofReal h

/-- For a probability law on `ℕ` with mean `m = ∫⁻ k, k ∈ [0, ∞]`, the iterates of its generating
function `f` satisfy `‖1 - f^[n] w‖ₑ ≤ m ^ n ‖1 - w‖ₑ` on the closed unit disc of `𝕜 = ℝ` or
`ℂ`. -/
theorem eNorm_one_sub_iterate_integral_pow_le (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ)
    (hw : ‖w‖ ≤ 1) :
    ‖1 - (fun z : 𝕜 => ∫ k, z ^ k ∂ν)^[n] w‖ₑ ≤ (∫⁻ k, (k : ℝ≥0∞) ∂ν) ^ n * ‖1 - w‖ₑ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (eNorm_one_sub_integral_pow_le ν (norm_iterate_integral_pow_le_one ν n hw)).trans
      (by gcongr)

end MeasureTheory.Measure
