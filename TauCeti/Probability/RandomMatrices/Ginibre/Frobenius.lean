/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.RandomMatrices.Ginibre.Radial

/-!
# Frobenius norms of complex Ginibre matrices

The squared Frobenius norm of an `m × n` complex Ginibre matrix `X` is the real trace of its
Gram matrix `X Xᴴ`, which has the gamma law of shape `m n` and rate one
(`ProbabilityTheory.HasLaw.trace_re_gaussianGramComplex`), so its mean and variance are both
`m n`. For square Ginibre matrices of sizes `n + 1`, the squared Frobenius norm divided by
the number `(n + 1) ^ 2` of entries therefore has mean one and variance `(n + 1)⁻²`, which is
summable in `n`. By Chebyshev's inequality and the Borel–Cantelli lemma
(`TauCeti.Probability.ae_tendsto_sub_integral_of_summable_variance`) the normalized squared
Frobenius norms tend to one almost surely, whatever the coupling between different sizes.

In the normalization `Xₙ / √(n + 1)`, this says that the second moments
`‖Xₙ / √(n + 1)‖² / (n + 1)` of the singular-value measures tend to one almost surely, the
almost-sure Frobenius bound required by Girko's hermitization.

## Main results

* `TauCeti.Probability.ae_tendsto_frobenius_norm_sq_div_sq_ginibreComplex`: the almost-sure
  limit of the squared Frobenius norms of square Ginibre matrices divided by their numbers of
  entries.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For complex Ginibre matrices `X n` of sizes `n + 1` on one probability space, the squared
Frobenius norm divided by the number `(n + 1) ^ 2` of entries tends to one almost surely. The
matrices of different sizes may be dependent. -/
theorem ae_tendsto_frobenius_norm_sq_div_sq_ginibreComplex
    {X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hX : ∀ n, HasLaw (X n) (ginibreComplex (n + 1) (n + 1)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ‖X n ω‖ ^ 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 1) := by
  have := (hX 0).isProbabilityMeasure
  -- The squared norms are gamma variables of shape `N = (n + 1) ^ 2`, with mean and variance `N`.
  have hS (n : ℕ) : HasLaw (fun ω ↦ ‖X n ω‖ ^ 2) (gammaMeasure (((n : ℝ) + 1) ^ 2) 1) P := by
    have hnorm : (fun ω ↦ (X n ω * (X n ω)ᴴ).trace.re) = fun ω ↦ ‖X n ω‖ ^ 2 := by
      funext ω
      rw [Matrix.frobenius_norm_sq_eq_sum_norm_sq, ← Matrix.re_trace_mul_conjTranspose_self,
        RCLike.re_to_complex]
    rw [← hnorm, ← Nat.cast_add_one, sq]
    exact (hX n).mul_conjTranspose_self_ginibreComplex.trace_re_gaussianGramComplex
  have hN (n : ℕ) : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  -- Divided by `N`, they have mean one and variance `N⁻¹`, which is summable.
  have hmem (n : ℕ) : MemLp (fun ω ↦ ‖X n ω‖ ^ 2 / ((n : ℝ) + 1) ^ 2) 2 P := by
    have hsq : MemLp (fun ω ↦ ‖X n ω‖ ^ 2) 2 P :=
      (memLp_two_iff_integrable_sq (hS n).aemeasurable.aestronglyMeasurable).2
        ((hS n).integrable_pow_gammaMeasure (hN n) one_pos 2)
    simpa only [div_eq_mul_inv] using hsq.mul_const (((n : ℝ) + 1) ^ 2)⁻¹
  have hmean (n : ℕ) : ∫ ω, ‖X n ω‖ ^ 2 / ((n : ℝ) + 1) ^ 2 ∂P = 1 := by
    rw [integral_div, (hS n).integral_gammaMeasure (hN n) one_pos, div_one, div_self (hN n).ne']
  have hvar (n : ℕ) :
      Var[fun ω ↦ ‖X n ω‖ ^ 2 / ((n : ℝ) + 1) ^ 2; P] = (((n : ℝ) + 1) ^ 2)⁻¹ := by
    simp only [div_eq_mul_inv]
    rw [variance_mul_const, (hS n).variance_gammaMeasure (hN n) one_pos]
    field_simp
  have hsum : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ := by
    simpa only [Nat.cast_add_one] using
      (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  filter_upwards [ae_tendsto_sub_integral_of_summable_variance hmem
    (by simpa only [hvar] using hsum)] with ω hω
  simpa only [hmean, sub_add_cancel, zero_add] using hω.add_const 1

end TauCeti.Probability
