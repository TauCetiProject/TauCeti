/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.RandomMatrices.Ginibre.Radial

/-!
# Frobenius norms of complex Ginibre matrices

The squared Frobenius norm of an `m × n` complex Ginibre matrix `X` is the real trace of its
Gram matrix `X Xᴴ`, which has the gamma law of shape `m n` and rate one
(`ProbabilityTheory.HasLaw.trace_re_gaussianGramComplex`), so its mean and variance are both
`m n`. For square Ginibre matrices of sizes `n + 1`, Chebyshev's inequality bounds the
probability that the squared Frobenius norm divided by the number `(n + 1) ^ 2` of entries
deviates from one by at least `ε` by `ε⁻² (n + 1)⁻²`, which is summable in `n`. By the
Borel–Cantelli lemma the normalized squared Frobenius norms tend to one almost surely, whatever
the coupling between different sizes.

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
  -- Chebyshev's inequality bounds each deviation probability by `ε⁻² (n + 1)⁻²`.
  have hbound {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
      P {ω | ε ≤ dist (‖X n ω‖ ^ 2 / ((n : ℝ) + 1) ^ 2) 1} ≤
        ENNReal.ofReal ((ε ^ 2)⁻¹ * (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have hN : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    have hmem : MemLp (fun ω ↦ ‖X n ω‖ ^ 2) 2 P :=
      (memLp_two_iff_integrable_sq (hS n).aemeasurable.aestronglyMeasurable).2
        ((hS n).integrable_pow_gammaMeasure hN one_pos 2)
    refine (measure_mono fun ω hω ↦ ?_).trans
      ((meas_ge_le_variance_div_sq hmem (mul_pos hε hN)).trans_eq ?_)
    · rw [Set.mem_ofPred_eq, Real.dist_eq, div_sub_one hN.ne', abs_div, abs_of_pos hN,
        le_div_iff₀ hN] at hω
      rwa [Set.mem_ofPred_eq, (hS n).integral_gammaMeasure hN one_pos, div_one]
    · rw [(hS n).variance_gammaMeasure hN one_pos]
      congr 1
      field_simp
  have hsum : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ := by
    simpa only [Nat.cast_add_one] using
      (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  exact TauCeti.MeasureTheory.ae_tendsto_of_tsum_dist_ge_ne_top fun ε hε ↦
    ne_top_of_le_ne_top ((hsum.mul_left _).tsum_ofReal_ne_top)
      (tsum_le_tsum (hbound hε))

end TauCeti.Probability
