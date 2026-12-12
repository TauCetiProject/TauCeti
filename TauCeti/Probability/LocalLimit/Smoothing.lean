/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.WithDensity

/-!
# The smoothing condition

Let `X 0, X 1, …` be independent identically distributed real random variables, `φ` the
characteristic function of `X 0`, and `Sₙ = X 0 + ⋯ + X (n - 1)`. The **smoothing condition** of
Gnedenko's local limit theorem for densities asks that some power `|φ|^ν` be integrable. This file
proves that it holds exactly when some partial sum `Sₙ` has a bounded density
(`TauCeti.Probability.exists_integrable_norm_charFun_pow_iff`).

The characteristic function of `Sₙ` is `φⁿ`. If `|φ|^ν` is integrable, the inversion theorem
`MeasureTheory.Measure.eq_withDensity_charFunDensity` gives `S_ν` the density
`MeasureTheory.Measure.charFunDensity`, which is bounded by `(2π)⁻¹ ∫ |φ|^ν`. Conversely, a
bounded density of `Sₙ` is square integrable, so by Plancherel's theorem
(`MeasureTheory.memLp_charFun_withDensity_two_of_ae_le`) the characteristic function `φⁿ` is
square integrable, that is, `|φ|^(2n)` is integrable. The converse cannot in general keep the
exponent: the uniform law on `[-1, 1]` has a bounded density, while `|φ(t)| = |sin t / t|` is not
integrable and `|φ|²` is.

## Main results

* `TauCeti.Probability.exists_integrable_norm_charFun_pow_iff`: some power of `|φ|` is integrable
  if and only if some partial sum has a bounded density.

## References

* Sergey G. Bobkov and Arnaud Marsiglietti, *Asymptotic behavior of Rényi entropy in the central
  limit theorem*, arXiv:1802.10212, §2, the paragraph after (2.1).
* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, 1954.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The smoothing condition.** For independent identically distributed real random variables
`X i` with characteristic function `φ`, some power `|φ|^ν` is integrable if and only if, for some
`n`, the law of `X 0 + ⋯ + X (n - 1)` has a bounded measurable density with respect to Lebesgue
measure. -/
theorem exists_integrable_norm_charFun_pow_iff [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    (∃ ν : ℕ, Integrable (fun t ↦ ‖charFun (P.map (X 0)) t‖ ^ ν)) ↔
      ∃ n : ℕ, ∃ f : ℝ → ℝ, Measurable f ∧ (∃ C, ∀ x, |f x| ≤ C) ∧
        P.map (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) =
          volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  have mX i := (hident i).aemeasurable_fst
  have hm (μ : Measure ℝ) : AEStronglyMeasurable (charFun μ) :=
    TauCeti.continuous_charFun_of_opensMeasurableSpace.aestronglyMeasurable
  have hφ (n : ℕ) : charFun (P.map fun ω ↦ ∑ i ∈ Finset.range n, X i ω) =
      charFun (P.map (X 0)) ^ n := by
    rw [(hindep.restrict _).charFun_map_fun_finsetSum_eq_prod fun i _ ↦ mX i]
    simp [fun i ↦ (hident i).map_eq]
  constructor
  · rintro ⟨ν, hν⟩
    set μ := P.map fun ω ↦ ∑ i ∈ Finset.range ν, X i ω
    have hint : Integrable (charFun μ) := by
      refine (integrable_norm_iff (hm μ)).1 ?_
      simpa [μ, hφ] using hν
    refine ⟨ν, μ.charFunDensity, Measure.continuous_charFunDensity.measurable,
      ⟨(2 * Real.pi)⁻¹ * ∫ t, ‖charFun μ t‖, fun x ↦ ?_⟩,
      Measure.eq_withDensity_charFunDensity hint⟩
    rw [abs_of_nonneg (Measure.charFunDensity_nonneg x)]
    exact Measure.charFunDensity_le μ x
  · rintro ⟨n, f, hf, ⟨C, hC⟩, hμ⟩
    have h2 := memLp_charFun_withDensity_two_of_ae_le hf.ennreal_ofReal.aemeasurable
      (C := C.toNNReal) (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal
        ((le_abs_self (f x)).trans (hC x)))
    rw [← hμ, memLp_two_iff_integrable_sq_norm (hm _), hφ] at h2
    refine ⟨n * 2, h2.congr (ae_of_all _ fun t ↦ ?_)⟩
    simp [norm_pow, pow_mul]

end TauCeti.Probability
