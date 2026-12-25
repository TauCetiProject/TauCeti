/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.SpectrallyPositive
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
import TauCeti.Probability.LocalLimit.Stable.NormalAttraction

/-!
# The lattice local limit theorem with a spectrally positive stable limit

Let `X 0, X 1, …` be independent identically distributed integer random variables whose common law
has maximal span `d` on `e + dℤ`, and let `Sₙ = X 0 + ⋯ + X (n - 1)`. Suppose that for some real `m`

`E exp (i t (X 0 - m)) = 1 + c (-it) ^ α + o(|t| ^ α)` as `t → 0`,

where `α > 1` and `c ≠ 0`. This forces `α ≤ 2` and `c > 0`, and `m` is the mean of `X 0`. Then,
uniformly over the integers `k` in `n e + dℤ`,

`n ^ (1 / α) / d · P(Sₙ = k) - p_c((k - n m) / n ^ (1 / α)) → 0`,

where `p_c = TauCeti.Probability.stableDensity α c` is the density at time `c` of the spectrally
positive stable Lévy process with Laplace exponent `λ ^ α`.

This is the local limit theorem for normal attraction to a stable law,
`ProbabilityTheory.iIndepFun.localLimit_lattice_of_isLittleO_sub_charFun_stableMeasure`. Its
centering constants are those of the limit law, with a term in `n ^ (1 / α)`; written with
`stableDensity`, the centering is the mean `n m`.

## Main results

* `ProbabilityTheory.iIndepFun.localLimit_lattice_of_isLittleO_charFun_sub_cpow`: the local limit
  theorem.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Theorem 4.2.1, p. 121.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean, module
  `BGW.StableTrees.Scalar.LocalLimit`: an earlier Lean formalization of a lattice local limit
  theorem with a stable limit (`BGW.StableTrees.Scalar.localLimit`), with general norming.
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology

namespace TauCeti.Probability

variable {α : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The lattice local limit theorem with a spectrally positive stable limit.** Let `X 0, X 1, …`
be independent identically distributed integer random variables whose law has maximal span `d` on
`e + dℤ`, and suppose that `E exp (i t (X 0 - m)) = 1 + c (-it) ^ α + o(|t| ^ α)` as `t → 0`, with
`α > 1` and `c ≠ 0`; this forces `α ≤ 2`, `c > 0` and `E X 0 = m`. Then, uniformly over the integers
`k` in `n e + dℤ`,
`n ^ (1 / α) / d · P(X 0 + ⋯ + X (n - 1) = k) - p_c((k - n m) / n ^ (1 / α)) → 0`, where
`p_c = stableDensity α c`. For `c = 0` the sums can be of smaller order than `n ^ (1 / α)`, and
the conclusion can fail. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_lattice_of_isLittleO_charFun_sub_cpow
    {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {e : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan e d) {c m : ℝ} (hα : 1 < α) (hc : c ≠ 0)
    (hφ : (fun t : ℝ ↦ charFun (P.map fun ω ↦ (X 0 ω - m : ℝ)) t - 1 -
      c * (-(t * Complex.I)) ^ (α : ℂ)) =o[𝓝 0] fun t ↦ |t| ^ α) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * e →
      |(n : ℝ) ^ α⁻¹ / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        stableDensity α c ((k - n * m) / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have hX : AEMeasurable (fun ω ↦ (X 0 ω : ℝ)) P :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp_aemeasurable (hident 0).aemeasurable_fst
  obtain ⟨hα2, hc0⟩ := le_two_and_pos_of_isLittleO_charFun_sub_cpow hα hc hφ
  have hr : 0 < c ^ α⁻¹ := Real.rpow_pos_of_pos hc0 _
  -- The centering constants of the limit law `m + c ^ (1 / α) Z`.
  have hS1 : stableS1Location α 1 (Real.toNNReal (c ^ α⁻¹) * stableScale α)
      (m + c ^ α⁻¹ * stableLocation α) = m := by
    rw [stableS1Location_of_ne_one hα.ne', stableLocation_def, NNReal.coe_mul,
      Real.coe_toNNReal _ hr.le]
    ring
  have hshift (t : ℝ) : charFun (P.map fun ω ↦ (X 0 ω - m : ℝ)) t =
      Complex.exp (-(m * t * Complex.I)) * charFun (P.map fun ω ↦ (X 0 ω : ℝ)) t := by
    simpa [mul_comm t m] using hX.charFun_map_sub_const m t
  simp only [hshift] at hφ
  intro ε hε
  filter_upwards [hindep.localLimit_lattice_of_isLittleO_sub_charFun_stableMeasure hident hspan
    (mul_pos (Real.toNNReal_pos.2 hr) (stableScale_pos ⟨hα, hα2⟩))
    (isLittleO_sub_charFun_stableMeasure_stableScale ⟨hα, hα2⟩ hc0.le m hφ) ε hε,
    eventually_gt_atTop 0] with n hn hn0 k hk
  have harg : (k - (n - (n : ℝ) ^ α⁻¹) * m) / (n : ℝ) ^ α⁻¹ - m = (k - n * m) / (n : ℝ) ^ α⁻¹ := by
    field_simp
    ring
  simpa only [stableCentering_of_ne_one hα.ne', hS1, stablePDFReal_rpow_inv_mul_stableScale hc0.le,
    harg] using hn k hk

end TauCeti.Probability
