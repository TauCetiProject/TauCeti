/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Cocycle.FurstenbergKesten
public import TauCeti.Probability.Ergodic.Bernoulli.Shift

/-!
# Lyapunov exponents of products of i.i.d. random operators

Let `ν` be a probability measure on the operators `E →L[ℝ] E` of a finite-dimensional real inner
product space, carried by invertible operators and with `log⁺ ‖g‖ + log⁺ ‖g⁻¹‖` integrable. Under
the i.i.d. law `ν^{⊗ℕ}` on sequences `ω = (ω 0, ω 1, …)`, the products
`A_n(ω) = ω (n - 1) ∘ ⋯ ∘ ω 0` are the cocycle of the generator `ω ↦ ω 0` over the left shift.
The Bernoulli shift is ergodic, so the Furstenberg–Kesten theorem makes every Lyapunov exponent
almost surely equal to a constant `c i`, and the mean growth rate `(1 / n) E log ‖A_n‖` of the
norms converges to the top constant `c 0`. For `E = 0` all the constants are `0`.

## Main results

* `MeasureTheory.Measure.lyapunovExponent_iid`: the Lyapunov exponents of an i.i.d. product are
  almost surely constant, and `(1 / n) E log ‖A_n‖` converges to the top one.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 25.21,
  p. 572.
* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Advanced Mathematics 145,
  Cambridge University Press, 2014, §2.1.1, p. 7, and Theorem 3.12, p. 28.
-/

public section

open Filter MeasureTheory Topology ContinuousLinearMap
open scoped Ring

open TauCeti TauCeti.Probability

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace (E →L[ℝ] E)] [OpensMeasurableSpace (E →L[ℝ] E)]

/-- **Constant exponents of i.i.d. products.** Let `ν` be a probability law on `E →L[ℝ] E`,
carried by invertible operators, with `log⁺ ‖g‖ + log⁺ ‖g⁻¹‖` integrable. For the products
`A_n(ω) = ω (n - 1) ∘ ⋯ ∘ ω 0` of an i.i.d. sequence `ω` with law `ν`, there are constants `c i`
such that almost surely every Lyapunov exponent of index `i` equals `c i`, and
`(1 / n) E log ‖A_n‖` converges to `c 0`. -/
theorem lyapunovExponent_iid (ν : Measure (E →L[ℝ] E)) [IsProbabilityMeasure ν]
    (hinv : ∀ᵐ g ∂ν, IsUnit g)
    (hν : Integrable (fun g ↦ Real.posLog ‖g‖ + Real.posLog ‖g⁻¹ʳ‖) ν) :
    ∃ c : ℕ → ℝ,
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν), ∀ i,
        lyapunovExponent (fun ω : ℕ → E →L[ℝ] E ↦ ω 0) (shift _) i ω = c i) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ ω, Real.log
        ‖cocycle (fun ω : ℕ → E →L[ℝ] E ↦ ω 0) (shift _) n ω‖
          ∂(Measure.infinitePi fun _ ↦ ν))
        atTop (𝓝 (c 0)) := by
  set μ := Measure.infinitePi fun _ : ℕ ↦ ν
  have hT := ergodic_shift_infinitePi_const ν
  have he := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0
  have hA : AEStronglyMeasurable (fun ω : ℕ → E →L[ℝ] E ↦ ω 0) μ :=
    he.measurable.aestronglyMeasurable
  have hinv' : ∀ᵐ ω ∂μ, IsUnit (ω 0) := he.quasiMeasurePreserving.ae hinv
  -- Split the integrability of the sum into that of its two nonnegative terms.
  have hsum := he.integrable_comp_of_integrable hν
  have hA₁ : Integrable (fun ω : ℕ → E →L[ℝ] E ↦ Real.posLog ‖ω 0‖) μ :=
    hsum.mono' (Real.continuous_posLog.comp_aestronglyMeasurable hA.norm)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg Real.posLog_nonneg]
        exact le_add_of_nonneg_right Real.posLog_nonneg)
  have hA₂ : Integrable (fun ω : ℕ → E →L[ℝ] E ↦ Real.posLog ‖(ω 0)⁻¹ʳ‖) μ :=
    (hsum.sub hA₁).congr (.of_forall fun ω ↦ add_sub_cancel_left _ _)
  obtain ⟨c, hc⟩ := hT.exists_ae_lyapunovExponent_eq hA hinv' hA₁ hA₂
  refine ⟨c, hc, ?_⟩
  have hmean := (hT.toMeasurePreserving.tendsto_lyapunovSum hA hinv' hA₁ hA₂ 1).2.2.2.2
  simp only [wedgeNorm_one] at hmean
  -- The degree-one rate is the exponent of index `0`, almost surely equal to `c 0`.
  have hint : ∫ ω, lyapunovSum (fun ω : ℕ → E →L[ℝ] E ↦ ω 0) (shift _) 1 ω ∂μ = c 0 := by
    rw [integral_congr_ae (g := fun _ ↦ c 0), integral_const, probReal_univ, one_smul]
    filter_upwards [hc] with ω hω
    rw [← hω 0, lyapunovExponent_def, zero_add, lyapunovSum_zero, sub_zero]
  rwa [hint] at hmean

end MeasureTheory.Measure
