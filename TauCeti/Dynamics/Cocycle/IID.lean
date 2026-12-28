/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Dynamics.Cocycle.PositiveEntries
public import TauCeti.Probability.Process.PathLaw.Basic
import Mathlib.Dynamics.Ergodic.Function
import TauCeti.Dynamics.Cocycle.FurstenbergKesten
import TauCeti.Probability.Ergodic.Bernoulli.Shift

/-!
# Products of independent random matrices

Let `ν` be a probability measure on the operators `E →L[ℝ] E` of a finite-dimensional real inner
product space, carried by the invertible operators and with `log⁺ ‖g‖` and `log⁺ ‖g⁻¹‖`
integrable. On the path space `ℕ → (E →L[ℝ] E)` with the product law `ν^{⊗ℕ}`, the coordinates
`g_0, g_1, …` are independent with law `ν`, and the cocycle of the generator `ω ↦ ω 0` over the
shift is the product `A_n(ω) = g_{n-1} ∘ ⋯ ∘ g_0`. Since the Bernoulli shift is ergodic, the
Furstenberg–Kesten theorem makes the Lyapunov exponents of these random products almost surely
constant: each exponent is almost surely equal to its expectation `c_i`, and
`(1 / n) E log ‖A_n‖ → c_0`. If instead `ν` is carried by operators whose matrices in a fixed
basis have positive entries, with integrable logarithms, then, without any invertibility
assumption, every entry of the matrix of `A_n` grows at the almost sure rate `c_0 = ∫ λ_0`,
almost surely and in `L¹`.

## Main results

* `MeasureTheory.Measure.ae_lyapunovExponent_eq_integral_iid`: the exponents of a product of
  independent identically distributed random operators are almost surely constant.
* `MeasureTheory.Measure.tendsto_integral_log_norm_cocycle_iid`: `(1 / n) E log ‖A_n‖` converges
  to the top exponent.
* `MeasureTheory.Measure.tendsto_log_repr_cocycle_iid`: for laws carried by matrices with positive
  entries, `(1 / n) log (A_n)_{ij}` converges to the top exponent almost surely and in `L¹`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 25.21,
  p. 572.
* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Advanced Mathematics 145,
  Cambridge University Press, 2014, §2.1.1, p. 7, and Theorem 3.12, p. 28.
-/

public section

open Filter MeasureTheory Module Topology TauCeti TauCeti.Probability
open scoped Ring

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace (E →L[ℝ] E)] [OpensMeasurableSpace (E →L[ℝ] E)]
  (ν : Measure (E →L[ℝ] E)) [IsProbabilityMeasure ν]

/-- The hypotheses of the Furstenberg–Kesten theorem for the generator `ω ↦ ω 0` over the shift
of `ν^{⊗ℕ}`, transferred from the law `ν`; the shift is ergodic. -/
private theorem ergodic_and_hypotheses_iid (hinv : ∀ᵐ g ∂ν, IsUnit g)
    (hν₁ : Integrable (fun g ↦ Real.posLog ‖g‖) ν)
    (hν₂ : Integrable (fun g ↦ Real.posLog ‖g⁻¹ʳ‖) ν) :
    Ergodic (shift (E →L[ℝ] E)) (infinitePi fun _ : ℕ ↦ ν) ∧
      AEStronglyMeasurable (fun ω : ℕ → E →L[ℝ] E ↦ ω 0) (infinitePi fun _ : ℕ ↦ ν) ∧
      (∀ᵐ ω ∂(infinitePi fun _ : ℕ ↦ ν), IsUnit (ω 0)) ∧
      Integrable (fun ω : ℕ → E →L[ℝ] E ↦ Real.posLog ‖ω 0‖) (infinitePi fun _ : ℕ ↦ ν) ∧
      Integrable (fun ω : ℕ → E →L[ℝ] E ↦ Real.posLog ‖(ω 0)⁻¹ʳ‖)
        (infinitePi fun _ : ℕ ↦ ν) := by
  have h₀ := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0
  exact ⟨ergodic_shift_infinitePi_const ν, (measurable_pi_apply 0).aestronglyMeasurable,
    h₀.quasiMeasurePreserving.ae hinv, h₀.integrable_comp_of_integrable hν₁,
    h₀.integrable_comp_of_integrable hν₂⟩

/-- **The exponents of i.i.d. products are almost surely constant.** Let the operators `g_0, g_1, …`
be independent with law `ν`, almost surely invertible, with `log⁺ ‖g‖` and `log⁺ ‖g⁻¹‖`
integrable. Then each Lyapunov exponent of the products `A_n = g_{n-1} ∘ ⋯ ∘ g_0`, realised on the
path space with the product law `ν^{⊗ℕ}`, is almost surely equal to its expectation. -/
theorem ae_lyapunovExponent_eq_integral_iid (hinv : ∀ᵐ g ∂ν, IsUnit g)
    (hν₁ : Integrable (fun g ↦ Real.posLog ‖g‖) ν)
    (hν₂ : Integrable (fun g ↦ Real.posLog ‖g⁻¹ʳ‖) ν) :
    ∀ᵐ ω ∂(infinitePi fun _ : ℕ ↦ ν), ∀ i,
      lyapunovExponent (fun ω : ℕ → E →L[ℝ] E ↦ ω 0) (shift _) i ω =
        ∫ ω', lyapunovExponent (fun ω : ℕ → E →L[ℝ] E ↦ ω 0) (shift _) i ω'
          ∂(infinitePi fun _ : ℕ ↦ ν) := by
  obtain ⟨hT, hA, hA₀, hA₁, hA₂⟩ := ergodic_and_hypotheses_iid ν hinv hν₁ hν₂
  exact hT.ae_lyapunovExponent_eq_integral hA hA₀ hA₁ hA₂

/-- **The mean growth of i.i.d. products.** Under the hypotheses of
`MeasureTheory.Measure.ae_lyapunovExponent_eq_integral_iid`, `(1 / n) E log ‖A_n‖` converges to the
almost sure value of the top Lyapunov exponent. -/
theorem tendsto_integral_log_norm_cocycle_iid (hinv : ∀ᵐ g ∂ν, IsUnit g)
    (hν₁ : Integrable (fun g ↦ Real.posLog ‖g‖) ν)
    (hν₂ : Integrable (fun g ↦ Real.posLog ‖g⁻¹ʳ‖) ν) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ ω, Real.log
        ‖cocycle (fun ω : ℕ → E →L[ℝ] E ↦ ω 0) (shift _) n ω‖ ∂(infinitePi fun _ : ℕ ↦ ν))
      atTop (𝓝 (∫ ω, lyapunovExponent (fun ω : ℕ → E →L[ℝ] E ↦ ω 0) (shift _) 0 ω
        ∂(infinitePi fun _ : ℕ ↦ ν))) := by
  obtain ⟨hT, hA, hA₀, hA₁, hA₂⟩ := ergodic_and_hypotheses_iid ν hinv hν₁ hν₂
  exact (hT.toMeasurePreserving.tendsto_integral_log_norm_cocycle hA hA₀ hA₁ hA₂).2

/-- **Entries of i.i.d. products of positive matrices.** Let the operators `g_0, g_1, …` be
independent with law `ν`, and suppose that `ν` is carried by operators whose matrices in a basis `b`
have positive entries, the logarithm of each entry being integrable. Then for every pair of indices
`(i, j)`, `(1 / n) log (A_n)_{ij}` converges, almost surely and in `L¹`, to the almost sure value
`∫ λ_0` of the top Lyapunov exponent of `A_n = g_{n-1} ∘ ⋯ ∘ g_0`. No invertibility is assumed. -/
theorem tendsto_log_repr_cocycle_iid {ι : Type*} (b : Basis ι ℝ E)
    (hpos : ∀ᵐ g ∂ν, ∀ k l, 0 < b.repr (g (b l)) k)
    (hlog : ∀ k l, Integrable (fun g ↦ Real.log (b.repr (g (b l)) k)) ν) :
    (∀ᵐ ω ∂(infinitePi fun _ : ℕ ↦ ν), ∀ i j, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        Real.log (b.repr (cocycle (fun ω : ℕ → E →L[ℝ] E ↦ ω 0) (shift _) n ω (b j)) i)) atTop
      (𝓝 (∫ ω, lyapunovExponent (fun ω : ℕ → E →L[ℝ] E ↦ ω 0) (shift _) 0 ω
        ∂(infinitePi fun _ : ℕ ↦ ν)))) ∧
    ∀ i j, Tendsto (fun n : ℕ ↦ ∫ ω, |(n : ℝ)⁻¹ *
        Real.log (b.repr (cocycle (fun ω : ℕ → E →L[ℝ] E ↦ ω 0) (shift _) n ω (b j)) i) -
        ∫ ω, lyapunovExponent (fun ω : ℕ → E →L[ℝ] E ↦ ω 0) (shift _) 0 ω
          ∂(infinitePi fun _ : ℕ ↦ ν)| ∂(infinitePi fun _ : ℕ ↦ ν)) atTop (𝓝 0) := by
  have hT := ergodic_shift_infinitePi_const ν
  have hA : AEStronglyMeasurable (fun ω : ℕ → E →L[ℝ] E ↦ ω 0) (infinitePi fun _ : ℕ ↦ ν) :=
    (measurable_pi_apply 0).aestronglyMeasurable
  have h₀ := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0
  have hpos' := h₀.quasiMeasurePreserving.ae hpos
  have hlog' k l := h₀.integrable_comp_of_integrable (hlog k l)
  obtain ⟨hae, hL1⟩ := hT.toMeasurePreserving.tendsto_log_repr_cocycle hA b hpos' hlog'
  -- The top exponent is invariant, hence almost surely equal to its integral by ergodicity.
  obtain ⟨-, hint, hinvar, -⟩ :=
    hT.toMeasurePreserving.tendsto_log_norm_cocycle_of_repr_pos hA b hpos' hlog'
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp_ae hint.aestronglyMeasurable hinvar
  have hc' : ∀ᵐ ω ∂(infinitePi fun _ : ℕ ↦ ν),
      lyapunovExponent (fun ω : ℕ → E →L[ℝ] E ↦ ω 0) (shift _) 0 ω = c := hc
  have hI : ∫ ω, lyapunovExponent (fun ω : ℕ → E →L[ℝ] E ↦ ω 0) (shift _) 0 ω
      ∂(infinitePi fun _ : ℕ ↦ ν) = c := by
    rw [integral_congr_ae hc', integral_const, probReal_univ, one_smul]
  refine ⟨?_, fun i j ↦ (hL1 i j).congr fun n ↦ integral_congr_ae ?_⟩
  · filter_upwards [hae, hc'] with ω hω hcω i j
    rw [hI, ← hcω]
    exact hω i j
  · filter_upwards [hc'] with ω hcω
    rw [hI, hcω]

end MeasureTheory.Measure
