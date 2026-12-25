/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.RandomSums.Norm
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable

/-!
# Random sums of integrals

For finitely many integrable functions `fᵢ` on a measure space with values in a normed space,
the random norm of the tuple of their integrals is at most the integral of the random norms of
their values:

`‖∑ᵢ zᵢ • ∫ fᵢ dμ‖_{Lᵖ} ≤ ∫ ‖∑ᵢ zᵢ • fᵢ(t)‖_{Lᵖ} dμ(t)`

(`MeasureTheory.Measure.lawNorm_integral_le_lintegral_lawNorm`), for every moment
`1 ≤ p ≤ ∞` and every σ-finite coefficient law. This is Minkowski's integral inequality
(`TauCeti.eLpNorm_integral_le_lintegral_eLpNorm`) applied to the random sum
`(z, t) ↦ ∑ᵢ zᵢ • fᵢ(t)`, whose integral in `t` is the random sum of the integrals.
At infinity, continuity in the coefficients gives a bound on the support of their law.
The measure of integration is arbitrary: the finitely many integrable functions vanish almost
everywhere off a set on which it is σ-finite, so the inequality follows by restriction to that set.
The inequality bounds random sums of integral means of operator families.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [RCLike 𝕜] {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [Fintype ι] {ν : Measure 𝕜} [SigmaFinite ν] {p : ℝ≥0∞}

/-- **Minkowski's integral inequality for random sums.** For finitely many integrable functions
`fᵢ` on an arbitrary measure space and a moment `1 ≤ p ≤ ∞`, the random norm of the tuple of
integrals `∫ fᵢ dμ` is at most the integral of the random norms of the tuples of values `fᵢ(t)`.
The coefficient law `ν` is an arbitrary σ-finite measure. -/
theorem lawNorm_integral_le_lintegral_lawNorm (hp : 1 ≤ p)
    {f : ι → Ω → E} (hf : ∀ i, Integrable (f i) μ) :
    ν.lawNorm p (fun i ↦ ∫ t, f i t ∂μ) ≤ ∫⁻ t, ν.lawNorm p (fun i ↦ f i t) ∂μ := by
  -- Restrict to a common σ-finite support of the integrable functions.
  have hg : MemLp (fun t i ↦ f i t) 1 μ :=
    memLp_pi_iff.2 fun i ↦ memLp_one_iff_integrable.2 (hf i)
  obtain ⟨s, hs, hzero, hσ⟩ :=
    (hg.aefinStronglyMeasurable ENNReal.one_ne_top).exists_set_sigmaFinite
  have h0 (i : ι) : ∀ᵐ t ∂μ, t ∉ s → f i t = 0 := by
    filter_upwards [(ae_restrict_iff' hs.compl).1 hzero] with t ht hts
    exact congrFun (ht hts) i
  have := hσ
  calc ν.lawNorm p (fun i ↦ ∫ t, f i t ∂μ)
      = ν.lawNorm p (fun i ↦ ∫ t in s, f i t ∂μ) := by
        simp only [setIntegral_eq_integral_of_ae_compl_eq_zero (h0 _)]
    _ ≤ ∫⁻ t in s, ν.lawNorm p (fun i ↦ f i t) ∂μ := by
      -- The random sum of the integrals is the integral of the random sum.
      have hsum (z : ι → 𝕜) :
          ∑ i, z i • ∫ t in s, f i t ∂μ = ∫ t in s, ∑ i, z i • f i t ∂μ := by
        rw [integral_finsetSum _ fun i _ ↦ (hf i).restrict.fun_smul (z i)]
        simp only [integral_smul]
      have hF : AEStronglyMeasurable (Function.uncurry fun (z : ι → 𝕜) t ↦ ∑ i, z i • f i t)
          ((Measure.pi fun _ : ι ↦ ν).prod (μ.restrict s)) :=
        TauCeti.aestronglyMeasurable_sum_smul_prod (fun i (z : ι → 𝕜) ↦ z i) f
          (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable)
          fun i ↦ (hf i).restrict.aestronglyMeasurable
      simp only [lawNorm_def, hsum]
      exact TauCeti.eLpNorm_integral_le_lintegral_eLpNorm
        (Measure.pi fun _ : ι ↦ ν).support_mem_ae hF (fun _ ↦ by fun_prop) hp
    _ ≤ ∫⁻ t, ν.lawNorm p (fun i ↦ f i t) ∂μ := setLIntegral_le_lintegral _ _

end MeasureTheory.Measure
