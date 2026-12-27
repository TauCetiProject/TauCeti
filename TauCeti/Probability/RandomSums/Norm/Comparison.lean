/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm.Double
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Changing the coefficient law in a double random sum

Single-sum comparisons at the two side lengths of a rectangle give a double-sum
comparison with the product of the multipliers. The two laws can live on different
scalar fields with commuting actions, as when comparing real signs with complex
phases. For laws on the same field this also allows passage between unit and
Gaussian randomizations in both variables.

The argument uses the iterated seminorm formulas as in
`TauCeti.MomentBound.doubleNorm_le`, with the moment fixed throughout.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.5, pp. 130–145.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 𝕜' E ι κ : Type*} [NormedField 𝕜] [NormedField 𝕜']
  [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [MeasurableSpace 𝕜'] [OpensMeasurableSpace 𝕜'] [SecondCountableTopology 𝕜']
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E] [SMulCommClass 𝕜 𝕜' E]
  [Fintype ι] [Fintype κ] {μ : Measure 𝕜} {ν : Measure 𝕜'} [SigmaFinite μ] [SigmaFinite ν]
  {s A B : ℝ≥0∞}

/-- Changing both coefficient families of a double sum costs at most the product of
the single-sum comparison factors for rows and columns, at any fixed moment. -/
theorem doubleNorm_le_mul_of_lawNorm_le
    (hι : ∀ y : ι → E, lawNorm μ s y ≤ A * lawNorm ν s y)
    (hκ : ∀ y : κ → E, lawNorm μ s y ≤ B * lawNorm ν s y) (x : ι × κ → E) :
    doubleNorm μ s x ≤ A * B * doubleNorm ν s x := by
  let ρ := Measure.pi fun _ : ι ↦ ν
  let σ := Measure.pi fun _ : κ ↦ μ
  let F : (ι → 𝕜') × (κ → 𝕜) → E := fun z ↦ ∑ i, z.1 i • ∑ j, z.2 j • x (i, j)
  have hF : AEStronglyMeasurable F (ρ.prod σ) := by unfold F; fun_prop
  have hμ := (stronglyMeasurable_sum_sum_mul_smul (𝕜 := 𝕜) x).aestronglyMeasurable
    (μ := (Measure.pi fun _ : ι ↦ μ).prod σ)
  have hν := (stronglyMeasurable_sum_sum_mul_smul (𝕜 := 𝕜') x).aestronglyMeasurable
    (μ := ρ.prod (Measure.pi fun _ : κ ↦ ν))
  calc
    doubleNorm μ s x ≤ A * eLpNorm F s (ρ.prod σ) := by
      rw [doubleNorm_def, eLpNorm_prod_eq_eLpNorm_eLpNorm_left hμ,
        eLpNorm_prod_eq_eLpNorm_eLpNorm_left hF]
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' s hμ.eLpNorm_prod_left
        (.of_forall fun b ↦ ?_)
      simpa only [eNorm_eq_self, lawNorm_def, F, Finset.smul_sum, smul_smul] using
        hι (fun i ↦ ∑ j, b j • x (i, j))
    _ ≤ A * (B * doubleNorm ν s x) := by
      rw [doubleNorm_def, eLpNorm_prod_eq_eLpNorm_eLpNorm hF,
        eLpNorm_prod_eq_eLpNorm_eLpNorm hν]
      refine mul_le_mul' le_rfl (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' s hF.eLpNorm_prod_right
        (.of_forall fun a ↦ ?_))
      have h := hκ (fun j ↦ ∑ i, a i • x (i, j))
      simp only [lawNorm_def, Finset.smul_sum] at h
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset κ))] at h
      simpa only [eNorm_eq_self, F, Finset.smul_sum, smul_comm (_ : 𝕜) (_ : 𝕜'),
        smul_smul, mul_comm (_ : 𝕜') (a _)] using h
    _ = _ := (mul_assoc _ _ _).symm

end MeasureTheory.Measure
