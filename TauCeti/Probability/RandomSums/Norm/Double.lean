/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm.Endpoints
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Random norms of arrays with product coefficients

For a finite array `x : ι × κ → E`, `MeasureTheory.Measure.doubleNorm ν s x` is the extended
Lˢ norm of the double random sum `∑ i, ∑ j, εᵢ ε'ⱼ • x (i, j)`, where `(εᵢ)` and `(ε'ⱼ)` are two
independent families of independent coefficients of law `ν`. The products `εᵢ ε'ⱼ` are not
independent in general, so this norm differs in general from the random norm
`MeasureTheory.Measure.lawNorm ν s x` with one independent coefficient per entry. Comparing the
two norms defines the constants `αₚ⁺` and `αₚ⁻` of a normed space.

For coefficients of modulus at most one the double norm is finite and bounded by the sum of the
entry norms (`MeasureTheory.Measure.doubleNorm_le_sum_norm_of_ae_norm_le_one`). For a
sign-symmetric unimodular law, such as real signs or complex phases, the double norm at a
nonzero moment vanishes only at the zero array
(`MeasureTheory.Measure.doubleNorm_eq_zero_iff_of_ae_norm_eq_one`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.5.a, pp. 130–135.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

section NormedField

variable {𝕜 E ι κ : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] [Fintype κ]
  {ν : Measure 𝕜} {s : ℝ≥0∞}

/-- The extended Lˢ norm of the double random sum `∑ i, ∑ j, εᵢ ε'ⱼ • x (i, j)` of an array,
where the row coefficients `εᵢ` and the column coefficients `ε'ⱼ` are two independent families of
independent coefficients of law `ν`. -/
def doubleNorm (ν : Measure 𝕜) (s : ℝ≥0∞) (x : ι × κ → E) : ℝ≥0∞ :=
  eLpNorm (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j)) s
    ((Measure.pi fun _ : ι ↦ ν).prod (Measure.pi fun _ : κ ↦ ν))

/-- The product-measure formula for the double random norm. -/
theorem doubleNorm_def (ν : Measure 𝕜) (s : ℝ≥0∞) (x : ι × κ → E) :
    doubleNorm ν s x =
      eLpNorm (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j)) s
        ((Measure.pi fun _ : ι ↦ ν).prod (Measure.pi fun _ : κ ↦ ν)) := (rfl)

/-- The zero array has double random norm zero at every exponent. -/
@[simp]
theorem doubleNorm_zero : doubleNorm ν s (0 : ι × κ → E) = 0 := by
  simp [doubleNorm_def]

section Bounded

variable [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]

/-- The double random sum `∑ i, ∑ j, εᵢ ε'ⱼ • x (i, j)` of an array is strongly measurable as a
function of the row and column coefficients. -/
theorem _root_.MeasureTheory.stronglyMeasurable_sum_sum_mul_smul (x : ι × κ → E) :
    StronglyMeasurable (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j)) :=
  Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
    (((measurable_pi_apply i).comp measurable_fst).stronglyMeasurable.mul
      ((measurable_pi_apply j).comp measurable_snd).stronglyMeasurable).smul_const _

/-- The double random norm at the exponent zero vanishes. -/
@[simp]
theorem doubleNorm_exponent_zero (x : ι × κ → E) : doubleNorm ν 0 x = 0 := by
  rw [doubleNorm_def,
    eLpNorm_exponent_zero (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable]

variable [IsProbabilityMeasure ν]

/-- Coefficients of modulus at most one bound the double random norm by the sum of the entry
norms, at every moment, including infinity. -/
theorem doubleNorm_le_sum_norm_of_ae_norm_le_one (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1)
    (x : ι × κ → E) : doubleNorm ν s x ≤ ENNReal.ofReal (∑ ij, ‖x ij‖) := by
  have h₁ : ∀ᵐ z ∂Measure.pi (fun _ : ι ↦ ν), ∀ i, ‖z i‖ ≤ 1 :=
    Measure.ae_pi_of_ae (p := fun _ z ↦ ‖z‖ ≤ 1) fun _ ↦ hν
  have h₂ : ∀ᵐ z ∂Measure.pi (fun _ : κ ↦ ν), ∀ j, ‖z j‖ ≤ 1 :=
    Measure.ae_pi_of_ae (p := fun _ z ↦ ‖z‖ ≤ 1) fun _ ↦ hν
  have hbound : ∀ᵐ z ∂(Measure.pi fun _ : ι ↦ ν).prod (Measure.pi fun _ : κ ↦ ν),
      ‖∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j)‖ ≤ ∑ ij, ‖x ij‖ := by
    filter_upwards [quasiMeasurePreserving_fst.ae h₁, quasiMeasurePreserving_snd.ae h₂]
      with z h₁ h₂
    rw [Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ?_))
    rw [norm_smul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_mul (h₁ i) (h₂ j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  rw [doubleNorm_def]
  simpa using eLpNorm_le_of_ae_eNorm_bound (p := s)
    (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable
    (hbound.mono fun _ hz ↦ (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal hz))

/-- Coefficients of modulus at most one give every array a finite double random norm. -/
theorem doubleNorm_ne_top_of_ae_norm_le_one (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (x : ι × κ → E) :
    doubleNorm ν s x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (doubleNorm_le_sum_norm_of_ae_norm_le_one hν x)

end Bounded

end NormedField

section Lower

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [Fintype κ] {ν : Measure 𝕜} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
  {s : ℝ≥0∞}

/-- For a sign-symmetric unimodular law, the double random norm at a nonzero moment, possibly
infinite, vanishes only at the zero array. -/
theorem doubleNorm_eq_zero_iff_of_ae_norm_eq_one (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : s ≠ 0)
    {x : ι × κ → E} : doubleNorm ν s x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ doubleNorm_zero⟩
  rw [doubleNorm_def, eLpNorm_eq_zero_iff hs] at h
  -- For almost every choice of row coefficients, the column random sum of the row random sums
  -- vanishes almost surely, so each row random sum vanishes.
  have hrow : ∀ᵐ z₁ ∂Measure.pi (fun _ : ι ↦ ν), (fun j ↦ ∑ i, z₁ i • x (i, j)) = 0 := by
    filter_upwards [ae_ae_of_ae_prod h] with z₁ hz₁
    refine eq_zero_of_ae_sum_smul_eq_zero hν ?_
    filter_upwards [hz₁] with z₂ hz₂
    rw [Pi.zero_apply] at hz₂
    rw [← hz₂, Finset.sum_comm]
    simp only [Finset.smul_sum, smul_smul, mul_comm]
  funext ij
  have hcol : (fun i ↦ x (i, ij.2)) = 0 :=
    eq_zero_of_ae_sum_smul_eq_zero hν (hrow.mono fun z₁ hz₁ ↦ congrFun hz₁ ij.2)
  exact congrFun hcol ij.1

end Lower

end MeasureTheory.Measure
