/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Synthesis.Gaussian
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.Probability.RandomSums.Norm.Orthogonal

/-!
# Randomized Gaussian synthesis bounds

Randomizing scalar columns by independent centered coefficients makes them orthogonal on
the product space. An upper or lower bound on the individual column lengths therefore
suffices for the corresponding Gaussian synthesis estimate. For signs or phases and
columns of unit length, write `M` for the spatial `L²` norm of the random norm and `G₂(x)`
for the Gaussian norm of the tuple. Then `M ≤ cᵍ(2) G₂(x)` and `G₂(x) ≤ τᵍ(2) M`.

The two bounds apply separately over either scalar field, for arbitrary spatial measures.
For a general centered probability law of finite second moment, the column lengths acquire
the factor `eLpNorm id 2 ν`. The upper estimate applies in particular to the excess above
a threshold in the comparison between Gaussian and unit sums.

This extends the real Gaussian cotype argument of
`TauCeti.Analysis.Normed.Module.GaussianSum.RandomizedSynthesis`, using
`MeasureTheory.eLpNorm_lawNorm_two_smul` for the scalar identity.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 69–73.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.TypeCotype
open scoped ENNReal NNReal

namespace MeasureTheory.Measure.IsStandardGaussianLaw

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
  {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω}
  {g ν : Measure 𝕜} [IsProbabilityMeasure ν] {f : ι → Ω → 𝕜}

private theorem memLp_randomized_column (hν : MemLp id 2 ν) (hf : ∀ i, MemLp (f i) 2 μ)
    (i : ι) : MemLp (fun z : Ω × (ι → 𝕜) ↦ f i z.1 * z.2 i) 2
      (μ.prod (Measure.pi fun _ : ι ↦ ν)) :=
  (hf i).mul_prod (hν.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) i))

private theorem eLpNorm_randomized_sum_smul (hν : MemLp id 2 ν) (hf : ∀ i, MemLp (f i) 2 μ)
    (x : ι → E) :
    eLpNorm (fun z : Ω × (ι → 𝕜) ↦ ∑ i, (f i z.1 * z.2 i) • x i) 2
        (μ.prod (Measure.pi fun _ : ι ↦ ν)) =
      eLpNorm (fun ω ↦ ν.lawNorm 2 (fun i ↦ f i ω • x i)) 2 μ := by
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (memLp_randomized_column hν hf i).aestronglyMeasurable.smul_const (x i))]
  simp only [lawNorm_def, smul_smul, mul_comm]

variable [BorelSpace 𝕜]

private theorem eLpNorm_randomized_sum_mul [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (hf : ∀ i, MemLp (f i) 2 μ)
    (a : EuclideanSpace 𝕜 ι) :
    eLpNorm (fun z : Ω × (ι → 𝕜) ↦ ∑ i, f i z.1 * z.2 i * a i) 2
        (μ.prod (Measure.pi fun _ : ι ↦ ν)) =
      eLpNorm id 2 ν * eLpNorm (fun i ↦ eLpNorm (f i) 2 μ * ‖a i‖ₑ) 2 Measure.count := by
  -- The orthogonality identity uses the canonical Borel structure on the scalar field.
  obtain rfl : ‹MeasurableSpace 𝕜› = RCLike.measurableSpace :=
    BorelSpace.measurable_eq.trans (@BorelSpace.measurable_eq 𝕜 _ RCLike.measurableSpace _).symm
  simpa only [smul_eq_mul] using (eLpNorm_randomized_sum_smul hν hf a.ofLp).trans
    (eLpNorm_lawNorm_two_smul hν h0 (fun i ↦ (hf i).aestronglyMeasurable) a.ofLp)

/-- **Randomized synthesis, upper bound.** For columns of length at most `A`, Gaussian
cotype two controls the spatial `L²` norm of the random norm. The scalar factor
`eLpNorm id 2 ν` is one for random signs or phases. -/
theorem eLpNorm_lawNorm_smul_le_cot_mul_lawNorm (hg : IsStandardGaussianLaw g)
    (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) {A : ℝ≥0}
    (hA : ∀ i, eLpNorm (f i) 2 μ ≤ A) (x : ι → E) :
    eLpNorm (fun ω ↦ ν.lawNorm 2 (fun i ↦ f i ω • x i)) 2 μ ≤
      cot E g 2 2 * A * eLpNorm id 2 ν * lawNorm g 2 x := by
  let : MeasurableSpace ι := ⊤
  have hf (i : ι) : MemLp (f i) 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hA i).trans_lt ENNReal.coe_lt_top)
  rw [← eLpNorm_randomized_sum_smul hν hf, mul_assoc (cot E g 2 2),
    ← ENNReal.coe_toNNReal hν.eLpNorm_ne_top, ← ENNReal.coe_mul]
  refine hg.eLpNorm_sum_smul_le_cot_mul_lawNorm x fun a ↦ ?_
  rw [eLpNorm_randomized_sum_mul hν h0 hf, ENNReal.coe_mul,
    ENNReal.coe_toNNReal hν.eLpNorm_ne_top, mul_comm (A : ℝ≥0∞), mul_assoc]
  refine mul_le_mul_right ?_ _
  simpa only [eLpNorm_count_eq_enorm_toLp, WithLp.toLp_ofLp, ofReal_norm] using
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (μ := Measure.count)
      (f := fun i ↦ eLpNorm (f i) 2 μ * ‖a i‖ₑ) (g := a.ofLp) (c := A)
      .of_discrete (.of_forall fun i ↦ by
        simpa only [eNorm_eq_self] using mul_le_mul' (hA i) (le_refl ‖a i‖ₑ))

/-- **Randomized synthesis, lower bound.** A lower bound `B` on the individual column
lengths gives the reverse estimate with Gaussian type two. Only square integrability of
the columns is required in addition to the lower bound. -/
theorem mul_lawNorm_le_tau_mul_eLpNorm_lawNorm_smul (hg : IsStandardGaussianLaw g)
    (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (hf : ∀ i, MemLp (f i) 2 μ)
    {B : ℝ≥0} (hB : ∀ i, B ≤ eLpNorm (f i) 2 μ) (x : ι → E) :
    B * eLpNorm id 2 ν * lawNorm g 2 x ≤
      tau E g 2 2 * eLpNorm (fun ω ↦ ν.lawNorm 2 (fun i ↦ f i ω • x i)) 2 μ := by
  let : MeasurableSpace ι := ⊤
  rw [← eLpNorm_randomized_sum_smul hν hf, ← ENNReal.coe_toNNReal hν.eLpNorm_ne_top,
    ← ENNReal.coe_mul]
  refine hg.mul_lawNorm_le_tau_mul_eLpNorm_sum_smul (memLp_randomized_column hν hf) x fun a ↦ ?_
  rw [eLpNorm_randomized_sum_mul hν h0 hf, ENNReal.coe_mul,
    ENNReal.coe_toNNReal hν.eLpNorm_ne_top, mul_comm (B : ℝ≥0∞), mul_assoc]
  refine mul_le_mul_right ?_ _
  calc
    _ = eLpNorm (fun i ↦ (B : ℝ≥0∞) * ‖a i‖ₑ) 2 Measure.count := by
      rw [eLpNorm_const_mul_ennreal_of_pos two_pos, eLpNorm_eNorm a.ofLp .of_discrete,
        eLpNorm_count_eq_enorm_toLp, WithLp.toLp_ofLp, ofReal_norm]
    _ ≤ _ := eLpNorm_mono_eNorm .of_discrete fun i ↦ by
      simp only [eNorm_eq_self]
      exact mul_le_mul' (hB i) le_rfl

end MeasureTheory.Measure.IsStandardGaussianLaw
