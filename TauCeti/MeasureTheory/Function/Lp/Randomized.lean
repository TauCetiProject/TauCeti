/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Circle
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic

/-!
# Randomized operators on Bochner spaces

For measurable circle-valued phases, `exists_continuousLinearMap_apply_ae_eq_phase_smul`
lifts each operator to the product space and multiplies its output by its phase.
This works for arbitrary index sets without independence.

For finitely many bounded operators into a Bochner space, an estimate of their randomly
weighted sum can be tested on a dense set of inputs. The random coefficients need only
belong to the same scalar `Lᵖ` space; independence and probability normalization are
unnecessary. The output is measured on the product of space and the random parameter.

Finite synthesis into the iterated Bochner space makes this a closed norm inequality.
This permits Fourier-core estimates to be extended without choosing pointwise convergent
representatives of approximating inputs.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- Given measurable circle-valued phases on a probability space, lift a family of bounded
operators into a Bochner space to operators on the product space. Each output is multiplied
by its phase in the first coordinate. The phases need not be independent. -/
theorem exists_continuousLinearMap_apply_ae_eq_phase_smul
    {X Y S ι Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : Measure S} [SFinite σ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ι → Ω → Circle} (hr : ∀ i, Measurable (r i))
    (T : ι → Y →L[ℂ] Lp X p σ) :
    ∃ U : ι → Y →L[ℂ] Lp X p (μ.prod σ),
      ∀ i f, (U i f : Ω × S → X) =ᵐ[μ.prod σ] fun z ↦ (r i z.1 : ℂ) • T i f z.2 := by
  let a (i : ι) (z : Ω × S) := (r i z.1 : ℂ)
  have ha (i : ι) : MemLp (a i) ∞ (μ.prod σ) :=
    ((hr i).comp measurable_fst).aemeasurable.memLp_coe_circle
  let J := Lp.compMeasurePreservingₗᵢ (E := X) (p := p) ℂ Prod.snd
    (measurePreserving_snd (μ := μ) (ν := σ))
  refine ⟨fun i ↦ (Lp.multiplicationOperator ((ha i).toLp (a i))).comp
    (J.toContinuousLinearMap.comp (T i)), fun i f ↦ ?_⟩
  refine (Lp.multiplicationOperator_ae _ (J (T i f))).trans ?_
  have hJ : (J (T i f) : Ω × S → X) =ᵐ[μ.prod σ] (T i f) ∘ Prod.snd :=
    Lp.coeFn_compMeasurePreserving _ _
  filter_upwards [(ha i).coeFn_toLp, hJ] with z hz hj
  rw [hz, hj]
  rfl

variable {ι Ω α E Y D 𝕜 : Type*} [Fintype ι]
  [MeasurableSpace Ω] [MeasurableSpace α] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {μ : Measure α} {ν : Measure Ω} [SFinite μ] [SFinite ν]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A finite randomized estimate for bounded operators into `Lᵖ` extends from any dense
range, with the same constant. This includes exponent infinity and incomplete fibres. -/
theorem eLpNorm_sum_smul_apply_le_of_denseRange
    (T : ι → E →L[𝕜] Lp Y p μ) {r : ι → Ω → 𝕜}
    (hr : ∀ i, MemLp (r i) p ν) {e : D → E} (he : DenseRange e) {C : ℝ≥0}
    (h : ∀ a, eLpNorm (fun z : α × Ω ↦ ∑ i, r i z.2 • T i (e a) z.1)
      p (μ.prod ν) ≤ C * ‖e a‖ₑ) (f : E) :
    eLpNorm (fun z : α × Ω ↦ ∑ i, r i z.2 • T i f z.1) p (μ.prod ν) ≤
      C * ‖f‖ₑ := by
  let S (x : E) := synthesisLp hr (fun i ↦ T i x)
  have hS : Continuous S :=
    (continuous_synthesisLp hr).comp (continuous_pi fun i ↦ (T i).continuous)
  have hnorm (x : E) : ‖S x‖ₑ =
      eLpNorm (fun z : α × Ω ↦ ∑ i, r i z.2 • T i x z.1) p (μ.prod ν) := by
    have hm : AEStronglyMeasurable
        (fun z : α × Ω ↦ ∑ i, r i z.2 • T i x z.1) (μ.prod ν) :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (hr i).aestronglyMeasurable.comp_snd.smul (Lp.aestronglyMeasurable (T i x)).comp_fst
    rw [eLpNorm_prod_eq_eLpNorm_eLpNorm_left hm, Lp.eNorm_def,
      ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable (S x))]
    apply eLpNorm_congr_ae
    filter_upwards [coeFn_synthesisLp hr (fun i ↦ T i x)] with ω hω
    rw [hω]
    exact Lp.eNorm_sum_smul_eq_eLpNorm (fun i ↦ T i x) Finset.univ (fun i ↦ r i ω)
  rw [← hnorm]
  refine he.induction_on f (isClosed_le hS.eNorm
    ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp continuous_eNorm)) fun a ↦ ?_
  rw [hnorm]
  exact h a

end TauCeti
