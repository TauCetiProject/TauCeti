/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticIntegral.ControlProcess.Basic
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Probability.Kernel.Stieltjes
import TauCeti.Topology.Instances.ENNReal

/-!
# The control seminorm as an `L²` seminorm

Let `A` be a process with measurable values and nondecreasing, right-continuous paths, and `τ` a
measurable random time. The iterated integrals `E[A_{τ-} ∫_{(⊥, τ)} f dA]` which define the squared
control seminorm `MeasureTheory.Measure.controlNormSq P A τ` are the integrals of `f` for a measure
`ν` on `ι × Ω`. The control seminorm of a jointly strongly measurable process is therefore its
seminorm in `L²(ν)`, and has the properties of such a seminorm. No finiteness of `P` is needed.

## Main statements

* `MeasureTheory.Measure.exists_lintegral_eq_lintegral_leftValue_mul`: the measure `ν` exists.
* `MeasureTheory.Measure.eLpNorm_two_sq_eq_controlNormSq`: for such a measure `ν`, the squared
  control seminorm of a jointly strongly measurable process is the square of its seminorm in
  `L²(ν)`.
* `MeasureTheory.Measure.tendsto_controlNormSq_sub`: if the control seminorms of two families of
  jointly strongly measurable processes tend to `0`, then so do those of their differences.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.1.

## Provenance

The measure `ν` has a prior formalization in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Integral/ControlMeasure.lean` by Rémy Degenne, declarations `controlMeasure` and
`lintegral_controlMeasure`. There it is defined by a density on `ι × Ω`. Here it is built from the
kernel `ω ↦ dA(ω) ⊗ δ_ω`, which does not need `P` to be s-finite.
-/

public section

open Filter Function ProbabilityTheory Set TauCeti
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {A : ι → Ω → ℝ} {τ : Ω → WithTop ι}

/-- The iterated integrals `E[A_{τ-} ∫_{(⊥, τ)} f dA]` are the integrals of `f` for a measure on
`ι × Ω`. -/
theorem exists_lintegral_eq_lintegral_leftValue_mul [CompactIccSpace ι]
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hτ : Measurable τ) :
    ∃ ν : Measure (ι × Ω), ∀ f : ι × Ω → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂ν = ∫⁻ ω, leftValue A τ ω * ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, f (s, ω)
        ∂(stieltjesMeasureOfMono (A · ω)) ∂P := by
  have hK := measurable_stieltjesMeasureOfMono hA hA_mono hA_rc
  have hL : AEMeasurable (leftValue A τ) P := by
    simp only [funext fun ω ↦ leftValue_def (A := A) (τ := τ) (ω := ω)]
    exact aemeasurable_iSup_lt (fun t ↦ (hA t).ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun ω t _ ↦ ((hA_rc ω).continuous_comp ENNReal.continuous_ofReal) t)
      fun t ↦ (measurableSet_lt measurable_const hτ).nullMeasurableSet
  let R : Set (ι × Ω) := {p | ⊥ < p.1 ∧ (p.1 : WithTop ι) < τ p.2}
  have hR : MeasurableSet R := (measurableSet_lt measurable_const measurable_fst).inter <|
    measurableSet_lt (WithTop.measurable_coe.comp measurable_fst) (hτ.comp measurable_snd)
  -- the kernel `ω ↦ dA(ω) ⊗ δ_ω`, integrated against the measure with density `A_{τ-}`
  let κ : Kernel Ω (ι × Ω) := stieltjesKernelOfMono A ×ₖ Kernel.id
  refine ⟨((P.withDensity (leftValue A τ)).bind κ).restrict R, fun f hf ↦ ?_⟩
  have hf' : Measurable (R.indicator f) := hf.indicator hR
  have h_inner (ω : Ω) : ∫⁻ p, R.indicator f p ∂(κ ω) =
      ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, f (s, ω)
        ∂(stieltjesMeasureOfMono (A · ω)) := by
    rw [Kernel.lintegral_prod_id hf', stieltjesKernelOfMono_apply hK]
    exact lintegral_indicator (measurable_prodMk_right hR) _
  rw [← lintegral_indicator hR, lintegral_bind κ.aemeasurable hf'.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ hL hf'.lintegral_kernel.aemeasurable]
  simp only [Pi.mul_apply, h_inner]

/-- If the integrals for `ν` are the iterated integrals `E[A_{τ-} ∫_{(⊥, τ)} f dA]`, as for the
measure of `exists_lintegral_eq_lintegral_leftValue_mul`, then the squared control seminorm of a
jointly strongly measurable process is the square of its seminorm in `L²(ν)`. -/
theorem eLpNorm_two_sq_eq_controlNormSq [TopologicalSpace E] [ContinuousENorm E] {V : ι → Ω → E}
    {ν : Measure (ι × Ω)}
    (hν : ∀ f : ι × Ω → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂ν = ∫⁻ ω, leftValue A τ ω * ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, f (s, ω)
        ∂(stieltjesMeasureOfMono (A · ω)) ∂P) (hV : StronglyMeasurable (uncurry V)) :
    eLpNorm (uncurry V) 2 ν ^ 2 = P.controlNormSq A τ V := by
  have h := lintegral_enorm_pow_eq_eLpNorm_pow two_ne_zero (hV.aestronglyMeasurable (μ := ν))
  rw [Nat.cast_ofNat] at h
  rw [← h, hν _ (hV.eNorm.pow_const 2), controlNormSq_def]
  simp only [uncurry_apply_pair]

/-- If the squared control seminorms of the jointly strongly measurable processes `U i` and `U' i`
tend to `0`, then so do those of `U i - U' i`. -/
theorem tendsto_controlNormSq_sub [CompactIccSpace ι] [NormedAddCommGroup E]
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hτ : Measurable τ) {κ : Type*} {l : Filter κ}
    {U U' : κ → ι → Ω → E} (hU : ∀ i, StronglyMeasurable (uncurry (U i)))
    (hU' : ∀ i, StronglyMeasurable (uncurry (U' i)))
    (h : Tendsto (fun i ↦ P.controlNormSq A τ (U i)) l (𝓝 0))
    (h' : Tendsto (fun i ↦ P.controlNormSq A τ (U' i)) l (𝓝 0)) :
    Tendsto (fun i ↦ P.controlNormSq A τ (U i - U' i)) l (𝓝 0) := by
  obtain ⟨ν, hν⟩ := exists_lintegral_eq_lintegral_leftValue_mul (P := P) hA hA_mono hA_rc hτ
  simp only [← eLpNorm_two_sq_eq_controlNormSq hν (hU _),
    ← eLpNorm_two_sq_eq_controlNormSq hν (hU' _),
    ENNReal.tendsto_pow_nhds_zero_iff two_ne_zero] at h h'
  have h_sub := tendsto_eLpNorm_add_of_tendsto h (g := fun i ↦ -uncurry (U' i))
    (by simpa only [eLpNorm_neg] using h')
  refine ((ENNReal.tendsto_pow_nhds_zero_iff two_ne_zero).2 h_sub).congr fun i ↦ ?_
  rw [← sub_eq_add_neg]
  exact eLpNorm_two_sq_eq_controlNormSq hν (V := U i - U' i) ((hU i).sub (hU' i))

end MeasureTheory.Measure
