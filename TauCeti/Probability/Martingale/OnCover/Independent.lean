/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.Process.Filtration.Comap
import TauCeti.Probability.Independence.RelativeCondExp

/-!
# Martingales on a cover after adjoining an independent filtration

Let `f` be a martingale on a cover for a filtration `ℱ` on a finite measure space `(Ω, μ)`, and let
`𝒢` be any filtration on a probability space `(T, ν)`. On the product `Ω × T` with the
product measure, the paths `f i ∘ Prod.fst` form a martingale on a cover for the filtration whose
level `i` reveals `ℱ i` on the first factor and `𝒢 i` on the second
(`TauCeti.MartingaleOnCover.comp_fst_sup`). After normalizing `μ` to a probability measure, the
second factor is independent in the product of the entire σ-algebra of the first factor, not
merely of the path, and information independent of that whole σ-algebra does not change relative
conditional expectations (`TauCeti.IsRelativeCondExp.sup_of_indep`).

Auxiliary randomization, such as conditional copies of the increments sampled step by step from
independent noise, can therefore be revealed along a filtration without destroying the martingale
property of the original paths.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.MartingaleOnCover

variable {ι Ω T E : Type*} [Preorder ι] {m : MeasurableSpace Ω} {mT : MeasurableSpace T}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {ν : Measure T}
  {ℱ : Filtration ι m} {f : ι → Ω → E}

/-- The case of `TauCeti.MartingaleOnCover.comp_fst_sup` where both factors are probability
spaces, so that the two factors are independent under the product measure. -/
private theorem comp_fst_sup_of_isProbabilityMeasure [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hf : MartingaleOnCover f ℱ μ) (𝒢 : Filtration ι mT) :
    MartingaleOnCover (fun i ↦ f i ∘ Prod.fst)
      (ℱ.comap measurable_fst ⊔ 𝒢.comap measurable_snd) (μ.prod ν) := by
  have hlift := hf.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := ν))
    (fun i ↦ ℱ.comap_apply measurable_fst i)
  have hind : Indep (m.comap Prod.fst) (mT.comap Prod.snd) (μ.prod ν) :=
    (IndepFun_iff_Indep _ _ _).1 (indepFun_prod (μ := μ) (ν := ν) measurable_id measurable_id)
  have hle (i : ι) :
      ℱ.comap measurable_fst i ≤ (ℱ.comap measurable_fst ⊔ 𝒢.comap measurable_snd) i :=
    (le_sup_left : ℱ.comap measurable_fst ≤ _) i
  refine ⟨fun i ↦ (hlift.stronglyAdapted i).mono (hle i),
    fun i j hij ↦ (hlift.sigmaIntegrable hij).mono_measurableSpace (hle i), fun i j hij ↦ ?_⟩
  have hℱ : ℱ.comap (measurable_fst : Measurable (Prod.fst : Ω × T → Ω)) i ≤
      m.comap (Prod.fst : Ω × T → Ω) :=
    (ℱ.comap_apply measurable_fst i).le.trans (MeasurableSpace.comap_mono (ℱ.le i))
  have h𝒢 : 𝒢.comap (measurable_snd : Measurable (Prod.snd : Ω × T → T)) i ≤
      mT.comap (Prod.snd : Ω × T → T) :=
    (𝒢.comap_apply measurable_snd i).le.trans (MeasurableSpace.comap_mono (𝒢.le i))
  exact (hlift.isRelativeCondExp hij).sup_of_indep (hlift.sigmaIntegrable hij)
    (indep_of_indep_of_le_right hind h𝒢) hℱ measurable_fst.comap_le
    (h𝒢.trans measurable_snd.comap_le)
    (((hf.stronglyAdapted j).mono (ℱ.le j)).comp_measurable
      (comap_measurable Prod.fst)).aestronglyMeasurable

/-- **Adjoining an independent filtration.** A martingale on a cover on a finite measure space
stays one on the product with a probability space, for the filtration that reveals any
filtration `𝒢` of the second factor alongside the original one. -/
theorem comp_fst_sup [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hf : MartingaleOnCover f ℱ μ) (𝒢 : Filtration ι mT) :
    MartingaleOnCover (fun i ↦ f i ∘ Prod.fst)
      (ℱ.comap measurable_fst ⊔ 𝒢.comap measurable_snd) (μ.prod ν) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · -- On the zero measure only adaptedness matters.
    refine (martingaleOnCover_zero E _ _).congr (fun i ↦ ?_) fun _ ↦ by simp [Filter.EventuallyEq]
    exact (hf.stronglyAdapted i).comp_measurable (Filtration.measurable_fst_comap_sup ℱ 𝒢 i)
  -- Normalize the first factor to a probability measure, and scale back.
  have hc0 : μ Set.univ ≠ 0 := (NeZero.ne μ) ∘ Measure.measure_univ_eq_zero.1
  have hc : μ Set.univ ≠ ∞ := measure_ne_top μ Set.univ
  have : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hc0 hc]⟩
  have h := (comp_fst_sup_of_isProbabilityMeasure (ν := ν)
    (hf.smul_measure (ENNReal.inv_ne_top.2 hc0)) 𝒢).smul_measure hc
  rwa [← Measure.prod_smul_left, smul_smul, ENNReal.mul_inv_cancel hc0 hc, one_smul] at h

end TauCeti.MartingaleOnCover
