/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.PointProcess.Finite.Poisson.ConfigLaw
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.PointProcess.Finite.GNZ

/-!
# Campbell's formula for finite Poisson configurations

For a diffuse finite intensity on a window, the sum of a function over a Poisson configuration
is integrable exactly when the function is integrable against the intensity. Its expectation is
then the integral against the intensity. The converse integrability implication matters for
log-likelihood ratios, whose expectations can diverge even for two finite intensities.

We combine `TauCeti.lintegral_sum_erase_poissonConfigLaw` and
`ProbabilityTheory.Kernel.integral_comp` to prove the Bochner Mecke identity for a point paired
with the remaining configuration (`TauCeti.integral_sum_erase_poissonConfigLaw`, with
integrability in `TauCeti.integrable_sum_erase_poissonConfigLaw`). Campbell's formula follows by
ignoring the configuration.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal TauCeti.FiniteConfiguration

namespace TauCeti

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]
  {μ : Measure S} {W : Set S} {f : S → E}

/-- Integrability of a sum over Poisson configurations implies integrability on the window,
even when the intensity has atoms. -/
theorem integrableOn_of_integrable_sum_poissonConfigLaw (hW : μ W ≠ ∞)
    (hf : Integrable (fun x : Finset S ↦ ∑ u ∈ x, f u) (poissonConfigLaw μ W)) :
    IntegrableOn f W μ := by
  classical
  -- The one-point term has strictly positive weight and sees the entire intensity.
  rw [poissonConfigLaw_def] at hf
  have h₁ := hf.mono_measure (Measure.le_sum _ 1)
  simp only [Nat.factorial_one, Nat.cast_one, div_one] at h₁
  rw [integrable_smul_measure (by simp [hW]) ENNReal.coe_ne_top] at h₁
  have h := h₁.comp_measurable (measurable_toConfig 1)
  refine ((measurePreserving_funUnique (μ.restrict W) (Fin 1)).integrable_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) S).measurableEmbedding).mp ?_
  have hs (x : Fin 1 → S) : toConfig x = {x default} := by
    ext u
    simp [mem_toConfig, eq_comm]
  simp only [Function.comp_def, hs, Finset.sum_singleton, MeasurableEquiv.funUnique_apply] at h ⊢
  exact h

variable [MeasurableEq S] [NullSingletonClass (μ.restrict W)] [NormedSpace ℝ E]

/-- The two halves of the Bochner Mecke identity, stated separately below. -/
private theorem integrable_and_integral_sum_erase_poissonConfigLaw [DecidableEq S] [CompleteSpace E]
    {g : S × Finset S → E}
    (hg : Integrable g ((μ.restrict W).prod (poissonConfigLaw μ W))) :
    Integrable (fun x : Finset S ↦ ∑ u ∈ x, g (u, x.erase u)) (poissonConfigLaw μ W) ∧
      (∫ x, ∑ u ∈ x, g (u, x.erase u) ∂poissonConfigLaw μ W) =
        ∫ z, g z ∂(μ.restrict W).prod (poissonConfigLaw μ W) := by
  by_cases hW : μ W = ∞
  · simp [poissonConfigLaw_eq_zero_of_measure_eq_top μ hW]
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  have := isProbabilityMeasure_poissonConfigLaw μ hW
  let κ : Kernel (Finset S) (S × Finset S) := ⟨fun x ↦ ∑ u ∈ x, Measure.dirac (u, x.erase u), by
    refine Measure.measurable_measure.mpr fun A hA ↦ ?_
    simp only [_root_.sum_apply]
    exact measurable_sum_erase (g := fun u y ↦ Measure.dirac (u, y) A)
      ((Measure.measurable_coe hA).comp Measure.measurable_dirac)⟩
  let π := Kernel.const Unit (poissonConfigLaw μ W)
  have hκ (x : Finset S) : κ x = ∑ u ∈ x, Measure.dirac (u, x.erase u) := rfl
  have hmean : (κ ∘ₖ π) () = (μ.restrict W).prod (poissonConfigLaw μ W) := by
    ext A hA
    rw [Kernel.comp_apply' _ _ _ hA, Kernel.const_apply]
    simp only [hκ, _root_.sum_apply]
    have hm : Measurable (Function.uncurry fun u y ↦ Measure.dirac (u, y) A) :=
      (Measure.measurable_coe hA).comp Measure.measurable_dirac
    rw [lintegral_sum_erase_poissonConfigLaw μ (g := fun u y ↦ Measure.dirac (u, y) A)
      hm.comp_toConfig_snd, Measure.prod_apply hA]
    simp [Measure.dirac_apply' _ hA, ← Set.indicator_comp_right,
      lintegral_indicator (measurable_prodMk_left hA)]
  have hcomp : Integrable g ((κ ∘ₖ π) ()) := hmean.symm ▸ hg
  have hsum (x : Finset S) : (∫ z, g z ∂κ x) = ∑ u ∈ x, g (u, x.erase u) := by
    rw [hκ, integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
    simp
  constructor
  · simpa only [hsum, π, Kernel.const_apply] using hcomp.integral_comp
  · rw [← hmean, ProbabilityTheory.Kernel.integral_comp hcomp, Kernel.const_apply]
    simp_rw [hsum]

/-- For `g` integrable against the product of intensity and Poisson law, the sum of `g` over a
distinguished point and the rest of the configuration is integrable for the Poisson law. -/
theorem integrable_sum_erase_poissonConfigLaw [DecidableEq S] [CompleteSpace E]
    {g : S × Finset S → E} (hg : Integrable g ((μ.restrict W).prod (poissonConfigLaw μ W))) :
    Integrable (fun x : Finset S ↦ ∑ u ∈ x, g (u, x.erase u)) (poissonConfigLaw μ W) :=
  (integrable_and_integral_sum_erase_poissonConfigLaw hg).1

/-- **The Bochner Mecke identity.** Summing over a distinguished point and deleting it from
the configuration amounts to integrating against the product of intensity and Poisson law. -/
theorem integral_sum_erase_poissonConfigLaw [DecidableEq S] [CompleteSpace E]
    {g : S × Finset S → E} (hg : Integrable g ((μ.restrict W).prod (poissonConfigLaw μ W))) :
    (∫ x, ∑ u ∈ x, g (u, x.erase u) ∂poissonConfigLaw μ W) =
      ∫ z, g z ∂(μ.restrict W).prod (poissonConfigLaw μ W) :=
  (integrable_and_integral_sum_erase_poissonConfigLaw hg).2

private theorem integrable_and_integral_sum_poissonConfigLaw [CompleteSpace E]
    (hW : μ W ≠ ∞) (hf : IntegrableOn f W μ) :
    Integrable (fun x : Finset S ↦ ∑ u ∈ x, f u) (poissonConfigLaw μ W) ∧
      (∫ x, ∑ u ∈ x, f u ∂poissonConfigLaw μ W) = ∫ u in W, f u ∂μ := by
  classical
  have := isProbabilityMeasure_poissonConfigLaw μ hW
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  simpa [integral_fun_fst] using
    integrable_and_integral_sum_erase_poissonConfigLaw (μ := μ) (W := W)
      (hf.comp_fst (poissonConfigLaw μ W))

/-- A sum over a Poisson configuration of finite diffuse intensity is integrable exactly
when its summand is integrable against the intensity. -/
theorem integrable_sum_poissonConfigLaw_iff (hW : μ W ≠ ∞) :
    Integrable (fun x : Finset S ↦ ∑ u ∈ x, f u) (poissonConfigLaw μ W) ↔
      IntegrableOn f W μ := by
  refine ⟨integrableOn_of_integrable_sum_poissonConfigLaw hW, fun hf ↦ ?_⟩
  -- Integrability is preserved and reflected by the isometry into the completion.
  let e := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := E)
  rw [← e.lipschitzWith.integrable_comp_iff_of_antilipschitz e.antilipschitzWith e.map_zero]
  simpa only [Function.comp_def, map_sum] using
    (integrable_and_integral_sum_poissonConfigLaw hW (f := e ∘ f)
      (e.toContinuousLinearMap.integrable_comp hf)).1

/-- **Campbell's formula** for the Poisson law on a window of finite diffuse intensity.
When the summand is not integrable, both Bochner integrals take the value zero. -/
theorem integral_sum_poissonConfigLaw (hW : μ W ≠ ∞) (f : S → E) :
    (∫ x, ∑ u ∈ x, f u ∂poissonConfigLaw μ W) = ∫ u in W, f u ∂μ := by
  by_cases hE : CompleteSpace E
  · by_cases hf : IntegrableOn f W μ
    · exact (integrable_and_integral_sum_poissonConfigLaw hW hf).2
    · rw [integral_undef (mt (integrableOn_of_integrable_sum_poissonConfigLaw hW) hf),
        integral_undef hf]
  · simp [integral_of_not_completeSpace hE]

end TauCeti
