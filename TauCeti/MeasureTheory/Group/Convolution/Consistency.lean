/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Consistency of group convolution across exponents

A single L¹ kernel acts consistently on all finite Lᵖ spaces. Testing the Bochner integrals
against integrals over sets of finite measure compares representatives without any assumption
of σ-finiteness. In particular, the L² action determines the L¹ product on L¹ ∩ L².
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Lp

variable {G E 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant]
  [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Left convolution by `f` preserves almost-everywhere equality of representatives in
different Lᵖ spaces. -/
theorem convolutionL_ae_eq_convolutionL {hp : p ≠ ∞} {hq : q ≠ ∞} (f : Lp 𝕜 1 μ)
    {u : Lp E p μ} {v : Lp E q μ} (huv : u =ᵐ[μ] v) :
    convolutionL μ p hp f u =ᵐ[μ] convolutionL μ q hq f v := by
  -- As in `Lp.convolutionL_ae_eq`, an incomplete target gives zero Bochner integrals.
  by_cases hE : CompleteSpace E
  swap
  · have hz : ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞) (w : Lp E r μ),
        convolutionL μ r hr f w = 0 := by
      intro r _ hr w
      rcases subsingleton_or_nontrivial (Lp E r μ) with _ | _
      · exact Subsingleton.elim _ _
      rw [convolutionL_apply, integral_of_not_completeSpace
        (fun _ ↦ hE (completeSpace_of_completeSpace_Lp E r μ))]
    rw [hz hp, hz hq]
    exact (coeFn_zero E p μ).trans (coeFn_zero E q μ).symm
  refine AEFinStronglyMeasurable.ae_eq_of_forall_setIntegral_eq
    (fun _ _ hs ↦ integrableOn_Lp_of_measure_ne_top _ Fact.out hs.ne)
    (fun _ _ hs ↦ integrableOn_Lp_of_measure_ne_top _ Fact.out hs.ne) ?_
    (finStronglyMeasurable _ hp).aefinStronglyMeasurable
    (finStronglyMeasurable _ hq).aefinStronglyMeasurable
  intro s _ hs
  rw [← Set.setIntegralLp_apply (𝕜 := ℝ) s hs, ← Set.setIntegralLp_apply (𝕜 := ℝ) s hs,
    convolutionL_apply, convolutionL_apply,
    ← ContinuousLinearMap.integral_comp_comm
      _ (integrable_smul_leftTranslation hp (L1.integrable_coeFn f) u),
    ← ContinuousLinearMap.integral_comp_comm
      _ (integrable_smul_leftTranslation hq (L1.integrable_coeFn f) v)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [Set.setIntegralLp_apply, Set.setIntegralLp_apply]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [coeFn_smul (f y) (leftTranslation μ p 𝕜 y u),
    coeFn_smul (f y) (leftTranslation μ q 𝕜 y v),
    coeFn_leftTranslation (𝕜 := 𝕜) y u, coeFn_leftTranslation (𝕜 := 𝕜) y v,
    (measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae huv] with x hx hy hu hv he
  rw [hx, hy, Pi.smul_apply, Pi.smul_apply, hu, hv, he]

end MeasureTheory.Lp
