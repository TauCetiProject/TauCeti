/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Integrating bounded continuous functions against an integrable weight

On a space `α` with a measure `μ`, where `α` or `F` is second-countable, a bounded continuous
function `u : α →ᵇ F` times an integrable scalar weight `w` is integrable, and the integral
`∫ w • u ∂μ` depends Lipschitz continuously on `u` for the supremum norm, with constant
`∫ ‖w‖ ∂μ` (`MeasureTheory.Integrable.lipschitzWith_integral_smul`). The space need not
be compact, and the measure need not be finite. This is what lets an integral identity against a
fixed weight pass to uniform limits, for instance from smooth functions to all bounded uniformly
continuous ones in a distributional identity tested against a compactly supported function.

Integration against `w` is then a continuous linear functional `u ↦ ∫ w • u ∂μ` on
`α →ᵇ F` (`BoundedContinuousFunction.integralSMulCLM`), of norm at most `∫ ‖w‖ ∂μ`
(`BoundedContinuousFunction.norm_integralSMulCLM_le`).

Against a finite measure, the exponential of any multiple of a real bounded continuous function is
integrable (`BoundedContinuousFunction.integrable_exp_mul`).

More generally, a continuous bilinear pairing `B` with an integrable vector-valued weight defines
`ContinuousLinearMap.boundedContinuousFunctionIntegralCLM`, with norm at most `‖B‖ * ∫ ‖w‖`.
This includes scalar bounded functions acting on vector-valued windows.

For a real integrable weight `Y`, nonnegative pairings with all nonnegative bounded continuous
functions of an a.e. measurable observation `X` imply nonnegative integrals over Borel preimages.
The approximation uses `Integrable.exists_boundedContinuous_integral_sub_le` for the
pushforward of `‖Y‖ dμ` by `X`. This measure is finite even when `μ` is infinite.
-/

public section

namespace MeasureTheory

open scoped BoundedContinuousFunction

variable {α 𝕜 F : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {μ : Measure α} [NormedRing 𝕜] [NormedAddCommGroup F] [SecondCountableTopologyEither α F]
  [Module 𝕜 F] [IsBoundedSMul 𝕜 F] {w : α → 𝕜}

/-- A bounded continuous function times an integrable scalar weight is integrable. -/
theorem _root_.BoundedContinuousFunction.integrable_smul (u : α →ᵇ F) (hw : Integrable w μ) :
    Integrable (fun x ↦ w x • u x) μ :=
  hw.smul_of_top_left (memLp_top_of_bound u.continuous.aestronglyMeasurable ‖u‖
    (ae_of_all _ u.norm_coe_le_norm))

/-- The exponential of any multiple of a real bounded continuous function is integrable against a
finite measure. -/
theorem _root_.BoundedContinuousFunction.integrable_exp_mul [IsFiniteMeasure μ] (g : α →ᵇ ℝ)
    (r : ℝ) : Integrable (fun x ↦ Real.exp (r * g x)) μ :=
  .of_bound (by fun_prop : Continuous _).aestronglyMeasurable (Real.exp (|r| * ‖g‖))
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (abs_nonneg r))

variable [NormedSpace ℝ F]

/-- **Integration against an integrable weight is Lipschitz in the supremum norm.** For an
integrable scalar weight `w`, the map `u ↦ ∫ w • u ∂μ` on bounded continuous functions is
Lipschitz with constant `∫ ‖w‖ ∂μ`. -/
theorem Integrable.lipschitzWith_integral_smul (hw : Integrable w μ) :
    LipschitzWith (∫ x, ‖w x‖ ∂μ).toNNReal fun u : α →ᵇ F ↦ ∫ x, w x • u x ∂μ := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, ← integral_sub (u.integrable_smul hw) (v.integrable_smul hw), dist_eq_norm,
    Real.coe_toNNReal _ (integral_nonneg fun _ ↦ norm_nonneg _), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hw.norm.mul_const _) (ae_of_all _ fun x ↦ ?_)
  rw [← smul_sub]
  exact (norm_smul_le _ _).trans
    (mul_le_mul_of_nonneg_left ((u - v).norm_coe_le_norm x) (norm_nonneg _))

/-- Integration against an integrable weight is continuous in the supremum norm. -/
theorem Integrable.continuous_integral_smul (hw : Integrable w μ) :
    Continuous fun u : α →ᵇ F ↦ ∫ x, w x • u x ∂μ :=
  hw.lipschitzWith_integral_smul.continuous

variable [SMulCommClass 𝕜 ℝ F]

/-- Integration against an integrable scalar weight `w`, as the continuous linear map
`u ↦ ∫ w • u ∂μ` on bounded continuous functions, of norm at most `∫ ‖w‖ ∂μ`. -/
noncomputable def _root_.BoundedContinuousFunction.integralSMulCLM (hw : Integrable w μ) :
    (α →ᵇ F) →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun u := ∫ x, w x • u x ∂μ
      map_add' u v := by
        simp only [add_apply, smul_add]
        exact integral_add (u.integrable_smul hw) (v.integrable_smul hw)
      map_smul' c u := by
        simp only [smul_apply, smul_comm (w _) c, integral_smul, RingHom.id_apply] }
    (∫ x, ‖w x‖ ∂μ) fun u ↦ by
      simpa [Real.coe_toNNReal _ (integral_nonneg fun _ ↦ norm_nonneg _)] using
        hw.lipschitzWith_integral_smul.dist_le_mul u 0

/-- `integralSMulCLM hw` integrates `u` against the weight `w`. -/
@[simp]
theorem _root_.BoundedContinuousFunction.integralSMulCLM_apply (hw : Integrable w μ)
    (u : α →ᵇ F) : BoundedContinuousFunction.integralSMulCLM hw u = ∫ x, w x • u x ∂μ := by
  rfl

/-- The operator norm of integration against `w` is at most the `L¹` norm `∫ ‖w‖` of `w`. -/
theorem _root_.BoundedContinuousFunction.norm_integralSMulCLM_le (hw : Integrable w μ) :
    ‖(BoundedContinuousFunction.integralSMulCLM hw : (α →ᵇ F) →L[ℝ] F)‖ ≤ ∫ x, ‖w x‖ ∂μ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

open BoundedContinuousFunction Set TopologicalSpace
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [PseudoMetrizableSpace E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} {X : Ω → E} {Y : Ω → ℝ}

/-- If all nonnegative bounded continuous functions of `X` pair nonnegatively with `Y`, then
the integral of `Y` over every event `{X ∈ s}` with `s` Borel is nonnegative. -/
theorem Integrable.setIntegral_preimage_nonneg_of_forall_integral_mul_nonneg
    (hY : Integrable Y μ) (hX : AEMeasurable X μ)
    (h : ∀ g : E →ᵇ ℝ, (∀ x, 0 ≤ g x) → 0 ≤ ∫ ω, g (X ω) * Y ω ∂μ)
    {s : Set E} (hs : MeasurableSet s) : 0 ≤ ∫ ω in X ⁻¹' s, Y ω ∂μ := by
  let ν := μ.withDensity fun ω ↦ ‖Y ω‖ₑ
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hY.hasFiniteIntegral.ne
  let f := s.indicator fun _ ↦ (1 : ℝ)
  have hf : Integrable f (ν.map X) := (integrable_const _).indicator hs
  have hfY : (fun ω ↦ f (X ω) * Y ω) = (X ⁻¹' s).indicator Y := by
    funext ω
    simp only [f, ← indicator_comp_right, ← indicator_mul_left, Function.comp_apply, one_mul]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨g, hg, hgi⟩ := hf.exists_boundedContinuous_integral_sub_le hε
  -- Taking the absolute value preserves continuity and can only improve the approximation.
  have hpos := h g.normComp fun x ↦ by simp [coe_normComp]
  simp only [coe_normComp, Function.comp_apply] at hpos
  have hgY := hY.bdd_mul
    (g.continuous.norm.measurable.comp_aemeasurable hX).aestronglyMeasurable
    (.of_forall fun ω ↦ (norm_norm _).trans_le (g.norm_coe_le_norm (X ω)))
  simp only [Function.comp_def] at hgY
  have hfg : ∫ x, ‖f x - ‖g x‖‖ ∂ν.map X ≤ ε := by
    refine le_trans (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      (hf.sub hgi).norm (.of_forall fun x ↦ ?_)) hg
    have hx : 0 ≤ f x := indicator_nonneg (by simp) _
    simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hx] using
      abs_abs_sub_abs_le_abs_sub (f x) (g x)
  -- Pull the error back to the original space, where it bounds the pairing error.
  have hXν : AEMeasurable X ν := hX.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [integral_map hXν (hf.sub' hgi.norm).norm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hY.aestronglyMeasurable.eNorm
      (.of_forall fun _ ↦ eNorm_lt_top)] at hfg
  refine hpos.trans (sub_le_iff_le_add'.1 ?_)
  have ht := hX.nullMeasurable hs
  rw [← integral_indicator₀ ht, ← hfY, ← integral_sub hgY
    (hfY.symm ▸ hY.indicator₀ ht)]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [← sub_mul, norm_mul]
  simpa only [norm_sub_rev, smul_eq_mul, toReal_eNorm, mul_comm] using hfg

end MeasureTheory

namespace ContinuousLinearMap

open MeasureTheory
open scoped BoundedContinuousFunction

variable {α 𝕜 E F G : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {μ : Measure α} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SecondCountableTopologyEither α E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

variable [NormedSpace ℝ G] [SMulCommClass ℝ 𝕜 G]

/-- Integration of a bounded continuous function against an integrable vector-valued weight,
paired through a continuous bilinear map. The operator norm is at most `‖B‖ * ∫ ‖w‖`.
For an incomplete codomain, the Bochner integral and hence this operator are zero. -/
noncomputable def boundedContinuousFunctionIntegralCLM (B : E →L[𝕜] F →L[𝕜] G)
    {w : α → F} (hw : Integrable w μ) : (α →ᵇ E) →L[𝕜] G :=
  B.integralBilinCLM (BoundedContinuousFunction.evalCLM 𝕜)
    (fun u ↦ u.norm_coe_le_norm) (fun u ↦ u.continuous.aestronglyMeasurable) hw

/-- Applying the bilinear integration operator evaluates the paired Bochner integral. -/
@[simp]
theorem boundedContinuousFunctionIntegralCLM_apply (B : E →L[𝕜] F →L[𝕜] G)
    {w : α → F} (hw : Integrable w μ) (u : α →ᵇ E) :
    B.boundedContinuousFunctionIntegralCLM hw u = ∫ x, B (u x) (w x) ∂μ := by
  exact B.integralBilinCLM_apply (BoundedContinuousFunction.evalCLM 𝕜) _ _ hw u

/-- The bilinear integration operator is bounded by the pairing norm times the weight's
integral norm. -/
theorem norm_boundedContinuousFunctionIntegralCLM_le (B : E →L[𝕜] F →L[𝕜] G)
    {w : α → F} (hw : Integrable w μ) :
    ‖B.boundedContinuousFunctionIntegralCLM hw‖ ≤ ‖B‖ * ∫ x, ‖w x‖ ∂μ :=
  B.norm_integralBilinCLM_le _ _ _ hw

end ContinuousLinearMap
