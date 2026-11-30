/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Distributions.Gaussian.NullSets
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.BoundedVariation.Weighted.Gaussian
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Trace

/-!
# Gaussian perimeter of cylinders

Taking the inverse image of a Lebesgue-measurable set under orthogonal projection preserves
Gaussian perimeter. The ambient Gaussian splits along the subspace and its orthogonal complement.
Integrating the transverse divergence on each slice gives the upper bound, and compactly
supported cutoffs on the complement give the reverse bound.

This identity is used for cylindrical Gaussian clusters in Emanuel Milman and Joe Neeman,
*The Gaussian double-bubble and multi-bubble conjectures*, Annals of Mathematics **195** (2022),
§2.1 and §3.1. See [arXiv:1805.10961](https://arxiv.org/abs/1805.10961).
-/

public section

open LinearMap
open scoped RealInnerProductSpace

namespace LinearMap

variable {R M N : Type*} [Field R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [FiniteDimensional R M] [FiniteDimensional R N]

private theorem trace_eq_trace_fst_comp_inl_add_trace_snd_comp_inr (A : (M × N) →ₗ[R] M × N) :
    trace R (M × N) A =
      trace R M ((fst R M N).comp (A.comp (inl R M N))) +
        trace R N ((snd R M N).comp (A.comp (inr R M N))) := by
  have hid : (id : (M × N) →ₗ[R] M × N) =
      (inl R M N).comp (fst R M N) + (inr R M N).comp (snd R M N) := by
    ext p <;> simp
  calc
    trace R (M × N) A = trace R (M × N) (A.comp id) := by rw [comp_id]
    _ = trace R (M × N) ((A.comp (inl R M N)).comp (fst R M N)) +
        trace R (M × N) ((A.comp (inr R M N)).comp (snd R M N)) := by
      rw [hid, comp_add, map_add, comp_assoc, comp_assoc]
    _ = _ := by
      rw [trace_comp_comm' (fst R M N) (A.comp (inl R M N)),
        trace_comp_comm' (snd R M N) (A.comp (inr R M N))]

end LinearMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem trace_eq_trace_orthogonalProjectionOnto_add_trace_orthogonalProjectionOnto
    (K : Submodule ℝ E) (A : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E A =
      LinearMap.trace ℝ K
        (K.orthogonalProjectionOnto.toLinearMap.comp (A.comp K.subtype)) +
      LinearMap.trace ℝ Kᗮ
        (Kᗮ.orthogonalProjectionOnto.toLinearMap.comp (A.comp Kᗮ.subtype)) := by
  let e := K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal
  rw [← LinearMap.trace_conj' A e.symm, trace_eq_trace_fst_comp_inl_add_trace_snd_comp_inr]
  congr 1
  · congr 1
    apply LinearMap.ext
    intro x
    have h (v : E) : (e.symm v).1 = K.orthogonalProjectionOnto v := by
      obtain ⟨z, rfl⟩ := e.surjective v
      rw [e.symm_apply_apply]
      simp [e, Submodule.coe_prodEquivOfIsCompl',
        K.orthogonalProjectionOnto_eq_zero_iff.mpr z.2.property]
    change (e.symm (A (e (x, 0)))).1 = _
    rw [h]
    simp [e, Submodule.coe_prodEquivOfIsCompl']
  · congr 1
    apply LinearMap.ext
    intro y
    have h (v : E) : (e.symm v).2 = Kᗮ.orthogonalProjectionOnto v := by
      obtain ⟨z, rfl⟩ := e.surjective v
      rw [e.symm_apply_apply]
      have hz : (z.1 : E) ∈ Kᗮᗮ := (Submodule.le_orthogonal_orthogonal K) z.1.property
      simp [e, Submodule.coe_prodEquivOfIsCompl',
        Kᗮ.orthogonalProjectionOnto_eq_zero_iff.mpr hz]
    change (e.symm (A (e (0, y)))).2 = _
    rw [h]
    simp [e, Submodule.coe_prodEquivOfIsCompl']

private noncomputable def gaussianDivergence (X : E → E) (z : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ X z : E →ₗ[ℝ] E) - ⟪z, X z⟫

private noncomputable def horizontalField (K : Submodule ℝ E) (X : E → E)
    (y : Kᗮ) (x : K) : K := K.orthogonalProjectionOnto (X ((x : E) + y))

private noncomputable def verticalField (K : Submodule ℝ E) (X : E → E)
    (x : K) (y : Kᗮ) : Kᗮ := Kᗮ.orthogonalProjectionOnto (X ((x : E) + y))

private theorem gaussianDivergence_orthogonal_split
    (K : Submodule ℝ E) {X : E → E} {x : K} {y : Kᗮ}
    (hX : DifferentiableAt ℝ X ((x : E) + y)) :
    gaussianDivergence X ((x : E) + y) =
      gaussianDivergence (horizontalField K X y) x +
      gaussianDivergence (verticalField K X x) y := by
  have hx : HasFDerivAt (horizontalField K X y)
      (K.orthogonalProjectionOnto.comp ((fderiv ℝ X ((x : E) + y)).comp K.subtypeL)) x :=
    K.orthogonalProjectionOnto.hasFDerivAt.comp x
      (hX.hasFDerivAt.comp x (K.subtypeL.hasFDerivAt.add_const (y : E)))
  have hy : HasFDerivAt (verticalField K X x)
      (Kᗮ.orthogonalProjectionOnto.comp ((fderiv ℝ X ((x : E) + y)).comp Kᗮ.subtypeL)) y :=
    Kᗮ.orthogonalProjectionOnto.hasFDerivAt.comp y
      (hX.hasFDerivAt.comp y (Kᗮ.subtypeL.hasFDerivAt.const_add (x : E)))
  unfold gaussianDivergence
  rw [trace_eq_trace_orthogonalProjectionOnto_add_trace_orthogonalProjectionOnto K,
    hx.fderiv, hy.fderiv, inner_add_left]
  unfold horizontalField verticalField
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hK : K.subtypeL.toLinearMap = K.subtype := rfl
  have hL : Kᗮ.subtypeL.toLinearMap = Kᗮ.subtype := rfl
  simp only [ContinuousLinearMap.toLinearMap_comp, hK, hL]
  ring

open _root_.MeasureTheory ProbabilityTheory Set TopologicalSpace

variable [MeasurableSpace E] [BorelSpace E]

private theorem integral_gaussianDivergence_mul_eq {X : E → E}
    (u : E → ℝ) :
    (∫ x, gaussianDivergence X x * u x ∂stdGaussian E) =
      ∫ x, (LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E) -
        fderiv ℝ (gaussianWeight E) x (X x)) * Real.exp (-gaussianWeight E x) * u x := by
  rw [← withDensity_exp_neg_gaussianWeight (E := E),
    TauCeti.MeasureTheory.integral_withDensity_ofReal (μ := (volume : Measure E))
    continuous_exp_neg_gaussianWeight.aemeasurable (.of_forall fun _ ↦ Real.exp_nonneg _)]
  simp only [gaussianDivergence, fderiv_gaussianWeight, innerSL_apply_apply, smul_eq_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring)

private theorem integral_gaussianDivergence_eq_zero {X : E → E} (hX : ContDiff ℝ 1 X)
    (hXc : HasCompactSupport X) :
    (∫ x, gaussianDivergence X x ∂stdGaussian E) = 0 := by
  let Y : E → E := fun x ↦ Real.exp (-gaussianWeight E x) • X x
  have hY : ContDiff ℝ 1 Y :=
    (Real.contDiff_exp.comp (contDiff_gaussianWeight (E := E) (n := 1)).neg).smul hX
  have hYc : HasCompactSupport Y := hXc.smul_left
  have hs := integral_gaussianDivergence_mul_eq (X := X) (1 : E → ℝ)
  simp only [Pi.one_apply, mul_one] at hs
  rw [hs]
  have hint : Integrable (fderiv ℝ Y) volume :=
    (hY.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hYc.fderiv (𝕜 := ℝ))
  calc
    _ = ∫ x, traceCLM ℝ E (fderiv ℝ Y x) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only []
      rw [traceCLM_apply]
      exact (trace_fderiv_exp_neg_smul (contDiff_gaussianWeight.differentiable one_ne_zero x)
        (hX.differentiable one_ne_zero x)).symm
    _ = _ := by
      rw [(traceCLM ℝ E).integral_comp_comm hint,
        integral_fderiv_eq_zero_of_hasCompactSupport hY hYc, map_zero]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem horizontalField_fderiv (K : Submodule ℝ E) {X : E → E}
    {x : K} {y : Kᗮ} (hX : DifferentiableAt ℝ X ((x : E) + y)) :
    fderiv ℝ (horizontalField K X y) x =
      K.orthogonalProjectionOnto.comp ((fderiv ℝ X ((x : E) + y)).comp K.subtypeL) :=
  (K.orthogonalProjectionOnto.hasFDerivAt.comp x
    (hX.hasFDerivAt.comp x (K.subtypeL.hasFDerivAt.add_const (y : E)))).fderiv

omit [MeasurableSpace E] [BorelSpace E] in
private theorem verticalField_fderiv (K : Submodule ℝ E) {X : E → E}
    {x : K} {y : Kᗮ} (hX : DifferentiableAt ℝ X ((x : E) + y)) :
    fderiv ℝ (verticalField K X x) y =
      Kᗮ.orthogonalProjectionOnto.comp ((fderiv ℝ X ((x : E) + y)).comp Kᗮ.subtypeL) :=
  (Kᗮ.orthogonalProjectionOnto.hasFDerivAt.comp y
    (hX.hasFDerivAt.comp y (Kᗮ.subtypeL.hasFDerivAt.const_add (x : E)))).fderiv

omit [MeasurableSpace E] [BorelSpace E] in
private theorem compactSupport_fderiv_trace_part (K : Submodule ℝ E)
    {X : E → E} (hc : HasCompactSupport X) :
    HasCompactSupport (fun z ↦ traceCLM ℝ K
      (K.orthogonalProjectionOnto.comp ((fderiv ℝ X z).comp K.subtypeL))) := by
  let g (B : E →L[ℝ] E) := traceCLM ℝ K
    (K.orthogonalProjectionOnto.comp (B.comp K.subtypeL))
  exact (hc.fderiv (𝕜 := ℝ)).comp_left (g := g) (by simp [g])

omit [MeasurableSpace E] [BorelSpace E] in
private theorem compactSupport_inner_part (K : Submodule ℝ E)
    {X : E → E} (hc : HasCompactSupport X) :
    HasCompactSupport
      (fun z ↦ ⟪K.orthogonalProjectionOnto z, K.orthogonalProjectionOnto (X z)⟫) := by
  refine hc.mono ?_
  intro z hz
  by_contra hzX
  apply hz
  simp [show X z = 0 by simpa [Function.mem_support] using hzX]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_fderiv_trace_part (K : Submodule ℝ E)
    {X : E → E} (hX : ContDiff ℝ 1 X) :
    Continuous (fun z ↦ traceCLM ℝ K
      (K.orthogonalProjectionOnto.comp ((fderiv ℝ X z).comp K.subtypeL))) := by
  have _hD := hX.continuous_fderiv one_ne_zero
  fun_prop

private theorem integrable_gaussianDivergence_orthogonal_part (K : Submodule ℝ E)
    {X : E → E} (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    Integrable (fun z ↦ traceCLM ℝ K
      (K.orthogonalProjectionOnto.comp ((fderiv ℝ X z).comp K.subtypeL)) -
        ⟪K.orthogonalProjectionOnto z, K.orthogonalProjectionOnto (X z)⟫) (stdGaussian E) := by
  refine ((continuous_fderiv_trace_part K hX).sub ?_).integrable_of_hasCompactSupport
    ((compactSupport_fderiv_trace_part K hc).sub (compactSupport_inner_part K hc))
  exact K.orthogonalProjectionOnto.continuous.inner
    (K.orthogonalProjectionOnto.continuous.comp hX.continuous)

private theorem integrable_gaussianDivergence_slices (K : Submodule ℝ E)
    {X : E → E} (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    Integrable (fun p : K × Kᗮ ↦ gaussianDivergence (horizontalField K X p.2) p.1)
      ((stdGaussian K).prod (stdGaussian Kᗮ)) ∧
    Integrable (fun p : K × Kᗮ ↦ gaussianDivergence (verticalField K X p.1) p.2)
      ((stdGaussian K).prod (stdGaussian Kᗮ)) := by
  let add (p : K × Kᗮ) : E := (p.1 : E) + p.2
  have hAdd : MeasurePreserving add ((stdGaussian K).prod (stdGaussian Kᗮ)) (stdGaussian E) :=
    ⟨by fun_prop, K.map_add_prod_stdGaussian⟩
  have hD := hX.differentiable one_ne_zero
  constructor
  · have h := hAdd.integrable_comp_of_integrable
      (integrable_gaussianDivergence_orthogonal_part K hX hc)
    refine h.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    have he : K.orthogonalProjectionOnto (add p) = p.1 := by
      simp [add, K.orthogonalProjectionOnto_eq_zero_iff.mpr p.2.property]
    simp only [Function.comp_apply, gaussianDivergence, horizontalField_fderiv K (hD _),
      traceCLM_apply, he, horizontalField, add]
  · have h := hAdd.integrable_comp_of_integrable
      (integrable_gaussianDivergence_orthogonal_part Kᗮ hX hc)
    refine h.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    have hp : (p.1 : E) ∈ Kᗮᗮ := (Submodule.le_orthogonal_orthogonal K) p.1.property
    have he : Kᗮ.orthogonalProjectionOnto (add p) = p.2 := by
      simp [add, Kᗮ.orthogonalProjectionOnto_eq_zero_iff.mpr hp]
    simp only [Function.comp_apply, gaussianDivergence, verticalField_fderiv K (hD _),
      traceCLM_apply, he, verticalField, add]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem horizontalField_contDiff (K : Submodule ℝ E) {X : E → E}
    (hX : ContDiff ℝ 1 X) (y : Kᗮ) : ContDiff ℝ 1 (horizontalField K X y) := by
  exact K.orthogonalProjectionOnto.contDiff.comp (hX.comp (K.subtypeL.contDiff.add contDiff_const))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem verticalField_contDiff (K : Submodule ℝ E) {X : E → E}
    (hX : ContDiff ℝ 1 X) (x : K) : ContDiff ℝ 1 (verticalField K X x) := by
  exact Kᗮ.orthogonalProjectionOnto.contDiff.comp
    (hX.comp (contDiff_const.add Kᗮ.subtypeL.contDiff))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem horizontalField_compact (K : Submodule ℝ E) {X : E → E}
    (hc : HasCompactSupport X) (y : Kᗮ) : HasCompactSupport (horizontalField K X y) := by
  have he : Isometry (fun x : K ↦ (x : E) + (y : E)) :=
    (isometry_add_right (y : E)).comp K.subtypeₗᵢ.isometry
  exact (hc.comp_isClosedEmbedding he.isClosedEmbedding).comp_left
    (K.orthogonalProjectionOnto.map_zero)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem verticalField_compact (K : Submodule ℝ E) {X : E → E}
    (hc : HasCompactSupport X) (x : K) : HasCompactSupport (verticalField K X x) := by
  have he : Isometry (fun y : Kᗮ ↦ (x : E) + (y : E)) :=
    (isometry_add_left (x : E)).comp Kᗮ.subtypeₗᵢ.isometry
  exact (hc.comp_isClosedEmbedding he.isClosedEmbedding).comp_left
    (Kᗮ.orthogonalProjectionOnto.map_zero)

private theorem ofReal_integral_gaussianDivergence_indicator_le {S : Set E} (hS : MeasurableSet S)
    {X : E → E} (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) (hX1 : ∀ z, ‖X z‖ ≤ 1) :
    ENNReal.ofReal (∫ z, gaussianDivergence X z * S.indicator 1 z ∂stdGaussian E) ≤
      gaussianPerimeter S := by
  rw [integral_gaussianDivergence_mul_eq, gaussianPerimeter_def, weightedPerimeter_def]
  exact ofReal_integral_le_weightedVariation_of_contDiff contDiff_gaussianWeight
    (locallyIntegrableOn_indicator_const hS.nullMeasurableSet 1) hX hc (by simp) hX1

private theorem gaussianDivergence_measurable {X : E → E} (hX : ContDiff ℝ 1 X) :
    Measurable (gaussianDivergence X) := by
  have hT : Continuous (fun z ↦ traceCLM ℝ E (fderiv ℝ X z)) :=
    (traceCLM ℝ E).continuous.comp (hX.continuous_fderiv one_ne_zero)
  have hm := (hT.sub (continuous_id.inner hX.continuous)).measurable
  convert hm using 1
  funext z
  simp [gaussianDivergence, Pi.sub_apply, traceCLM_apply]

private theorem gaussianPerimeter_preimage_orthogonalProjectionOnto_le
    (K : Submodule ℝ E) {S : Set K} (hS : MeasurableSet S) :
    gaussianPerimeter (K.orthogonalProjectionOnto ⁻¹' S) ≤ gaussianPerimeter S := by
  by_cases htop : gaussianPerimeter S = ⊤
  · exact htop ▸ le_top
  rw [gaussianPerimeter_def, weightedPerimeter_def, weightedVariation_def]
  refine iSup₂_le fun X hX1 ↦ ?_
  have hX : ContDiff ℝ 1 X := X.contDiff.of_le (by simp)
  let A := K.orthogonalProjectionOnto ⁻¹' S
  let add (p : K × Kᗮ) : E := (p.1 : E) + p.2
  let u := S.indicator (1 : K → ℝ)
  let H (p : K × Kᗮ) := gaussianDivergence (horizontalField K X p.2) p.1 * u p.1
  let V (p : K × Kᗮ) := gaussianDivergence (verticalField K X p.1) p.2 * u p.1
  have hXc := X.hasCompactSupport
  have hpre (p : K × Kᗮ) : K.orthogonalProjectionOnto (add p) = p.1 := by
    simp [add, K.orthogonalProjectionOnto_eq_zero_iff.mpr p.2.property]
  have hIndicator (p : K × Kᗮ) : A.indicator (1 : E → ℝ) (add p) = u p.1 := by
    have hp : add p ∈ A ↔ p.1 ∈ S := by
      change K.orthogonalProjectionOnto (add p) ∈ S ↔ p.1 ∈ S
      rw [hpre]
    by_cases hs : p.1 ∈ S <;> simp [u, hs, hp]
  have hInt₁ : Integrable H ((stdGaussian K).prod (stdGaussian Kᗮ)) := by
    have hi := (integrable_gaussianDivergence_slices K hX hXc).1.indicator
      (hS.preimage measurable_fst)
    refine hi.congr (.of_forall fun p ↦ ?_)
    by_cases hp : p.1 ∈ S <;> simp [H, u, Set.indicator, hp]
  have hInt₂ : Integrable V ((stdGaussian K).prod (stdGaussian Kᗮ)) := by
    have hi := (integrable_gaussianDivergence_slices K hX hXc).2.indicator
      (hS.preimage measurable_fst)
    refine hi.congr (.of_forall fun p ↦ ?_)
    by_cases hp : p.1 ∈ S <;> simp [V, u, Set.indicator, hp]
  have hd : (∫ z, (TestFunction.divergenceCLM X z - fderiv ℝ (gaussianWeight E) z (X z)) *
        Real.exp (-gaussianWeight E z) * A.indicator 1 z) =
      ∫ z, gaussianDivergence X z * A.indicator 1 z ∂stdGaussian E := by
    simp only [TestFunction.divergenceCLM_apply]
    exact (integral_gaussianDivergence_mul_eq _).symm
  have hI : Measurable (fun z ↦ gaussianDivergence X z * A.indicator 1 z) :=
    (gaussianDivergence_measurable hX).mul (measurable_const.indicator
      (hS.preimage K.orthogonalProjectionOnto.continuous.measurable))
  rw [hd, ← K.map_add_prod_stdGaussian, integral_map (by fun_prop) hI.aestronglyMeasurable]
  have hsplit :
      (fun p : K × Kᗮ ↦ gaussianDivergence X (add p) * A.indicator 1 (add p)) =
        (fun p ↦ H p + V p) := by
    funext p
    rw [hIndicator, gaussianDivergence_orthogonal_split K (hX.differentiable one_ne_zero _)]
    exact add_mul _ _ _
  rw [hsplit, integral_add hInt₁ hInt₂, integral_prod_symm H hInt₁, integral_prod V hInt₂]
  have hzero (x : K) : (∫ y, V (x, y) ∂stdGaussian Kᗮ) = 0 := by
    dsimp only [V]
    rw [integral_mul_const, integral_gaussianDivergence_eq_zero (verticalField_contDiff K hX x)
      (verticalField_compact K hXc x), zero_mul]
  simp only [hzero, integral_zero, add_zero]
  apply (ENNReal.ofReal_le_iff_le_toReal htop).2
  calc
    (∫ y, ∫ x, H (x, y) ∂stdGaussian K ∂stdGaussian Kᗮ) ≤
        ∫ _y : Kᗮ, (gaussianPerimeter S).toReal ∂stdGaussian Kᗮ := by
      refine integral_mono hInt₁.integral_prod_right (integrable_const _) fun y ↦ ?_
      exact (ENNReal.ofReal_le_iff_le_toReal htop).1 <|
        ofReal_integral_gaussianDivergence_indicator_le hS
          (horizontalField_contDiff K hX y) (horizontalField_compact K hXc y)
          (fun x ↦ (K.norm_orthogonalProjectionOnto_apply_le _).trans (hX1 (add (x, y))))
    _ = _ := by simp

private noncomputable def liftedField (K : Submodule ℝ E) (X : K → K) (χ : Kᗮ → ℝ)
    (z : E) : E := χ (Kᗮ.orthogonalProjectionOnto z) • (X (K.orthogonalProjectionOnto z) : E)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem liftedField_contDiff (K : Submodule ℝ E) {X : K → K} {χ : Kᗮ → ℝ}
    (hX : ContDiff ℝ 1 X) (hχ : ContDiff ℝ 1 χ) :
    ContDiff ℝ 1 (liftedField K X χ) :=
  (hχ.comp Kᗮ.orthogonalProjectionOnto.contDiff).smul
    (K.subtypeL.contDiff.comp (hX.comp K.orthogonalProjectionOnto.contDiff))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem liftedField_compact (K : Submodule ℝ E) {X : K → K} {χ : Kᗮ → ℝ}
    (hX : HasCompactSupport X) (hχ : HasCompactSupport χ) :
    HasCompactSupport (liftedField K X χ) := by
  let e := (K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal).toContinuousLinearEquiv
  refine IsCompact.of_isClosed_subset ((hX.isCompact.prod hχ.isCompact).image e.continuous)
    isClosed_closure ?_
  refine closure_minimal (fun z hz ↦ ?_) ?_
  · obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective z
    have he : e (x, y) = (x : E) + y := rfl
    have hx := (K.orthogonalProjectionOnto_eq_zero_iff.mpr y.property)
    have hy := (Kᗮ.orthogonalProjectionOnto_eq_zero_iff.mpr
      ((Submodule.le_orthogonal_orthogonal K) x.property))
    refine ⟨(x,y), ⟨subset_closure ?_, subset_closure ?_⟩, rfl⟩
    · intro hx0
      apply hz
      simp [he, liftedField, hx, hy, hx0]
    · intro hy0
      apply hz
      simp [he, liftedField, hx, hy, hy0]
  · exact ((hX.isCompact.prod hχ.isCompact).image e.continuous).isClosed

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gaussianDivergence_const_smul {X : E → E}
    {z : E} (hX : DifferentiableAt ℝ X z) (c : ℝ) :
    gaussianDivergence (fun w ↦ c • X w) z = c * gaussianDivergence X z := by
  have hd := fderiv_const_smul hX c
  rw [gaussianDivergence, show fderiv ℝ (fun w ↦ c • X w) z = _ from hd]
  simp [gaussianDivergence, real_inner_smul_right, mul_sub]

private theorem integral_gaussianDivergence_liftedField (K : Submodule ℝ E) {S : Set K}
    (hS : MeasurableSet S) {X : K → K} {χ : Kᗮ → ℝ}
    (hX : ContDiff ℝ 1 X) (hχ : ContDiff ℝ 1 χ) :
    (∫ z, gaussianDivergence (liftedField K X χ) z *
      (K.orthogonalProjectionOnto ⁻¹' S).indicator 1 z ∂stdGaussian E) =
      (∫ x, gaussianDivergence X x * S.indicator 1 x ∂stdGaussian K) *
        ∫ y, χ y ∂stdGaussian Kᗮ := by
  have hY := liftedField_contDiff K hX hχ
  have hI : Measurable (fun z ↦ gaussianDivergence (liftedField K X χ) z *
      (K.orthogonalProjectionOnto ⁻¹' S).indicator 1 z) :=
    (gaussianDivergence_measurable hY).mul (measurable_const.indicator
      (hS.preimage K.orthogonalProjectionOnto.continuous.measurable))
  rw [← K.map_add_prod_stdGaussian, integral_map (by fun_prop) hI.aestronglyMeasurable,
    ← integral_prod_mul]
  congr 1
  funext p
  obtain ⟨x,y⟩ := p
  have hx (x : K) (y : Kᗮ) : K.orthogonalProjectionOnto ((x : E) + y) = x := by
    simp [K.orthogonalProjectionOnto_eq_zero_iff.mpr y.property]
  have hy (x : K) (y : Kᗮ) : Kᗮ.orthogonalProjectionOnto ((x : E) + y) = y := by
    simp [Kᗮ.orthogonalProjectionOnto_eq_zero_iff.mpr
      ((Submodule.le_orthogonal_orthogonal K) x.property)]
  have hhor : horizontalField K (liftedField K X χ) y = (fun a ↦ χ y • X a) := by
    funext a
    simp [horizontalField, liftedField, hx, hy]
  have hver : verticalField K (liftedField K X χ) x = 0 := by
    funext b
    simp [verticalField, liftedField, hx, hy,
      Kᗮ.orthogonalProjectionOnto_eq_zero_iff.mpr
        ((Submodule.le_orthogonal_orthogonal K) (X x).property)]
  have hind : (K.orthogonalProjectionOnto ⁻¹' S).indicator (1 : E → ℝ) ((x : E) + y) =
      S.indicator (1 : K → ℝ) x := by
    have hh : (x : E) + y ∈ K.orthogonalProjectionOnto ⁻¹' S ↔ x ∈ S := by
      change K.orthogonalProjectionOnto ((x : E) + y) ∈ S ↔ x ∈ S
      rw [hx]
    by_cases hs : x ∈ S <;> simp [hs, hh]
  dsimp only [Function.comp_apply]
  rw [hind, gaussianDivergence_orthogonal_split K (hY.differentiable one_ne_zero _),
    hhor, hver, gaussianDivergence_const_smul (hX.differentiable one_ne_zero x)]
  simp [gaussianDivergence]
  ring

open Filter
open scoped Topology Filter

private def gaussianCylinderBump (F : Type*) [Zero F] (n : ℕ) : ContDiffBump (0 : F) :=
  ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩

private theorem tendsto_integral_gaussianCylinderBump :
    Tendsto (fun n ↦ ∫ z, gaussianCylinderBump E n z ∂stdGaussian E) atTop (𝓝 1) := by
  have h := tendsto_integral_of_dominated_convergence (μ := stdGaussian E)
    (F := fun n z ↦ gaussianCylinderBump E n z) (f := fun _ ↦ (1 : ℝ))
    (fun _ ↦ 1)
    (fun n ↦ (gaussianCylinderBump E n).continuous.aestronglyMeasurable)
    (integrable_const _)
    (fun n ↦ .of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (gaussianCylinderBump E n).nonneg]
      exact (gaussianCylinderBump E n).le_one)
    (.of_forall fun z ↦ by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
      filter_upwards [eventually_ge_atTop N] with n hn
      symm
      apply (gaussianCylinderBump E n).one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hN.trans ((Nat.cast_le.mpr hn).trans (by dsimp [gaussianCylinderBump]; linarith)))
  simpa using h

private theorem le_gaussianPerimeter_preimage_orthogonalProjectionOnto
    (K : Submodule ℝ E) {S : Set K} (hS : MeasurableSet S) :
    gaussianPerimeter S ≤ gaussianPerimeter (K.orthogonalProjectionOnto ⁻¹' S) := by
  rw [gaussianPerimeter_def, weightedPerimeter_def, weightedVariation_def]
  refine iSup₂_le fun X hX1 ↦ ?_
  have hX : ContDiff ℝ 1 X := X.contDiff.of_le (by simp)
  let a := ∫ z, gaussianDivergence X z * S.indicator 1 z ∂stdGaussian K
  have hd : (∫ z, (TestFunction.divergenceCLM X z -
      fderiv ℝ (gaussianWeight K) z (X z)) * Real.exp (-gaussianWeight K z) *
      S.indicator 1 z) = a := by
    simp only [TestFunction.divergenceCLM_apply, a]
    exact (integral_gaussianDivergence_mul_eq _).symm
  rw [hd]
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal
      (a * ∫ y, gaussianCylinderBump Kᗮ n y ∂stdGaussian Kᗮ)) atTop (𝓝 (ENNReal.ofReal a)) := by
    simpa only [mul_one, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (a * 1)).comp
      (tendsto_const_nhds.mul (tendsto_integral_gaussianCylinderBump (E := Kᗮ)))
  refine le_of_tendsto hlim (.of_forall fun n ↦ ?_)
  let χ := gaussianCylinderBump Kᗮ n
  have hχ : ContDiff ℝ 1 χ := χ.contDiff
  have hXχ (z : E) : ‖liftedField K X χ z‖ ≤ 1 := by
    rw [liftedField, norm_smul, Real.norm_of_nonneg χ.nonneg]
    exact (mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg _)).trans
      (by simpa using hX1 (K.orthogonalProjectionOnto z))
  rw [← integral_gaussianDivergence_liftedField K hS hX hχ]
  exact ofReal_integral_gaussianDivergence_indicator_le
    (hS.preimage K.orthogonalProjectionOnto.continuous.measurable)
    (liftedField_contDiff K hX hχ) (liftedField_compact K X.hasCompactSupport χ.hasCompactSupport)
    hXχ

/-- The Gaussian perimeter of a cylinder equals that of its Lebesgue-measurable base, including
when the perimeter is infinite or the base subspace is zero-dimensional. -/
theorem gaussianPerimeter_preimage_orthogonalProjectionOnto
    (K : Submodule ℝ E) {S : Set K} (hS : NullMeasurableSet S volume) :
    gaussianPerimeter (K.orthogonalProjectionOnto ⁻¹' S) = gaussianPerimeter S := by
  let T := toMeasurable volume S
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have heq : T =ᵐ[(volume : Measure K)] S := hS.toMeasurable_ae_eq
  have hp : MeasurePreserving K.orthogonalProjectionOnto (stdGaussian E) (stdGaussian K) :=
    ⟨K.orthogonalProjectionOnto.continuous.measurable, K.map_orthogonalProjectionOnto_stdGaussian⟩
  have hpre : K.orthogonalProjectionOnto ⁻¹' T =ᵐ[(volume : Measure E)]
      K.orthogonalProjectionOnto ⁻¹' S := by
    apply (TauCeti.Probability.volume_absolutelyContinuous_stdGaussian (E := E)).ae_le
    exact hp.quasiMeasurePreserving.preimage_ae_eq
      ((TauCeti.Probability.stdGaussian_absolutelyContinuous_volume (E := K)).ae_le heq)
  rw [← gaussianPerimeter_congr_ae hpre, ← gaussianPerimeter_congr_ae heq]
  exact le_antisymm (gaussianPerimeter_preimage_orthogonalProjectionOnto_le K hT)
    (le_gaussianPerimeter_preimage_orthogonalProjectionOnto K hT)

end TauCeti
