/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Distributions.Gaussian.NullSets
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Exhaustion
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.BoundedVariation.Weighted.Gaussian.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.BoundedVariation.Weighted.Isometry
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.InnerProductSpace.Trace.Projection
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Gaussian perimeter of cylinders

Taking the inverse image of a Lebesgue-measurable set under orthogonal projection preserves
Gaussian perimeter. The ambient Gaussian splits along the subspace and its orthogonal complement.
Integrating the transverse divergence on each slice gives the upper bound, and compactly
supported cutoffs on the complement give the reverse bound
(`Submodule.gaussianPerimeter_preimage_orthogonalProjectionOnto`). The same holds for the preimage
under the adjoint of a linear isometric embedding, the cylinder over the embedded set
(`LinearIsometry.gaussianPerimeter_preimage_adjoint`).

This identity is used for cylindrical Gaussian clusters in Emanuel Milman and Joe Neeman,
*The Gaussian double-bubble and multi-bubble conjectures*, Annals of Mathematics **195** (2022),
§2.1 and §3.1. See [arXiv:1805.10961](https://arxiv.org/abs/1805.10961).
-/

public section

open LinearMap
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Splitting along `K × Kᗮ` -/

private theorem indicator_preimage_orthogonalProjectionOnto_coe_add (K : Submodule ℝ E)
    (S : Set K) (x : K) (y : Kᗮ) :
    (K.orthogonalProjectionOnto ⁻¹' S).indicator (1 : E → ℝ) ((x : E) + y) =
      S.indicator 1 x := by
  by_cases hx : x ∈ S <;> simp [hx, K.orthogonalProjectionOnto_coe_add]

private noncomputable def horizontalField (K : Submodule ℝ E) (X : E → E)
    (y : Kᗮ) (x : K) : K := K.orthogonalProjectionOnto (X ((x : E) + y))

private noncomputable def verticalField (K : Submodule ℝ E) (X : E → E)
    (x : K) (y : Kᗮ) : Kᗮ := Kᗮ.orthogonalProjectionOnto (X ((x : E) + y))

private theorem horizontalField_fderiv (K : Submodule ℝ E) {X : E → E}
    {x : K} {y : Kᗮ} (hX : DifferentiableAt ℝ X ((x : E) + y)) :
    fderiv ℝ (horizontalField K X y) x =
      K.orthogonalProjectionOnto.comp ((fderiv ℝ X ((x : E) + y)).comp K.subtypeL) :=
  (K.orthogonalProjectionOnto.hasFDerivAt.comp x
    (hX.hasFDerivAt.comp x (K.subtypeL.hasFDerivAt.add_const (y : E)))).fderiv

private theorem verticalField_fderiv (K : Submodule ℝ E) {X : E → E}
    {x : K} {y : Kᗮ} (hX : DifferentiableAt ℝ X ((x : E) + y)) :
    fderiv ℝ (verticalField K X x) y =
      Kᗮ.orthogonalProjectionOnto.comp ((fderiv ℝ X ((x : E) + y)).comp Kᗮ.subtypeL) :=
  (Kᗮ.orthogonalProjectionOnto.hasFDerivAt.comp y
    (hX.hasFDerivAt.comp y (Kᗮ.subtypeL.hasFDerivAt.const_add (x : E)))).fderiv

private theorem gaussianDivergence_orthogonal_split
    (K : Submodule ℝ E) {X : E → E} {x : K} {y : Kᗮ}
    (hX : DifferentiableAt ℝ X ((x : E) + y)) :
    gaussianDivergence X ((x : E) + y) =
      gaussianDivergence (horizontalField K X y) x +
      gaussianDivergence (verticalField K X x) y := by
  rw [gaussianDivergence_def, gaussianDivergence_def, gaussianDivergence_def,
    trace_eq_trace_orthogonalProjectionOnto_comp_comp_subtype_add_orthogonal _ K,
    horizontalField_fderiv K hX, verticalField_fderiv K hX, inner_add_left]
  unfold horizontalField verticalField
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  simp only [ContinuousLinearMap.toLinearMap_comp, Submodule.toLinearMap_subtypeL]
  ring

open _root_.MeasureTheory ProbabilityTheory Set TopologicalSpace

private theorem compactSupport_fderiv_trace_part (K : Submodule ℝ E)
    {X : E → E} (hc : HasCompactSupport X) :
    HasCompactSupport (fun z ↦ traceCLM ℝ K
      (K.orthogonalProjectionOnto.comp ((fderiv ℝ X z).comp K.subtypeL))) := by
  let g (B : E →L[ℝ] E) := traceCLM ℝ K
    (K.orthogonalProjectionOnto.comp (B.comp K.subtypeL))
  exact (hc.fderiv (𝕜 := ℝ)).comp_left (g := g) (by simp [g])

private theorem compactSupport_inner_part (K : Submodule ℝ E)
    {X : E → E} (hc : HasCompactSupport X) :
    HasCompactSupport
      (fun z ↦ ⟪K.orthogonalProjectionOnto z, K.orthogonalProjectionOnto (X z)⟫) := by
  refine hc.mono ?_
  intro z hz
  by_contra hzX
  apply hz
  simp [show X z = 0 by simpa [Function.mem_support] using hzX]

private theorem continuous_fderiv_trace_part (K : Submodule ℝ E)
    {X : E → E} (hX : ContDiff ℝ 1 X) :
    Continuous (fun z ↦ traceCLM ℝ K
      (K.orthogonalProjectionOnto.comp ((fderiv ℝ X z).comp K.subtypeL))) := by
  have _hD := hX.continuous_fderiv one_ne_zero
  fun_prop

private theorem horizontalField_contDiff (K : Submodule ℝ E) {X : E → E}
    (hX : ContDiff ℝ 1 X) (y : Kᗮ) : ContDiff ℝ 1 (horizontalField K X y) := by
  exact K.orthogonalProjectionOnto.contDiff.comp (hX.comp (K.subtypeL.contDiff.add contDiff_const))

private theorem verticalField_contDiff (K : Submodule ℝ E) {X : E → E}
    (hX : ContDiff ℝ 1 X) (x : K) : ContDiff ℝ 1 (verticalField K X x) := by
  exact Kᗮ.orthogonalProjectionOnto.contDiff.comp
    (hX.comp (contDiff_const.add Kᗮ.subtypeL.contDiff))

private theorem horizontalField_compact (K : Submodule ℝ E) {X : E → E}
    (hc : HasCompactSupport X) (y : Kᗮ) : HasCompactSupport (horizontalField K X y) := by
  have he : Isometry (fun x : K ↦ (x : E) + (y : E)) :=
    (isometry_add_right (y : E)).comp K.subtypeₗᵢ.isometry
  exact (hc.comp_isClosedEmbedding he.isClosedEmbedding).comp_left
    (K.orthogonalProjectionOnto.map_zero)

private theorem verticalField_compact (K : Submodule ℝ E) {X : E → E}
    (hc : HasCompactSupport X) (x : K) : HasCompactSupport (verticalField K X x) := by
  have he : Isometry (fun y : Kᗮ ↦ (x : E) + (y : E)) :=
    (isometry_add_left (x : E)).comp Kᗮ.subtypeₗᵢ.isometry
  exact (hc.comp_isClosedEmbedding he.isClosedEmbedding).comp_left
    (Kᗮ.orthogonalProjectionOnto.map_zero)

variable [MeasurableSpace E] [BorelSpace E]

private theorem integrable_gaussianDivergence_orthogonal_part (K : Submodule ℝ E)
    {X : E → E} (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    Integrable (fun z ↦ traceCLM ℝ K
      (K.orthogonalProjectionOnto.comp ((fderiv ℝ X z).comp K.subtypeL)) -
        ⟪K.orthogonalProjectionOnto z, K.orthogonalProjectionOnto (X z)⟫) (stdGaussian E) := by
  refine ((continuous_fderiv_trace_part K hX).sub ?_).integrable_of_hasCompactSupport
    ((compactSupport_fderiv_trace_part K hc).sub (compactSupport_inner_part K hc))
  exact K.orthogonalProjectionOnto.continuous.inner
    (K.orthogonalProjectionOnto.continuous.comp hX.continuous)

/-- The horizontal and vertical Gaussian divergences of the slices of `X`, restricted to the
cylinder over `S`, are integrable on `K × Kᗮ`. -/
private theorem integrable_gaussianDivergence_slices (K : Submodule ℝ E) {S : Set K}
    (hS : MeasurableSet S) {X : E → E} (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    Integrable (fun p : K × Kᗮ ↦ gaussianDivergence (horizontalField K X p.2) p.1 *
        S.indicator 1 p.1) ((stdGaussian K).prod (stdGaussian Kᗮ)) ∧
    Integrable (fun p : K × Kᗮ ↦ gaussianDivergence (verticalField K X p.1) p.2 *
        S.indicator 1 p.1) ((stdGaussian K).prod (stdGaussian Kᗮ)) := by
  have hAdd : MeasurePreserving (fun p : K × Kᗮ ↦ (p.1 : E) + p.2)
      ((stdGaussian K).prod (stdGaussian Kᗮ)) (stdGaussian E) :=
    ⟨by fun_prop, K.map_add_prod_stdGaussian⟩
  have hD := hX.differentiable one_ne_zero
  have hmul {f : K × Kᗮ → ℝ} (hf : Integrable f ((stdGaussian K).prod (stdGaussian Kᗮ))) :
      Integrable (fun p ↦ f p * S.indicator 1 p.1) ((stdGaussian K).prod (stdGaussian Kᗮ)) :=
    (hf.indicator (hS.preimage measurable_fst)).congr
      (.of_forall fun p ↦ by by_cases hp : p.1 ∈ S <;> simp [Set.indicator, hp])
  constructor
  · refine hmul <| (hAdd.integrable_comp_of_integrable
      (integrable_gaussianDivergence_orthogonal_part K hX hc)).congr (.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, gaussianDivergence_def, horizontalField_fderiv K (hD _),
      traceCLM_apply, K.orthogonalProjectionOnto_coe_add, horizontalField]
  · refine hmul <| (hAdd.integrable_comp_of_integrable
      (integrable_gaussianDivergence_orthogonal_part Kᗮ hX hc)).congr (.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, gaussianDivergence_def, verticalField_fderiv K (hD _),
      traceCLM_apply, K.orthogonalProjectionOnto_orthogonal_coe_add, verticalField]

private theorem ofReal_integral_gaussianDivergence_indicator_le {S : Set E} (hS : MeasurableSet S)
    {X : E → E} (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) (hX1 : ∀ z, ‖X z‖ ≤ 1) :
    ENNReal.ofReal (∫ z, gaussianDivergence X z * S.indicator 1 z ∂stdGaussian E) ≤
      gaussianPerimeter S := by
  rw [integral_gaussianDivergence_mul_eq, gaussianPerimeter_def, weightedPerimeter_def]
  exact ofReal_integral_le_weightedVariation_of_contDiff contDiff_gaussianWeight
    (locallyIntegrableOn_indicator_const hS.nullMeasurableSet 1) hX hc (by simp) hX1

private theorem measurable_gaussianDivergence_mul_indicator_preimage (K : Submodule ℝ E)
    {S : Set K} (hS : MeasurableSet S) {X : E → E} (hX : ContDiff ℝ 1 X) :
    Measurable (fun z ↦ gaussianDivergence X z *
      (K.orthogonalProjectionOnto ⁻¹' S).indicator 1 z) :=
  (continuous_gaussianDivergence hX).measurable.mul (measurable_const.indicator
    (hS.preimage K.orthogonalProjectionOnto.continuous.measurable))

/-- Integrating over the splitting `E = K ⊕ Kᗮ`, the Gaussian divergence of `X` on the cylinder
over `S` integrates to the average over `y ∈ Kᗮ` of the divergence of its horizontal slice
`horizontalField K X y` on `S`: the vertical slices have compact support, so their Gaussian
divergences integrate to zero. -/
private theorem integral_gaussianDivergence_mul_indicator_preimage (K : Submodule ℝ E)
    {S : Set K} (hS : MeasurableSet S) {X : E → E} (hX : ContDiff ℝ 1 X)
    (hc : HasCompactSupport X) :
    (∫ z, gaussianDivergence X z * (K.orthogonalProjectionOnto ⁻¹' S).indicator 1 z
      ∂stdGaussian E) =
      ∫ y, ∫ x, gaussianDivergence (horizontalField K X y) x * S.indicator 1 x
        ∂stdGaussian K ∂stdGaussian Kᗮ := by
  let H (p : K × Kᗮ) := gaussianDivergence (horizontalField K X p.2) p.1 * S.indicator 1 p.1
  let V (p : K × Kᗮ) := gaussianDivergence (verticalField K X p.1) p.2 * S.indicator 1 p.1
  obtain ⟨hH, hV⟩ := integrable_gaussianDivergence_slices K hS hX hc
  rw [← K.map_add_prod_stdGaussian, integral_map (by fun_prop)
    (measurable_gaussianDivergence_mul_indicator_preimage K hS hX).aestronglyMeasurable]
  have hsplit (p : K × Kᗮ) : gaussianDivergence X ((p.1 : E) + p.2) *
      (K.orthogonalProjectionOnto ⁻¹' S).indicator 1 ((p.1 : E) + p.2) = H p + V p := by
    rw [indicator_preimage_orthogonalProjectionOnto_coe_add,
      gaussianDivergence_orthogonal_split K (hX.differentiable one_ne_zero _), add_mul]
  have hzero (x : K) : (∫ y, V (x, y) ∂stdGaussian Kᗮ) = 0 := by
    dsimp only [V]
    rw [integral_mul_const, integral_gaussianDivergence_eq_zero (verticalField_contDiff K hX x)
      (verticalField_compact K hc x), zero_mul]
  simp only [hsplit]
  rw [integral_add hH hV, integral_prod_symm H hH, integral_prod V hV]
  simp only [hzero, integral_zero, add_zero, H]

private theorem gaussianPerimeter_preimage_orthogonalProjectionOnto_le
    (K : Submodule ℝ E) {S : Set K} (hS : MeasurableSet S) :
    gaussianPerimeter (K.orthogonalProjectionOnto ⁻¹' S) ≤ gaussianPerimeter S := by
  by_cases htop : gaussianPerimeter S = ⊤
  · exact htop ▸ le_top
  rw [gaussianPerimeter_def, weightedPerimeter_def, weightedVariation_def]
  refine iSup₂_le fun X hX1 ↦ ?_
  have hX : ContDiff ℝ 1 X := X.contDiff.of_le (by simp)
  simp only [TestFunction.divergenceCLM_apply]
  rw [← integral_gaussianDivergence_mul_eq,
    integral_gaussianDivergence_mul_indicator_preimage K hS hX X.hasCompactSupport,
    ENNReal.ofReal_le_iff_le_toReal htop]
  -- Each horizontal slice is a `C¹` field on `K` of norm at most `1`.
  calc
    (∫ y, ∫ x, gaussianDivergence (horizontalField K X y) x * S.indicator 1 x
        ∂stdGaussian K ∂stdGaussian Kᗮ) ≤
        ∫ _y : Kᗮ, (gaussianPerimeter S).toReal ∂stdGaussian Kᗮ := by
      refine integral_mono
        ((integrable_gaussianDivergence_slices K hS hX X.hasCompactSupport).1.integral_prod_right)
        (integrable_const _) fun y ↦ ?_
      exact (ENNReal.ofReal_le_iff_le_toReal htop).1 <|
        ofReal_integral_gaussianDivergence_indicator_le hS
          (horizontalField_contDiff K hX y) (horizontalField_compact K X.hasCompactSupport y)
          (fun x ↦ (K.norm_orthogonalProjectionOnto_apply_le _).trans (hX1 _))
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
    refine ⟨(x, y), ⟨subset_closure ?_, subset_closure ?_⟩, rfl⟩ <;> intro h0 <;> apply hz <;>
      simp [e, Submodule.coe_prodEquivOfIsCompl', liftedField, K.orthogonalProjectionOnto_coe_add,
        K.orthogonalProjectionOnto_orthogonal_coe_add, h0]
  · exact ((hX.isCompact.prod hχ.isCompact).image e.continuous).isClosed

private theorem integral_gaussianDivergence_liftedField (K : Submodule ℝ E) {S : Set K}
    (hS : MeasurableSet S) {X : K → K} {χ : Kᗮ → ℝ}
    (hX : ContDiff ℝ 1 X) (hχ : ContDiff ℝ 1 χ) :
    (∫ z, gaussianDivergence (liftedField K X χ) z *
      (K.orthogonalProjectionOnto ⁻¹' S).indicator 1 z ∂stdGaussian E) =
      (∫ x, gaussianDivergence X x * S.indicator 1 x ∂stdGaussian K) *
        ∫ y, χ y ∂stdGaussian Kᗮ := by
  have hY := liftedField_contDiff K hX hχ
  rw [← K.map_add_prod_stdGaussian, integral_map (by fun_prop)
    (measurable_gaussianDivergence_mul_indicator_preimage K hS hY).aestronglyMeasurable,
    ← integral_prod_mul]
  congr 1
  funext p
  obtain ⟨x, y⟩ := p
  have hhor : horizontalField K (liftedField K X χ) y = χ y • X := by
    funext a
    simp [horizontalField, liftedField, K.orthogonalProjectionOnto_coe_add,
      K.orthogonalProjectionOnto_orthogonal_coe_add]
  have hver : verticalField K (liftedField K X χ) x = 0 := by
    funext b
    simp [verticalField, liftedField, K.orthogonalProjectionOnto_coe_add,
      K.orthogonalProjectionOnto_orthogonal_coe_add,
      K.orthogonalProjectionOnto_orthogonal_apply_eq_zero (X x).property]
  dsimp only [Function.comp_apply]
  rw [indicator_preimage_orthogonalProjectionOnto_coe_add,
    gaussianDivergence_orthogonal_split K (hY.differentiable one_ne_zero _),
    hhor, hver, gaussianDivergence_const_smul]
  simp [gaussianDivergence_def]
  ring

open Filter
open scoped Topology Filter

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
    exact (integral_gaussianDivergence_mul_eq _ _).symm
  rw [hd]
  -- Lift `X` to the cylinder with cutoffs `χ n` on `Kᗮ` tending to `1`: the lifted pairings are
  -- `a * ∫ χ n dγ`, bounded by the cylinder's perimeter, and they tend to `a`.
  obtain ⟨_, χ, hχ, hχc, hχ01, _, hχev⟩ :=
    exists_seq_contDiff_cutoff_eventually_eq_one (E := Kᗮ)
  have hχlim : Tendsto (fun n ↦ ∫ y, χ n y ∂stdGaussian Kᗮ) atTop (𝓝 1) := by
    have h := tendsto_integral_of_dominated_convergence (μ := stdGaussian Kᗮ)
      (F := χ) (f := fun _ ↦ (1 : ℝ)) (fun _ ↦ 1)
      (fun n ↦ (hχ n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hχ01 n y).1]
        exact (hχ01 n y).2)
      (.of_forall fun y ↦ tendsto_const_nhds.congr' ((hχev y).mono fun _ he ↦ he.symm))
    simpa using h
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal
      (a * ∫ y, χ n y ∂stdGaussian Kᗮ)) atTop (𝓝 (ENNReal.ofReal a)) := by
    simpa only [mul_one, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (a * 1)).comp
      (tendsto_const_nhds.mul hχlim)
  refine le_of_tendsto hlim (.of_forall fun n ↦ ?_)
  have hsmooth : ContDiff ℝ 1 (χ n) := (hχ n).of_le (by simp)
  have hXχ (z : E) : ‖liftedField K X (χ n) z‖ ≤ 1 := by
    rw [liftedField, norm_smul, Real.norm_of_nonneg (hχ01 n _).1]
    exact (mul_le_mul_of_nonneg_right (hχ01 n _).2 (norm_nonneg _)).trans
      (by simpa using hX1 (K.orthogonalProjectionOnto z))
  rw [← integral_gaussianDivergence_liftedField K hS hX hsmooth]
  exact ofReal_integral_gaussianDivergence_indicator_le
    (hS.preimage K.orthogonalProjectionOnto.continuous.measurable)
    (liftedField_contDiff K hX hsmooth) (liftedField_compact K X.hasCompactSupport (hχc n))
    hXχ

end TauCeti

namespace Submodule

open MeasureTheory ProbabilityTheory TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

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

end Submodule

namespace LinearIsometry

open MeasureTheory TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **The Gaussian perimeter of a cylinder over an isometrically embedded set.** For a linear
isometric embedding `ι : F → E` and a Lebesgue-measurable `S ⊆ F`, the preimage of `S` under the
adjoint of `ι` is the cylinder `ι(S) ⊕ (range ι)ᗮ`, and its Gaussian perimeter in `E` equals that
of `S` in `F`. -/
theorem gaussianPerimeter_preimage_adjoint (ι : F →ₗᵢ[ℝ] E) {S : Set F}
    (hS : NullMeasurableSet S volume) :
    gaussianPerimeter (LinearMap.adjoint ι.toLinearMap ⁻¹' S) = gaussianPerimeter S := by
  set K := LinearMap.range ι.toLinearMap
  set e : F ≃ₗᵢ[ℝ] K := ι.equivRange
  -- `ι*` is the orthogonal projection onto the range of `ι` followed by the inverse of `ι`.
  have hadj (y : E) :
      LinearMap.adjoint ι.toLinearMap y = e.symm (K.orthogonalProjectionOnto y) := by
    refine ext_inner_right ℝ fun x ↦ ?_
    rw [LinearMap.adjoint_inner_left, ← e.inner_map_map, e.apply_symm_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    rfl
  have hpre : LinearMap.adjoint ι.toLinearMap ⁻¹' S = K.orthogonalProjectionOnto ⁻¹' (e '' S) := by
    ext y
    rw [Set.mem_preimage, hadj, e.image_eq_preimage_symm, Set.mem_preimage, Set.mem_preimage]
  have hS' : NullMeasurableSet (e '' S) volume := by
    rw [e.image_eq_preimage_symm]
    exact hS.preimage e.symm.measurePreserving.quasiMeasurePreserving
  rw [hpre, K.gaussianPerimeter_preimage_orthogonalProjectionOnto hS', e.gaussianPerimeter_image]

end LinearIsometry
