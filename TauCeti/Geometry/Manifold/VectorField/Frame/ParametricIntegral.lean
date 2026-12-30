/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Manifold.VectorField.Frame.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Geometry.Manifold.VectorField.Frame.Bound

/-!
# Differentiation under the integral sign along a frame

Let `M` be a boundaryless manifold with a finite smooth global frame `V`, let `(Z, μ)` be a measure
space, and let `f z : M → F` be a family of smooth functions, measurable in `z : Z`. If every
iterated frame derivative `L_w (f z)` (`TauCeti.frameDerivWord`) is, near every point of `M`,
dominated by a `μ`-integrable function of `z`, then `x ↦ ∫ z, f z x ∂μ` is smooth and
`L_w (∫ z, f z ∂μ) = ∫ z, L_w (f z) ∂μ` for every word `w`.

The parameter space `Z` is an arbitrary measure space, and the integrand need not be continuous in
the parameter. On a Lie group this applies to the invariant vector fields of a basis of the Lie
algebra. An example is the convolution with a function that is only measurable.

## Main results

* `IsLocalFrameOn.contMDiff_integral_of_dominated`: the integral is smooth.
* `IsLocalFrameOn.frameDerivWord_integral_of_dominated`: its iterated frame derivatives.
* `TauCeti.aestronglyMeasurable_frameDerivWord`: the iterated derivatives of `f z` are measurable
  in `z`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} [Finite ι] {V : ι → Π x : M, TangentSpace I x}
  {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {f : Z → M → F}

/-- In the chart at `x₀`, the integral of a family with dominated first frame derivatives is
differentiable at the centre of the chart, and its derivative is the integral of the derivatives. -/
private theorem hasFDerivAt_integral_comp_extChartAt_symm (hV : IsLocalFrameOn I E ∞ V univ)
    (hf : ∀ᵐ z ∂μ, MDifferentiable I 𝓘(ℝ, F) (f z)) (hi : ∀ x, Integrable (fun z ↦ f z x) μ)
    (x₀ : M) (hm : ∀ j, AEStronglyMeasurable (fun z ↦ frameDeriv I V j (f z) x₀) μ)
    (hb : ∀ j, ∃ b : Z → ℝ, Integrable b μ ∧
      ∃ u ∈ 𝓝 x₀, ∀ᵐ z ∂μ, ∀ x ∈ u, ‖frameDeriv I V j (f z) x‖ ≤ b z) :
    Integrable (fun z ↦ fderiv ℝ (f z ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x₀)) μ ∧
      HasFDerivAt (fun y ↦ ∫ z, f z ((extChartAt I x₀).symm y) ∂μ)
        (∫ z, fderiv ℝ (f z ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x₀) ∂μ)
        (extChartAt I x₀ x₀) := by
  have := Fintype.ofFinite ι
  obtain ⟨A, hA, hfA⟩ := hV.exists_fderiv_comp_extChartAt_symm_eq_sum (F := F) x₀
  simp only [preimage_univ, inter_univ] at hA hfA
  choose b hbi u hu hbu using hb
  let ψ := extChartAt I x₀
  have hT : ψ.target ∈ 𝓝 (ψ x₀) := extChartAt_target_mem_nhds x₀
  have hx₀ : ψ.symm (ψ x₀) = x₀ := extChartAt_to_inv x₀
  -- Near the centre the coefficients `A j` are bounded and the frame derivatives are dominated.
  let s := {y | y ∈ ψ.target ∧ ∀ j, ψ.symm y ∈ u j ∧ ‖A j y‖ < ‖A j (ψ x₀)‖ + 1}
  have hs : s ∈ 𝓝 (ψ x₀) := Filter.Eventually.and hT <| eventually_all.2 fun j ↦
    Filter.Eventually.and
      ((continuousAt_extChartAt_symm x₀).preimage_mem_nhds (hx₀.symm ▸ hu j)) <|
      ((hA j).continuousOn.continuousAt hT).norm.eventually_lt_const (lt_add_one _)
  have hm' : AEStronglyMeasurable (fun z ↦ fderiv ℝ (f z ∘ ψ.symm) (ψ x₀)) μ := by
    refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (StrongDual.smulRightL ℝ E F (A j (ψ x₀))).continuous.comp_aestronglyMeasurable
        (hm j)).congr ?_
    filter_upwards [hf] with z hz
    rw [hfA _ _ (mem_of_mem_nhds hT) (hz _), hx₀]
    simp only [StrongDual.smulRightL, ContinuousLinearMap.smulRightL_apply_apply]
  have hbound : ∀ᵐ z ∂μ, ∀ y ∈ s,
      ‖fderiv ℝ (f z ∘ ψ.symm) y‖ ≤ ∑ j, (‖A j (ψ x₀)‖ + 1) * b j z := by
    filter_upwards [hf, ae_all_iff.2 hbu] with z hz hbz y hy
    rw [hfA _ _ hy.1 (hz _)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul (hy.2 j).2.le (hbz j _ (hy.2 j).1) (norm_nonneg _) (by positivity)
  have hbi' : Integrable (fun z ↦ ∑ j, (‖A j (ψ x₀)‖ + 1) * b j z) μ :=
    integrable_finsetSum _ fun j _ ↦ (hbi j).const_mul _
  refine ⟨hbi'.mono' hm' (hbound.mono fun z hz ↦ hz _ (mem_of_mem_nhds hs)),
    hasFDerivAt_integral_of_dominated_of_fderiv_le hs
      (.of_forall fun y ↦ (hi _).aestronglyMeasurable) (hi _) hm' hbound hbi' ?_⟩
  filter_upwards [hf] with z hz y hy
  exact ((hz _).comp y (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds hy.1)).mdifferentiableAt
      (by simp))).differentiableAt.hasFDerivAt

/-- One derivative under the integral sign, for a family with dominated first frame derivatives. -/
private theorem mdifferentiable_integral_and_frameDeriv (hV : IsLocalFrameOn I E ∞ V univ)
    (hf : ∀ᵐ z ∂μ, MDifferentiable I 𝓘(ℝ, F) (f z)) (hi : ∀ x, Integrable (fun z ↦ f z x) μ)
    (hm : ∀ j x, AEStronglyMeasurable (fun z ↦ frameDeriv I V j (f z) x) μ)
    (hb : ∀ j x₀, ∃ b : Z → ℝ, Integrable b μ ∧
      ∃ u ∈ 𝓝 x₀, ∀ᵐ z ∂μ, ∀ x ∈ u, ‖frameDeriv I V j (f z) x‖ ≤ b z) :
    MDifferentiable I 𝓘(ℝ, F) (fun x ↦ ∫ z, f z x ∂μ) ∧
      ∀ j, frameDeriv I V j (fun x ↦ ∫ z, f z x ∂μ) = fun x ↦ ∫ z, frameDeriv I V j (f z) x ∂μ := by
  have hd : MDifferentiable I 𝓘(ℝ, F) (fun x ↦ ∫ z, f z x ∂μ) := fun x₀ ↦ by
    refine ((hasFDerivAt_integral_comp_extChartAt_symm hV hf hi x₀ (hm · x₀)
      (hb · x₀)).2.differentiableAt.mdifferentiableAt.comp x₀
        ((contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := I) x₀] with x hx
    simp only [comp_apply, (extChartAt I x₀).left_inv hx]
  refine ⟨hd, fun j ↦ funext fun x₀ ↦ ?_⟩
  obtain ⟨hint, hD⟩ := hasFDerivAt_integral_comp_extChartAt_symm hV hf hi x₀ (hm · x₀) (hb · x₀)
  have hj {g : M → F} (hg : MDifferentiable I 𝓘(ℝ, F) g) :=
    fderiv_comp_extChartAt_symm_mpullback_eq_frameDeriv V j (mem_extChartAt_target x₀) (hg _)
  simp only [extChartAt_to_inv] at hj
  rw [← hj hd]
  refine (congrArg (fun L : E →L[ℝ] F ↦ L _) hD.fderiv).trans <|
    (ContinuousLinearMap.integral_apply hint _).trans <| integral_congr_ae ?_
  filter_upwards [hf] with z hz using hj hz

section Smooth

omit [Finite ι] in
/-- The derivative at `x` along a vector field of a family of functions, differentiable in `x` and
measurable in the parameter, is measurable in the parameter. -/
private theorem aestronglyMeasurable_frameDeriv (hf : ∀ᵐ z ∂μ, MDifferentiable I 𝓘(ℝ, F) (f z))
    (hm : ∀ x, AEStronglyMeasurable (fun z ↦ f z x) μ) (j : ι) (x : M) :
    AEStronglyMeasurable (fun z ↦ frameDeriv I V j (f z) x) μ := by
  let ψ := extChartAt I x
  let v : E := VectorField.mpullback 𝓘(ℝ, E) I ψ.symm (V j) (ψ x)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) z ↦ (n : ℝ) • (f z (ψ.symm (ψ x + (n : ℝ)⁻¹ • v)) - f z (ψ.symm (ψ x))))
    (fun n ↦ ((hm _).sub (hm _)).const_smul _) ?_
  filter_upwards [hf] with z hz
  have h := fderiv_comp_extChartAt_symm_mpullback_eq_frameDeriv V j (mem_extChartAt_target x)
    (hz _)
  rw [extChartAt_to_inv] at h
  have hd : DifferentiableAt ℝ (f z ∘ ψ.symm) (ψ x) :=
    ((hz _).comp _ (((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      (extChartAt_target_mem_nhds x)).mdifferentiableAt (by simp))).differentiableAt
  rw [← h]
  exact hd.hasFDerivAt.lim v (by simpa using tendsto_natCast_atTop_atTop)

omit [Finite ι] in
/-- If the functions `f z` are smooth and `f z x` is measurable in `z` for every `x`, then the
iterated derivatives of `f z` along smooth vector fields are measurable in `z`. -/
theorem aestronglyMeasurable_frameDerivWord
    (hV : ∀ j, ContMDiff I I.tangent ∞ (fun x ↦ (V j x : TangentBundle I M)))
    (hf : ∀ᵐ z ∂μ, ContMDiff I 𝓘(ℝ, F) ∞ (f z)) (hm : ∀ x, AEStronglyMeasurable (fun z ↦ f z x) μ)
    (w : List ι) (x : M) : AEStronglyMeasurable (fun z ↦ frameDerivWord I V w (f z) x) μ := by
  induction w generalizing x with
  | nil => simpa using hm x
  | cons j w ih =>
    simpa only [frameDerivWord_cons] using aestronglyMeasurable_frameDeriv
      (hf.mono fun z hz ↦ (hz.frameDerivWord hV w).mdifferentiable (by simp)) ih j x

variable (hV : IsLocalFrameOn I E ∞ V univ) (hf : ∀ᵐ z ∂μ, ContMDiff I 𝓘(ℝ, F) ∞ (f z))
  (hm : ∀ x, AEStronglyMeasurable (fun z ↦ f z x) μ)
  (hb : ∀ w x₀, ∃ b : Z → ℝ, Integrable b μ ∧
    ∃ u ∈ 𝓝 x₀, ∀ᵐ z ∂μ, ∀ x ∈ u, ‖frameDerivWord I V w (f z) x‖ ≤ b z)
include hV hf hm hb

/-- The first derivatives of the integrals of the iterated frame derivatives. -/
private theorem mdifferentiable_integral_frameDerivWord (w : List ι) :
    MDifferentiable I 𝓘(ℝ, F) (fun x ↦ ∫ z, frameDerivWord I V w (f z) x ∂μ) ∧
      ∀ j, frameDeriv I V j (fun x ↦ ∫ z, frameDerivWord I V w (f z) x ∂μ) =
        fun x ↦ ∫ z, frameDerivWord I V (j :: w) (f z) x ∂μ := by
  have hV' (j : ι) := contMDiffOn_univ.1 (hV.contMDiffOn j)
  have hm' := aestronglyMeasurable_frameDerivWord hV' hf hm
  simp only [frameDerivWord_cons]
  refine mdifferentiable_integral_and_frameDeriv hV
    (hf.mono fun z hz ↦ (hz.frameDerivWord hV' w).mdifferentiable (by simp)) (fun x ↦ ?_)
    (fun j x ↦ by simpa using hm' (j :: w) x) (fun j x ↦ by simpa using hb (j :: w) x)
  obtain ⟨b, hbi, u, hu, hbu⟩ := hb w x
  exact hbi.mono' (hm' w x) (hbu.mono fun z hz ↦ hz x (mem_of_mem_nhds hu))

/-- **Differentiation under the integral sign along a frame.** If the functions `f z` are smooth,
`f z x` is measurable in `z`, and the iterated frame derivatives of `f z` are dominated by
integrable functions of `z`, locally uniformly on the manifold, then `x ↦ ∫ z, f z x ∂μ` is
smooth. -/
theorem _root_.IsLocalFrameOn.contMDiff_integral_of_dominated :
    ContMDiff I 𝓘(ℝ, F) ∞ fun x ↦ ∫ z, f z x ∂μ := by
  have h (n : ℕ) : ∀ w, ContMDiff I 𝓘(ℝ, F) n fun x ↦ ∫ z, frameDerivWord I V w (f z) x ∂μ := by
    induction n with
    | zero =>
      exact fun w ↦ contMDiff_zero_iff.2
        (mdifferentiable_integral_frameDerivWord hV hf hm hb w).1.continuous
    | succ n ih =>
      intro w
      obtain ⟨hd, hj⟩ := mdifferentiable_integral_frameDerivWord hV hf hm hb w
      exact_mod_cast hV.contMDiff_add_one_of_frameDeriv hd fun j ↦ hj j ▸ ih (j :: w)
  exact contMDiff_infty.2 fun n ↦ by simpa using h n []

/-- **Iterated frame derivatives of an integral**, under the hypotheses of
`IsLocalFrameOn.contMDiff_integral_of_dominated`: `L_w (∫ z, f z ∂μ) = ∫ z, L_w (f z) ∂μ`. -/
theorem _root_.IsLocalFrameOn.frameDerivWord_integral_of_dominated (w : List ι) :
    frameDerivWord I V w (fun x ↦ ∫ z, f z x ∂μ) =
      fun x ↦ ∫ z, frameDerivWord I V w (f z) x ∂μ := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [frameDerivWord_cons, ih, (mdifferentiable_integral_frameDerivWord hV hf hm hb w).2]

end Smooth

end TauCeti
