/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Manifold.VectorField.Frame.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.VectorField.Frame.Bound

/-!
# Differentiation under the integral sign along a frame

Let `M` be a boundaryless manifold with a finite smooth frame `V` on an open set `U`, let `(Z, μ)`
be a measure space, and let `f z : M → F` be a family of functions, smooth on `U` and measurable in
`z : Z`. If every iterated frame derivative `L_w (f z)` (`TauCeti.frameDerivWord`) is, near every
point of `U`, dominated by a `μ`-integrable function of `z`, then `x ↦ ∫ z, f z x ∂μ` is smooth on
`U` and `L_w (∫ z, f z ∂μ) = ∫ z, L_w (f z) ∂μ` on `U` for every word `w`.

The parameter space `Z` is an arbitrary measure space, and the integrand need not be continuous in
the parameter. On a Lie group this applies to the invariant vector fields of a basis of the Lie
algebra, with `U` the whole group. An example is the convolution with a function that is only
measurable.

## Main results

* `IsLocalFrameOn.mdifferentiableOn_integral_of_dominated`,
  `IsLocalFrameOn.frameDeriv_integral_of_dominated`: one derivative under the integral sign, if only
  the first frame derivatives are dominated.
* `IsLocalFrameOn.contMDiffOn_integral_of_dominated`: the integral is smooth on `U`.
* `IsLocalFrameOn.frameDerivWord_integral_of_dominated`: its iterated frame derivatives.
* `TauCeti.aestronglyMeasurable_frameDeriv`, `TauCeti.aestronglyMeasurable_frameDerivWord`: the
  derivatives of `f z` are measurable in `z`.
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
  {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {f : Z → M → F} {U : Set M}

omit [Finite ι] in
/-- The derivative at `x` along a vector field of a family of functions, differentiable at `x` and
measurable in the parameter near `x`, is measurable in the parameter. -/
theorem aestronglyMeasurable_frameDeriv {x : M}
    (hf : ∀ᵐ z ∂μ, MDifferentiableAt I 𝓘(ℝ, F) (f z) x)
    (hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun z ↦ f z y) μ) (j : ι) :
    AEStronglyMeasurable (fun z ↦ frameDeriv I V j (f z) x) μ := by
  let ψ := extChartAt I x
  -- The pullback of `V j` is typed in `TangentSpace 𝓘(ℝ, E) (ψ x)`, which is `E` by definition. The
  -- ascription to `E` is needed to apply the lemmas on derivatives of functions on `E`.
  let v : E := VectorField.mpullback 𝓘(ℝ, E) I ψ.symm (V j) (ψ x)
  have hx : ψ.symm (ψ x) = x := extChartAt_to_inv x
  have hline : Tendsto (fun s : ℝ ↦ ψ.symm (ψ x + s • v)) (𝓝[≠] 0) (𝓝 x) := by
    have h : ContinuousAt (fun s : ℝ ↦ ψ.symm (ψ x + s • v)) 0 :=
      ContinuousAt.comp (g := ψ.symm)
        (by rw [zero_smul, add_zero]; exact continuousAt_extChartAt_symm x) (by fun_prop)
    simpa [ContinuousAt, hx] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hd : ∀ᵐ z ∂μ, HasLineDerivAt ℝ (f z ∘ ψ.symm) (frameDeriv I V j (f z) x) (ψ x) v := by
    filter_upwards [hf] with z hz
    rw [← hx] at hz
    have h := fderiv_comp_extChartAt_symm_mpullback_eq_frameDeriv V j (mem_extChartAt_target x) hz
    rw [extChartAt_to_inv] at h
    rw [← h]
    exact (hz.comp _ (((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      (extChartAt_target_mem_nhds x)).mdifferentiableAt
        (by simp))).differentiableAt.hasFDerivAt.hasLineDerivAt v
  exact (aestronglyMeasurable_deriv_of_ae_differentiableAt
    (f := fun (s : ℝ) z ↦ f z (ψ.symm (ψ x + s • v))) (hline.eventually hm).frequently
    (hd.mono fun z hz ↦ hz.differentiableAt)).congr (hd.mono fun z hz ↦ hz.deriv)

/-- In the chart at `x₀ ∈ U`, the integral of a family with dominated first frame derivatives is
differentiable at the centre of the chart, and its derivative is the integral of the derivatives. -/
private theorem hasFDerivAt_integral_comp_extChartAt_symm (hV : IsLocalFrameOn I E ∞ V U)
    (hU : IsOpen U) (hf : ∀ᵐ z ∂μ, MDifferentiableOn I 𝓘(ℝ, F) (f z) U)
    (hi : ∀ x ∈ U, Integrable (fun z ↦ f z x) μ) {x₀ : M} (hx₀U : x₀ ∈ U)
    (hb : ∀ j, ∃ b : Z → ℝ, Integrable b μ ∧
      ∃ u ∈ 𝓝 x₀, ∀ᵐ z ∂μ, ∀ x ∈ u, ‖frameDeriv I V j (f z) x‖ ≤ b z) :
    Integrable (fun z ↦ fderiv ℝ (f z ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x₀)) μ ∧
      HasFDerivAt (fun y ↦ ∫ z, f z ((extChartAt I x₀).symm y) ∂μ)
        (∫ z, fderiv ℝ (f z ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x₀) ∂μ)
        (extChartAt I x₀ x₀) := by
  have := Fintype.ofFinite ι
  have hm (j : ι) : AEStronglyMeasurable (fun z ↦ frameDeriv I V j (f z) x₀) μ :=
    aestronglyMeasurable_frameDeriv (hf.mono fun z hz ↦ hz.mdifferentiableAt (hU.mem_nhds hx₀U))
      (Filter.mem_of_superset (hU.mem_nhds hx₀U) fun y hy ↦ (hi y hy).aestronglyMeasurable) j
  obtain ⟨A, hA, hfA⟩ := hV.exists_fderiv_comp_extChartAt_symm_eq_sum (F := F) x₀
  choose b hbi u hu hbu using hb
  let ψ := extChartAt I x₀
  have hx₀ : ψ.symm (ψ x₀) = x₀ := extChartAt_to_inv x₀
  have hT : ψ.target ∩ ψ.symm ⁻¹' U ∈ 𝓝 (ψ x₀) :=
    (isOpen_extChartAt_target_inter_preimage hU x₀).mem_nhds
      ⟨mem_extChartAt_target x₀, by rwa [mem_preimage, hx₀]⟩
  have hd {z : Z} (hz : MDifferentiableOn I 𝓘(ℝ, F) (f z) U) {y : E}
      (hy : y ∈ ψ.target ∩ ψ.symm ⁻¹' U) : MDifferentiableAt I 𝓘(ℝ, F) (f z) (ψ.symm y) :=
    hz.mdifferentiableAt (hU.mem_nhds hy.2)
  -- Near the centre the coefficients `A j` are bounded and the frame derivatives are dominated.
  let s := {y | y ∈ ψ.target ∩ ψ.symm ⁻¹' U ∧
    ∀ j, ψ.symm y ∈ u j ∧ ‖A j y‖ < ‖A j (ψ x₀)‖ + 1}
  have hs : s ∈ 𝓝 (ψ x₀) := Filter.Eventually.and hT <| eventually_all.2 fun j ↦
    Filter.Eventually.and
      ((continuousAt_extChartAt_symm x₀).preimage_mem_nhds (hx₀.symm ▸ hu j)) <|
      ((hA j).continuousOn.continuousAt hT).norm.eventually_lt_const (lt_add_one _)
  have hm' : AEStronglyMeasurable (fun z ↦ fderiv ℝ (f z ∘ ψ.symm) (ψ x₀)) μ := by
    refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (StrongDual.smulRightL ℝ E F (A j (ψ x₀))).continuous.comp_aestronglyMeasurable
        (hm j)).congr ?_
    filter_upwards [hf] with z hz
    rw [hfA _ _ (mem_of_mem_nhds hT) (hd hz (mem_of_mem_nhds hT)), hx₀]
    simp only [StrongDual.smulRightL, ContinuousLinearMap.smulRightL_apply_apply]
  have hbound : ∀ᵐ z ∂μ, ∀ y ∈ s,
      ‖fderiv ℝ (f z ∘ ψ.symm) y‖ ≤ ∑ j, (‖A j (ψ x₀)‖ + 1) * b j z := by
    filter_upwards [hf, ae_all_iff.2 hbu] with z hz hbz y hy
    rw [hfA _ _ hy.1 (hd hz hy.1)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul (hy.2 j).2.le (hbz j _ (hy.2 j).1) (norm_nonneg _) (by positivity)
  have hbi' : Integrable (fun z ↦ ∑ j, (‖A j (ψ x₀)‖ + 1) * b j z) μ :=
    integrable_finsetSum _ fun j _ ↦ (hbi j).const_mul _
  refine ⟨hbi'.mono' hm' (hbound.mono fun z hz ↦ hz _ (mem_of_mem_nhds hs)),
    hasFDerivAt_integral_of_dominated_of_fderiv_le hs
      (Filter.mem_of_superset hT fun y hy ↦ (hi _ hy.2).aestronglyMeasurable)
      (hi _ (mem_of_mem_nhds hT).2) hm' hbound hbi' ?_⟩
  filter_upwards [hf] with z hz y hy
  exact ((hd hz hy.1).comp y (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds hy.1.1)).mdifferentiableAt
      (by simp))).differentiableAt.hasFDerivAt

section FirstDerivative

variable (hV : IsLocalFrameOn I E ∞ V U) (hU : IsOpen U)
  (hf : ∀ᵐ z ∂μ, MDifferentiableOn I 𝓘(ℝ, F) (f z) U)
  (hi : ∀ x ∈ U, Integrable (fun z ↦ f z x) μ)
  (hb : ∀ j, ∀ x₀ ∈ U, ∃ b : Z → ℝ, Integrable b μ ∧
    ∃ u ∈ 𝓝 x₀, ∀ᵐ z ∂μ, ∀ x ∈ u, ‖frameDeriv I V j (f z) x‖ ≤ b z)
include hV hU hf hi hb

/-- **One derivative under the integral sign along a frame.** Let `V` be a finite smooth frame on an
open set `U`. If the functions `f z` are differentiable on `U`, `f z x` is integrable in `z` for
`x ∈ U`, and the first frame derivatives of `f z` are dominated by integrable functions of `z`,
locally uniformly on `U`, then `x ↦ ∫ z, f z x ∂μ` is differentiable on `U`. -/
theorem _root_.IsLocalFrameOn.mdifferentiableOn_integral_of_dominated :
    MDifferentiableOn I 𝓘(ℝ, F) (fun x ↦ ∫ z, f z x ∂μ) U := by
  refine fun x₀ hx₀ ↦ MDifferentiableAt.mdifferentiableWithinAt ?_
  refine ((hasFDerivAt_integral_comp_extChartAt_symm hV hU hf hi hx₀
    (hb · x₀ hx₀)).2.differentiableAt.mdifferentiableAt.comp x₀
      ((contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x₀] with x hx
  simp only [comp_apply, (extChartAt I x₀).left_inv hx]

/-- **The first frame derivatives of an integral**, under the hypotheses of
`IsLocalFrameOn.mdifferentiableOn_integral_of_dominated`: `L_j (∫ z, f z ∂μ) = ∫ z, L_j (f z) ∂μ` on
`U`. -/
theorem _root_.IsLocalFrameOn.frameDeriv_integral_of_dominated (j : ι) :
    EqOn (frameDeriv I V j fun x ↦ ∫ z, f z x ∂μ) (fun x ↦ ∫ z, frameDeriv I V j (f z) x ∂μ) U := by
  intro x₀ hx₀
  obtain ⟨hint, hD⟩ := hasFDerivAt_integral_comp_extChartAt_symm hV hU hf hi hx₀ (hb · x₀ hx₀)
  have hj {g : M → F} (hg : MDifferentiableOn I 𝓘(ℝ, F) g U) :=
    fderiv_comp_extChartAt_symm_mpullback_eq_frameDeriv V j (mem_extChartAt_target x₀)
      (by rw [extChartAt_to_inv]; exact hg.mdifferentiableAt (hU.mem_nhds hx₀))
  simp only [extChartAt_to_inv] at hj
  rw [← hj (hV.mdifferentiableOn_integral_of_dominated hU hf hi hb)]
  -- The pullback of `V j` is typed in `TangentSpace 𝓘(ℝ, E) _`, which is `E` by definition. The
  -- ascription `L : E →L[ℝ] F` is needed to apply the lemmas on continuous linear maps on `E`.
  refine (congrArg (fun L : E →L[ℝ] F ↦ L _) hD.fderiv).trans <|
    (ContinuousLinearMap.integral_apply hint _).trans <| integral_congr_ae ?_
  filter_upwards [hf] with z hz using hj hz

end FirstDerivative

section Smooth

omit [Finite ι] in
/-- If the functions `f z` are smooth on an open set `U` and `f z x` is measurable in `z` for every
`x ∈ U`, then the iterated derivatives of `f z` along vector fields smooth on `U` are measurable in
`z` at the points of `U`. -/
theorem aestronglyMeasurable_frameDerivWord (hU : IsOpen U)
    (hV : ∀ j, ContMDiffOn I I.tangent ∞ (fun x ↦ (V j x : TangentBundle I M)) U)
    (hf : ∀ᵐ z ∂μ, ContMDiffOn I 𝓘(ℝ, F) ∞ (f z) U)
    (hm : ∀ x ∈ U, AEStronglyMeasurable (fun z ↦ f z x) μ) (w : List ι) {x : M} (hx : x ∈ U) :
    AEStronglyMeasurable (fun z ↦ frameDerivWord I V w (f z) x) μ := by
  induction w generalizing x with
  | nil => simpa using hm x hx
  | cons j w ih =>
    simp only [frameDerivWord_cons]
    exact aestronglyMeasurable_frameDeriv
      (hf.mono fun z hz ↦ ((hz.frameDerivWord hU hV w).contMDiffAt
        (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (Filter.mem_of_superset (hU.mem_nhds hx) fun y hy ↦ ih hy) j

variable (hV : IsLocalFrameOn I E ∞ V U) (hU : IsOpen U)
  (hf : ∀ᵐ z ∂μ, ContMDiffOn I 𝓘(ℝ, F) ∞ (f z) U)
  (hm : ∀ x ∈ U, AEStronglyMeasurable (fun z ↦ f z x) μ)
  (hb : ∀ w, ∀ x₀ ∈ U, ∃ b : Z → ℝ, Integrable b μ ∧
    ∃ u ∈ 𝓝 x₀, ∀ᵐ z ∂μ, ∀ x ∈ u, ‖frameDerivWord I V w (f z) x‖ ≤ b z)
include hV hU hf hm hb

/-- The first derivatives of the integrals of the iterated frame derivatives. -/
private theorem mdifferentiableOn_integral_frameDerivWord (w : List ι) :
    MDifferentiableOn I 𝓘(ℝ, F) (fun x ↦ ∫ z, frameDerivWord I V w (f z) x ∂μ) U ∧
      ∀ j, EqOn (frameDeriv I V j fun x ↦ ∫ z, frameDerivWord I V w (f z) x ∂μ)
        (fun x ↦ ∫ z, frameDerivWord I V (j :: w) (f z) x ∂μ) U := by
  have hd := hf.mono fun z hz ↦
    (hz.frameDerivWord hU hV.contMDiffOn w).mdifferentiableOn (by simp)
  have hi (x : M) (hx : x ∈ U) : Integrable (fun z ↦ frameDerivWord I V w (f z) x) μ := by
    obtain ⟨b, hbi, u, hu, hbu⟩ := hb w x hx
    exact hbi.mono' (aestronglyMeasurable_frameDerivWord hU hV.contMDiffOn hf hm w hx)
      (hbu.mono fun z hz ↦ hz x (mem_of_mem_nhds hu))
  have hb' (j : ι) (x : M) (hx : x ∈ U) := hb (j :: w) x hx
  simp only [frameDerivWord_cons] at hb' ⊢
  exact ⟨hV.mdifferentiableOn_integral_of_dominated hU hd hi hb',
    hV.frameDeriv_integral_of_dominated hU hd hi hb'⟩

/-- **Differentiation under the integral sign along a frame.** Let `V` be a finite smooth frame on
an open set `U`. If the functions `f z` are smooth on `U`, `f z x` is measurable in `z` for `x ∈ U`,
and the iterated frame derivatives of `f z` are dominated by integrable functions of `z`, locally
uniformly on `U`, then `x ↦ ∫ z, f z x ∂μ` is smooth on `U`. -/
theorem _root_.IsLocalFrameOn.contMDiffOn_integral_of_dominated :
    ContMDiffOn I 𝓘(ℝ, F) ∞ (fun x ↦ ∫ z, f z x ∂μ) U := by
  have h (n : ℕ) :
      ∀ w, ContMDiffOn I 𝓘(ℝ, F) n (fun x ↦ ∫ z, frameDerivWord I V w (f z) x ∂μ) U := by
    induction n with
    | zero =>
      exact fun w ↦ contMDiffOn_zero_iff.2
        (mdifferentiableOn_integral_frameDerivWord hV hU hf hm hb w).1.continuousOn
    | succ n ih =>
      intro w
      obtain ⟨hd, hj⟩ := mdifferentiableOn_integral_frameDerivWord hV hU hf hm hb w
      exact_mod_cast hV.contMDiffOn_succ_of_frameDeriv hU (n := n) hd
        fun j ↦ (ih (j :: w)).congr (hj j)
  exact contMDiffOn_infty.2 fun n ↦ by simpa using h n []

/-- **Iterated frame derivatives of an integral**, under the hypotheses of
`IsLocalFrameOn.contMDiffOn_integral_of_dominated`: `L_w (∫ z, f z ∂μ) = ∫ z, L_w (f z) ∂μ` on
`U`. -/
theorem _root_.IsLocalFrameOn.frameDerivWord_integral_of_dominated (w : List ι) :
    EqOn (frameDerivWord I V w fun x ↦ ∫ z, f z x ∂μ)
      (fun x ↦ ∫ z, frameDerivWord I V w (f z) x ∂μ) U := by
  induction w with
  | nil => exact fun x _ ↦ by simp
  | cons j w ih =>
    intro x hx
    rw [← (mdifferentiableOn_integral_frameDerivWord hV hU hf hm hb w).2 j hx, frameDerivWord_cons,
      frameDeriv_apply, frameDeriv_apply, (ih.eventuallyEq_of_mem (hU.mem_nhds hx)).mvfderiv_eq]

end Smooth

end TauCeti
