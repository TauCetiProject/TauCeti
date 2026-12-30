/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import TauCeti.Geometry.Manifold.VectorField.Frame.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible

/-!
# Chart derivatives are bounded by derivatives along a frame

Let `M` be a boundaryless manifold modelled on a real normed space `E`, and let
`V : ι → Π x, TangentSpace I x` be a smooth frame on an open set `U` (`IsLocalFrameOn I E ∞ V U`)
indexed by a finite type: the vectors `V j x` form a basis of the tangent space at every point
`x ∈ U`. For a function `f : M → F` into a normed space which is smooth on `U`, the *frame
derivatives* `L_w f = L_{j₁} ⋯ L_{jₙ} f` along words `w = [j₁, …, jₙ]` in `ι`
(`TauCeti.frameDerivWord`) are again smooth on `U`.

The main result bounds the coordinate derivatives of `f` by its frame derivatives:
for a chart `ψ = extChartAt I x`, an order `k` and a compact set `K` in the chart target with
`ψ⁻¹ K ⊆ U`, there is a constant `C`, independent of `f`, with
`‖D^k (f ∘ ψ⁻¹) y‖ ≤ C * c` for every `y ∈ K` whenever `‖L_w f (ψ⁻¹ y)‖ ≤ c` for every `y ∈ K`
and every word `w` of length at most `k`
(`IsLocalFrameOn.exists_norm_iteratedFDerivWithin_extChartAt_symm_le`).

The proof is an induction on `k`. In the chart the frame becomes a smooth family of bases
`e_j y` of `E` (the inverse-chart pullbacks of the `V j`), for `y` in the part of the chart
target mapped into `U`, and the derivative of `f ∘ ψ⁻¹` at `y` is `a ↦ ∑ j, a_j • L_j f (ψ⁻¹ y)`
composed with the inverse of the coordinate map
`A y : (ι → ℝ) →L[ℝ] E`, `a ↦ ∑ j, a_j • e_j y`. Since `A⁻¹` is smooth, the Leibniz rule for
the composition bilinear map bounds the `k`-th derivative of `D(f ∘ ψ⁻¹)` by derivatives of order
at most `k` of `A⁻¹` (bounded on `K`) and of the functions `L_j f ∘ ψ⁻¹`, to which the induction
hypothesis applies.

On a Lie group the left-invariant and right-invariant vector fields of a basis of the Lie algebra
are such frames, with `U` the whole group. The bound compares the word seminorms of smooth vectors
and of test functions on a Lie group with the chart-derivative seminorms of the weak Whitney
topology.

## Main results

* `IsLocalFrameOn.exists_norm_iteratedFDerivWithin_extChartAt_symm_le`: the chart-derivative bound.
* `IsLocalFrameOn.exists_fderiv_comp_extChartAt_symm_eq_sum`: the first derivative in a chart as a
  combination of the frame derivatives, with smooth coefficients independent of the function.
* `IsLocalFrameOn.contMDiffOn_succ_of_frameDeriv`: a differentiable function with `C^n` frame
  derivatives is `C^(n + 1)`.
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*}

section Bound

variable [I.Boundaryless] [IsManifold I ∞ M]

variable [Fintype ι]

variable (I) in
/-- The coordinate map `a ↦ ∑ j, a_j • e_j y` of the frame `V` read in the chart at `x`, where
`e_j` is the inverse-chart pullback of `V j`. -/
private def chartFrame (V : ι → Π x : M, TangentSpace I x) (x : M) (y : E) :
    (ι → ℝ) →L[ℝ] E :=
  ∑ j, ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ι → ℝ) E (ContinuousLinearMap.proj j)
    (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm (V j) y)

omit [I.Boundaryless] [IsManifold I ∞ M] in
private theorem chartFrame_apply (V : ι → Π x : M, TangentSpace I x) (x : M) (y : E)
    (a : ι → ℝ) :
    chartFrame I V x y a =
      ∑ j, a j • VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm (V j) y := by
  simp only [chartFrame, FunLike.coe_sum, Finset.sum_apply]
  -- The pullbacks are typed as tangent vectors `TangentSpace 𝓘(ℝ, E) y`, so the lemmas
  -- `smulRightL_apply_apply` and `proj_apply`, stated at `E`, do not match syntactically (neither
  -- `simp` nor `rw` applies them); the summands agree by unfolding `smulRightL` and `proj`.
  rfl

private theorem contDiffOn_chartFrame {V : ι → Π x : M, TangentSpace I x} {U : Set M}
    (hV : IsLocalFrameOn I E ∞ V U) (x : M) :
    ContDiffOn ℝ ∞ (chartFrame I V x) ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) := by
  have he (j : ι) : ContDiffOn ℝ ∞
      (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm (V j))
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) := by
    have := (hV.contMDiffOn j).contDiffOn_mpullback_extChartAt_symm (x := x)
      (m := ∞) (n := ∞) (by simp)
    rwa [(isOpen_extChartAt_target x).interior_eq] at this
  unfold chartFrame
  exact ContDiffOn.sum fun j _ ↦ (ContinuousLinearMap.contDiff _).comp_contDiffOn (he j)

/-- In the chart, the frame is a basis at every point of the target mapped into `U`. -/
private theorem bijective_chartFrame {V : ι → Π x : M, TangentSpace I x} {U : Set M}
    (hV : IsLocalFrameOn I E ∞ V U) (x : M) {y : E}
    (hy : y ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :
    Bijective (chartFrame I V x y) := by
  -- The pullbacks are the images of the frame basis at `ψ⁻¹ y` under the inverse chart derivative.
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt_symm (I := I) hy.1
  have h : ⇑(chartFrame I V x y) =
      ((hV.toBasisAt hy.2).map e.symm.toLinearEquiv).equivFun.symm := by
    funext a
    rw [chartFrame_apply, Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Module.Basis.map_apply, IsLocalFrameOn.toBasisAt_coe, VectorField.mpullback_apply, ← he,
      ContinuousLinearMap.inverse_equiv]
    -- The two sides differ only in the scalar action, taken on `E` on the left and on the
    -- tangent space `TangentSpace 𝓘(ℝ, E) y` on the right; these agree by unfolding.
    rfl
  rw [h]
  exact LinearEquiv.bijective _

/-- In the chart, the frame gives a linear equivalence `(ι → ℝ) ≃L[ℝ] E` at every point of the
target mapped into `U`. -/
private def chartFrameEquiv {V : ι → Π x : M, TangentSpace I x} {U : Set M}
    (hV : IsLocalFrameOn I E ∞ V U) (x : M) {y : E}
    (hy : y ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) : (ι → ℝ) ≃L[ℝ] E :=
  (LinearEquiv.ofBijective (chartFrame I V x y : (ι → ℝ) →ₗ[ℝ] E)
    (bijective_chartFrame hV x hy)).toContinuousLinearEquiv

private theorem coe_chartFrameEquiv {V : ι → Π x : M, TangentSpace I x} {U : Set M}
    (hV : IsLocalFrameOn I E ∞ V U) (x : M) {y : E}
    (hy : y ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :
    (chartFrameEquiv hV x hy : (ι → ℝ) →L[ℝ] E) = chartFrame I V x y := by
  ext a
  simp [chartFrameEquiv]

/-- The inverse of the frame read in the chart is smooth on the part of the chart target mapped
into `U`. -/
private theorem contDiffOn_inverse_chartFrame {V : ι → Π x : M, TangentSpace I x} {U : Set M}
    (hV : IsLocalFrameOn I E ∞ V U) (x : M) :
    ContDiffOn ℝ ∞ (fun y ↦ (chartFrame I V x y).inverse)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) := by
  intro y hy
  have h := contDiffAt_map_inverse (n := ∞) (chartFrameEquiv hV x hy)
  rw [coe_chartFrameEquiv] at h
  exact h.comp_contDiffWithinAt y (contDiffOn_chartFrame hV x y hy)

/-- In the chart, the derivative of `f ∘ ψ⁻¹` is `a ↦ ∑ j, a_j • L_j f (ψ⁻¹ y)` composed with
the inverse of the frame. -/
private theorem fderiv_comp_extChartAt_symm_eq {V : ι → Π x : M, TangentSpace I x} {U : Set M}
    (hV : IsLocalFrameOn I E ∞ V U) {f : M → F} (x : M) {y : E}
    (hy : y ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f ((extChartAt I x).symm y)) :
    fderiv ℝ (f ∘ (extChartAt I x).symm) y = ContinuousLinearMap.compL ℝ E (ι → ℝ) F
        (∑ j, ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ι → ℝ) F (ContinuousLinearMap.proj j)
          (frameDeriv I V j f ((extChartAt I x).symm y)))
        (chartFrame I V x y).inverse := by
  ext e
  have he : e = chartFrame I V x y ((chartFrame I V x y).inverse e) := by
    rw [← coe_chartFrameEquiv hV x hy, ContinuousLinearMap.inverse_equiv]
    exact ((chartFrameEquiv hV x hy).apply_symm_apply e).symm
  conv_lhs => rw [he]
  -- The pullbacks are typed as tangent vectors of the model space, so state linearity at `E`.
  have hsum (L : E →L[ℝ] F) (c : ι → ℝ) (m : ι → E) :
      L (∑ j, c j • m j) = ∑ j, c j • L (m j) := by simp
  rw [chartFrame_apply]
  refine (hsum (fderiv ℝ (f ∘ (extChartAt I x).symm) y) _ _).trans ?_
  simp only [fderiv_comp_extChartAt_symm_mpullback_eq_frameDeriv V _ hy.1 hf,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]

/-- **The differential in a chart from the frame derivatives.** Let `V` be a smooth frame on `U` and
`ψ = extChartAt I x` a chart. There are smooth covector fields `A j` on the part of the chart target
mapped into `U`, independent of `f`, with `D(f ∘ ψ⁻¹) y = ∑ j, A j y ⊗ L_j f (ψ⁻¹ y)` for every
function `f` differentiable at `ψ⁻¹ y`. -/
theorem _root_.IsLocalFrameOn.exists_fderiv_comp_extChartAt_symm_eq_sum
    {V : ι → Π x : M, TangentSpace I x} {U : Set M} (hV : IsLocalFrameOn I E ∞ V U) (x : M) :
    ∃ A : ι → E → E →L[ℝ] ℝ,
      (∀ j, ContDiffOn ℝ ∞ (A j) ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U)) ∧
      ∀ (f : M → F), ∀ y ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U,
        MDifferentiableAt I 𝓘(ℝ, F) f ((extChartAt I x).symm y) →
        fderiv ℝ (f ∘ (extChartAt I x).symm) y =
          ∑ j, (A j y).smulRight (frameDeriv I V j f ((extChartAt I x).symm y)) := by
  refine ⟨fun j y ↦ ContinuousLinearMap.comp (.proj j) (chartFrame I V x y).inverse,
    fun j ↦ contDiffOn_const.clm_comp (contDiffOn_inverse_chartFrame hV x), fun f y hy hf ↦ ?_⟩
  rw [fderiv_comp_extChartAt_symm_eq hV x hy hf]
  ext e
  simp

omit [Fintype ι] in
/-- **Regularity along a frame.** On a boundaryless manifold with a finite smooth frame on an open
set `U`, a function which is differentiable on `U` and whose derivatives along the frame are `C^n`
on `U` is `C^(n + 1)` on `U`. -/
theorem _root_.IsLocalFrameOn.contMDiffOn_succ_of_frameDeriv [Finite ι]
    {V : ι → Π x : M, TangentSpace I x} {U : Set M} (hV : IsLocalFrameOn I E ∞ V U)
    (hU : IsOpen U) {n : ℕ∞} {f : M → F} (hf : MDifferentiableOn I 𝓘(ℝ, F) f U)
    (h : ∀ j, ContMDiffOn I 𝓘(ℝ, F) n (frameDeriv I V j f) U) :
    ContMDiffOn I 𝓘(ℝ, F) (n + 1) f U := by
  have := Fintype.ofFinite ι
  intro x hx
  obtain ⟨A, hA, hfA⟩ := hV.exists_fderiv_comp_extChartAt_symm_eq_sum (F := F) x
  set T := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U
  have hT : IsOpen T := isOpen_extChartAt_target_inter_preimage hU x
  have hψ : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I x).symm T :=
    (contMDiffOn_extChartAt_symm x).mono inter_subset_left
  have hf' (y : E) (hy : y ∈ T) : MDifferentiableAt I 𝓘(ℝ, F) f ((extChartAt I x).symm y) :=
    hf.mdifferentiableAt (hU.mem_nhds hy.2)
  have hs : ContDiffOn ℝ (n + 1) (f ∘ (extChartAt I x).symm) T := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hT]
    refine ⟨fun y hy ↦ DifferentiableAt.differentiableWithinAt ?_, by simp, ?_⟩
    · simpa only [(extChartAt I x).right_inv hy.1] using
        (hf' y hy).differentiableAt_comp_extChartAt_symm_of_mem_source
          ((extChartAt I x).map_target hy.1)
    have hj (j : ι) : ContDiffOn ℝ n (frameDeriv I V j f ∘ (extChartAt I x).symm) T :=
      ((h j).comp (hψ.of_le (by simp)) fun _ hy ↦ hy.2).contDiffOn
    exact (ContDiffOn.sum (s := Finset.univ) fun j _ ↦ ((hA j).of_le (by simp)).smulRight
      (hj j)).congr fun y hy ↦ hfA f y hy (hf' y hy)
  exact (contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.2 (hs.contDiffAt (hT.mem_nhds
    ⟨mem_extChartAt_target x, by simpa using hx⟩))).contMDiffWithinAt

/-- **One step of the chart-derivative bound.** The derivative of order `k + 1` of `f ∘ ψ⁻¹` is
bounded through the Leibniz rule by the derivatives of order at most `k` of the functions
`L_j f ∘ ψ⁻¹` and of the inverse frame. -/
private theorem norm_iteratedFDerivWithin_succ_le {V : ι → Π x : M, TangentSpace I x}
    {U : Set M} (hU : IsOpen U) (hV : IsLocalFrameOn I E ∞ V U) {f : M → F}
    (hf : ContMDiffOn I 𝓘(ℝ, F) ∞ f U) (x : M) (k : ℕ) {y : E}
    (hy : y ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :
    ‖iteratedFDerivWithin ℝ (k + 1) (f ∘ (extChartAt I x).symm) (extChartAt I x).target y‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        (∑ j, ‖ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ι → ℝ) F (ContinuousLinearMap.proj j)‖ *
          ‖iteratedFDerivWithin ℝ i (frameDeriv I V j f ∘ (extChartAt I x).symm)
            (extChartAt I x).target y‖) *
        ‖iteratedFDerivWithin ℝ (k - i) (fun y ↦ (chartFrame I V x y).inverse)
          ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) y‖ := by
  simp only [iteratedFDerivWithin_extChartAt_target_inter_preimage hU hy]
  set T := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U
  have hT : UniqueDiffOn ℝ T := (isOpen_extChartAt_target_inter_preimage hU x).uniqueDiffOn
  let S (j : ι) : F →L[ℝ] (ι → ℝ) →L[ℝ] F :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ι → ℝ) F (ContinuousLinearMap.proj j)
  let Hf (j : ι) : E → F := frameDeriv I V j f ∘ (extChartAt I x).symm
  have hH (j : ι) : ContDiffOn ℝ ∞ (Hf j) T :=
    ((hf.frameDeriv hU hV.contMDiffOn j).comp ((contMDiffOn_extChartAt_symm x).mono
      inter_subset_left) fun _ hz ↦ hz.2).contDiffOn
  have hΛeq : (fun y ↦ ∑ j, S j (Hf j y)) = ∑ j, fun y ↦ S j (Hf j y) := by
    funext y
    simp only [Finset.sum_apply]
  have hΛ : ContDiffOn ℝ ∞ (fun y ↦ ∑ j, S j (Hf j y)) T :=
    ContDiffOn.sum (f := fun j y ↦ S j (Hf j y)) fun j _ ↦
      (S j).contDiff.comp_contDiffOn (hH j)
  have hΛb (i : ℕ) : ‖iteratedFDerivWithin ℝ i (fun y ↦ ∑ j, S j (Hf j y)) T y‖ ≤
      ∑ j, ‖S j‖ * ‖iteratedFDerivWithin ℝ i (Hf j) T y‖ := by
    rw [hΛeq, iteratedFDerivWithin_sum_apply (f := fun j y ↦ S j (Hf j y)) hT hy fun j _ ↦
      ((S j).contDiff.comp_contDiffOn (hH j)).contDiffWithinAt hy |>.of_le (by simp)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      (S j).norm_iteratedFDerivWithin_comp_left ((hH j).contDiffWithinAt hy) hT hy
        (by simp : (i : ℕ∞ω) ≤ ∞))
  rw [← norm_iteratedFDerivWithin_fderivWithin hT hy,
    iteratedFDerivWithin_congr (fun z hz ↦ (fderivWithin_of_isOpen
      (isOpen_extChartAt_target_inter_preimage hU x) hz).trans <| fderiv_comp_extChartAt_symm_eq hV
        x hz <| (hf.contMDiffAt (hU.mem_nhds hz.2)).mdifferentiableAt (by simp)) hy]
  refine ((ContinuousLinearMap.compL ℝ E (ι → ℝ) F)
    |>.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hΛ
      (contDiffOn_inverse_chartFrame hV x) hT hy (by simp)
    (ContinuousLinearMap.norm_compL_le ℝ E (ι → ℝ) F)).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΛb i) (Nat.cast_nonneg _))
    (norm_nonneg _)

omit [Fintype ι] in
/-- **Chart derivatives are bounded by frame derivatives.** Let `V` be a smooth frame on an open
subset `U` of a boundaryless manifold `M`, `ψ = extChartAt I x` a chart, `k` an order and `K` a
compact subset of the chart target that `ψ⁻¹` maps into `U`. There is a constant `C` such that
for every `f : M → F` smooth on `U`, if every iterated frame derivative `L_w f` along a word `w`
of length at most `k` is bounded by `c` on `ψ⁻¹ K`, then the `k`-th derivative of `f ∘ ψ⁻¹` is
bounded by `C * c` on `K`. -/
theorem _root_.IsLocalFrameOn.exists_norm_iteratedFDerivWithin_extChartAt_symm_le [Finite ι]
    {V : ι → Π x : M, TangentSpace I x} {U : Set M}
    (hV : IsLocalFrameOn I E ∞ V U) (hU : IsOpen U) (x : M) (k : ℕ) {K : Set E}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :
    ∃ C, ∀ f : M → F, ContMDiffOn I 𝓘(ℝ, F) ∞ f U → ∀ c : ℝ,
      (∀ w : List ι, w.length ≤ k → ∀ y ∈ K,
        ‖frameDerivWord I V w f ((extChartAt I x).symm y)‖ ≤ c) →
      ∀ y ∈ K, ‖iteratedFDerivWithin ℝ k (f ∘ (extChartAt I x).symm)
        (extChartAt I x).target y‖ ≤ C * c := by
  have := Fintype.ofFinite ι
  set T := (extChartAt I x).target
  have hA (m : ℕ) : ∃ A, ∀ y ∈ K, ‖iteratedFDerivWithin ℝ m
      (fun y ↦ (chartFrame I V x y).inverse) (T ∩ (extChartAt I x).symm ⁻¹' U) y‖ ≤ A :=
    hK.exists_bound_of_continuousOn (((contDiffOn_inverse_chartFrame hV x)
      |>.continuousOn_iteratedFDerivWithin (by simp)
        (isOpen_extChartAt_target_inter_preimage hU x).uniqueDiffOn).mono hKT)
  choose A hA using hA
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  cases k with
  | zero =>
    refine ⟨1, fun f _ c hc y hy ↦ ?_⟩
    rw [norm_iteratedFDerivWithin_zero, one_mul]
    simpa only [frameDerivWord_nil, Function.comp_apply] using hc [] (by simp) y hy
  | succ k =>
  have ih' (i : ℕ) : ∃ C, i ≤ k → ∀ f : M → F, ContMDiffOn I 𝓘(ℝ, F) ∞ f U → ∀ c : ℝ,
      (∀ w : List ι, w.length ≤ i → ∀ y ∈ K,
        ‖frameDerivWord I V w f ((extChartAt I x).symm y)‖ ≤ c) →
      ∀ y ∈ K, ‖iteratedFDerivWithin ℝ i (f ∘ (extChartAt I x).symm) T y‖ ≤ C * c := by
    by_cases hi : i ≤ k
    · obtain ⟨C, hC⟩ := ih i (Nat.lt_succ_of_le hi)
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose C hC using ih'
  set s : ℝ := ∑ j : ι,
    ‖ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ι → ℝ) F (ContinuousLinearMap.proj j)‖
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (s * C i) * A (k - i),
    fun f hf c hc y hy ↦ (norm_iteratedFDerivWithin_succ_le hU hV hf x k (hKT hy)).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hj : ∑ j, ‖ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ι → ℝ) F (ContinuousLinearMap.proj j)‖ *
      ‖iteratedFDerivWithin ℝ i (frameDeriv I V j f ∘ (extChartAt I x).symm) T y‖ ≤
        s * (C i * c) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg _)
    refine hC i hik _ (hf.frameDeriv hU hV.contMDiffOn j) c (fun w hw z hz ↦ ?_) y hy
    have := hc (w ++ [j]) (by rw [List.length_append, List.length_singleton]; omega) z hz
    rwa [frameDerivWord_append, frameDerivWord_cons, frameDerivWord_nil] at this
  calc _ ≤ (k.choose i : ℝ) * (s * (C i * c)) * A (k - i) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)) (hA _ y hy)
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
            ((Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg _)).trans hj))
    _ = (k.choose i : ℝ) * (s * C i) * A (k - i) * c := by ring

end Bound

end TauCeti
