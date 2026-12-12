/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Section.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
public import TauCeti.LinearAlgebra.Complex.Complexification.Basis

/-!
# Sections of a complexified vector bundle in the complexified frames

The sections of the complexification `ℂ ⊗ V` of a real vector bundle `V` are read in a chart `e` in
two ways: through a real frame `t` along a basis `b` of the model fibre `F`, with real and imaginary
parts (`OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz`,
`OpenPartialHomeomorph.sectionComplexCutoffPullback`), and through the complexified frame `t_ℂ`
along the complexified basis `b_ℂ` of `F_ℂ` (`Module.Basis.complexification`), as for any complex
bundle. The coordinates of `x + i y` along `b_ℂ` are `b*(x) + i b*(y)`, so the two readings agree.

## Main results

* `OpenPartialHomeomorph.cutoffPushforwardSchwartz_cutoffFrameCoeff_complexification`: the reading
  through `ψ₀` of the cut-off coefficient `ρ b_k*(t_ℂ u)` is the `k`-th component of the reading of
  `u` in `ℂ^ι` when `ρ = 1` where it is read.
* `OpenPartialHomeomorph.sectionComplexCutoffPullback_apply_eq_sum_smul_cutoffFrameSection`: the
  pullback of `h : ℝⁿ → ℂ^ι` through `θ` is the combination of the cut-off frame sections
  `ρ t_ℂ⁻¹ b_l` with the coefficients `θ h_l` when `ρ = 1` on `e⁻¹(supp θ)`.
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap TensorProduct

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F)

/-- The smooth sections of the complexification `ℂ ⊗ V`. -/
local notation "Γℂ" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯

namespace OpenPartialHomeomorph

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (ht : e.source ⊆ t.baseSet)
  (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ t.complexification.baseSet)

omit [T2Space M] in
/-- **Readings of frame coefficients.** If `ρ = 1` on `e⁻¹(supp ψ₀)`, the reading through `ψ₀`
of the cut-off coefficient `ρ b_k*(t_ℂ u)` of a section `u` of `ℂ ⊗ V` along the complexified
basis is the `k`-th component of the reading `ψ₀ · t(u ∘ e⁻¹)` of `u` in `ℂ^ι`. -/
theorem cutoffPushforwardSchwartz_cutoffFrameCoeff_complexification
    (ψ₀ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hρψ₀ : ∀ y ∈ tsupport ψ₀, ρ (e.symm y) = 1)
    (u : Γℂ) (k : ι) :
    e.cutoffPushforwardSchwartz he ψ₀ (t.complexification.cutoffFrameCoeff ρ hρ
        (b.complexification.coord k).toContinuousLinearMap u) =
      (e.sectionComplexCutoffPushforwardSchwartz he t ht b ψ₀ u).postcompCLM
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) k) := by
  ext y
  simp only [cutoffPushforwardSchwartz_apply, Trivialization.cutoffFrameCoeff_apply,
    SchwartzMap.postcompCLM_apply, ContinuousLinearMap.proj_apply,
    sectionComplexCutoffPushforwardSchwartz_apply, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.complexification_coord_apply]
  by_cases hψ : ψ₀ y = 0
  · simp [hψ]
  have hy : e.symm y ∈ t.baseSet := ht (e.map_target (ψ₀.tsupport_subset (subset_tsupport _ hψ)))
  rw [hρψ₀ y (subset_tsupport _ hψ), t.re_continuousLinearMapAt_complexification hy,
    t.im_continuousLinearMapAt_complexification hy]
  simp only [Complex.real_smul, Complex.ofReal_one, one_mul, Complex.ofReal_mul]
  ring

omit [FiniteDimensional ℝ F] in
/-- **Frame sections of `ℂ ⊗ V`.** If `ρ = 1` on `e⁻¹(supp θ)`, the pullback through `θ` of a
smooth function `h : ℝⁿ → ℂ^ι` is, at a point `x` of the chart source, the combination
`∑ₗ θ(e x) h_l(e x) ρ(x) t_ℂ⁻¹ b_l` of the cut-off frame sections along the complexified basis. -/
theorem sectionComplexCutoffPullback_apply_eq_sum_smul_cutoffFrameSection
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hρθ : ∀ y ∈ tsupport θ, ρ (e.symm y) = 1)
    (h : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; 𝓘(ℝ, ι → ℂ), ι → ℂ⟯) {x : M}
    (hx : x ∈ e.source) :
    e.sectionComplexCutoffPullback he t ht b θ h x =
      ∑ l, ((θ (e x) : ℂ) * h (e x) l) •
        t.complexification.cutoffFrameSection ρ hρ (b.complexification l) x := by
  have hxt : x ∈ t.baseSet := ht hx
  have hxt' : x ∈ t.complexification.baseSet := by simpa using hxt
  by_cases hθ : θ (e x) = 0
  · have h0 : e.sectionComplexCutoffPullback he t ht b θ h x = 0 := by
      refine complexification_ext ?_ ?_
      · rw [realPart_sectionComplexCutoffPullback_apply_of_mem he t ht b θ h hx]
        rw [hθ]
        simp
      · rw [imaginaryPart_sectionComplexCutoffPullback_apply_of_mem he t ht b θ h hx, hθ]
        simp
    simp [h0, hθ]
  have hρx : ρ x = 1 := by simpa [e.left_inv hx] using hρθ (e x) (subset_tsupport _ hθ)
  refine (t.complexification.continuousLinearEquivAt ℂ x hxt').injective ?_
  simp only [Trivialization.coe_continuousLinearEquivAt_eq, map_sum, map_smul,
    Trivialization.cutoffFrameSection_apply_eq_symmL _ _ _ _ hxt',
    Trivialization.continuousLinearMapAt_symmL _ hxt', hρx, Complex.ofReal_one, one_smul,
    Module.Basis.complexification_apply]
  ext
  · rw [t.re_continuousLinearMapAt_complexification hxt,
      realPart_sectionComplexCutoffPullback_apply_of_mem he t ht b θ h hx,
      Trivialization.continuousLinearMapAt_symmL t hxt]
    rw [← Complexification.reLm_apply, map_sum]
    simp [Complexification.smul_re]
  · rw [t.im_continuousLinearMapAt_complexification hxt,
      imaginaryPart_sectionComplexCutoffPullback_apply_of_mem he t ht b θ h hx,
      Trivialization.continuousLinearMapAt_symmL t hxt]
    rw [← Complexification.imLm_apply, map_sum]
    simp [Complexification.smul_im]

end OpenPartialHomeomorph
