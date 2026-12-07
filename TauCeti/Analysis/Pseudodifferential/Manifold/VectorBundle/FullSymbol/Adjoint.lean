/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Adjoint.Weighted
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FullSymbol.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.Measure.Chart.Basic

/-!
# The full symbol of a formal adjoint between vector bundles

Let `M` be a manifold modelled on `ℝⁿ` with a measure `μ` with a smooth positive density, and let
`E`, `F` be smooth complex vector bundles over `M` whose fibres carry smooth real inner products
invariant under multiplication by `i`, the real parts of Hermitian metrics. An operator
`Q : Γ(F) → Γ(E)` is a formal adjoint of `P : Γ(E) → Γ(F)` when
`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ` for compactly supported smooth sections
(`LinearMap.IsFormalAdjoint`). This file computes the full symbol of `Q` in a chart `e` and frames
`t` of `E`, `t'` of `F` (`TauCeti.HasSectionChartFullSymbol`) from that of `P`.

Read in the chart and the frames, `μ` is `ρ(y) dy` and the fibre metrics are Gram operators: the
inner product of `t⁻¹ v` and `t⁻¹ w` at `e⁻¹ y` is the real part of `⟪v, h(y) w⟫` for an operator
`h(y)` on the model fibre `V`, and likewise `h'(y)` on `W`. So the `L²` pairings of sections are
the weighted pairings `∫ ⟪u, g v⟫ dy` and `∫ ⟪w, k z⟫ dy` for the weights `g = ρ h` and
`k = ρ h'`, and `Q` is read as `g⁻¹ Op(a)* k`, where `Op(a)*` is the adjoint for the flat pairings.
Its full symbol is the weighted adjoint symbol `a^♯ = g⁻¹ (k† a)*`, with the weighted adjoint
expansion (`TauCeti.Symbol.weightedAdjointTerm`)

`∑ⱼ g⁻¹ ((-i)^j / j!) ∑_{|w| = j} (∂_x^w ∂_ξ^w (k† a))†`.

Its leading term is `g(x)⁻¹ a(x, ξ)† k(x)`, the pointwise adjoint of `a(x, ξ)` for the fibre
metrics; the lower order terms involve the derivatives of the density and of the fibre metrics in
the frames.

* `OpenPartialHomeomorph.integral_inner_sectionChartQuantization_weightedAdjoint`: for a classical
  symbol `a` with compact spatial support, the chart quantization of `a^♯` from `F` to `E`,
  localized by `ψ` and `φ`, is a formal adjoint of the chart quantization of `a` from `E` to `F`,
  localized by `φ` and `ψ`.
* `TauCeti.HasSectionChartFullSymbol.of_isFormalAdjoint`: if `a` is a full symbol of `P` in `e`,
  `t`, `t'`, then every classical symbol `c ∼ ∑ⱼ weightedAdjointTerm a j` is a full symbol of `Q` in
  `e`, `t'`, `t`.

The weights are required to be smooth on all of `ℝⁿ`, with `g(y)` invertible, and to agree with
`ρ h` and `ρ h'` on the chart target, so that the terms of the expansion are symbols on `ℝⁿ`.
This is the bundle form of `TauCeti.HasChartFullSymbol.of_forall_integral_inner_eq`, where both
weights are the density `ρ`.

## Proof outline

Fix cutoffs `φ`, `ψ` in the chart target, and a cutoff `θ` equal to `1` near both supports. The
symbol `p = θ a` has compact spatial support. Since `a` is a full symbol of `P`, the operator
`ψ P φ - Op_e(p)` has order `-∞`. Its formal adjoint `φ Q ψ - Op_e(p^♯)` is then properly supported
and of every order (`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint`),
so of order `-∞`. Finally `p = a` near the support of `φ`, so there the weighted adjoint expansions
of `p` and `a` agree, `p^♯` is `c` up to a smoothing symbol
(`TauCeti.Symbol.isSmoothing_smulLeft_weightedAdjoint_sub_of_isAsymptoticSum`), and the two chart
quantizations differ by an operator of order `-∞`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.7 and
  §18.1 after Definition 18.1.20.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (2.3) and §8.
-/

public section

noncomputable section

open Bundle Filter Set MeasureTheory TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  {m : ℝ}

section Integrable

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F]
  [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]

namespace OpenPartialHomeomorph

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {ρ : CoordinateSpace n → ℝ}

include he

/-- The pairing `x ↦ ⟪Op_e(a) s (x), s' (x)⟫` of a chart quantization between bundles with a smooth
section is integrable, for a measure with a continuous chart density. -/
theorem integrable_inner_sectionChartQuantization_apply (hρ : ContinuousOn ρ e.target)
    (hμ : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) (a : ClassicalSymbol n V W m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    Integrable (fun x ↦ inner ℝ (e.sectionChartQuantization he t t' φ ψ hφ hψ a s x) (s' x)) μ :=
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := W) (V := F)
  integrable_of_support_subset_symm_image hμ hρ
    (ContMDiffSection.continuous_inner _ _).continuousOn φ.hasCompactSupport.isCompact
    φ.tsupport_subset fun x hx ↦ tsupport_sectionChartQuantization_subset he t t' φ ψ hφ hψ a s
      ((e.sectionChartQuantization he t t' φ ψ hφ hψ a s).mem_tsupport_of_ne_zero
        fun h ↦ hx (by simp [h]))

/-- The pairing `x ↦ ⟪s (x), Op_e(a) s' (x)⟫` of a smooth section with a chart quantization between
bundles is integrable, for a measure with a continuous chart density. -/
theorem integrable_inner_apply_sectionChartQuantization (hρ : ContinuousOn ρ e.target)
    (hμ : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) (a : ClassicalSymbol n V W m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    Integrable (fun x ↦ inner ℝ (s x) (e.sectionChartQuantization he t t' φ ψ hφ hψ a s' x)) μ :=
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := W) (V := F)
  integrable_of_support_subset_symm_image hμ hρ
    (ContMDiffSection.continuous_inner _ _).continuousOn φ.hasCompactSupport.isCompact
    φ.tsupport_subset fun x hx ↦ tsupport_sectionChartQuantization_subset he t t' φ ψ hφ hψ a s'
      ((e.sectionChartQuantization he t t' φ ψ hφ hψ a s').mem_tsupport_of_ne_zero
        fun h ↦ hx (by simp [h]))

end OpenPartialHomeomorph

end Integrable

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E]
  [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F]
  [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]

namespace OpenPartialHomeomorph

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']

include he

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F] in
/-- **Localized chart quantizations of a weighted adjoint symbol between bundles.** Let `θ` be a
cutoff equal to `1` near the support of `φ`, and let `c ∼ ∑ⱼ weightedAdjointTerm a j` be a
classical symbol with the weighted adjoint expansion of the classical symbol `a` for weights `g` and
`k`. Then the chart quantizations from `F` to `E` by `φ` and `ψ` of the weighted adjoint
`(θ a)^♯` of `θ a` and of `c` differ by an operator of order `-∞`: where `φ ≠ 0`, the factor `θ` is
invisible to the terms of the expansion. -/
private theorem sectionChartQuantization_weightedAdjoint_smulLeft_sub_mem
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t'.baseSet) (hθφ : ∀ᶠ y in 𝓝ˢ (tsupport φ), θ y = 1)
    {g : CoordinateSpace n → V →L[ℂ] V} (hg : ContDiff ℝ ∞ g) (hgi : ∀ y, (g y).IsInvertible)
    {k : CoordinateSpace n → W →L[ℂ] W} (hk : ContDiff ℝ ∞ k) (a : ClassicalSymbol n V W m)
    {c : ClassicalSymbol n W V m}
    (hc : Symbol.IsAsymptoticSum (m := fun j : ℕ ↦ m - j) (Symbol.inclusion (by simp) c.toSymbol)
      (Symbol.weightedAdjointTerm a.toSymbol hg hgi hk)) :
    e.sectionChartQuantization he t' t φ ψ hφ hψ ((ClassicalSymbol.smulLeft
        (Complex.ofRealCLM.contDiff.comp θ.contDiff) a).weightedAdjoint
          (ClassicalSymbol.hasCompactSpatialSupport_smulLeft _ a
            (θ.hasCompactSupport.comp_left Complex.ofReal_zero)) hg hgi hk) -
        e.sectionChartQuantization he t' t φ ψ hφ hψ c ∈
      sectionSmoothingPseudodifferentialOperators := by
  -- A smooth `θ₁` equal to `1` near the support of `φ`, with `θ = 1` near the support of `θ₁`.
  obtain ⟨N, hN, hφN, hNθ⟩ := mem_nhdsSet_iff_exists.1 hθφ
  obtain ⟨θ₁, hθ₁, -, hθ₁φ, -, hθ₁N⟩ :=
    IsCompact.exists_contDiff_cutoff_eventuallyEq_one φ.hasCompactSupport.isCompact hN hφN
  have hθ₁c : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ θ₁) := Complex.ofRealCLM.contDiff.comp hθ₁
  set p := ClassicalSymbol.smulLeft (Complex.ofRealCLM.contDiff.comp θ.contDiff) a
  have hp : p.toSymbol.HasCompactSpatialSupport :=
    ClassicalSymbol.hasCompactSpatialSupport_smulLeft _ a
      (θ.hasCompactSupport.comp_left Complex.ofReal_zero)
  set d := p.weightedAdjoint hp hg hgi hk
  -- Since `θ₁ = 1` on the support of `φ`, the difference is the chart quantization of `θ₁ (d - c)`.
  rw [show e.sectionChartQuantization he t' t φ ψ hφ hψ d -
      e.sectionChartQuantization he t' t φ ψ hφ hψ c =
      e.sectionChartQuantization he t' t φ ψ hφ hψ (ClassicalSymbol.smulLeft hθ₁c (d - c)) by
    rw [sectionChartQuantization_smulLeft he t' t φ ψ hφ hψ _ hθ₁c fun y hy ↦ by
        simp [(hθ₁φ y hy).self_of_nhds],
      sectionChartQuantization_eq_add he t' t φ ψ hφ hψ _ (b := c) (c := d - c)
        (by rw [ClassicalSymbol.toSymbol_sub, Symbol.coefficient_sub, add_sub_cancel]),
      add_sub_cancel_left]]
  refine sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators he t' t φ ψ hφ hψ
    ?_
  -- `θ a = a` near the support of `θ₁`, so `θ₁ (d - c)` is smoothing.
  have hpa : ∀ᶠ y in 𝓝ˢ (tsupport (Complex.ofRealCLM ∘ θ₁)), ∀ ξ,
      p.toSymbol.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ) :=
    mem_nhdsSet_iff_exists.2 ⟨N, hN, (tsupport_comp_subset Complex.ofReal_zero _).trans hθ₁N,
      fun y hy ξ ↦ by
        have hθy : θ y = 1 := hNθ hy
        simp [p, ClassicalSymbol.toSymbol_smulLeft, Symbol.coefficient_smulLeft, hθy]⟩
  refine (Symbol.isSmoothing_smulLeft_weightedAdjoint_sub_of_isAsymptoticSum hg hgi hk hc hθ₁c hp
    hpa).of_coefficient_eq (funext fun q ↦ ?_)
  simp [d, ClassicalSymbol.toSymbol_smulLeft, Symbol.coefficient_smulLeft]

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {ρ : CoordinateSpace n → ℝ}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E] in
/-- In the chart and the frame `t'`, the pairing `∫ ⟪Op_e(a) s, s'⟫ dμ` is
`∫ Re ⟪Op(a) w₁, k w₂⟫ dy`, for the readings `w₁ = ψ · t(s ∘ e⁻¹)` and `w₂ = φ · t'(s' ∘ e⁻¹)` of
`s` and `s'`, when `ρ ⟪t'⁻¹ v, t'⁻¹ w⟫ = Re ⟪v, k w⟫` on the support of `φ`. -/
private theorem integral_inner_sectionChartQuantization_apply_eq (hρ : ContinuousOn ρ e.target)
    (hρ0 : ∀ y ∈ e.target, 0 ≤ ρ y)
    (hμ : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    {k : CoordinateSpace n → W →L[ℂ] W} (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (hφ : e.symm '' tsupport φ ⊆ t'.baseSet) (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
    (hkt : ∀ y ∈ tsupport φ, ∀ v w : W, ρ y * inner ℝ (t'.symmL ℂ (e.symm y) v)
      (t'.symmL ℂ (e.symm y) w) = RCLike.re (inner ℂ v (k y w)))
    (a : ClassicalSymbol n V W m) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ∫ x, inner ℝ (e.sectionChartQuantization he t t' φ ψ hφ hψ a s x) (s' x) ∂μ =
      ∫ y, RCLike.re (inner ℂ (quantizeSchwartzValue a.toSymbol.coefficient
        (e.sectionCutoffPushforwardSchwartz he t ψ hψ s) y)
          (k y (e.sectionCutoffPushforwardSchwartz he t' φ hφ s' y))) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := W) (V := F)
  rw [integral_eq_setIntegral_target_smul hμ (hρ.aemeasurable e.open_target.measurableSet) hρ0
      (ContMDiffSection.continuous_inner _ _).continuousOn
      fun x hx ↦ by simp [sectionChartQuantization_apply_of_notMem he t t' φ ψ hφ hψ a s hx],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target)
      (f := fun y ↦ RCLike.re (inner ℂ (quantizeSchwartzValue a.toSymbol.coefficient
        (e.sectionCutoffPushforwardSchwartz he t ψ hψ s) y)
          (k y (e.sectionCutoffPushforwardSchwartz he t' φ hφ s' y)))) fun y hy ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (φ.tsupport_subset h)]]
  refine setIntegral_congr_fun e.open_target.measurableSet fun y hy ↦ ?_
  have hx : e.symm y ∈ e.source := e.map_target hy
  rw [sectionChartQuantization_apply_of_mem he t t' φ ψ hφ hψ a s hx, e.right_inv hy,
    sectionCutoffPushforwardSchwartz_apply]
  by_cases hφy : φ y = 0
  · simp [hφy]
  have hyφ : y ∈ tsupport φ := subset_tsupport _ hφy
  -- Write `s'` at `e⁻¹ y` through the frame `t'`, and read the inner product with the weight `k`.
  conv_lhs => rw [← t'.symmL_continuousLinearMapAt (R := ℂ) (hφ (mem_image_of_mem _ hyφ))
    (s' (e.symm y))]
  rw [smul_eq_mul, hkt y hyφ, RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_ofReal]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E] in
/-- In the chart and the frame `t'`, the pairing `∫ ⟪s, Op_e(b) s'⟫ dμ` is
`∫ Re ⟪w₁, k Op(b) w₂⟫ dy`, for the readings `w₁ = φ · t'(s ∘ e⁻¹)` and `w₂ = ψ · t(s' ∘ e⁻¹)` of
`s` and `s'`, when `ρ ⟪t'⁻¹ v, t'⁻¹ w⟫ = Re ⟪v, k w⟫` on the support of `φ`. -/
private theorem integral_inner_apply_sectionChartQuantization_eq (hρ : ContinuousOn ρ e.target)
    (hρ0 : ∀ y ∈ e.target, 0 ≤ ρ y)
    (hμ : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    {k : CoordinateSpace n → W →L[ℂ] W} (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (hφ : e.symm '' tsupport φ ⊆ t'.baseSet) (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
    (hkt : ∀ y ∈ tsupport φ, ∀ v w : W, ρ y * inner ℝ (t'.symmL ℂ (e.symm y) v)
      (t'.symmL ℂ (e.symm y) w) = RCLike.re (inner ℂ v (k y w)))
    (b : ClassicalSymbol n V W m) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∫ x, inner ℝ (s x) (e.sectionChartQuantization he t t' φ ψ hφ hψ b s' x) ∂μ =
      ∫ y, RCLike.re (inner ℂ (e.sectionCutoffPushforwardSchwartz he t' φ hφ s y)
        (k y (quantizeSchwartzValue b.toSymbol.coefficient
          (e.sectionCutoffPushforwardSchwartz he t ψ hψ s') y))) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := W) (V := F)
  rw [integral_eq_setIntegral_target_smul hμ (hρ.aemeasurable e.open_target.measurableSet) hρ0
      (ContMDiffSection.continuous_inner _ _).continuousOn
      fun x hx ↦ by simp [sectionChartQuantization_apply_of_notMem he t t' φ ψ hφ hψ b s' hx],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target)
      (f := fun y ↦ RCLike.re (inner ℂ (e.sectionCutoffPushforwardSchwartz he t' φ hφ s y)
        (k y (quantizeSchwartzValue b.toSymbol.coefficient
          (e.sectionCutoffPushforwardSchwartz he t ψ hψ s') y)))) fun y hy ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (φ.tsupport_subset h)]]
  refine setIntegral_congr_fun e.open_target.measurableSet fun y hy ↦ ?_
  have hx : e.symm y ∈ e.source := e.map_target hy
  rw [sectionChartQuantization_apply_of_mem he t t' φ ψ hφ hψ b s' hx, e.right_inv hy,
    sectionCutoffPushforwardSchwartz_apply]
  by_cases hφy : φ y = 0
  · simp [hφy]
  have hyφ : y ∈ tsupport φ := subset_tsupport _ hφy
  -- Write `s` at `e⁻¹ y` through the frame `t'`, and read the inner product with the weight `k`.
  conv_lhs => rw [← t'.symmL_continuousLinearMapAt (R := ℂ) (hφ (mem_image_of_mem _ hyφ))
    (s (e.symm y))]
  rw [smul_eq_mul, hkt y hyφ, RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_ofReal]

/-- **The formal adjoint of a chart quantization between bundles is the chart quantization of the
weighted adjoint symbol.** Let `μ` read in the chart `e` as `ρ(y) dy`, with `ρ` continuous and
nonnegative on the chart target, and let `g` and `k` be smooth weights on `ℝⁿ`, with `g(y)`
invertible, that read the fibre metrics of `E` and `F` in the frames `t` and `t'`:
`ρ ⟪t⁻¹ v, t⁻¹ w⟫ = Re ⟪v, g w⟫` on the support of `ψ` and `ρ ⟪t'⁻¹ v, t'⁻¹ w⟫ = Re ⟪v, k w⟫` on the
support of `φ`. For a classical symbol `a` with compact spatial support, let `a^♯ = g⁻¹ (k† a)*` be
its weighted adjoint symbol (`TauCeti.ClassicalSymbol.weightedAdjoint`). Then the chart quantization
of `a^♯` from `F` to `E`, localized by `ψ` and `φ`, is a formal adjoint of the chart quantization of
`a` from `E` to `F`, localized by `φ` and `ψ`:

`∫ ⟪Op_e(a) s, s'⟫ dμ = ∫ ⟪s, Op_e(a^♯) s'⟫ dμ`

for all smooth sections `s` of `E` and `s'` of `F`. -/
theorem integral_inner_sectionChartQuantization_weightedAdjoint (hρ : ContinuousOn ρ e.target)
    (hρ0 : ∀ y ∈ e.target, 0 ≤ ρ y)
    (hμ : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
    {g : CoordinateSpace n → V →L[ℂ] V} (hg : ContDiff ℝ ∞ g) (hgi : ∀ y, (g y).IsInvertible)
    (hgt : ∀ y ∈ tsupport ψ, ∀ v w : V, ρ y * inner ℝ (t.symmL ℂ (e.symm y) v)
      (t.symmL ℂ (e.symm y) w) = RCLike.re (inner ℂ v (g y w)))
    {k : CoordinateSpace n → W →L[ℂ] W} (hk : ContDiff ℝ ∞ k)
    (hkt : ∀ y ∈ tsupport φ, ∀ v w : W, ρ y * inner ℝ (t'.symmL ℂ (e.symm y) v)
      (t'.symmL ℂ (e.symm y) w) = RCLike.re (inner ℂ v (k y w)))
    {a : ClassicalSymbol n V W m} (ha : a.toSymbol.HasCompactSpatialSupport)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ∫ x, inner ℝ (e.sectionChartQuantization he t t' φ ψ hφ hψ a s x) (s' x) ∂μ =
      ∫ x, inner ℝ (s x)
        (e.sectionChartQuantization he t' t ψ φ hψ hφ (a.weightedAdjoint ha hg hgi hk) s' x)
        ∂μ := by
  -- The readings `w₁ = ψ · t(s ∘ e⁻¹)` and `w₂ = φ · t'(s' ∘ e⁻¹)` of `s` and `s'` in the chart.
  set w₁ := e.sectionCutoffPushforwardSchwartz he t ψ hψ s
  set w₂ := e.sectionCutoffPushforwardSchwartz he t' φ hφ s'
  rw [integral_inner_sectionChartQuantization_apply_eq he t t' hρ hρ0 hμ φ ψ hφ hψ hkt a s s',
    integral_inner_apply_sectionChartQuantization_eq he t' t hρ hρ0 hμ ψ φ hψ hφ hgt _ s s']
  -- Both integrands are continuous and vanish off the supports of `φ` and `ψ` respectively.
  have hcs (χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {f : CoordinateSpace n → ℂ}
      (hf : ∀ y, χ y = 0 → f y = 0) : HasCompactSupport f :=
    χ.hasCompactSupport.mono' fun y hy ↦ by_contra fun h ↦ hy (hf y
      (image_eq_zero_of_notMem_tsupport h))
  have h₁ := (((a.toSymbol.contDiff_quantizeSchwartzValue w₁).continuous).inner
    (hk.continuous.clm_apply (SchwartzMap.continuous w₂))).integrable_of_hasCompactSupport
    (μ := volume) (hcs φ fun y hy ↦ by simp [w₂, hy])
  have h₂ := ((SchwartzMap.continuous w₁).inner (hg.continuous.clm_apply
    ((a.weightedAdjoint ha hg hgi hk).toSymbol.contDiff_quantizeSchwartzValue
      w₂).continuous)).integrable_of_hasCompactSupport (μ := volume)
    (hcs ψ fun y hy ↦ by simp [w₁, hy])
  rw [integral_re h₁, integral_re h₂, ClassicalSymbol.toSymbol_weightedAdjoint,
    Symbol.integral_inner_quantizeSchwartzValue_weightedAdjoint a.toSymbol ha hg hgi hk w₁ w₂]

end OpenPartialHomeomorph

namespace TauCeti

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, IsScalarTower ℝ ℂ (F x)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {t : Trivialization V (π V E)} [MemTrivializationAtlas t]
  {t' : Trivialization W (π W F)} [MemTrivializationAtlas t']
  {hE : e.source ⊆ t.baseSet} {hF : e.source ⊆ t'.baseSet}

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- A cutoff read on `M` through a chart is real, so it moves from one side of a real inner
product of vectors of a complex vector space to the other. -/
private theorem inner_complexCutoffPullback_smul_left {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [Module ℂ G] [IsScalarTower ℝ ℂ G] (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (x : M) (v w : G) :
    inner ℝ (e.complexCutoffPullback he φ 1 x • v) w =
      inner ℝ v (e.complexCutoffPullback he φ 1 x • w) := by
  have h (u : G) : ((e.cutoffPullback he φ 1 x : ℝ) : ℂ) • u = e.cutoffPullback he φ 1 x • u :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) _ u).symm
  rw [e.complexCutoffPullback_one_apply he, h, h, real_inner_smul_left, real_inner_smul_right]

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {ρ : CoordinateSpace n → ℝ}

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [FiniteDimensional ℂ W] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The pairing `∫ ⟪ψ P (φ s), s'⟫ dμ` of the compression of `P` by cutoffs in a chart with a smooth
section is `∫ ⟪s, φ Q (ψ s')⟫ dμ` for a formal adjoint `Q` of `P`, and both pairings are
integrable. -/
private theorem integral_inner_smul_comp_comp_smul_eq (hρ : ContinuousOn ρ e.target)
    (hμe : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    Integrable (fun x ↦ inner ℝ ((e.complexCutoffPullback he ψ 1 •
      (P ∘ₗ (e.complexCutoffPullback he φ 1 • LinearMap.id))) s x) (s' x)) μ ∧
    Integrable (fun x ↦ inner ℝ (s x) ((e.complexCutoffPullback he φ 1 •
      (Q ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id))) s' x)) μ ∧
    ∫ x, inner ℝ ((e.complexCutoffPullback he ψ 1 •
        (P ∘ₗ (e.complexCutoffPullback he φ 1 • LinearMap.id))) s x) (s' x) ∂μ =
      ∫ x, inner ℝ (s x) ((e.complexCutoffPullback he φ 1 •
        (Q ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id))) s' x) ∂μ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := W) (V := F)
  -- The cutoffs vanish off the images of their supports.
  have hzero (χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {x : M} (hx : x ∉ e.symm '' tsupport χ) :
      e.complexCutoffPullback he χ 1 x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (e.tsupport_complexCutoffPullback_subset he χ _ h)
  refine ⟨e.integrable_of_support_subset_symm_image hμe hρ
      (ContMDiffSection.continuous_inner _ _).continuousOn ψ.hasCompactSupport.isCompact
      ψ.tsupport_subset fun x hx ↦ by_contra fun h ↦ hx (by simp [hzero ψ h]),
    e.integrable_of_support_subset_symm_image hμe hρ
      (ContMDiffSection.continuous_inner _ _).continuousOn φ.hasCompactSupport.isCompact
      φ.tsupport_subset fun x hx ↦ by_contra fun h ↦ hx (by simp [hzero φ h]), ?_⟩
  -- The cutoffs are real, so they move from one side of the pairing to the other.
  have hc (χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} :
      IsCompact (e.complexCutoffPullback he χ 1 • G).tsupport :=
    (e.hasCompactSupport_complexCutoffPullback he χ 1).isCompact.of_isClosed_subset
      (ContMDiffSection.isClosed_tsupport _)
      ((ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ _).trans
        inter_subset_left)
  calc ∫ x, inner ℝ ((e.complexCutoffPullback he ψ 1 •
          (P ∘ₗ (e.complexCutoffPullback he φ 1 • LinearMap.id))) s x) (s' x) ∂μ
      _ = ∫ x, inner ℝ (P (e.complexCutoffPullback he φ 1 • s) x)
          ((e.complexCutoffPullback he ψ 1 • s') x) ∂μ := integral_congr_ae
        (Eventually.of_forall fun x ↦ by simp [inner_complexCutoffPullback_smul_left])
      _ = ∫ x, inner ℝ ((e.complexCutoffPullback he φ 1 • s) x)
          (Q (e.complexCutoffPullback he ψ 1 • s') x) ∂μ :=
        hPQ.integral_inner_eq (Or.inl (hc φ))
      _ = _ := integral_congr_ae
        (Eventually.of_forall fun x ↦ by simp [inner_complexCutoffPullback_smul_left])

/-- **The full symbol of a formal adjoint between bundles.** Let `μ` be a measure on `M` with a
smooth positive density, reading in the chart `e` as `ρ(y) dy`, and let the fibres of `E` and `F`
carry smooth real inner products invariant under multiplication by `i`. Let `g` and `k` be smooth
weights on `ℝⁿ`, with `g(y)` invertible, which read the density and the fibre metrics in the frames
`t` and `t'` on the chart target: `ρ ⟪t⁻¹ v, t⁻¹ w⟫ = Re ⟪v, g w⟫` and
`ρ ⟪t'⁻¹ v, t'⁻¹ w⟫ = Re ⟪v, k w⟫`. Let `Q` be a formal adjoint of `P` for `μ`. If `a` is a full
symbol of `P` in `e`, `t`, `t'`, then every classical symbol `c` with
`c ∼ ∑ⱼ weightedAdjointTerm a j`, an asymptotic sum of the terms
`g⁻¹ ((-i)^j / j!) ∑_{|w| = j} (∂_x^w ∂_ξ^w (k† a))†` of the weighted adjoint expansion of `a`, is a
full symbol of `Q` in `e`, `t'`, `t`. -/
theorem HasSectionChartFullSymbol.of_isFormalAdjoint [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hEi : ∀ x (v w : E x), inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w)
    (hFi : ∀ x (v w : F x), inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w)
    (hρ : ContinuousOn ρ e.target) (hρ0 : ∀ y ∈ e.target, 0 ≤ ρ y)
    (hμe : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    {g : CoordinateSpace n → V →L[ℂ] V} (hg : ContDiff ℝ ∞ g) (hgi : ∀ y, (g y).IsInvertible)
    (hgt : ∀ y ∈ e.target, ∀ v w : V, ρ y * inner ℝ (t.symmL ℂ (e.symm y) v)
      (t.symmL ℂ (e.symm y) w) = RCLike.re (inner ℂ v (g y w)))
    {k : CoordinateSpace n → W →L[ℂ] W} (hk : ContDiff ℝ ∞ k)
    (hkt : ∀ y ∈ e.target, ∀ v w : W, ρ y * inner ℝ (t'.symmL ℂ (e.symm y) v)
      (t'.symmL ℂ (e.symm y) w) = RCLike.re (inner ℂ v (k y w)))
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    {a : ClassicalSymbol n V W m} {c : ClassicalSymbol n W V m}
    (ha : HasSectionChartFullSymbol P he t hE t' hF a)
    (hc : Symbol.IsAsymptoticSum (m := fun j : ℕ ↦ m - j) (Symbol.inclusion (by simp) c.toSymbol)
      (Symbol.weightedAdjointTerm a.toSymbol hg hgi hk)) :
    HasSectionChartFullSymbol Q he t' hF t hE c := by
  refine hasSectionChartFullSymbol_iff.2 fun φ ψ ↦ ?_
  have hφE := (e.symm_image_tsupport_subset_source φ).trans hE
  have hψF := (e.symm_image_tsupport_subset_source ψ).trans hF
  -- A cutoff `θ` equal to `1` near the supports of `φ` and `ψ`.
  obtain ⟨θ, hθ, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨e.target, e.open_target⟩)
    (n := ⊤) (φ.hasCompactSupport.isCompact.union ψ.hasCompactSupport.isCompact)
    (union_subset φ.tsupport_subset ψ.tsupport_subset)
  -- The symbol `p = θ a`, with compact spatial support, and its weighted adjoint `d = p^♯`.
  set p := ClassicalSymbol.smulLeft (Complex.ofRealCLM.contDiff.comp θ.contDiff) a
  have hp : p.toSymbol.HasCompactSpatialSupport := ClassicalSymbol.hasCompactSpatialSupport_smulLeft
    _ a (θ.hasCompactSupport.comp_left Complex.ofReal_zero)
  set d := p.weightedAdjoint hp hg hgi hk
  set Φ := e.complexCutoffPullback he φ 1
  set Ψ := e.complexCutoffPullback he ψ 1
  -- `ψ P φ - Op_e(p)` has order `-∞`, since `θ = 1` on the support of `ψ`.
  have hR : Ψ • (P ∘ₗ (Φ • LinearMap.id)) - e.sectionChartQuantization he t t' ψ φ hψF hφE p ∈
      sectionSmoothingPseudodifferentialOperators := by
    rw [e.sectionChartQuantization_smulLeft he t t' ψ φ hψF hφE a _ fun y hy ↦ by
      simp [hθ.self_of_nhdsSet y (subset_union_right hy)]]
    exact hasSectionChartFullSymbol_iff.1 ha ψ φ
  -- Its formal adjoint `φ Q ψ - Op_e(d)` has order `-∞` as well.
  have hD : Φ • (Q ∘ₗ (Ψ • LinearMap.id)) - e.sectionChartQuantization he t' t φ ψ hφE hψF d ∈
      sectionSmoothingPseudodifferentialOperators := by
    refine mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun m' ↦
      mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hEi hFi
        (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
          m' hR) ?_ (LinearMap.isFormalAdjoint_iff.2 fun s s' _ ↦ ?_)
    · have h := (isSectionProperlySupported_smul_comp_comp_smul (P := Q)
        (e.hasCompactSupport_complexCutoffPullback he φ 1)
        (e.hasCompactSupport_complexCutoffPullback he ψ 1)).add
        ((e.isSectionProperlySupported_sectionChartQuantization he t' t φ ψ hφE hψF d).smul (-1))
      convert h using 1
      rw [neg_one_smul, sub_eq_add_neg]
    -- Split the pairings: `φ Q ψ` is a formal adjoint of `ψ P φ`, and `Op_e(d)` of `Op_e(p)`.
    obtain ⟨hint₁, hint₂, hadj⟩ := integral_inner_smul_comp_comp_smul_eq hρ hμe hPQ φ ψ s s'
    simp only [LinearMap.coe_restrictScalars, LinearMap.sub_apply, ContMDiffSection.coe_sub,
      Pi.sub_apply, inner_sub_left, inner_sub_right]
    rw [integral_sub hint₁ (e.integrable_inner_sectionChartQuantization_apply he t t' hρ hμe ψ φ
        hψF hφE p s s'),
      integral_sub hint₂ (e.integrable_inner_apply_sectionChartQuantization he t' t hρ hμe φ ψ
        hφE hψF d s s'), hadj,
      e.integral_inner_sectionChartQuantization_weightedAdjoint he t t' hρ hρ0 hμe ψ φ hψF hφE hg
        hgi (fun y hy ↦ hgt y (φ.tsupport_subset hy)) hk
        (fun y hy ↦ hkt y (ψ.tsupport_subset hy)) hp s s']
  -- `Op_e(d) - Op_e(c)` has order `-∞`, since `θ = 1` near the support of `φ`.
  rw [← sub_add_sub_cancel _ (e.sectionChartQuantization he t' t φ ψ hφE hψF d)]
  exact add_mem hD
    (OpenPartialHomeomorph.sectionChartQuantization_weightedAdjoint_smulLeft_sub_mem he t t' hφE
      hψF (hθ.filter_mono (nhdsSet_mono subset_union_left)) hg hgi hk a hc)

end TauCeti
