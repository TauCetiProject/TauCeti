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
import TauCeti.Analysis.Calculus.ContDiff.InvertibleOperatorField
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing
import TauCeti.Geometry.Manifold.Measure.Chart.Basic
import TauCeti.Geometry.Manifold.Measure.Chart.Subchart
import TauCeti.Geometry.Manifold.VectorBundle.Section.Gram
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.VectorBundle.Section
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# The full symbol of a formal adjoint between vector bundles

Let `M` be a manifold modelled on `ℝⁿ`, `E` and `F` smooth complex vector bundles over `M` with
model fibres `V` and `W`, whose fibres carry smooth real inner products invariant under
multiplication by `i` (the real parts of Hermitian metrics), and `μ` a measure on `M` with a smooth
positive density. Let `Q : Γ(F) → Γ(E)` be a formal adjoint of `P : Γ(E) → Γ(F)` for `μ`
(`LinearMap.IsFormalAdjoint`). This file computes the full symbol of `Q` in a chart `e` and frames
`t` of `E` and `t'` of `F` (`TauCeti.HasSectionChartFullSymbol`) from that of `P`.

Read in the chart and the frames, the pairing of sections is weighted. If `μ` reads in `e` as
`ρ(y) dy` and the fibre metrics read in the frames as the Gram operators `h_E(y)` on `V` and
`h_F(y)` on `W`, then `∫ ⟪s₁, s₂⟫ dμ` is `∫ Re ⟪t s₁, g (t s₂)⟫ dy` for the weight `g = ρ h_E`, and
likewise with the weight `k = ρ h_F` for `F`. The weights are given here as smooth operator-valued
functions `g` on `V` and `k` on `W` defined on all of `ℝⁿ`, with `g(y)` invertible, related to the
density and the metrics over the chart target by

`Re ⟪v, g(y) w⟫ = ρ(y) ⟪t⁻¹_{e⁻¹ y} v, t⁻¹_{e⁻¹ y} w⟫`,

and likewise for `k`. Read in the chart and the frames, `Q` is then `g⁻¹ Op(a)* k` modulo order
`-∞`, so its full symbol is the weighted adjoint symbol of the full symbol `a` of `P`, which has
the weighted adjoint expansion (`TauCeti.Symbol.weightedAdjointTerm`)

`∑ⱼ g⁻¹ ((-i)^j / j!) ∑_{|w| = j} (∂_x^w ∂_ξ^w (k† a))†`

with Hermitian matrix adjoints. Every classical symbol `c ∼ ∑ⱼ weightedAdjointTerm a j` is a full
symbol of `Q` in `e`, `t'`, `t` (`TauCeti.HasSectionChartFullSymbol.of_isFormalAdjoint`). The
leading term `g⁻¹ a† k` is the pointwise adjoint of `a(y, ξ)` for the fibre metrics, and the next
term already involves the derivatives of `k`, so of the density and of the metric of `F` in the
frame `t'`.

The proof follows the scalar case `TauCeti.HasChartFullSymbol.of_forall_integral_inner_eq`. Its
main step is the formal adjoint of a chart quantization between bundles: for a symbol `a` with
compact spatial support, the chart quantization of its weighted adjoint symbol `a^♯ = g⁻¹ (k† a)*`
(`TauCeti.ClassicalSymbol.weightedAdjoint`) is a formal adjoint of the chart quantization of `a`
(`OpenPartialHomeomorph.integral_inner_sectionChartQuantization_weightedAdjoint`). In the chart,
both pairings become the two sides of the weighted adjoint identity
`TauCeti.Symbol.integral_inner_quantizeSchwartzValue_weightedAdjoint` on `ℝⁿ`.

**Weights in relatively compact charts.** Over the chart target, `ρ h_E` is smooth and positive
definite, but it need not extend smoothly to `ℝⁿ`. When the chart target lies in a compact subset
`K` of the target of a larger chart `e₁` with the same inverse, it does: `ρ` and `h_E` are smooth on
the target of `e₁`, and a cutoff equal to `1` near `K` interpolates `ρ h_E` with the identity into
a weight on `ℝⁿ` that is invertible everywhere
(`TauCeti.exists_contDiff_isInvertible_re_inner_eq_mul_inner`, from
`ContDiffOn.exists_contDiff_isInvertible_eqOn` and the smooth Gram operators
`Bundle.Trivialization.exists_contMDiffOn_inner_apply_eq`). The density of `μ` in `e₁` is its
density in `e` (`OpenPartialHomeomorph.map_restrict_source_eq_restrict_map_restrict_source`). In
such charts the computation therefore applies to every formal adjoint, with no hypothesis on the
weights
(`TauCeti.exists_forall_hasSectionChartFullSymbol_weightedAdjoint_of_isFormalAdjoint`), and it
gives an explicit full symbol: for `θ` smooth with compact support and equal to `1` on the chart
target, the weighted adjoint symbol `(θ a)^♯` of `θ a` is a full symbol of `Q`
(`TauCeti.HasSectionChartFullSymbol.weightedAdjoint_of_isFormalAdjoint`).

## Main results

* `OpenPartialHomeomorph.integral_inner_sectionChartQuantization_weightedAdjoint`: the chart
  quantization of the weighted adjoint symbol is a formal adjoint of the chart quantization.
* `OpenPartialHomeomorph.integrable_inner_sectionChartQuantization_apply`,
  `OpenPartialHomeomorph.integrable_inner_apply_sectionChartQuantization`: the pairings of a chart
  quantization between bundles with smooth sections are integrable.
* `sectionChartQuantization_weightedAdjoint_sub_mem_sectionSmoothingPseudodifferentialOperators`,
  in the namespace `OpenPartialHomeomorph`:
  near the support of the output cutoff, an asymptotic sum of the weighted adjoint expansion has
  the same chart quantization as the weighted adjoint symbol, modulo order `-∞`.
* `TauCeti.HasSectionChartFullSymbol.of_isFormalAdjoint`: the full symbol of a formal adjoint
  between bundles in a chart and frames is an asymptotic sum of the weighted adjoint expansion of
  the full symbol of the operator.
* `TauCeti.HasSectionChartFullSymbol.weightedAdjoint_of_isFormalAdjoint`: the weighted adjoint
  symbol of a cut-off full symbol of the operator is a full symbol of the formal adjoint.
* `TauCeti.exists_contDiff_isInvertible_re_inner_eq_mul_inner`: weights on all of `ℝⁿ` reading
  a density and a fibre metric over a compact subset of a chart target.
* `TauCeti.exists_forall_hasSectionChartFullSymbol_weightedAdjoint_of_isFormalAdjoint`: in a chart
  relatively compact in a larger chart, weights exist, and the weighted adjoint symbols of the
  cut-off full symbols of the operator are full symbols of every formal adjoint.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.7 and
  §18.1 after Definition 18.1.20.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (2.3) and §8.
-/

public section

noncomputable section

open Bundle Filter Set MeasureTheory TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap Topology RealInnerProductSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]

/-! ### Localized chart quantizations of weighted adjoint symbols -/

section Smoothing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] {m : ℝ}

namespace OpenPartialHomeomorph

variable [T2Space M] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']

include he

/-- **Localized chart quantizations of a weighted adjoint symbol between bundles.** Let `θ` be a
cutoff equal to `1` near the support of `φ`, and let `c ∼ ∑ⱼ weightedAdjointTerm a j` be a
classical symbol with the weighted adjoint expansion of the classical symbol `a` for weights `g`
and `k`. Then the chart quantizations from `F` to `E` by `φ` and `ψ` of the weighted adjoint
`(θ a)^♯` of `θ a` and of `c` differ by an operator of order `-∞`: where `φ ≠ 0`, the factor `θ`
is invisible to the terms of the expansion. -/
theorem sectionChartQuantization_weightedAdjoint_sub_mem_sectionSmoothingPseudodifferentialOperators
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
      sectionChartQuantization_eq_add he t' t φ ψ hφ hψ d (b := c) (c := d - c)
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

end OpenPartialHomeomorph

end Smoothing

/-! ### Integrability of pairings with chart quantizations -/

section Integrable

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F]
  [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContinuousRiemannianBundle W F] {m : ℝ}

namespace OpenPartialHomeomorph

variable [T2Space M] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} {ρ : CoordinateSpace n → ℝ}

include he

/-- The pairing `x ↦ ⟪Op_e(a) s (x), s' (x)⟫` of a chart quantization between bundles with a smooth
section is integrable, for a measure with a continuous chart density. This is the bundle
counterpart of `OpenPartialHomeomorph.integrable_inner_chartQuantization_apply`. -/
theorem integrable_inner_sectionChartQuantization_apply (hρ : ContinuousOn ρ e.target)
    (hμ : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) (a : ClassicalSymbol n V W m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    Integrable (fun x ↦ ⟪e.sectionChartQuantization he t t' φ ψ hφ hψ a s x, s' x⟫) μ :=
  integrable_of_support_subset_symm_image hμ hρ
    (ContMDiffSection.continuous_inner _ _).continuousOn φ.hasCompactSupport.isCompact
    φ.tsupport_subset fun x hx ↦ tsupport_sectionChartQuantization_subset he t t' φ ψ hφ hψ a s
      ((e.sectionChartQuantization he t t' φ ψ hφ hψ a s).mem_tsupport_of_ne_zero
        fun h ↦ hx (by simp [h]))

/-- The pairing `x ↦ ⟪s (x), Op_e(a) s' (x)⟫` of a smooth section with a chart quantization between
bundles is integrable, for a measure with a continuous chart density. This is the bundle
counterpart of `OpenPartialHomeomorph.integrable_inner_apply_chartQuantization`. -/
theorem integrable_inner_apply_sectionChartQuantization (hρ : ContinuousOn ρ e.target)
    (hμ : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) (a : ClassicalSymbol n V W m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    Integrable (fun x ↦ ⟪s x, e.sectionChartQuantization he t t' φ ψ hφ hψ a s' x⟫) μ :=
  (integrable_inner_sectionChartQuantization_apply he t t' hρ hμ φ ψ hφ hψ a s' s).congr
    (Eventually.of_forall fun _ ↦ real_inner_comm _ _)

end OpenPartialHomeomorph

end Integrable

/-! ### Formal adjoints for Hermitian metrics -/

section Metric

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F] {m : ℝ}

namespace OpenPartialHomeomorph

variable [T2Space M] {e : OpenPartialHomeomorph M (CoordinateSpace n)} {ρ : CoordinateSpace n → ℝ}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']

include he

section Reading

variable [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] {g : CoordinateSpace n → V →L[ℂ] V}

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- In the chart and the frame, the pairing of `t⁻¹ (χ X)` with a section `s` is the weighted
pairing of `X` with the reading `χ · t (s ∘ e⁻¹)` of `s`. -/
private theorem mul_inner_symmL_smul_eq_re_inner
    {χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχ : e.symm '' tsupport χ ⊆ t.baseSet)
    (hgρ : ∀ y ∈ tsupport χ, ∀ v w : V, RCLike.re (inner ℂ v (g y w)) =
      ρ y * ⟪t.symmL ℂ (e.symm y) v, t.symmL ℂ (e.symm y) w⟫) (X : V)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (y : CoordinateSpace n) :
    ρ y * ⟪t.symmL ℂ (e.symm y) (χ y • X), s (e.symm y)⟫ =
      RCLike.re (inner ℂ X (g y (e.sectionCutoffPushforwardSchwartz he t χ hχ s y))) := by
  rw [sectionCutoffPushforwardSchwartz_apply]
  by_cases hχy : χ y = 0
  · simp [hχy]
  -- Over the support of `χ` the frame `t` is defined, so `s = t⁻¹ (t s)` there.
  have hb : e.symm y ∈ t.baseSet := hχ ⟨y, subset_tsupport _ hχy, rfl⟩
  conv_lhs => rw [← t.symmL_continuousLinearMapAt (R := ℂ) hb (s (e.symm y))]
  rw [← hgρ y (subset_tsupport _ hχy), (g y).map_smul_of_tower,
    RCLike.real_smul_eq_coe_smul (K := ℂ) (χ y) X,
    RCLike.real_smul_eq_coe_smul (K := ℂ) (χ y) (g y _), inner_smul_real_left,
    inner_smul_real_right]

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- The pairing of a section `s` with `t⁻¹ (χ X)`, read in the chart and the frame: the mirror
image of `mul_inner_symmL_smul_eq_re_inner`. -/
private theorem mul_inner_apply_symmL_smul_eq_re_inner
    {χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχ : e.symm '' tsupport χ ⊆ t.baseSet)
    (hgρ : ∀ y ∈ tsupport χ, ∀ v w : V, RCLike.re (inner ℂ v (g y w)) =
      ρ y * ⟪t.symmL ℂ (e.symm y) v, t.symmL ℂ (e.symm y) w⟫) (X : V)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (y : CoordinateSpace n) :
    ρ y * ⟪s (e.symm y), t.symmL ℂ (e.symm y) (χ y • X)⟫ =
      RCLike.re (inner ℂ (e.sectionCutoffPushforwardSchwartz he t χ hχ s y) (g y X)) := by
  by_cases hy : y ∈ tsupport χ
  · rw [real_inner_comm, mul_inner_symmL_smul_eq_re_inner he t hχ hgρ X s y, hgρ y hy, hgρ y hy,
      real_inner_comm]
  · simp [sectionCutoffPushforwardSchwartz_apply, image_eq_zero_of_notMem_tsupport hy]

end Reading

section Adjoint

variable [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

omit [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (F x)] in
/-- **The formal adjoint of a chart quantization between bundles is the chart quantization of the
weighted adjoint symbol.** Let `μ` read in the chart `e` as `ρ(y) dy`, with `ρ` a.e. measurable
and a.e. nonnegative on the chart target. Let `g` and `k` be smooth weights on `V` and `W`, with
`g(y)` invertible, reading the density and the fibre metrics of
`E` and `F` in the frames `t` and `t'`: `Re ⟪v, g(y) w⟫ = ρ(y) ⟪t⁻¹ v, t⁻¹ w⟫` at `e⁻¹ y` on the
support of `ψ`, and `Re ⟪v, k(y) w⟫ = ρ(y) ⟪t'⁻¹ v, t'⁻¹ w⟫` at `e⁻¹ y` on the support of `φ`.
For a classical symbol `a` with compact spatial support, let `a^♯ = g⁻¹ (k† a)*` be its weighted
adjoint symbol (`TauCeti.ClassicalSymbol.weightedAdjoint`). Then the chart quantization of `a^♯`
from `F` to `E`, localized by `ψ` and `φ`, is a formal adjoint of the chart quantization of `a`
from `E` to `F` localized by `φ` and `ψ`:

`∫ ⟪Op_e(a) u, v⟫ dμ = ∫ ⟪u, Op_e(a^♯) v⟫ dμ`

for all smooth sections `u` of `E` and `v` of `F`. -/
theorem integral_inner_sectionChartQuantization_weightedAdjoint
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
    [IsContinuousRiemannianBundle V E] [IsContinuousRiemannianBundle W F]
    (hρ : AEMeasurable ρ (volume.restrict e.target))
    (hρ0 : ∀ᵐ y ∂volume.restrict e.target, 0 ≤ ρ y)
    (hμ : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
    {g : CoordinateSpace n → V →L[ℂ] V} (hg : ContDiff ℝ ∞ g) (hgi : ∀ y, (g y).IsInvertible)
    {k : CoordinateSpace n → W →L[ℂ] W} (hk : ContDiff ℝ ∞ k)
    (hgρ : ∀ y ∈ tsupport ψ, ∀ v w : V, RCLike.re (inner ℂ v (g y w)) =
      ρ y * ⟪t.symmL ℂ (e.symm y) v, t.symmL ℂ (e.symm y) w⟫)
    (hkρ : ∀ y ∈ tsupport φ, ∀ v w : W, RCLike.re (inner ℂ v (k y w)) =
      ρ y * ⟪t'.symmL ℂ (e.symm y) v, t'.symmL ℂ (e.symm y) w⟫) {a : ClassicalSymbol n V W m}
    (ha : a.toSymbol.HasCompactSpatialSupport) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ∫ x, ⟪e.sectionChartQuantization he t t' φ ψ hφ hψ a u x, v x⟫ ∂μ =
      ∫ x, ⟪u x, e.sectionChartQuantization he t' t ψ φ hψ hφ
        (a.weightedAdjoint ha hg hgi hk) v x⟫ ∂μ := by
  -- The readings `w₁ = ψ · t (u ∘ e⁻¹)` and `w₂ = φ · t' (v ∘ e⁻¹)` of `u` and `v`.
  set w₁ := e.sectionCutoffPushforwardSchwartz he t ψ hψ u
  set w₂ := e.sectionCutoffPushforwardSchwartz he t' φ hφ v
  set d := a.weightedAdjoint ha hg hgi hk
  have hw₁ : HasCompactSupport w₁ := ψ.hasCompactSupport.mono fun y hy ↦ hy ∘ fun h ↦ by
    simp [w₁, h]
  have hw₂ : HasCompactSupport w₂ := φ.hasCompactSupport.mono fun y hy ↦ hy ∘ fun h ↦ by
    simp [w₂, h]
  have hread {f : M → ℝ} (hf : Continuous f) (hf0 : ∀ x ∉ e.source, f x = 0)
      {G : CoordinateSpace n → ℝ} (hG : ∀ y ∈ e.target, ρ y * f (e.symm y) = G y)
      (hG0 : ∀ y ∉ e.target, G y = 0) : ∫ x, f x ∂μ = ∫ y, G y := by
    rw [integral_eq_setIntegral_target_smul hμ hρ hρ0
        (hμ ▸ ((hf.comp_continuousOn e.continuousOn_symm).aestronglyMeasurable
          e.open_target.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _))
        (ae_of_all _ hf0), ← setIntegral_eq_integral_of_forall_compl_eq_zero hG0]
    exact setIntegral_congr_fun e.open_target.measurableSet hG
  -- In the chart, `∫ ⟪Op_e(a) u, v⟫ dμ = ∫ Re ⟪Op(a) w₁, k w₂⟫ dy`.
  have h₁ : ∫ x, ⟪e.sectionChartQuantization he t t' φ ψ hφ hψ a u x, v x⟫ ∂μ =
      ∫ y, RCLike.re (inner ℂ (quantizeSchwartzValue a.toSymbol.coefficient w₁ y) (k y (w₂ y))) :=
    hread (ContMDiffSection.continuous_inner _ _)
      (fun x hx ↦ by simp [sectionChartQuantization_apply_of_notMem he t t' φ ψ hφ hψ a u hx])
      (fun y hy ↦ by
        rw [sectionChartQuantization_apply_of_mem he t t' φ ψ hφ hψ a u (e.map_target hy),
          e.right_inv hy]
        exact mul_inner_symmL_smul_eq_re_inner he t' hφ hkρ _ v y)
      fun y hy ↦ by simp [w₂, image_eq_zero_of_notMem_tsupport fun h ↦ hy (φ.tsupport_subset h)]
  -- Likewise `∫ ⟪u, Op_e(a^♯) v⟫ dμ = ∫ Re ⟪w₁, g Op(a^♯) w₂⟫ dy`.
  have h₂ : ∫ x, ⟪u x, e.sectionChartQuantization he t' t ψ φ hψ hφ d v x⟫ ∂μ =
      ∫ y, RCLike.re (inner ℂ (w₁ y) (g y (quantizeSchwartzValue d.toSymbol.coefficient w₂ y))) :=
    hread (ContMDiffSection.continuous_inner _ _)
      (fun x hx ↦ by simp [sectionChartQuantization_apply_of_notMem he t' t ψ φ hψ hφ d v hx])
      (fun y hy ↦ by
        rw [sectionChartQuantization_apply_of_mem he t' t ψ φ hψ hφ d v (e.map_target hy),
          e.right_inv hy]
        exact mul_inner_apply_symmL_smul_eq_re_inner he t hψ hgρ _ u y)
      fun y hy ↦ by simp [w₁, image_eq_zero_of_notMem_tsupport fun h ↦ hy (ψ.tsupport_subset h)]
  -- Both integrands have compact support, and on `ℝⁿ` the weighted adjoint identity applies.
  have hint₁ : Integrable fun y ↦
      inner ℂ (quantizeSchwartzValue a.toSymbol.coefficient w₁ y) (k y (w₂ y)) :=
    ((a.toSymbol.contDiff_quantizeSchwartzValue w₁).continuous.inner
      (hk.continuous.clm_apply w₂.continuous)).integrable_of_hasCompactSupport
      (hw₂.mono fun y hy ↦ hy ∘ fun h ↦ by simp [h])
  have hint₂ : Integrable fun y ↦
      inner ℂ (w₁ y) (g y (quantizeSchwartzValue d.toSymbol.coefficient w₂ y)) :=
    (w₁.continuous.inner (hg.continuous.clm_apply
      (d.toSymbol.contDiff_quantizeSchwartzValue w₂).continuous)).integrable_of_hasCompactSupport
      (hw₁.mono fun y hy ↦ hy ∘ fun h ↦ by simp [h])
  rw [h₁, h₂, integral_re hint₁, integral_re hint₂, ClassicalSymbol.toSymbol_weightedAdjoint,
    Symbol.integral_inner_quantizeSchwartzValue_weightedAdjoint a.toSymbol ha hg hgi hk w₁ w₂]

end Adjoint

end OpenPartialHomeomorph

namespace TauCeti

omit [FiniteDimensional ℂ V] [∀ x, IsScalarTower ℝ ℂ (E x)] [VectorBundle ℂ V E] in
/-- In positive rank the metric weight determines a continuous density, which is positive almost
everywhere by comparison with the smooth density of the same measure. -/
private theorem aemeasurable_ae_pos_of_re_inner_eq_mul_inner [Nontrivial V]
    [IsContinuousRiemannianBundle V E] {t : Trivialization V (π V E)} [t.IsLinear ℂ]
    [T2Space M] [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
    [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (hE : e.source ⊆ t.baseSet)
    {ρ : CoordinateSpace n → ℝ} (hμe : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    {g : CoordinateSpace n → V →L[ℂ] V} (hg : ContinuousOn g e.target)
    (hgρ : ∀ y ∈ e.target, ∀ v w : V, RCLike.re (inner ℂ v (g y w)) =
      ρ y * ⟪t.symmL ℂ (e.symm y) v, t.symmL ℂ (e.symm y) w⟫) :
    AEMeasurable ρ (volume.restrict e.target) ∧ ∀ᵐ y ∂volume.restrict e.target, 0 < ρ y := by
  -- Evaluate the weight on one nonzero vector and divide by the squared length of its lift.
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have ht : MapsTo e.symm e.target t.baseSet := fun _ hy ↦ hE (e.map_target hy)
  have hs := (t.continuousOn_mk_symmL (𝕜 := ℂ) v).comp e.continuousOn_symm ht
  have hne (y : CoordinateSpace n) (hy : y ∈ e.target) :
      ⟪t.symmL ℂ (e.symm y) v, t.symmL ℂ (e.symm y) v⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq, t.symmL_apply (ht hy)]
    exact pow_ne_zero _ (norm_ne_zero_iff.2 ((t.symm_apply_ne_zero_iff (R := ℂ) (ht hy)).2 hv))
  have h : ContinuousOn (fun y ↦ RCLike.re (inner ℂ v (g y v))) e.target :=
    RCLike.continuous_re.comp_continuousOn
      (continuousOn_const.inner (hg.clm_apply continuousOn_const))
  have hρ : ContinuousOn ρ e.target := (h.div (hs.inner_bundle hs) hne).congr fun y hy ↦ by
    simp only [Pi.div_apply, hgρ y hy, mul_div_cancel_right₀ _ (hne y hy)]
  have hm := hρ.aemeasurable (μ := volume) e.open_target.measurableSet
  refine ⟨hm, ?_⟩
  obtain ⟨w, hw, hw0, hwμ⟩ := hμ.exists_map_restrict_source_eq_withDensity he
  have hae := (withDensity_eq_iff_of_sigmaFinite hm.ennreal_ofReal
    (hw.continuousOn.aemeasurable e.open_target.measurableSet).ennreal_ofReal).1
      (hμe.symm.trans hwμ)
  filter_upwards [ae_restrict_mem e.open_target.measurableSet, hae] with y hy heq
  exact ENNReal.ofReal_pos.1 (heq.symm ▸ ENNReal.ofReal_pos.2 (hw0 y hy))

variable [T2Space M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [MeasurableSpace M] {μ : Measure M}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {t : Trivialization V (π V E)} [MemTrivializationAtlas t]
  {t' : Trivialization W (π W F)} [MemTrivializationAtlas t'] {ρ : CoordinateSpace n → ℝ}
  {g : CoordinateSpace n → V →L[ℂ] V} {k : CoordinateSpace n → W →L[ℂ] W}

/-- If `Q` is a formal adjoint of `P`, then for cutoffs `φ`, `ψ` in a chart the compression
`φ Q ψ` minus the chart quantization of the weighted adjoint symbol `p^♯` is a formal adjoint of
the compression `ψ P φ` minus the chart quantization of `p`. -/
private theorem isFormalAdjoint_smul_comp_comp_smul_sub_sectionChartQuantization
    [IsContinuousRiemannianBundle V E] [IsContinuousRiemannianBundle W F]
    [OpensMeasurableSpace M] [IsFiniteMeasureOnCompacts μ]
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hρ : AEMeasurable ρ (volume.restrict e.target))
    (hρ0 : ∀ᵐ y ∂volume.restrict e.target, 0 ≤ ρ y)
    (hμe : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    (hg : ContDiff ℝ ∞ g) (hgi : ∀ y, (g y).IsInvertible) (hk : ContDiff ℝ ∞ k)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t'.baseSet)
    (hgρ : ∀ y ∈ tsupport φ, ∀ v w : V, RCLike.re (inner ℂ v (g y w)) =
      ρ y * ⟪t.symmL ℂ (e.symm y) v, t.symmL ℂ (e.symm y) w⟫)
    (hkρ : ∀ y ∈ tsupport ψ, ∀ v w : W, RCLike.re (inner ℂ v (k y w)) =
      ρ y * ⟪t'.symmL ℂ (e.symm y) v, t'.symmL ℂ (e.symm y) w⟫)
    {p : ClassicalSymbol n V W m} (hp : p.toSymbol.HasCompactSpatialSupport) :
    ((e.complexCutoffPullback he ψ 1 • (P ∘ₗ (e.complexCutoffPullback he φ 1 • LinearMap.id)) -
        e.sectionChartQuantization he t t' ψ φ hψ hφ p).restrictScalars ℝ).IsFormalAdjoint
      ((e.complexCutoffPullback he φ 1 • (Q ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id)) -
        e.sectionChartQuantization he t' t φ ψ hφ hψ
          (p.weightedAdjoint hp hg hgi hk)).restrictScalars ℝ) μ := by
  set Φ := e.complexCutoffPullback he φ 1
  set Ψ := e.complexCutoffPullback he ψ 1
  have hΦ : HasCompactSupport Φ := e.hasCompactSupport_complexCutoffPullback he φ 1
  have hΨ : HasCompactSupport Ψ := e.hasCompactSupport_complexCutoffPullback he ψ 1
  refine LinearMap.isFormalAdjoint_iff.2 fun s σ _ ↦ ?_
  -- Split the pairings: `φ Q ψ` is a formal adjoint of `ψ P φ`, and `Op_e(p^♯)` of `Op_e(p)`. All
  -- four pairings are integrable, since the compressions and the chart quantizations have compact
  -- supports.
  simp only [LinearMap.coe_restrictScalars, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.id_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    inner_sub_left, inner_sub_right]
  have hc₁ : IsCompact (e.sectionChartQuantization he t t' ψ φ hψ hφ p s).tsupport :=
    (e.isCompact_symm_image_tsupport ψ).of_isClosed_subset (ContMDiffSection.isClosed_tsupport _)
      (e.tsupport_sectionChartQuantization_subset he t t' ψ φ hψ hφ p s)
  have hc₂ : IsCompact (e.sectionChartQuantization he t' t φ ψ hφ hψ
      (p.weightedAdjoint hp hg hgi hk) σ).tsupport :=
    (e.isCompact_symm_image_tsupport φ).of_isClosed_subset (ContMDiffSection.isClosed_tsupport _)
      (e.tsupport_sectionChartQuantization_subset he t' t φ ψ hφ hψ _ σ)
  rw [integral_sub (ContMDiffSection.integrable_inner (.inl
      (ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra
        hΨ _)))
      (ContMDiffSection.integrable_inner (.inl hc₁)),
    integral_sub (ContMDiffSection.integrable_inner (.inr
      (ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra
        hΦ _)))
      (ContMDiffSection.integrable_inner (.inr hc₂)),
    e.integral_inner_sectionChartQuantization_weightedAdjoint he t t' hρ hρ0 hμe ψ φ hψ hφ
      hg hgi hk hgρ hkρ hp s σ]
  congr 1
  -- The cutoffs are real, so they move from one side of the pairing to the other.
  calc ∫ x, ⟪(Ψ • P (Φ • s)) x, σ x⟫ ∂μ
      _ = ∫ x, ⟪P (Φ • s) x, (Ψ • σ) x⟫ ∂μ := integral_congr_ae (Eventually.of_forall fun x ↦
        inner_complexCutoffPullback_smul_apply he ψ (P (Φ • s)) σ x)
      _ = ∫ x, ⟪(Φ • s) x, Q (Ψ • σ) x⟫ ∂μ := LinearMap.isFormalAdjoint_iff.1 hPQ _ _ (.inl
        (ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra
          hΦ _))
      _ = _ := integral_congr_ae (Eventually.of_forall fun x ↦
        inner_complexCutoffPullback_smul_apply he φ s (Q (Ψ • σ)) x)

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]

/-- **The full symbol of a formal adjoint between bundles.** Let `E` and `F` be smooth complex
vector bundles whose fibres carry smooth real inner products invariant under multiplication by `i`,
the real parts of Hermitian metrics, and let `μ` be a measure on `M`, finite on compact sets, with
a smooth positive density, reading in the chart `e` as `ρ(y) dy`. Let `g` and `k` be smooth weights
on `V` and `W`, with `g(y)` invertible, reading the density and the fibre metrics in the frames `t`
of `E` and `t'` of `F` over the chart target: `Re ⟪v, g(y) w⟫ = ρ(y) ⟪t⁻¹ v, t⁻¹ w⟫` and
`Re ⟪v, k(y) w⟫ = ρ(y) ⟪t'⁻¹ v, t'⁻¹ w⟫` at `e⁻¹ y`. Let `Q : Γ(F) → Γ(E)` be a formal adjoint of
`P : Γ(E) → Γ(F)` for `μ`. If `a` is a full symbol of `P` in the chart `e` and the frames `t`, `t'`,
then every classical symbol `c` with `c ∼ ∑ⱼ weightedAdjointTerm a j`, an asymptotic sum of the
terms `g⁻¹ ((-i)^j / j!) ∑_{|w| = j} (∂_x^w ∂_ξ^w (k† a))†` of the weighted adjoint expansion of
`a`, is a full symbol of `Q` in the chart `e` and the frames `t'`, `t`.

No separate regularity or sign hypothesis on `ρ` is needed. When `V` is nontrivial, the weight
identity implies continuity, and uniqueness of densities gives positivity almost everywhere. -/
theorem HasSectionChartFullSymbol.of_isFormalAdjoint [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hEI : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hFI : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hμe : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    (hg : ContDiff ℝ ∞ g) (hgi : ∀ y, (g y).IsInvertible) (hk : ContDiff ℝ ∞ k)
    (hgρ : ∀ y ∈ e.target, ∀ v w : V, RCLike.re (inner ℂ v (g y w)) =
      ρ y * ⟪t.symmL ℂ (e.symm y) v, t.symmL ℂ (e.symm y) w⟫)
    (hkρ : ∀ y ∈ e.target, ∀ v w : W, RCLike.re (inner ℂ v (k y w)) =
      ρ y * ⟪t'.symmL ℂ (e.symm y) v, t'.symmL ℂ (e.symm y) w⟫)
    {hE : e.source ⊆ t.baseSet} {hF : e.source ⊆ t'.baseSet} {a : ClassicalSymbol n V W m}
    {c : ClassicalSymbol n W V m} (ha : HasSectionChartFullSymbol P he t hE t' hF a)
    (hc : Symbol.IsAsymptoticSum (m := fun j : ℕ ↦ m - j) (Symbol.inclusion (by simp) c.toSymbol)
      (Symbol.weightedAdjointTerm a.toSymbol hg hgi hk)) :
    HasSectionChartFullSymbol Q he t' hF t hE c := by
  refine hasSectionChartFullSymbol_iff.2 fun φ ψ ↦ ?_
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [sub_eq_zero.mpr (LinearMap.ext fun _ ↦ ContMDiffSection.ext fun x ↦
      (subsingleton_fiber_of_subsingleton V E x).elim _ _)]
    exact zero_mem _
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := W) (V := F)
  obtain ⟨hρ, hρ0⟩ := aemeasurable_ae_pos_of_re_inner_eq_mul_inner hμ he hE hμe
    hg.continuous.continuousOn hgρ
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
  -- `ψ P φ - Op_e(p)` has order `-∞`, since `θ = 1` on the support of `ψ`.
  have hR : e.complexCutoffPullback he ψ 1 •
        (P ∘ₗ (e.complexCutoffPullback he φ 1 • LinearMap.id)) -
      e.sectionChartQuantization he t t' ψ φ hψF hφE p ∈
      sectionSmoothingPseudodifferentialOperators := by
    rw [e.sectionChartQuantization_smulLeft he t t' ψ φ hψF hφE a _ fun y hy ↦ by
      simp [hθ.self_of_nhdsSet y (subset_union_right hy)]]
    exact hasSectionChartFullSymbol_iff.1 ha ψ φ
  -- Its formal adjoint `φ Q ψ - Op_e(d)`, properly supported, has order `-∞` as well.
  have hD : e.complexCutoffPullback he φ 1 •
        (Q ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id)) -
      e.sectionChartQuantization he t' t φ ψ hφE hψF d ∈
      sectionSmoothingPseudodifferentialOperators := by
    refine mem_sectionSmoothingPseudodifferentialOperators_of_isFormalAdjoint hμ hEI hFI hR ?_
      (isFormalAdjoint_smul_comp_comp_smul_sub_sectionChartQuantization hPQ hρ
        (hρ0.mono fun _ hy ↦ hy.le) hμe hg hgi hk φ ψ hφE hψF
        (fun y hy ↦ hgρ y (φ.tsupport_subset hy)) (fun y hy ↦ hkρ y (ψ.tsupport_subset hy)) hp)
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (e.sectionChartQuantization he t' t φ ψ hφE hψF d)]
    exact (isSectionProperlySupported_smul_comp_comp_smul
      (e.hasCompactSupport_complexCutoffPullback he φ 1)
      (e.hasCompactSupport_complexCutoffPullback he ψ 1) Q).add
      ((e.isSectionProperlySupported_sectionChartQuantization he t' t φ ψ hφE hψF d).smul (-1))
  -- `Op_e(d) - Op_e(c)` has order `-∞`, since `θ = 1` near the support of `φ`.
  rw [← sub_add_sub_cancel _ (e.sectionChartQuantization he t' t φ ψ hφE hψF d)]
  exact add_mem hD
    (e.sectionChartQuantization_weightedAdjoint_sub_mem_sectionSmoothingPseudodifferentialOperators
      he t t' hφE hψF (hθ.filter_mono (nhdsSet_mono subset_union_left)) hg hgi hk a hc)

/-! ### Weights in relatively compact charts -/

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F] in
/-- **Weights on all of `ℝⁿ` reading a density and a fibre metric in a chart.** Let `ρ` be smooth
and positive on the target of a chart `e₁` whose source lies in the base set of a frame `t` of `E`,
and let `K` be a compact subset of the chart target. There is a weight `g` on `V`, smooth on all of
`ℝⁿ` and invertible at every point, reading `ρ` and the fibre metric of `E` in the frame over `K`:
`Re ⟪v, g(y) w⟫ = ρ(y) ⟪t⁻¹ v, t⁻¹ w⟫` at `e₁⁻¹ y` for `y ∈ K`. Over the chart target `ρ` times the
Gram operator of the metric in the frame is such a weight, but it need not extend beyond the chart
target; a cutoff equal to `1` near `K` interpolates it with the identity. These are the weights
`g` and `k` taken by `TauCeti.HasSectionChartFullSymbol.of_isFormalAdjoint`, for charts whose
target lies in `K`. -/
theorem exists_contDiff_isInvertible_re_inner_eq_mul_inner
    (hEI : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    {e₁ : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hE₁ : e₁.source ⊆ t.baseSet) (hρ : ContDiffOn ℝ ∞ ρ e₁.target)
    (hρ0 : ∀ y ∈ e₁.target, 0 < ρ y) {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hKe₁ : K ⊆ e₁.target) :
    ∃ g : CoordinateSpace n → V →L[ℂ] V, ContDiff ℝ ∞ g ∧ (∀ y, (g y).IsInvertible) ∧
      ∀ y ∈ K, ∀ v w : V, RCLike.re (inner ℂ v (g y w)) =
        ρ y * ⟪t.symmL ℂ (e₁.symm y) v, t.symmL ℂ (e₁.symm y) w⟫ := by
  obtain ⟨G, hGs, hG⟩ :=
    t.exists_contMDiffOn_inner_apply_eq (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) hEI
  have hx (y : CoordinateSpace n) (hy : y ∈ e₁.target) : e₁.symm y ∈ t.baseSet :=
    hE₁ (e₁.map_target hy)
  -- Over the chart target, `ρ` times the Gram operator `G` read through `e₁` is a smooth weight.
  have hH : ContDiffOn ℝ ∞ (fun y ↦ ρ y • G (e₁.symm y)) e₁.target :=
    hρ.smul (contMDiffOn_iff_contDiffOn.1
      (hGs.comp (contMDiffOn_symm_of_mem_maximalAtlas he₁) fun y hy ↦ hx y hy))
  have hre (y : CoordinateSpace n) (hy : y ∈ e₁.target) (v w : V) :
      RCLike.re (inner ℂ v ((ρ y • G (e₁.symm y)) w)) =
        ρ y * ⟪t.symmL ℂ (e₁.symm y) v, t.symmL ℂ (e₁.symm y) w⟫ := by
    rw [smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
      RCLike.re_ofReal_mul, hG _ (hx y hy), RCLike.re_to_complex, TauCeti.re_extendRCLike_innerₗ,
      t.symmL_apply (hx y hy), t.symmL_apply (hx y hy)]
  -- It is positive definite there, so it agrees on `K` with a smooth invertible weight on `ℝⁿ`.
  obtain ⟨g, hg, hgi, hgK⟩ := hH.exists_contDiff_isInvertible_eqOn e₁.open_target hK hKe₁
    fun y hy v hv ↦ by
      rw [inner_re_symm, hre y hy, real_inner_self_eq_norm_sq, t.symmL_apply (hx y hy)]
      exact mul_pos (hρ0 y hy) (pow_pos (norm_pos_iff.2
        ((t.symm_apply_ne_zero_iff (R := ℂ) (hx y hy)).2 hv)) 2)
  exact ⟨g, hg, hgi, fun y hy v w ↦ by rw [hgK hy, hre y (hKe₁ hy)]⟩

/-! ### The weighted adjoint of a cut-off full symbol -/

/-- **The full symbol of a formal adjoint as a weighted adjoint symbol.** In the setting of
`TauCeti.HasSectionChartFullSymbol.of_isFormalAdjoint`, let `a` be a full symbol of `P` in the chart
`e` and the frames `t`, `t'`, and let `θ` be a smooth compactly supported function on `ℝⁿ` equal to
`1` on the chart target. Then the weighted adjoint symbol `(θ a)^♯ = g⁻¹ (k† θ a)*` of `θ a`
(`TauCeti.ClassicalSymbol.weightedAdjoint`) is a full symbol of the formal adjoint `Q` of `P` in
the chart `e` and the frames `t'`, `t`. Its principal symbol is `g⁻¹ a_m† k` on the chart target
(`TauCeti.ClassicalSymbol.coefficient_principal_weightedAdjoint`). -/
theorem HasSectionChartFullSymbol.weightedAdjoint_of_isFormalAdjoint [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hEI : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hFI : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hμe : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    (hg : ContDiff ℝ ∞ g) (hgi : ∀ y, (g y).IsInvertible) (hk : ContDiff ℝ ∞ k)
    (hgρ : ∀ y ∈ e.target, ∀ v w : V, RCLike.re (inner ℂ v (g y w)) =
      ρ y * ⟪t.symmL ℂ (e.symm y) v, t.symmL ℂ (e.symm y) w⟫)
    (hkρ : ∀ y ∈ e.target, ∀ v w : W, RCLike.re (inner ℂ v (k y w)) =
      ρ y * ⟪t'.symmL ℂ (e.symm y) v, t'.symmL ℂ (e.symm y) w⟫)
    {hE : e.source ⊆ t.baseSet} {hF : e.source ⊆ t'.baseSet} {a : ClassicalSymbol n V W m}
    (ha : HasSectionChartFullSymbol P he t hE t' hF a) {θ : CoordinateSpace n → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθ1 : ∀ y ∈ e.target, θ y = 1) :
    HasSectionChartFullSymbol Q he t' hF t hE
      ((ClassicalSymbol.smulLeft (Complex.ofRealCLM.contDiff.comp hθ) a).weightedAdjoint
        (ClassicalSymbol.hasCompactSpatialSupport_smulLeft _ a
          (hθc.comp_left Complex.ofReal_zero)) hg hgi hk) := by
  -- `θ a` is a full symbol of `P` as well, since `θ = 1` on the chart target.
  have hθa : HasSectionChartFullSymbol P he t hE t' hF
      (ClassicalSymbol.smulLeft (Complex.ofRealCLM.contDiff.comp hθ) a) := by
    refine hasSectionChartFullSymbol_iff.2 fun φ ψ ↦ ?_
    rw [e.sectionChartQuantization_smulLeft he t t' φ ψ _ _ a _ fun y hy ↦ by
      simp [hθ1 y (φ.tsupport_subset hy)]]
    exact hasSectionChartFullSymbol_iff.1 ha φ ψ
  -- The weighted adjoint symbol of `θ a` is an asymptotic sum of its weighted adjoint expansion.
  refine HasSectionChartFullSymbol.of_isFormalAdjoint hμ hEI hFI hPQ hμe hg hgi hk hgρ hkρ
    hθa ?_
  rw [ClassicalSymbol.toSymbol_weightedAdjoint]
  exact Symbol.isAsymptoticSum_weightedAdjoint _ _ hg hgi hk

/-- **The full symbol of a formal adjoint in a relatively compact chart.** Let `μ` be finite on
compact sets with a smooth positive density, and let `Q : Γ(F) → Γ(E)` be a formal adjoint of
`P : Γ(E) → Γ(F)` for `μ` and the fibre metrics, real parts of Hermitian metrics. Let `e` be a chart
whose target lies in a compact subset `K` of the target of a chart `e₁`, with the same inverse on
the target of `e`, and let the sources lie in the base sets of frames `t` of `E` and `t'` of `F`.
Then there are weights `g` on `V` and `k` on `W`, smooth on `ℝⁿ` with `g(y)` invertible, reading
`μ = ρ(y) dy`, for a smooth positive `ρ`, and the fibre metrics in the chart and the frames over
the chart target, such that for every full symbol `a` of `P` in `e`, `t`, `t'` and every smooth
compactly supported `θ` equal to `1` on the chart target, the weighted adjoint symbol
`(θ a)^♯ = g⁻¹ (k† θ a)*` is a full symbol of `Q` in `e`, `t'`, `t`
(`TauCeti.HasSectionChartFullSymbol.weightedAdjoint_of_isFormalAdjoint`). With these weights, every
classical asymptotic sum of the weighted adjoint expansion of `a` is a full symbol of `Q` as well
(`TauCeti.HasSectionChartFullSymbol.of_isFormalAdjoint`). -/
theorem exists_forall_hasSectionChartFullSymbol_weightedAdjoint_of_isFormalAdjoint
    [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hEI : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hFI : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    {e₁ : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hE₁ : e₁.source ⊆ t.baseSet) (hF₁ : e₁.source ⊆ t'.baseSet) {K : Set (CoordinateSpace n)}
    (hK : IsCompact K) (hKe₁ : K ⊆ e₁.target) (heK : e.target ⊆ K)
    (hee₁ : EqOn e.symm e₁.symm e.target) (hE : e.source ⊆ t.baseSet)
    (hF : e.source ⊆ t'.baseSet) :
    ∃ (g : CoordinateSpace n → V →L[ℂ] V) (hg : ContDiff ℝ ∞ g) (hgi : ∀ y, (g y).IsInvertible)
      (k : CoordinateSpace n → W →L[ℂ] W) (hk : ContDiff ℝ ∞ k),
      (∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, 0 < ρ y) ∧
        (μ.restrict e.source).map e =
          (volume.restrict e.target).withDensity (fun y ↦ ENNReal.ofReal (ρ y)) ∧
        (∀ y ∈ e.target, ∀ v w : V, RCLike.re (inner ℂ v (g y w)) =
          ρ y * ⟪t.symmL ℂ (e.symm y) v, t.symmL ℂ (e.symm y) w⟫) ∧
        ∀ y ∈ e.target, ∀ v w : W, RCLike.re (inner ℂ v (k y w)) =
          ρ y * ⟪t'.symmL ℂ (e.symm y) v, t'.symmL ℂ (e.symm y) w⟫) ∧
      ∀ (a : ClassicalSymbol n V W m), HasSectionChartFullSymbol P he t hE t' hF a →
        ∀ (θ : CoordinateSpace n → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ),
          (∀ y ∈ e.target, θ y = 1) →
          HasSectionChartFullSymbol Q he t' hF t hE
            ((ClassicalSymbol.smulLeft (Complex.ofRealCLM.contDiff.comp hθ) a).weightedAdjoint
              (ClassicalSymbol.hasCompactSpatialSupport_smulLeft _ a
                (hθc.comp_left Complex.ofReal_zero)) hg hgi hk) := by
  have heK₁ : e.target ⊆ e₁.target := heK.trans hKe₁
  -- The density `ρ` of `μ` in `e₁`, smooth on a neighbourhood of `K`, is its density in `e`.
  obtain ⟨ρ, hρ, hρ0, hμe₁⟩ := hμ.exists_map_restrict_source_eq_withDensity he₁
  have hμe : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y) := by
    rw [e.map_restrict_source_eq_restrict_map_restrict_source heK₁ hee₁, hμe₁,
      restrict_withDensity e.open_target.measurableSet,
      Measure.restrict_restrict e.open_target.measurableSet, inter_eq_left.2 heK₁]
  -- The weights, read on the target of `e` through `e⁻¹ = e₁⁻¹`.
  obtain ⟨g, hg, hgi, hgρ⟩ :=
    exists_contDiff_isInvertible_re_inner_eq_mul_inner hEI he₁ hE₁ hρ hρ0 hK hKe₁
  obtain ⟨k, hk, -, hkρ⟩ :=
    exists_contDiff_isInvertible_re_inner_eq_mul_inner hFI he₁ hF₁ hρ hρ0 hK hKe₁
  have hgρ' (y : CoordinateSpace n) (hy : y ∈ e.target) (v w : V) :
      RCLike.re (inner ℂ v (g y w)) = ρ y * ⟪t.symmL ℂ (e.symm y) v, t.symmL ℂ (e.symm y) w⟫ := by
    rw [hee₁ hy, hgρ y (heK hy)]
  have hkρ' (y : CoordinateSpace n) (hy : y ∈ e.target) (v w : W) :
      RCLike.re (inner ℂ v (k y w)) = ρ y * ⟪t'.symmL ℂ (e.symm y) v, t'.symmL ℂ (e.symm y) w⟫ := by
    rw [hee₁ hy, hkρ y (heK hy)]
  refine ⟨g, hg, hgi, k, hk, ⟨ρ, hρ.mono heK₁, fun y hy ↦ hρ0 y (heK₁ hy), hμe, hgρ', hkρ'⟩,
    fun a ha θ hθ hθc hθ1 ↦ ?_⟩
  exact ha.weightedAdjoint_of_isFormalAdjoint hμ hEI hFI hPQ hμe hg hgi hk hgρ' hkρ' hθ hθc hθ1

end TauCeti

end Metric
