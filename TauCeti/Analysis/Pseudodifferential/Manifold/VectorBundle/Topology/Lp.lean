/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2.Fredholm
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
public import TauCeti.Topology.VectorBundle.ContinuousSection
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Compact
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Localization
import TauCeti.MeasureTheory.Function.LpSection.ContinuousSection
import TauCeti.Topology.Algebra.Module.RealAdditive

/-!
# Operator-norm continuity on the `Lᵖ` sections

Let `E`, `F` be smooth complex vector bundles of finite rank over a compact manifold `M` modelled on
`ℝⁿ`, `n ≠ 0`, with continuous fibre norms, those of `F` coming from Hermitian inner products, and
let `μ` be a finite measure on `M` with a smooth positive density. A classical pseudodifferential
operator `P : Γ(E) → Γ(F)` of order `m ≤ 0` extends to a bounded operator `Lᵖ(E, μ) → Lᵖ(F, μ)` for
`1 < p < ∞` (`TauCeti.sectionLpExtension`). This file proves that the extension depends continuously
on `P` in the operator norm, when the operators of order `m` carry the coefficient and remainder
seminorms of their local symbols
(`TauCeti.sectionClassicalPseudodifferentialOperators.instTopologicalSpace`). In particular the
index on `L²` of an elliptic operator of order `0` is locally constant along continuous families.

## The argument

The operators of order `m` form a Fréchet space, so the closed graph theorem applies twice. For a
smooth section `u` of `E`, the values `(P u)(x)` depend continuously on `P`
(`TauCeti.sectionClassicalPseudodifferentialOperators.continuous_coe_apply_of_isCompact_tsupport`)
and determine `P u`, so `P ↦ P u` is continuous for the sup norm, hence for the `Lᵖ` norm. The
classes of smooth sections are dense in `Lᵖ(E, μ)`, so a bounded operator `S` on `Lᵖ(E, μ)` is
determined by its values on them, and the graph of `P ↦ sectionLpExtension p μ P` is closed too.

## Main results

All are in the namespace `TauCeti.sectionClassicalPseudodifferentialOperators`.

* `continuous_continuousSection_mk_apply`: for a smooth section `u` of `E`, the section `P u`
  depends continuously on `P` in the sup norm.
* `continuous_sectionLpExtension`: the extension of `P` to `Lᵖ` depends continuously on `P` in the
  operator norm.
* `isLocallyConstant_index_sectionLpExtension`: the index on `L²` is locally constant along
  continuous families of elliptic operators of order `0`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §3 and §8.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  and Theorem 19.2.2.
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorem 2.15 (the closed graph
  theorem).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal

universe u

namespace TauCeti.sectionClassicalPseudodifferentialOperators

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [CompactSpace M] {m : ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

section SupNorm

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]

/-- **The image of a smooth section depends continuously on the operator, in the sup norm.** Over a
compact manifold modelled on `ℝⁿ`, `n ≠ 0`, for a smooth section `u` of `E`, the continuous section
`P u` of `F` depends continuously, in the sup norm, on the classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m`. -/
theorem continuous_continuousSection_mk_apply (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦
      ContinuousSection.mk ℂ (P.val u) (P.val u).contMDiff.continuous := by
  let e : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m →+ ContinuousSection ℂ W F :=
    .mk' (fun P ↦ .mk ℂ (P.val u) (P.val u).contMDiff.continuous) fun P Q ↦
      ContinuousSection.ext fun x ↦ by simp
  let g : ContinuousSection ℂ W F →+ ∀ x, F x := .mk' (fun s x ↦ s x) fun s t ↦ by ext; simp
  exact e.continuous_of_injective_comp g
    (continuous_pi fun x ↦ (ContinuousSection.evalCLM ℂ x).continuous.congr fun s ↦ by simp [g])
    DFunLike.coe_injective
    (continuous_pi fun x ↦ (continuous_coe_apply_of_isCompact_tsupport
      u.isClosed_tsupport.isCompact x).congr fun P ↦ by simp [e, g])

end SupNorm

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ : Measure M} [IsFiniteMeasure μ]

section Lp

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]

/-- **Operator-norm continuity on `Lᵖ`.** Over a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, with a
finite measure `μ` having a smooth positive density, for `m ≤ 0` and `1 < p < ∞`, the extension
`Lᵖ(E, μ) → Lᵖ(F, μ)` of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`
depends continuously on `P`, in the operator norm. -/
theorem continuous_sectionLpExtension (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hm : m ≤ 0) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦ sectionLpExtension p μ P.val := by
  have hL (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m) (u) : sectionLpExtension p μ P.val (ContMDiffSection.toLp p μ u) =
        ContMDiffSection.toLp p μ (P.val u) :=
    sectionLpExtension_toLp hμ P.property hm hp hp_top u
  have hdense := ContMDiffSection.denseRange_toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (E := E)
    p μ hp_top
  let e : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m →+ LpSection ℂ V E p μ →L[ℂ] LpSection ℂ W F p μ :=
    .mk' (fun P ↦ sectionLpExtension p μ P.val) fun P Q ↦
      (eq_sectionLpExtension hμ (P + Q).property hm hp hp_top _ fun u ↦ by simp [hL]).symm
  -- An operator on `Lᵖ(E, μ)` is determined by its values on the classes of smooth sections.
  let g : (LpSection ℂ V E p μ →L[ℂ] LpSection ℂ W F p μ) →+
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → LpSection ℂ W F p μ :=
    .mk' (fun S u ↦ S (ContMDiffSection.toLp p μ u)) fun S T ↦ by ext1; simp
  refine e.continuous_of_injective_comp g
    (continuous_pi fun u ↦ (ContinuousLinearMap.apply ℂ _ _).continuous)
    (fun S T h ↦ DFunLike.coe_injective (hdense.equalizer S.continuous T.continuous h))
    (continuous_pi fun u ↦ ?_)
  -- The class of `P u` is continuous in `P`, because `P u` is in the sup norm.
  refine ((ContinuousSection.toLpSection (𝕜 := ℂ) p μ).continuous.comp
    (continuous_continuousSection_mk_apply u)).congr fun P ↦ ?_
  have h : ContinuousSection.toLpSection (𝕜 := ℂ) p μ
      (.mk ℂ (P.val u) (P.val u).contMDiff.continuous) = ContMDiffSection.toLp p μ (P.val u) := by
    ext
    filter_upwards [ContinuousSection.coeFn_toLpSection (𝕜 := ℂ) p μ
        (.mk ℂ (P.val u) (P.val u).contMDiff.continuous),
      ContMDiffSection.coeFn_toLp (I := 𝓘(ℝ, CoordinateSpace n)) p μ (P.val u)] with x hx hx'
    rw [hx, hx', ContinuousSection.coe_mk]
  exact h.trans (hL P u).symm

end Lp

/-- **The index on `L²` is locally constant along continuous families of elliptic operators.** On a
compact manifold modelled on `ℝⁿ`, `n ≠ 0`, with a finite measure `μ` having a smooth positive
density, let `y ↦ P y` be a family of elliptic classical pseudodifferential operators `Γ(E) → Γ(F)`
of order `0` between Hermitian bundles, continuous for the coefficient and remainder seminorms of
the local symbols. The index of the extension `L²(E, μ) → L²(F, μ)` of `P y` is a locally constant
function of `y`. -/
theorem isLocallyConstant_index_sectionLpExtension
    {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
    [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
    {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
    [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
    [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) {X : Type*} [TopologicalSpace X]
    {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) 0} (hP : Continuous P) (hPe : ∀ y, IsSectionClassicalElliptic 0 (P y).val) :
    IsLocallyConstant fun y ↦ (sectionLpExtension 2 μ (P y).val).index :=
  ((continuous_sectionLpExtension hμ le_rfl ENNReal.one_lt_two ENNReal.ofNat_ne_top).comp
    hP).isLocallyConstant_index fun y ↦ (hPe y).isFredholm_sectionLpExtension hμ (P y).property

end TauCeti.sectionClassicalPseudodifferentialOperators
