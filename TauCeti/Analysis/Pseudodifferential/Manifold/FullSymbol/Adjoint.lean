/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.FormalAdjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.FullSymbol.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The full symbol of a formal adjoint in a chart

Let `M` be a manifold modelled on `ℝⁿ`, `μ` a measure on `M` with a smooth positive density, and `e`
a chart of the maximal atlas in which `μ` reads as `ρ(y) dy`. A classical symbol `a` is a full
symbol of an operator `P` in `e` (`TauCeti.HasChartFullSymbol`) when every compression `φ P ψ` by
cutoffs in the chart agrees with the chart quantization `φ Op_e(a) ψ` modulo order `-∞`. This file
computes the full symbol of a formal adjoint `Q` of `P` for `μ`,
`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ`, from that of `P`.

Read in the chart, `Q` is `ρ⁻¹ Op(a)* ρ` modulo order `-∞`, where `Op(a)*` is the adjoint for
Lebesgue measure. So its full symbol is the weighted adjoint symbol of `a` for the weight `ρ`,
`ρ⁻¹ (ρ a)*`, which has the weighted adjoint expansion (`TauCeti.Symbol.weightedAdjointTerm`)

`∑ⱼ ρ⁻¹ ((-i)^j / j!) ∑_{|w| = j} conj (∂_x^w ∂_ξ^w (ρ a))`.

Its leading term is `conj a`, so the principal symbol of `Q` is the conjugate of that of `P`
(`TauCeti.classicalPrincipalSymbol_eq_conj_of_forall_integral_inner_eq`). The next term
`-i ∑ⱼ (conj (∂_{xⱼ} ∂_{ξⱼ} a) + ρ⁻¹ ∂ⱼρ conj (∂_{ξⱼ} a))` already depends on the density.

To state this for a symbol `a` without compact spatial support, the weight must be defined on all
of `ℝⁿ`: let `g` be a smooth function on `ℝⁿ` with invertible values which is multiplication by
`ρ` on the chart target. Then every classical symbol `c ∼ ∑ⱼ weightedAdjointTerm a j`, an
asymptotic sum of the terms of the weighted adjoint expansion of `a` for the weight `g`, is a full
symbol of `Q` in `e` (`TauCeti.HasChartFullSymbol.of_forall_integral_inner_eq`). When the chart
target is relatively compact, a smooth compactly supported `θ` equal to `1` on it exists, and then
the weighted adjoint symbol `(θ a)^♯` of `θ a` is itself a full symbol of `Q`, with no asymptotic
summation (`TauCeti.HasChartFullSymbol.weightedAdjoint_of_forall_integral_inner_eq`).

**Relatively compact charts.** Let `e` have the same inverse as a chart `e₁` of the maximal atlas
on its target, which lies in a compact subset `K` of the target of `e₁`, as for the charts of
`TauCeti.exists_hasChartFullSymbol`. Then the weight exists, so the full symbol of a formal adjoint
is given by the weighted adjoint expansion with no further hypothesis
(`TauCeti.exists_forall_hasChartFullSymbol_of_forall_integral_inner_eq`). The density `ρ` of `μ` in
`e₁` is also its density in `e`, since `e₁⁻¹ y` lies in the source of `e` only for `y` in the
target of `e`. For a cutoff `χ` with values in `[0, 1]`, equal to `1` near `K` and supported in
the target of `e₁`, the function `χ ρ + 1 - χ` is smooth on `ℝⁿ`, positive, and equal to `ρ` on
`K`, and multiplication by it is the weight.

## Proof outline

Fix cutoffs `φ`, `ψ` in the chart target, and a cutoff `θ` equal to `1` near the supports of `φ`
and `ψ`. The weighted adjoint `p^♯` of the symbol `p = θ a`, which has compact spatial support, is
the symbol of the formal adjoint of its chart quantization: `Op_e(p^♯)`, localized by `φ` and `ψ`,
is a formal adjoint of `Op_e(p)` localized by `ψ` and `φ`
(`OpenPartialHomeomorph.integral_inner_chartQuantization_weightedAdjoint`). Since `a` is a full
symbol of `P` and `θ = 1` on the support of `ψ`, the operator `ψ P φ - Op_e(p)` has order `-∞`;
its formal adjoint `φ Q ψ - Op_e(p^♯)` is then of order `-∞` as well
(`TauCeti.mem_classicalPseudodifferentialOperators_of_forall_integral_inner_eq`). Finally `p = a`
near the support of `φ`, so there the weighted adjoint expansions of `p` and `a` agree and `p^♯`
is `c` up to a smoothing symbol
(`TauCeti.Symbol.isSmoothing_smulLeft_weightedAdjoint_sub_of_isAsymptoticSum`), and the two chart
quantizations differ by an operator of order `-∞`.

## Main results

* `chartQuantization_weightedAdjoint_smulLeft_sub_mem_smoothingPseudodifferentialOperators`, in the
  namespace `OpenPartialHomeomorph`: for `θ = 1` near the support of `φ` and
  `c ∼ ∑ⱼ weightedAdjointTerm a j`, the chart quantizations of `(θ a)^♯` and of `c` by `φ`, `ψ`
  differ by an operator of order `-∞`.
* `TauCeti.HasChartFullSymbol.of_forall_integral_inner_eq`: the full symbol of a formal adjoint in
  a chart is an asymptotic sum of the terms of the weighted adjoint expansion of the full symbol of
  the operator.
* `TauCeti.HasChartFullSymbol.weightedAdjoint_of_forall_integral_inner_eq`: for `θ` smooth with
  compact support and equal to `1` on the chart target, the weighted adjoint symbol `(θ a)^♯` is a
  full symbol of the formal adjoint.
* `TauCeti.exists_forall_hasChartFullSymbol_of_forall_integral_inner_eq`: in a chart relatively
  compact in a chart of the maximal atlas, a weight reading the density exists, so the weighted
  adjoint expansion gives the full symbol of every formal adjoint.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.7 and
  §18.1 after Definition 18.1.20.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (2.3) and §8.
-/

public section

noncomputable section

open Filter Set MeasureTheory TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace OpenPartialHomeomorph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) {m : ℝ}

include he

/-- **Localized chart quantizations of a weighted adjoint symbol.** Let `θ` be a cutoff equal to
`1` near the support of `φ`, and let `c ∼ ∑ⱼ weightedAdjointTerm a j` be a classical symbol with the
weighted adjoint expansion of the classical symbol `a` for weights `g` and `k`. Then the chart
quantizations by `φ` and `ψ` of the weighted adjoint `(θ a)^♯` of `θ a` and of `c` differ by an
operator of order `-∞`: where `φ ≠ 0`, the factor `θ` is invisible to the terms of the
expansion. -/
theorem chartQuantization_weightedAdjoint_smulLeft_sub_mem_smoothingPseudodifferentialOperators
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθφ : ∀ᶠ y in 𝓝ˢ (tsupport φ), θ y = 1)
    {g k : CoordinateSpace n → ℂ →L[ℂ] ℂ} (hg : ContDiff ℝ ∞ g) (hgi : ∀ y, (g y).IsInvertible)
    (hk : ContDiff ℝ ∞ k) (a : ClassicalSymbol n ℂ ℂ m) {c : ClassicalSymbol n ℂ ℂ m}
    (hc : Symbol.IsAsymptoticSum (m := fun j : ℕ ↦ m - j) (Symbol.inclusion (by simp) c.toSymbol)
      (Symbol.weightedAdjointTerm a.toSymbol hg hgi hk)) :
    e.chartQuantization he φ ψ ((ClassicalSymbol.smulLeft
        (Complex.ofRealCLM.contDiff.comp θ.contDiff) a).weightedAdjoint
          (ClassicalSymbol.hasCompactSpatialSupport_smulLeft _ a
            (θ.hasCompactSupport.comp_left Complex.ofReal_zero)) hg hgi hk) -
        e.chartQuantization he φ ψ c ∈
      smoothingPseudodifferentialOperators := by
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
  rw [show e.chartQuantization he φ ψ d - e.chartQuantization he φ ψ c =
      e.chartQuantization he φ ψ (ClassicalSymbol.smulLeft hθ₁c (d - c)) by
    rw [e.chartQuantization_smulLeft he φ ψ hθ₁c fun y hy ↦ by simp [(hθ₁φ y hy).self_of_nhds],
      e.chartQuantization_eq_add he φ ψ (b := c) (c := d - c)
        (by rw [ClassicalSymbol.toSymbol_sub, Symbol.coefficient_sub, add_sub_cancel]),
      add_sub_cancel_left]]
  refine e.chartQuantization_mem_smoothingPseudodifferentialOperators he φ ψ ?_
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

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} {m : ℝ}
  {P Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The pairing `∫ ⟪φ P ψ u, v⟫ dμ` of the compression of `P` by cutoffs in a chart with a smooth
function is `∫ ⟪u, ψ Q φ v⟫ dμ` for a formal adjoint `Q` of `P`, and both pairings are
integrable. -/
private theorem integral_inner_mulLeft_comp_comp_mulLeft_eq {ρ : CoordinateSpace n → ℝ}
    (hρ : ContinuousOn ρ e.target)
    (hμe : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
      HasCompactSupport v → ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (Q v x) ∂μ)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    Integrable (fun x ↦ inner ℂ ((LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ P ∘ₗ
      LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1)) u x) (v x)) μ ∧
    Integrable (fun x ↦ inner ℂ (u x) ((LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1) ∘ₗ
      Q ∘ₗ LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1)) v x)) μ ∧
    ∫ x, inner ℂ ((LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ P ∘ₗ
        LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1)) u x) (v x) ∂μ =
      ∫ x, inner ℂ (u x) ((LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1) ∘ₗ Q ∘ₗ
        LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1)) v x) ∂μ := by
  set Φ := e.complexCutoffPullback he φ 1
  set Ψ := e.complexCutoffPullback he ψ 1
  -- The pairings vanish off the supports of `Φ` and `Ψ` respectively.
  have hzero (χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {x : M} (hx : x ∉ e.symm '' tsupport χ) :
      e.complexCutoffPullback he χ 1 x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (e.tsupport_complexCutoffPullback_subset he χ _ h)
  refine ⟨e.integrable_of_support_subset_symm_image hμe hρ (Continuous.continuousOn
      (by fun_prop)) φ.hasCompactSupport.isCompact φ.tsupport_subset
      (Function.support_subset_iff'.2 fun x hx ↦ by
        have h : Φ x = 0 := hzero φ hx
        simp [h]),
    e.integrable_of_support_subset_symm_image hμe hρ (Continuous.continuousOn
      (by fun_prop)) ψ.hasCompactSupport.isCompact ψ.tsupport_subset
      (Function.support_subset_iff'.2 fun x hx ↦ by
        have h : Ψ x = 0 := hzero ψ hx
        simp [h]), ?_⟩
  -- The cutoffs are real, so they move from one side of the pairing to the other.
  calc ∫ x, inner ℂ ((LinearMap.mulLeft ℂ Φ ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ Ψ) u x) (v x) ∂μ
      _ = ∫ x, inner ℂ (P (Ψ * u) x) ((Φ * v) x) ∂μ := integral_congr_ae
        (Eventually.of_forall fun x ↦ (inner_mul_complexCutoffPullback_apply he φ _ _ x).symm)
      _ = ∫ x, inner ℂ ((Ψ * u) x) (Q (Φ * v) x) ∂μ :=
        hPQ _ _ (e.hasCompactSupport_complexCutoffPullback he ψ 1).mul_right
          (e.hasCompactSupport_complexCutoffPullback he φ 1).mul_right
      _ = _ := integral_congr_ae (Eventually.of_forall fun x ↦
        (inner_mul_complexCutoffPullback_apply he ψ _ _ x).symm)

/-- The compression `φ Q ψ` of a formal adjoint `Q` of `P` agrees modulo order `-∞` with the chart
quantization of the weighted adjoint `(θ a)^♯` of a full symbol `a` of `P` cut off by a smooth
compactly supported `θ`, as soon as `θ = 1` on the support of `ψ`. -/
private theorem mulLeft_comp_comp_mulLeft_sub_chartQuantization_weightedAdjoint_mem
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) {ρ : CoordinateSpace n → ℝ}
    (hρ0 : ∀ y ∈ e.target, 0 < ρ y)
    (hμe : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    {g : CoordinateSpace n → ℂ →L[ℂ] ℂ} (hg : ContDiff ℝ ∞ g) (hgi : ∀ y, (g y).IsInvertible)
    (hgρ : ∀ y ∈ e.target, g y = (ρ y : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
      HasCompactSupport v → ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (Q v x) ∂μ)
    {a : ClassicalSymbol n ℂ ℂ m} (ha : HasChartFullSymbol P he a)
    {θ : CoordinateSpace n → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hθψ : ∀ y ∈ tsupport ψ, θ y = 1) :
    LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ Q ∘ₗ
        LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1) -
      e.chartQuantization he φ ψ ((ClassicalSymbol.smulLeft
        (Complex.ofRealCLM.contDiff.comp hθ) a).weightedAdjoint
          (ClassicalSymbol.hasCompactSpatialSupport_smulLeft _ a
            (hθc.comp_left Complex.ofReal_zero)) hg hgi hg) ∈
      smoothingPseudodifferentialOperators := by
  have hρ : ContinuousOn ρ e.target := continuousOn_of_eq_smul_id hg.continuous hgρ
  -- The symbol `p = θ a`, with compact spatial support, and its weighted adjoint `d = p^♯`.
  set p := ClassicalSymbol.smulLeft (Complex.ofRealCLM.contDiff.comp hθ) a
  have hp : p.toSymbol.HasCompactSpatialSupport := ClassicalSymbol.hasCompactSpatialSupport_smulLeft
    _ a (hθc.comp_left Complex.ofReal_zero)
  set d := p.weightedAdjoint hp hg hgi hg
  set Φ := e.complexCutoffPullback he φ 1
  set Ψ := e.complexCutoffPullback he ψ 1
  -- `ψ P φ - Op_e(p)` has order `-∞`, since `θ = 1` on the support of `ψ`.
  have hR : LinearMap.mulLeft ℂ Ψ ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ Φ - e.chartQuantization he ψ φ p ∈
      smoothingPseudodifferentialOperators := by
    rw [e.chartQuantization_smulLeft he ψ φ _ fun y hy ↦ by simp [hθψ y hy]]
    exact (hasChartFullSymbol_iff he a).1 ha ψ φ
  -- Its formal adjoint `φ Q ψ - Op_e(d)` has order `-∞` as well.
  refine mem_smoothingPseudodifferentialOperators_iff.2 fun m' ↦
    mem_classicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ
      (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m' hR) ?_
      fun u v _ _ ↦ ?_
  · have h := (isProperlySupported_mulLeft_comp_comp_mulLeft (P := Q) (f := Φ) (g := Ψ)
      (e.hasCompactSupport_complexCutoffPullback he φ 1)
      (e.hasCompactSupport_complexCutoffPullback he ψ 1)).add
      ((e.isProperlySupported_chartQuantization he φ ψ d).smul (-1))
    convert h using 1
    ext u x
    simp [sub_eq_add_neg]
  -- Split the pairings: `φ Q ψ` is a formal adjoint of `ψ P φ`, and `Op_e(d)` of `Op_e(p)`.
  obtain ⟨hint₁, hint₂, hadj⟩ := integral_inner_mulLeft_comp_comp_mulLeft_eq hρ hμe hPQ ψ φ u v
  simp only [LinearMap.sub_apply, ContMDiffMap.coe_sub, Pi.sub_apply, inner_sub_left,
    inner_sub_right]
  rw [integral_sub hint₁ (e.integrable_inner_chartQuantization_apply he hρ hμe ψ φ p u v),
    integral_sub hint₂ (e.integrable_inner_apply_chartQuantization he hρ hμe φ ψ d u v), hadj,
    e.integral_inner_chartQuantization_weightedAdjoint he hρ0 hμe hg hgi hgρ ψ φ hp u v]

/-- **The full symbol of a formal adjoint.** Let `μ` be a measure on `M` with a smooth positive
density, reading in the chart `e` as `ρ(y) dy`, and let `g` be a smooth function on `ℝⁿ` with
invertible values which is multiplication by `ρ` on the chart target. Let `Q` be a formal adjoint of
the operator `P` for `μ`, `∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ` for compactly supported smooth `u` and
`v`. If `a` is a full symbol of `P` in `e`, then every classical symbol `c` with
`c ∼ ∑ⱼ weightedAdjointTerm a j`, an asymptotic sum of the terms
`g⁻¹ ((-i)^j / j!) ∑_{|w| = j} (∂_x^w ∂_ξ^w (g† a))†` of the weighted adjoint expansion of `a` for
the weight `g`, is a full symbol of `Q` in `e`. -/
theorem HasChartFullSymbol.of_forall_integral_inner_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) {ρ : CoordinateSpace n → ℝ}
    (hρ0 : ∀ y ∈ e.target, 0 < ρ y)
    (hμe : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    {g : CoordinateSpace n → ℂ →L[ℂ] ℂ} (hg : ContDiff ℝ ∞ g) (hgi : ∀ y, (g y).IsInvertible)
    (hgρ : ∀ y ∈ e.target, g y = (ρ y : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
      HasCompactSupport v → ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (Q v x) ∂μ)
    {a c : ClassicalSymbol n ℂ ℂ m} (ha : HasChartFullSymbol P he a)
    (hc : Symbol.IsAsymptoticSum (m := fun j : ℕ ↦ m - j) (Symbol.inclusion (by simp) c.toSymbol)
      (Symbol.weightedAdjointTerm a.toSymbol hg hgi hg)) :
    HasChartFullSymbol Q he c := by
  refine (hasChartFullSymbol_iff he c).2 fun φ ψ ↦ ?_
  -- A cutoff `θ` equal to `1` near the supports of `φ` and `ψ`. Then `φ Q ψ` is the chart
  -- quantization of the weighted adjoint `(θ a)^♯` modulo order `-∞`, and so is that of `c`.
  obtain ⟨θ, hθ, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨e.target, e.open_target⟩)
    (n := ⊤) (φ.hasCompactSupport.isCompact.union ψ.hasCompactSupport.isCompact)
    (union_subset φ.tsupport_subset ψ.tsupport_subset)
  rw [← sub_add_sub_cancel _ (e.chartQuantization he φ ψ _)]
  exact add_mem (mulLeft_comp_comp_mulLeft_sub_chartQuantization_weightedAdjoint_mem hμ hρ0 hμe hg
      hgi hgρ hPQ ha θ.contDiff θ.hasCompactSupport φ ψ
      fun y hy ↦ hθ.self_of_nhdsSet y (subset_union_right hy))
    (e.chartQuantization_weightedAdjoint_smulLeft_sub_mem_smoothingPseudodifferentialOperators he
      (hθ.filter_mono (nhdsSet_mono subset_union_left)) hg hgi hg a hc)

/-- **The full symbol of a formal adjoint, without asymptotic summation.** Under the hypotheses of
`TauCeti.HasChartFullSymbol.of_forall_integral_inner_eq`, let `θ` be a smooth compactly supported
function equal to `1` on the chart target, which exists when the target is relatively compact. Then
the weighted adjoint symbol `(θ a)^♯ = g⁻¹ (g† θ a)*` of `θ a` for the weight `g`
(`TauCeti.ClassicalSymbol.weightedAdjoint`) is a full symbol of `Q` in `e`. -/
theorem HasChartFullSymbol.weightedAdjoint_of_forall_integral_inner_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) {ρ : CoordinateSpace n → ℝ}
    (hρ0 : ∀ y ∈ e.target, 0 < ρ y)
    (hμe : (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y))
    {g : CoordinateSpace n → ℂ →L[ℂ] ℂ} (hg : ContDiff ℝ ∞ g) (hgi : ∀ y, (g y).IsInvertible)
    (hgρ : ∀ y ∈ e.target, g y = (ρ y : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
      HasCompactSupport v → ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (Q v x) ∂μ)
    {a : ClassicalSymbol n ℂ ℂ m} (ha : HasChartFullSymbol P he a)
    {θ : CoordinateSpace n → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθ1 : ∀ y ∈ e.target, θ y = 1) :
    HasChartFullSymbol Q he ((ClassicalSymbol.smulLeft
      (Complex.ofRealCLM.contDiff.comp hθ) a).weightedAdjoint
        (ClassicalSymbol.hasCompactSpatialSupport_smulLeft _ a
          (hθc.comp_left Complex.ofReal_zero)) hg hgi hg) :=
  (hasChartFullSymbol_iff he _).2 fun φ ψ ↦
    mulLeft_comp_comp_mulLeft_sub_chartQuantization_weightedAdjoint_mem hμ hρ0 hμe hg hgi hgρ hPQ
      ha hθ hθc φ ψ fun y hy ↦ hθ1 y (ψ.tsupport_subset hy)

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [BorelSpace M] in
/-- In a chart `e` with the same inverse as a chart `e₁` on its target, contained in the target of
`e₁`, integration against `μ` reads with the density `ρ` of `μ` in `e₁`. -/
private theorem integral_eq_setIntegral_target_of_eqOn_symm
    {e₁ : OpenPartialHomeomorph M (CoordinateSpace n)} (hee₁ : EqOn e.symm e₁.symm e.target)
    (het : e.target ⊆ e₁.target) {ρ : CoordinateSpace n → ℝ}
    (hint : ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e₁.source →
      ∫ x, f x ∂μ = ∫ y in e₁.target, (ρ y : ℂ) * f (e₁.symm y))
    (f : M → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f) (hfe : tsupport f ⊆ e.source) :
    ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y) := by
  -- A point of `e.source` is `e⁻¹ (e x) = e₁⁻¹ (e x)`, so it lies in `e₁.source`.
  have hsrc : e.source ⊆ e₁.source := fun x hx ↦ by
    rw [← e.left_inv hx, hee₁ (e.map_source hx)]
    exact e₁.map_target (het (e.map_source hx))
  rw [hint f hf hfc (hfe.trans hsrc), setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    e₁.open_target.measurableSet het fun y hy ↦ ?_]
  · exact setIntegral_congr_fun e.open_target.measurableSet fun y hy ↦ by rw [hee₁ hy]
  -- Off `e.target`, the point `x = e₁⁻¹ y` is not in `e.source`: otherwise `y = e x`.
  refine mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun h ↦ hy.2 ?_)
  have hx := e.map_source (hfe h)
  have h1 : e₁.symm (e (e₁.symm y)) = e₁.symm y := by rw [← hee₁ hx, e.left_inv (hfe h)]
  have h2 := e₁.right_inv (het hx)
  rw [h1, e₁.right_inv hy.1] at h2
  exact h2 ▸ hx

/-- **The full symbol of a formal adjoint in a relatively compact chart.** Let `μ` be a measure on
`M` with a smooth positive density, finite on compact sets, and let `e` be a chart of the maximal
atlas with the same inverse as a chart `e₁` of the maximal atlas on its target, which lies in a
compact subset `K` of the target of `e₁`. Then `μ` reads in `e` as `ρ(y) dy` for a function `ρ`
positive on the chart target, and multiplication by `ρ` there extends to a smooth weight `g` on
`ℝⁿ` with invertible values, such that for every operator `P` with a full symbol `a` in `e` and
every formal adjoint `Q` of `P` for `μ`, every classical symbol `c ∼ ∑ⱼ weightedAdjointTerm a j`
of the weighted adjoint expansion of `a` for the weight `g` is a full symbol of `Q` in `e`. -/
theorem exists_forall_hasChartFullSymbol_of_forall_integral_inner_eq [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) {e₁ : OpenPartialHomeomorph M
      (CoordinateSpace n)} (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) (hKe₁ : K ⊆ e₁.target)
    (heK : e.target ⊆ K) (hee₁ : EqOn e.symm e₁.symm e.target) :
    ∃ (ρ : CoordinateSpace n → ℝ) (g : CoordinateSpace n → ℂ →L[ℂ] ℂ) (hg : ContDiff ℝ ∞ g)
      (hgi : ∀ y, (g y).IsInvertible), (∀ y ∈ e.target, 0 < ρ y) ∧
      (μ.restrict e.source).map e =
        (volume.restrict e.target).withDensity (fun y ↦ ENNReal.ofReal (ρ y)) ∧
      (∀ y ∈ e.target, g y = (ρ y : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∧
      ∀ P Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
          C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        (∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
          HasCompactSupport v → ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (Q v x) ∂μ) →
        ∀ a c : ClassicalSymbol n ℂ ℂ m, HasChartFullSymbol P he a →
          Symbol.IsAsymptoticSum (m := fun j : ℕ ↦ m - j) (Symbol.inclusion (by simp) c.toSymbol)
            (Symbol.weightedAdjointTerm a.toSymbol hg hgi hg) →
          HasChartFullSymbol Q he c := by
  -- The density `ρ` of `μ` in `e₁` is also its density in `e`.
  obtain ⟨ρ, hρ, hρ0, hint⟩ := hasSmoothPositiveDensity_iff.1 hμ e₁ he₁
  have het : e.target ⊆ e₁.target := heK.trans hKe₁
  have hμe := map_restrict_source_eq_withDensity_of_forall_integral_eq
    (hρ.continuousOn.mono het) (fun y hy ↦ (hρ0 y (het hy)).le)
    (integral_eq_setIntegral_target_of_eqOn_symm hee₁ het hint)
  -- A cutoff `χ` equal to `1` near `K`: the weight `χ ρ + 1 - χ` is smooth and positive.
  obtain ⟨χ, hχ, hχ01⟩ := TestFunction.exists_eventually_eq_one
    (Ω := ⟨e₁.target, e₁.open_target⟩) (n := ⊤) hK hKe₁
  set w : CoordinateSpace n → ℝ := fun y ↦ χ y * ρ y + (1 - χ y)
  have hw : ContDiff ℝ ∞ w := (ContDiffOn.contDiff_smul_of_tsupport_subset hρ e₁.open_target
    χ.contDiff.contDiffOn χ.tsupport_subset).add (contDiff_const.sub χ.contDiff)
  have hw0 (y : CoordinateSpace n) : 0 < w y := by
    by_cases hy : χ y = 0
    · simp [w, hy]
    have hρy := hρ0 y (χ.tsupport_subset (subset_tsupport _ hy))
    have hχy := hχ01 y
    have := mul_pos (lt_of_le_of_ne hχy.1 (Ne.symm hy)) hρy
    simp only [w]
    linarith [hχy.2]
  have hgi (y : CoordinateSpace n) :
      ((w y : ℂ) • ContinuousLinearMap.id ℂ ℂ).IsInvertible :=
    (ContinuousLinearMap.isInvertible_smul_iff (Complex.ofReal_ne_zero.2 (hw0 y).ne')).2
      (by simp)
  have hgρ : ∀ y ∈ e.target, (w y : ℂ) • ContinuousLinearMap.id ℂ ℂ =
      (ρ y : ℂ) • ContinuousLinearMap.id ℂ ℂ := fun y hy ↦ by
    simp [w, hχ.self_of_nhdsSet y (heK hy)]
  exact ⟨ρ, _, (Complex.ofRealCLM.contDiff.comp hw).smul contDiff_const, hgi,
    fun y hy ↦ hρ0 y (het hy), hμe, hgρ, fun P Q hPQ a c ha hc ↦
      HasChartFullSymbol.of_forall_integral_inner_eq hμ (fun y hy ↦ hρ0 y (het hy)) hμe _ hgi hgρ
        hPQ ha hc⟩

end TauCeti
