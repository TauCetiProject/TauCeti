/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.InnerProductSpace.OuterUnitNormal
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterUnitNormal
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.DifferentiableAt
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.Algebra.Module.Trace

/-!
# The Gauss–Green formula for Sobolev functions on a Lipschitz domain

Let `Ω` be a bounded Lipschitz domain in a nontrivial finite-dimensional real inner product space
`F` of dimension `n`, with outer unit normal `ν = Set.outerUnitNormal Ω` and surface measure
`Hⁿ⁻¹ = μHE[n - 1]`. For `1 ≤ p < ∞`, `w ∈ W^{1,p}(Ω)` with trace `Tr w`
(`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`) and a vector field `φ` that is `C¹` near
`closure Ω`,

`∫_Ω ((div φ) w + ⟪φ, ∇w⟫) = ∫_{∂Ω} (Tr w) ⟪φ, ν⟫ dHⁿ⁻¹`

(`TauCeti.W1p.setIntegral_trace_fderiv_mul_value_add_inner_gradient`). For `φ = ∇f` with `f` of
class `C²` near `closure Ω` this is Green's first formula
(`TauCeti.W1p.setIntegral_laplacian_mul_value_add_inner_gradient`). If moreover `f` is harmonic in
`Ω` and `u` is a Sobolev function equal to `f`, then

`∫_Ω ⟪∇u, ∇w⟫ = ∫_{∂Ω} ⟪∇f, ν⟫ (Tr w) dHⁿ⁻¹`

(`TauCeti.W1p.setIntegral_inner_gradient_eq_of_harmonicOnNhd`). The left side is the weak conormal
derivative of `u`, tested with any function `w` having a given trace; the formula says that it is
the classical normal derivative `⟪∇f, ν⟫`. This is how the boundary integral operators defined
through weak conormal derivatives are identified with the classical ones.

## The argument

For `w` the restriction of a test function `ψ` this is the divergence theorem for the compactly
supported field `ψ φ`. Restrictions of test functions are dense in `W^{1,p}(Ω)`, and both sides are
continuous in `w`: the left side pairs `w` and `∇w` with bounded coefficients of compact support,
and the right side pairs `Tr w` with the function `⟪φ, ν⟫`, which is bounded on a frontier of
finite measure.

## Main results

* `TauCeti.W1p.setIntegral_trace_fderiv_mul_value_add_inner_gradient`: the Gauss–Green formula.
* `TauCeti.W1p.setIntegral_laplacian_mul_value_add_inner_gradient`: Green's first formula.
* `TauCeti.W1p.setIntegral_inner_gradient_eq_of_harmonicOnNhd`: Green's formula for harmonic
  functions.

## References

* S. A. Sauter and C. Schwab, *Boundary Element Methods*, Springer, 2011, §2.7 (Theorem 2.7.7).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.5 and Appendix C.2.
* W. McLean, *Strongly Elliptic Systems and Boundary Integral Equations*, Chapter 4.
-/

public section

open Bornology InnerProductSpace MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Gradient Distributions InnerProductSpace Laplacian

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Gauss–Green formula for a compactly supported `C¹` field, by density of the restrictions of
test functions, for which it is the divergence theorem. -/
private theorem W1p.setIntegral_trace_fderiv_mul_value_add_inner_gradient_of_hasCompactSupport
    (hp : p ≠ ∞) (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (w : W1p volume Ω p) {φ : F → F} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ x in (Ω : Set F), (LinearMap.trace ℝ F (fderiv ℝ φ x : F →ₗ[ℝ] F) * W1p.value w x +
        ⟪φ x, W1p.gradient w x⟫_ℝ) =
      ∫ x in frontier (Ω : Set F), W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb w x *
        ⟪φ x, (Ω : Set F).outerUnitNormal x⟫_ℝ ∂μHE[finrank ℝ F - 1] := by
  have hdiv : Continuous fun x ↦ LinearMap.trace ℝ F (fderiv ℝ φ x : F →ₗ[ℝ] F) :=
    continuous_trace.comp (hφ.continuous_fderiv one_ne_zero)
  have hdivc : HasCompactSupport fun x ↦ LinearMap.trace ℝ F (fderiv ℝ φ x : F →ₗ[ℝ] F) :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun T : F →L[ℝ] F ↦ LinearMap.trace ℝ F T) (by simp)
  have hL := W1p.continuous_setIntegral_mul_value_add_inner_gradient (Omega := Ω) (p := p)
    ((hdiv.memLp_of_hasCompactSupport (μ := volume) hdivc).restrict _)
    ((hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _)
  have hR := (W1p.frontierTraceOfIsLipschitzDomain (mu := volume) hp hΩ hb
    ).continuous_integral_apply_mul (g := fun x ↦ ⟪φ x, (Ω : Set F).outerUnitNormal x⟫_ℝ) (by
      have : IsFiniteMeasure ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))) :=
        ⟨by simpa using hΩ.euclideanHausdorffMeasure_frontier_lt_top hb⟩
      obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
      refine .of_bound (hφ.continuous.aestronglyMeasurable.inner
        hΩ.aestronglyMeasurable_outerUnitNormal) C ?_
      filter_upwards [hΩ.ae_norm_outerUnitNormal] with x hx
      exact (norm_inner_le_norm _ _).trans (by rw [hx, mul_one]; exact hC x))
  refine (W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain
    (mu := volume) hp hΩ hb).induction_on w (isClosed_eq hL hR) fun ψ ↦ ?_
  have hψ : ContDiff ℝ 1 (ψ : F → ℝ) := ψ.contDiff.of_le (by simp)
  have hval := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p)
    (le_top : Ω ≤ ⊤) ψ
  calc
    _ = ∫ x in (Ω : Set F), LinearMap.trace ℝ F (fderiv ℝ (fun x ↦ ψ x • φ x) x : F →ₗ[ℝ] F) := by
      apply integral_congr_ae
      filter_upwards [hval, W1p.gradient_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p)
        (le_top : Ω ≤ ⊤) ψ] with x hv hg
      rw [hv, hg, trace_fderiv_smul (hψ.differentiable one_ne_zero x)
        (hφ.differentiable one_ne_zero x), real_inner_comm, inner_gradient_left, mul_comm]
    _ = ∫ x in frontier (Ω : Set F), ⟪ψ x • φ x, (Ω : Set F).outerUnitNormal x⟫_ℝ
          ∂μHE[finrank ℝ F - 1] :=
      hΩ.setIntegral_trace_fderiv_eq_setIntegral_inner_outerUnitNormal (hψ.smul hφ)
        hφc.smul_left
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn hp hΩ hb
        ψ.continuous.continuousOn hval] with x hx
      rw [hx, real_inner_smul_left]

/-- **The Gauss–Green formula for Sobolev functions on a bounded Lipschitz domain.** Let
`1 ≤ p < ∞` and `w ∈ W^{1,p}(Ω)`, and let the vector field `φ` be `C¹` at every point of
`closure Ω`. Then

`∫_Ω ((div φ) w + ⟪φ, ∇w⟫) = ∫_{∂Ω} (Tr w) ⟪φ, ν⟫ dHⁿ⁻¹`,

where `div φ = tr (Dφ)`, `Tr w` is the trace of `w` and `ν = Set.outerUnitNormal Ω`. -/
theorem W1p.setIntegral_trace_fderiv_mul_value_add_inner_gradient
    (hp : p ≠ ∞) (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (w : W1p volume Ω p) {φ : F → F} (hφ : ∀ x ∈ closure (Ω : Set F), ContDiffAt ℝ 1 φ x) :
    ∫ x in (Ω : Set F), (LinearMap.trace ℝ F (fderiv ℝ φ x : F →ₗ[ℝ] F) * W1p.value w x +
        ⟪φ x, W1p.gradient w x⟫_ℝ) =
      ∫ x in frontier (Ω : Set F), W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb w x *
        ⟪φ x, (Ω : Set F).outerUnitNormal x⟫_ℝ ∂μHE[finrank ℝ F - 1] := by
  obtain ⟨g, hg, hgc, hgφ⟩ := hb.isCompact_closure.exists_contDiff_eventuallyEq 1 hφ
  have h := W1p.setIntegral_trace_fderiv_mul_value_add_inner_gradient_of_hasCompactSupport
    hp hΩ hb w hg hgc
  rw [setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
      rw [← (hgφ x (subset_closure hx)).fderiv_eq, ← (hgφ x (subset_closure hx)).eq_of_nhds], h]
  exact setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ by
    rw [(hgφ x (frontier_subset_closure hx)).eq_of_nhds]

/-- **Green's first formula on a bounded Lipschitz domain.** Let `1 ≤ p < ∞` and
`w ∈ W^{1,p}(Ω)`, and let `f` be `C²` at every point of `closure Ω`. Then

`∫_Ω ((Δf) w + ⟪∇f, ∇w⟫) = ∫_{∂Ω} (Tr w) ⟪∇f, ν⟫ dHⁿ⁻¹`. -/
theorem W1p.setIntegral_laplacian_mul_value_add_inner_gradient
    (hp : p ≠ ∞) (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (w : W1p volume Ω p) {f : F → ℝ} (hf : ∀ x ∈ closure (Ω : Set F), ContDiffAt ℝ 2 f x) :
    ∫ x in (Ω : Set F), (Δ f x * W1p.value w x + ⟪∇ f x, W1p.gradient w x⟫_ℝ) =
      ∫ x in frontier (Ω : Set F), W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb w x *
        ⟪∇ f x, (Ω : Set F).outerUnitNormal x⟫_ℝ ∂μHE[finrank ℝ F - 1] := by
  simp only [laplacian_eq_trace_fderiv_gradient]
  exact W1p.setIntegral_trace_fderiv_mul_value_add_inner_gradient hp hΩ hb w fun x hx ↦
    (hf x hx).gradient_right (by norm_num)

/-- **Green's formula for a harmonic function.** Let `f` be harmonic in the bounded Lipschitz domain
`Ω` and `C²` at its frontier points, and let `u` be a Sobolev function equal to `f` almost
everywhere in `Ω`. Then for every `w ∈ W^{1,p}(Ω)`, `1 ≤ p < ∞`,

`∫_Ω ⟪∇u, ∇w⟫ = ∫_{∂Ω} ⟪∇f, ν⟫ (Tr w) dHⁿ⁻¹`:

the weak conormal derivative of `u` is the classical normal derivative of `f` (Sauter–Schwab,
Theorem 2.7.7). In particular the left side depends on `w` only through its trace. -/
theorem W1p.setIntegral_inner_gradient_eq_of_harmonicOnNhd {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hp : p ≠ ∞) (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    {f : F → ℝ} (hf : ∀ x ∈ frontier (Ω : Set F), ContDiffAt ℝ 2 f x) (hfΩ : HarmonicOnNhd f Ω)
    {u : W1p volume Ω q} (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set F)] f)
    (w : W1p volume Ω p) :
    ∫ x in (Ω : Set F), ⟪W1p.gradient u x, W1p.gradient w x⟫_ℝ =
      ∫ x in frontier (Ω : Set F), ⟪∇ f x, (Ω : Set F).outerUnitNormal x⟫_ℝ *
        W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb w x ∂μHE[finrank ℝ F - 1] := by
  have hf' : ∀ x ∈ closure (Ω : Set F), ContDiffAt ℝ 2 f x := fun x hx ↦ by
    rcases closure_eq_self_union_frontier (Ω : Set F) ▸ hx with hx | hx
    exacts [(hfΩ x hx).1, hf x hx]
  simp only [mul_comm ⟪_, _⟫_ℝ]
  rw [← W1p.setIntegral_laplacian_mul_value_add_inner_gradient hp hΩ hb w hf']
  apply integral_congr_ae
  filter_upwards [((W1p.hasWeakFDerivOn u).congr_ae hu).ae_eq_fderiv_of_differentiableAt,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  have hg : W1p.gradient u x = ∇ f x := by
    rw [_root_.gradient, ← hx ((hfΩ x hxΩ).1.differentiableAt two_ne_zero)]
    exact ((toDual ℝ F).symm_apply_apply _).symm
  rw [hg, (hfΩ x hxΩ).2.self_of_nhds, Pi.zero_apply, zero_mul, zero_add]

end TauCeti
