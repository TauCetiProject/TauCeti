/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.C2Domain
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.ConormalDerivative
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Perimeter
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Green's formula for the conormal derivative

Let `Ω` be a bounded Lipschitz domain of a real inner product space of dimension `n ≥ 2`, with
measure-theoretic outer normal `ν` (`TauCeti.outerNormal`) and surface measure `σ = Hⁿ⁻¹` on
`∂Ω`. For a vector field `w` that is `C¹` at every point of the closure of `Ω` and
`v ∈ W^{1,p}(Ω)`, `1 ≤ p < ∞`, with boundary trace `Tr v`,

`∫_Ω (div w) v = ∫_{∂Ω} ⟪w, ν⟫ Tr v dσ - ∫_Ω ⟪w, ∇v⟫`.

For `w = ∇U` this is Green's first identity. If `U` is harmonic on `Ω`, `C²` at the points of
`∂Ω`, and its restriction to `Ω` is `u ∈ H¹(Ω)`, then the weak conormal derivative of `u`
(`TauCeti.conormalDerivative`) is the functional `v ↦ ∫_{∂Ω} ⟪∇U, ν⟫ Tr v dσ`: it is represented
by the classical normal derivative of `U`. On a bounded `C²` domain `ν` is the pointwise outer unit
normal (`Set.outerUnitNormal`).

## Main results

* `TauCeti.W1p.setIntegral_trace_fderiv_mul_eq_setIntegral_frontierTrace_sub`: integration by parts
  for a `C¹` vector field against a Sobolev function on a bounded Lipschitz domain.
* `TauCeti.W1p.setIntegral_inner_gradient_add_setIntegral_laplacian_mul_eq`: Green's first identity
  for a `C²` function and a Sobolev function.
* `TauCeti.conormalDerivative_apply_eq_setIntegral_inner_outerNormal`: Green's formula for the
  conormal derivative on a bounded Lipschitz domain.
* `TauCeti.conormalDerivative_apply_eq_integral_inner_outerUnitNormal`: the same formula on a
  bounded `C²` domain, with the pointwise outer unit normal.

## References

* S. A. Sauter and C. Schwab, *Boundary Element Methods*, Springer, 2011, Definition 2.7.6 and
  Theorem 2.7.7, p. 69.
-/

public section

open Bornology InnerProductSpace MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient Laplacian RealInnerProductSpace

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Opens F}

/-- The normal component of a field continuous on the closure of a bounded Lipschitz domain lies in
every `Lᵖ` space of the frontier. -/
private theorem memLp_inner_outerNormal (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {w : F → F} (hw : ContinuousOn w (closure Ω)) (p : ℝ≥0∞) :
    MemLp (fun x ↦ ⟪w x, outerNormal volume ⊤ Ω x⟫) p
      ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))) := by
  have : IsFiniteMeasure ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))) :=
    isFiniteMeasure_restrict.2 (hΩ.euclideanHausdorffMeasure_frontier_lt_top
      (hb.closure.subset frontier_subset_closure)).ne
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hw
  have hν : ∀ᵐ x ∂(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F)),
      ‖outerNormal volume ⊤ (Ω : Set F) x‖ = 1 := by
    simpa using hΩ.ae_norm_outerNormal_eq_one (μ := volume) ⊤
  refine .of_bound ((hw.aestronglyMeasurable_of_subset_isCompact hb.isCompact_closure
    isClosed_frontier.measurableSet frontier_subset_closure).inner
      measurable_outerNormal.aestronglyMeasurable) C ?_
  filter_upwards [hν, ae_restrict_mem isClosed_frontier.measurableSet] with x hx hxf
  calc ‖⟪w x, outerNormal volume ⊤ Ω x⟫‖ ≤ ‖w x‖ * ‖outerNormal volume ⊤ Ω x‖ :=
        norm_inner_le_norm _ _
    _ ≤ C := by rw [hx, mul_one]; exact hC x (frontier_subset_closure hxf)

variable [Nontrivial F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Integration by parts on a bounded Lipschitz domain** in dimension at least two. For a vector
field `w` that is `C¹` at every point of the closure of `Ω` and `v ∈ W^{1,p}(Ω)`, `1 ≤ p < ∞`,

`∫_Ω (div w) v = ∫_{∂Ω} ⟪w, ν⟫ Tr v dσ - ∫_Ω ⟪w, ∇v⟫`,

where `ν` is the outer normal of `Ω` and `Tr v` the boundary trace of `v`. -/
theorem W1p.setIntegral_trace_fderiv_mul_eq_setIntegral_frontierTrace_sub
    (hn : 2 ≤ finrank ℝ F) (hp : p ≠ ⊤) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {w : F → F} (hw : ∀ x ∈ closure (Ω : Set F), ContDiffAt ℝ 1 w x)
    (v : W1p volume Ω p) :
    ∫ x in Ω, LinearMap.trace ℝ F (fderiv ℝ w x : F →ₗ[ℝ] F) * W1p.value v x =
      (∫ x in frontier (Ω : Set F), ⟪w x, outerNormal volume ⊤ Ω x⟫ *
        W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb v x ∂μHE[finrank ℝ F - 1]) -
        ∫ x in Ω, ⟪w x, W1p.gradient v x⟫ := by
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hK := hb.isCompact_closure
  have hm : MeasurableSet (Ω : Set F) := Ω.isOpen.measurableSet
  have hwc : ContinuousOn w (closure Ω) := fun x hx ↦ (hw x hx).continuousAt.continuousWithinAt
  have hD : MemLp (fun x ↦ LinearMap.trace ℝ F (fderiv ℝ w x : F →ₗ[ℝ] F)) p.conjExponent
      (volume.restrict Ω) :=
    (continuousOn_trace_fderiv hw).memLp_restrict_of_subset_isCompact hK hm subset_closure _
  have hW : MemLp w p.conjExponent (volume.restrict Ω) :=
    hwc.memLp_restrict_of_subset_isCompact hK hm subset_closure _
  -- Both sides are continuous in `v`, so it is enough to take a test function on the whole space.
  have hcL : Continuous fun v : W1p volume Ω p ↦
      ∫ x in Ω, LinearMap.trace ℝ F (fderiv ℝ w x : F →ₗ[ℝ] F) * W1p.value v x := by
    simp_rw [mul_comm (LinearMap.trace ℝ F _)]
    exact W1p.value.continuous_integral_apply_mul hD
  have hcG : Continuous fun v : W1p volume Ω p ↦ ∫ x in Ω, ⟪w x, W1p.gradient v x⟫ := by
    let G := (innerSL ℝ).lpPairing (volume.restrict (Ω : Set F)) p.conjExponent p (hW.toLp _)
    refine (G.continuous.comp W1p.gradient.continuous).congr fun v ↦ ?_
    rw [Function.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hW.coeFn_toLp] with x hx
    rw [hx, innerSL_apply_apply]
  have hcB : Continuous fun v : W1p volume Ω p ↦
      ∫ x in frontier (Ω : Set F), ⟪w x, outerNormal volume ⊤ Ω x⟫ *
        W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb v x ∂μHE[finrank ℝ F - 1] := by
    simp_rw [mul_comm ⟪w _, _⟫]
    exact (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb).continuous_integral_apply_mul
      (memLp_inner_outerNormal hΩ hb hwc _)
  refine (W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain (mu := volume)
    hp hΩ hb).induction_on v (isClosed_eq hcL (hcB.sub hcG)) fun φ ↦ ?_
  have hval := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p) (le_top : Ω ≤ ⊤) φ
  have hgrad := W1p.gradient_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p)
    (le_top : Ω ≤ ⊤) φ
  have hφ : ContDiff ℝ 1 (φ : F → ℝ) := φ.contDiff.of_le (by simp)
  have htr := W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn hp hΩ hb
    φ.continuous.continuousOn hval
  -- For a test function `φ` this is the divergence theorem for the field `φ w`.
  have hdiv := hΩ.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal_of_isBounded hn hb
    (φ := fun x ↦ φ x • w x) fun x hx ↦ hφ.contDiffAt.smul (hw x hx)
  rw [eq_sub_iff_add_eq]
  refine (integral_add (hD.integrable_mul (Lp.memLp _))
    (hW.integrable_inner_of_holderConjugate (Lp.memLp _))).symm.trans ?_
  refine Eq.trans (integral_congr_ae ?_) (hdiv.trans (integral_congr_ae ?_))
  · filter_upwards [hval, hgrad, ae_restrict_mem hm] with x h₁ h₂ hx
    rw [Pi.mul_apply, h₁, h₂, trace_fderiv_smul (hφ.differentiable one_ne_zero x)
      ((hw x (subset_closure hx)).differentiableAt one_ne_zero), real_inner_comm,
      inner_gradient_left, mul_comm]
  · filter_upwards [htr] with x hx
    rw [hx, real_inner_smul_left, mul_comm]

/-- **Green's first identity on a bounded Lipschitz domain** in dimension at least two. For `U` of
class `C²` at every point of the closure of `Ω` and `v ∈ W^{1,p}(Ω)`, `1 ≤ p < ∞`,

`∫_Ω ⟪∇U, ∇v⟫ + ∫_Ω ΔU v = ∫_{∂Ω} ⟪∇U, ν⟫ Tr v dσ`,

where `ν` is the outer normal of `Ω` and `Tr v` the boundary trace of `v`. -/
theorem W1p.setIntegral_inner_gradient_add_setIntegral_laplacian_mul_eq
    (hn : 2 ≤ finrank ℝ F) (hp : p ≠ ⊤) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {U : F → ℝ} (hU : ∀ x ∈ closure (Ω : Set F), ContDiffAt ℝ 2 U x)
    (v : W1p volume Ω p) :
    (∫ x in Ω, ⟪∇ U x, W1p.gradient v x⟫) + ∫ x in Ω, Δ U x * W1p.value v x =
      ∫ x in frontier (Ω : Set F), ⟪∇ U x, outerNormal volume ⊤ Ω x⟫ *
        W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb v x ∂μHE[finrank ℝ F - 1] := by
  simp only [laplacian_eq_trace_fderiv_gradient]
  rw [W1p.setIntegral_trace_fderiv_mul_eq_setIntegral_frontierTrace_sub hn hp hΩ hb
    (fun x hx ↦ (hU x hx).gradient_right (by norm_num)) v, add_sub_cancel]

/-- **Green's formula for the conormal derivative** on a bounded Lipschitz domain in dimension at
least two. Let `U` be harmonic on `Ω` and of class `C²` at every frontier point, with
restriction `u ∈ H¹(Ω)` to `Ω`. Then the weak conormal derivative of `u` is
`v ↦ ∫_{∂Ω} ⟪∇U, ν⟫ Tr v dσ`, where `ν` is the outer normal of `Ω`. -/
theorem conormalDerivative_apply_eq_setIntegral_inner_outerNormal
    (hn : 2 ≤ finrank ℝ F) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {U : F → ℝ} (hU : ∀ x ∈ frontier (Ω : Set F), ContDiffAt ℝ 2 U x)
    (hharm : HarmonicOnNhd U Ω) {u : W1p volume Ω 2}
    (hu : W1p.value u =ᵐ[volume.restrict Ω] U) (v : HHalf volume Ω) :
    conormalDerivative u v =
      ∫ x in frontier (Ω : Set F), ⟪∇ U x, outerNormal volume ⊤ Ω x⟫ *
        HHalf.traceL hΩ hb v x ∂μHE[finrank ℝ F - 1] := by
  have hU' : ∀ x ∈ closure (Ω : Set F), ContDiffAt ℝ 2 U x := fun x hx ↦ by
    rw [closure_eq_self_union_frontier] at hx
    exact hx.elim (fun h ↦ (hharm x h).1) (hU x)
  have hgrad := W1p.gradient_ae_eq_of_contDiffOn u
    (hharm.contDiffOn.of_le (by norm_num)) hu
  have hzero : ∫ x in Ω, Δ U x * W1p.value (HHalf.subtypeₗᵢ v) x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [(hharm x hx).2.self_of_nhds, Pi.zero_apply, zero_mul]
  rw [HHalf.traceL_apply, ← W1p.setIntegral_inner_gradient_add_setIntegral_laplacian_mul_eq
    (p := 2) hn ENNReal.ofNat_ne_top hΩ hb hU', hzero, add_zero,
    conormalDerivative_apply_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hgrad] with x hx
  rw [hx]

/-- **Green's formula for the conormal derivative on a bounded `C²` domain** of `ℝ × H`, with `H`
of positive dimension. Let `U` be harmonic on `Ω` and of class `C²` at every frontier
point, with restriction `u ∈ H¹(Ω)` to `Ω`. Then the weak conormal derivative of `u` is
`v ↦ ∫ ⟪∇U, ν⟫ Tr v dσ`, where `ν` is the pointwise outer unit normal and `σ` the surface
measure. -/
theorem conormalDerivative_apply_eq_integral_inner_outerUnitNormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] {Ω : Opens (WithLp 2 (ℝ × H))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × H))).IsC2Domain) (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × H))))
    {U : WithLp 2 (ℝ × H) → ℝ}
    (hU : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × H))), ContDiffAt ℝ 2 U x)
    (hharm : HarmonicOnNhd U Ω) {u : W1p volume Ω 2}
    (hu : W1p.value u =ᵐ[volume.restrict Ω] U) (v : HHalf volume Ω) :
    conormalDerivative u v =
      ∫ x, ⟪∇ U x, (Ω : Set (WithLp 2 (ℝ × H))).outerUnitNormal x⟫ *
        HHalf.traceL (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain hb v x
          ∂boundaryMeasure (Ω : Set (WithLp 2 (ℝ × H))) := by
  rw [conormalDerivative_apply_eq_setIntegral_inner_outerNormal WithLp.two_le_finrank_prod
    (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain hb hU hharm hu, boundaryMeasure_def]
  simp only [hΩ.outerNormal_eq_outerUnitNormal (Opens.mem_top _)]

end TauCeti
