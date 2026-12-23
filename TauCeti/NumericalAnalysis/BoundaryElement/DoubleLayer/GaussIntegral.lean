/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
public import TauCeti.NumericalAnalysis.BoundaryElement.LayerPotential
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.C2Domain
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterNormal
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.MeasureTheory.Integral.Bochner.SymmDiff
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.NumericalAnalysis.BoundaryElement.DoubleLayer.Integrable

/-!
# Gauss's integral: the double-layer potential of the constant density

Let `Ω ⊆ ℝ × E`, `dim E ≥ 1`, be a bounded `C²` domain with surface measure `σ` and outer unit
normal `ν`, and let `k(x, y) = ∂Φ(x - y)/∂ν(y)` be the double-layer kernel
(`TauCeti.doubleLayerKernel`). Then

`∫ k(x, y) dσ(y) = -1` for `x ∈ Ω`, `-1/2` for `x ∈ ∂Ω`, and `0` for `x ∉ closure Ω`

(Kress, Example 6.17). This is the double-layer potential of the constant density `1`; its jumps
across the boundary are the source of the jump relations of the double-layer potential.

Let `G = TauCeti.divergenceKernel volume`, so that `k(x, y) = -⟪G(y - x), ν y⟫`. For a `C¹` function
`χ` equal to `1` near `x`, the field `(1 - χ) G(· - x)` is `C¹` with divergence
`-Dχ(y) G(y - x)`, and the divergence theorem gives

`∫_Ω Dχ(y) G(y - x) dy = ∫ (1 - χ y) k(x, y) dσ(y)`.

* For `x ∉ closure Ω` choose `χ` supported off `closure Ω`: the left side is `0`.
* For `x ∈ Ω` choose `χ` supported in `Ω`: the left side is `-χ x = -1`, since `div G = δ₀`.
* For `x ∈ ∂Ω` choose `χ y = η((y - x) / r)` with an even bump function `η`. By homogeneity of `G`
  the left side is the integral of `f = Dη · G` over the blow-up `(Ω - x) / r`. As `r → 0` the
  blow-ups converge to a half-space, over which the even function `f` has half its integral `-1`
  over the whole space. The right side converges to `∫ k(x, y) dσ(y)` by dominated convergence,
  since `k(x, ·)` is integrable (`Set.IsC2Domain.integrable_doubleLayerKernel`).

Kress excludes a small ball about `x` from `Ω` instead, and computes the area of the part of its
sphere inside `Ω`. The smooth cut-off avoids the domain with a corner that this produces.

## Main results

* `Set.IsC2Domain.integral_doubleLayerKernel_of_mem`,
  `Set.IsC2Domain.integral_doubleLayerKernel_of_mem_frontier`,
  `Set.IsC2Domain.integral_doubleLayerKernel_of_notMem_closure`: **Gauss's integral** for a point
  of the domain, of its boundary and of its exterior.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Example 6.17, (6.27).
-/

public section

open Filter MeasureTheory Metric Module Set TauCeti
open scoped Gradient RealInnerProductSpace symmDiff Topology

namespace TauCeti

section Cutoff

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- If `χ` is `1` near `x`, the field `(1 - χ) G(· - x)` is `C¹`, also at the singularity `x`. -/
private theorem contDiffAt_one_sub_smul_divergenceKernel {χ : F → ℝ} (hχ : ContDiff ℝ 1 χ) {x : F}
    (hχx : χ =ᶠ[𝓝 x] 1) (y : F) :
    ContDiffAt ℝ 1 (fun y ↦ (1 - χ y) • divergenceKernel volume (y - x)) y := by
  rcases eq_or_ne y x with rfl | hy
  · refine contDiffAt_const (c := (0 : F)) |>.congr_of_eventuallyEq ?_
    filter_upwards [hχx] with z hz
    simp [hz]
  · exact (contDiffAt_const.sub hχ.contDiffAt).smul
      ((contDiffAt_divergenceKernel volume (sub_ne_zero.2 hy)).comp y
        (contDiffAt_id.sub contDiffAt_const))

/-- If `χ` is `1` near `x`, the field `(1 - χ) G(· - x)` has divergence `-Dχ(y) G(y - x)`. -/
private theorem trace_fderiv_one_sub_smul_divergenceKernel {χ : F → ℝ} (hχ : ContDiff ℝ 1 χ)
    {x : F} (hχx : χ =ᶠ[𝓝 x] 1) (y : F) :
    LinearMap.trace ℝ F (fderiv ℝ (fun y ↦ (1 - χ y) • divergenceKernel volume (y - x)) y :
      F →ₗ[ℝ] F) = -fderiv ℝ χ y (divergenceKernel volume (y - x)) := by
  rcases eq_or_ne y x with rfl | hy
  · have h : (fun z ↦ (1 - χ z) • divergenceKernel volume (z - y)) =ᶠ[𝓝 y] fun _ ↦ (0 : F) := by
      filter_upwards [hχx] with z hz
      simp [hz]
    simp [h.fderiv_eq]
  · have hG : DifferentiableAt ℝ (fun y ↦ divergenceKernel volume (y - x)) y :=
      ((hasFDerivAt_divergenceKernel volume (sub_ne_zero.2 hy)).differentiableAt).comp y
        (differentiableAt_id.sub_const x)
    have hd : DifferentiableAt ℝ χ y := hχ.differentiable one_ne_zero y
    rw [trace_fderiv_smul (hd.const_sub 1) hG, fderiv_comp_sub,
      trace_fderiv_divergenceKernel, fderiv_const_sub]
    simp

/-- `div G(· - x) = δₓ`, tested with a compactly supported `C¹` function. -/
private theorem integral_fderiv_apply_divergenceKernel_sub [Nontrivial F] {χ : F → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (x : F) :
    ∫ y, fderiv ℝ χ y (divergenceKernel volume (y - x)) = -χ x := by
  have h := integral_inner_divergenceKernel_gradient (μ := (volume : Measure F))
    (hχ.comp (contDiff_id.add (contDiff_const (c := x))))
    (hχc.comp_homeomorph (Homeomorph.addRight x))
  rw [← integral_add_right_eq_self _ x]
  simpa [Function.comp_def, inner_gradient_right, fderiv_comp_add_right] using h

omit [MeasurableSpace F] [BorelSpace F] in
/-- In every neighbourhood of `x` there is a `C¹` cut-off function equal to `1` near `x`. -/
private theorem exists_cutoff {x : F} {s : Set F} (hs : s ∈ 𝓝 x) :
    ∃ χ : F → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ χ =ᶠ[𝓝 x] 1 ∧ tsupport χ ⊆ s := by
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 hs
  let η : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  exact ⟨η, η.contDiff, η.hasCompactSupport, η.eventuallyEq_one, η.tsupport_eq.trans_subset hrs⟩

/-- **Rescaling the cut-off.** With `χ y = η((y - x) / r)`, the integral of `Dχ · G(· - x)` over `s`
is the integral of `Dη · G` over the blow-up `(s - x) / r`, by homogeneity of `G`. -/
private theorem setIntegral_fderiv_comp_smul_sub_divergenceKernel (η : F → ℝ) {s : Set F}
    (hs : MeasurableSet s) (x : F) {r : ℝ} (hr : 0 < r) :
    ∫ y in s, fderiv ℝ (fun y ↦ η (r⁻¹ • (y - x))) y (divergenceKernel volume (y - x)) =
      ∫ z in (fun z ↦ x + r • z) ⁻¹' s, fderiv ℝ η z (divergenceKernel volume z) := by
  set g : F → ℝ := ((fun z ↦ x + r • z) ⁻¹' s).indicator
    fun z ↦ fderiv ℝ η z (divergenceKernel volume z)
  have hpre : MeasurableSet ((fun z ↦ x + r • z) ⁻¹' s) := hs.preimage (by fun_prop)
  have h (y : F) : s.indicator (fun y ↦ fderiv ℝ (fun y ↦ η (r⁻¹ • (y - x))) y
      (divergenceKernel volume (y - x))) y = (r ^ finrank ℝ F)⁻¹ * g (r⁻¹ • (y - x)) := by
    have hy : x + r • r⁻¹ • (y - x) = y := by rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
    by_cases hys : y ∈ s
    · have hG : divergenceKernel volume (y - x) =
          r ^ (1 - (finrank ℝ F : ℝ)) • divergenceKernel volume (r⁻¹ • (y - x)) := by
        rw [← divergenceKernel_smul_of_pos _ hr, smul_inv_smul₀ hr.ne']
      have hD : fderiv ℝ (fun y ↦ η (r⁻¹ • (y - x))) y = r⁻¹ • fderiv ℝ η (r⁻¹ • (y - x)) := by
        rw [fderiv_comp_sub (f := fun z ↦ η (r⁻¹ • z)), fderiv_comp_smul]
      have hz : r⁻¹ • (y - x) ∈ (fun z ↦ x + r • z) ⁻¹' s := by rwa [mem_preimage, hy]
      simp only [g, indicator_of_mem hys, indicator_of_mem hz]
      rw [hG, hD, smul_apply,
        map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      congr 1
      rw [Real.rpow_sub hr, Real.rpow_one, Real.rpow_natCast]
      field_simp
    · have hz : r⁻¹ • (y - x) ∉ (fun z ↦ x + r • z) ⁻¹' s := by rwa [mem_preimage, hy]
      simp only [g, indicator_of_notMem hys, indicator_of_notMem hz, mul_zero]
  rw [← integral_indicator hs, ← integral_indicator hpre, integral_congr_ae (.of_forall h),
    integral_const_mul, integral_sub_right_eq_self (fun y ↦ g (r⁻¹ • y)) x,
    Measure.integral_comp_inv_smul_of_nonneg _ _ hr.le, smul_eq_mul, inv_mul_cancel_left₀]
  positivity

/-- For a cut-off `η` with `η 0 = 1`, the function `Dη · G` is integrable with integral `-1`. -/
private theorem integrable_and_integral_fderiv_apply_divergenceKernel [Nontrivial F] {η : F → ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hη0 : η 0 = 1) :
    Integrable (fun z ↦ fderiv ℝ η z (divergenceKernel volume z)) ∧
      ∫ z, fderiv ℝ η z (divergenceKernel volume z) = -1 := by
  have h : ∫ z, fderiv ℝ η z (divergenceKernel volume z) = -1 := by
    simpa [hη0] using integral_fderiv_apply_divergenceKernel_sub hη hηc 0
  exact ⟨.of_integral_ne_zero (by rw [h]; norm_num), h⟩

/-- For an even cut-off `η` with `η 0 = 1`, the integral of `Dη · G` over an open half-space
through the origin is `-1/2`, half the integral over the whole space. -/
private theorem setIntegral_halfSpace_fderiv_apply_divergenceKernel [Nontrivial F] {η : F → ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hη0 : η 0 = 1) (heven : ∀ z, η (-z) = η z)
    {ℓ : F →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    ∫ z in {z | 0 < ℓ z}, fderiv ℝ η z (divergenceKernel volume z) = -1 / 2 := by
  obtain ⟨hint, htot⟩ := integrable_and_integral_fderiv_apply_divergenceKernel hη hηc hη0
  have hfeven (z : F) : fderiv ℝ η (-z) (divergenceKernel volume (-z)) =
      fderiv ℝ η z (divergenceKernel volume z) := by
    have h : fderiv ℝ η z = -fderiv ℝ η (-z) := by
      rw [← fderiv_comp_neg, funext heven]
    simp [h]
  -- The open half-space is the complement of the closed half-space on the other side.
  have hset : {z | 0 < ℓ z} = {z | 0 ≤ (-ℓ) z}ᶜ := by ext z; simp
  rw [hset, setIntegral_compl (measurableSet_le measurable_const (-ℓ).measurable) hint,
    setIntegral_halfSpace_of_even (.of_forall hfeven) (neg_ne_zero.2 hℓ), htot]
  norm_num

end Cutoff

end TauCeti

namespace Set.IsC2Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}
  {x : WithLp 2 (ℝ × E)}

/-- **The divergence theorem with a cut-off at the singularity.** For a `C¹` function `χ` equal to
`1` near `x`, the integral of `Dχ · G(· - x)` over `Ω` is the integral of `(1 - χ) k(x, ·)` over the
boundary. -/
private theorem setIntegral_fderiv_apply_divergenceKernel_sub (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχx : χ =ᶠ[𝓝 x] 1) :
    ∫ y in Ω, fderiv ℝ χ y (divergenceKernel volume (y - x)) =
      ∫ y, (1 - χ y) * doubleLayerKernel Ω.outerUnitNormal x y ∂boundaryMeasure Ω := by
  have h := hΩ.setIntegral_trace_fderiv_eq_integral_inner_outerUnitNormal hb
    fun y _ ↦ contDiffAt_one_sub_smul_divergenceKernel hχ hχx y
  simp_rw [trace_fderiv_one_sub_smul_divergenceKernel hχ hχx] at h
  rw [integral_neg, neg_eq_iff_eq_neg, ← integral_neg] at h
  rw [h]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [doubleLayerKernel_def, ← neg_sub y x, divergenceKernel_neg, inner_neg_right,
    real_inner_smul_left, real_inner_comm, mul_neg]

/-- **Gauss's integral at an exterior point**: outside the closure of a bounded `C²` domain the
double-layer kernel has integral `0` over the boundary (Kress, Example 6.17). -/
theorem integral_doubleLayerKernel_of_notMem_closure (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hx : x ∉ closure Ω) :
    ∫ y, doubleLayerKernel Ω.outerUnitNormal x y ∂boundaryMeasure Ω = 0 := by
  obtain ⟨χ, hχ, -, hχx, hχs⟩ := exists_cutoff (isClosed_closure.isOpen_compl.mem_nhds hx)
  have hχ0 (y) (hy : y ∈ closure Ω) : y ∉ tsupport χ := fun h ↦ hχs h hy
  calc _ = ∫ y, (1 - χ y) * doubleLayerKernel Ω.outerUnitNormal x y ∂boundaryMeasure Ω := by
        rw [boundaryMeasure_def]
        refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦ ?_
        simp [image_eq_zero_of_notMem_tsupport (hχ0 y (frontier_subset_closure hy))]
    _ = _ := by
        rw [← hΩ.setIntegral_fderiv_apply_divergenceKernel_sub hb hχ hχx]
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (hχ0 y (subset_closure hy))]

/-- **Gauss's integral at an interior point**: in a bounded `C²` domain the double-layer kernel
has integral `-1` over the boundary (Kress, Example 6.17). -/
theorem integral_doubleLayerKernel_of_mem (hΩ : Ω.IsC2Domain) (hb : Bornology.IsBounded Ω)
    (hx : x ∈ Ω) : ∫ y, doubleLayerKernel Ω.outerUnitNormal x y ∂boundaryMeasure Ω = -1 := by
  obtain ⟨χ, hχ, hχc, hχx, hχs⟩ := exists_cutoff (hΩ.isOpen.mem_nhds hx)
  calc _ = ∫ y, (1 - χ y) * doubleLayerKernel Ω.outerUnitNormal x y ∂boundaryMeasure Ω := by
        rw [boundaryMeasure_def]
        refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦ ?_
        have hyΩ : y ∉ tsupport χ := fun h ↦ (hΩ.isOpen.frontier_eq ▸ hy).2 (hχs h)
        simp [image_eq_zero_of_notMem_tsupport hyΩ]
    _ = _ := by
        rw [← hΩ.setIntegral_fderiv_apply_divergenceKernel_sub hb hχ hχx,
          setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
            simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h ↦ hy (hχs h)],
          integral_fderiv_apply_divergenceKernel_sub hχ hχc, hχx.eq_of_nhds, Pi.one_apply]

/-- At a boundary point `x` of a `C²` domain the integrals of `Dη · G` over the blow-ups
`(Ω - x) / r` converge to `-1/2`, the integral over the tangent half-space. -/
private theorem tendsto_setIntegral_preimage_fderiv_apply_divergenceKernel (hΩ : Ω.IsC2Domain)
    (hx : x ∈ frontier Ω) {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) (hη0 : η 0 = 1) (heven : ∀ z, η (-z) = η z) :
    Tendsto (fun r : ℝ ↦ ∫ z in (fun z ↦ x + r • z) ⁻¹' Ω,
      fderiv ℝ η z (divergenceKernel volume z)) (𝓝[>] 0) (𝓝 (-1 / 2)) := by
  obtain ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ, hdφ, hgraph⟩ := (isC2Domain_iff.1 hΩ).2 x hx
  -- The first coordinate of the chart: the tangent half-space is `{z | 0 < ℓ z}`.
  let ℓ : WithLp 2 (ℝ × E) →L[ℝ] ℝ :=
    (WithLp.fstL 2 ℝ ℝ E).comp (e.linearIsometryEquiv : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))
  have hℓ : ℓ ≠ 0 := fun h ↦ by
    simpa [ℓ] using DFunLike.congr_fun h
      (e.linearIsometryEquiv.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E))))
  rw [← setIntegral_halfSpace_fderiv_apply_divergenceKernel hη hηc hη0 heven hℓ]
  have hC : ∀ᶠ z in 𝓝 x, e z ∈ normalCylinder a b :=
    e.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_normalCylinder a b).mem_nhds (hex ▸ zero_mem_normalCylinder ha hb))
  have hs : ∀ᶠ z in 𝓝 x, z ∈ Ω ↔ φ (e z).snd < (e z).fst :=
    hC.mono fun z hz ↦ by simpa using hgraph _ hz
  have hd : HasFDerivAt φ (0 : E →L[ℝ] ℝ) (e x).snd := by
    rw [hex, WithLp.zero_snd, ← hdφ]
    exact (hφ.differentiable two_ne_zero 0).hasFDerivAt
  have hblow := tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_fst_inter (μ := volume) hd
    (by simp [hex, hφ0]) hs hηc.isCompact
  have hsupp (z) (hz : z ∉ tsupport η) : fderiv ℝ η z (divergenceKernel volume z) = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hz, zero_apply]
  exact tendsto_setIntegral_of_tendsto_measure_symmDiff_inter
    (integrable_and_integral_fderiv_apply_divergenceKernel hη hηc hη0).1
    (fun r ↦ hΩ.isOpen.measurableSet.preimage (by fun_prop))
    (measurableSet_lt measurable_const ℓ.measurable) hsupp (by simpa [ℓ] using hblow)

/-- **Gauss's integral at a boundary point**: on the boundary of a bounded `C²` domain the
double-layer kernel has integral `-1/2` over the boundary (Kress, Example 6.17). -/
theorem integral_doubleLayerKernel_of_mem_frontier (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hx : x ∈ frontier Ω) :
    ∫ y, doubleLayerKernel Ω.outerUnitNormal x y ∂boundaryMeasure Ω = -1 / 2 := by
  have hc : IsCompact (frontier Ω) := hb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  let η : ContDiffBump (0 : WithLp 2 (ℝ × E)) := ⟨1, 2, one_pos, one_lt_two⟩
  have hη : ContDiff ℝ 1 η := η.contDiff
  -- The interior integral, over the blow-ups of the domain at `x`.
  have hvol := hΩ.tendsto_setIntegral_preimage_fderiv_apply_divergenceKernel hx hη
    η.hasCompactSupport η.eventuallyEq_one.eq_of_nhds η.neg
  refine tendsto_nhds_unique (Tendsto.congr' (f₁ := fun r : ℝ ↦
    ∫ y, (1 - η (r⁻¹ • (y - x))) * doubleLayerKernel Ω.outerUnitNormal x y ∂boundaryMeasure Ω)
    ?_ ?_) hvol
  · -- The divergence theorem with the cut-off `η((y - x) / r)`.
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [← setIntegral_fderiv_comp_smul_sub_divergenceKernel _ hΩ.isOpen.measurableSet x hr,
      hΩ.setIntegral_fderiv_apply_divergenceKernel_sub hb (by fun_prop)]
    have : Tendsto (fun y ↦ r⁻¹ • (y - x)) (𝓝 x) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact this.eventually η.eventuallyEq_one
  · -- The boundary integral converges by dominated convergence.
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ ‖doubleLayerKernel Ω.outerUnitNormal x y‖) (.of_forall fun r ↦ ?_)
      (.of_forall fun r ↦ .of_forall fun y ↦ ?_) (hΩ.integrable_doubleLayerKernel hc x).norm
      (.of_forall fun y ↦ ?_)
    · have : Continuous fun y ↦ 1 - η (r⁻¹ • (y - x)) := by fun_prop
      exact this.aestronglyMeasurable.mul (hΩ.integrable_doubleLayerKernel hc x).1
    · rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.2 η.le_one)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ η.nonneg)
    · rcases eq_or_ne y x with rfl | hy
      · simp
      refine tendsto_const_nhds.congr' ?_
      -- For small `r` the point `y` is outside the support of the cut-off.
      have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
      filter_upwards [Ioo_mem_nhdsGT (half_pos hpos)] with r ⟨hr, hry⟩
      rw [η.zero_of_le_dist, sub_zero, one_mul]
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div,
        le_div_iff₀ hr]
      linarith

end Set.IsC2Domain
