/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.HalfDisc.FlatTrace
public import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic

/-!
# Flat-segment Gauss–Green formula on the half-disc

For a test supported inside the full disc, only the flat segment contributes to the Gauss–Green
formula. The smooth half-space identity gives the formula on restrictions of ambient smooth
tests. Density and the continuity of the native half-disc trace then give it for Sobolev
functions at every finite exponent, including one.

## Main declarations

* `TauCeti.W1p.setIntegral_halfDisc_fderiv_mul_value_add_mul_inner_gradient`: integration
  by parts with a boundary term on the flat segment.
* `TauCeti.W1p.setIntegral_halfDisc_fderiv_mul_value_eq_neg_of_flatTraceZero`: integration by
  parts for functions with zero flat trace.
* `TauCeti.W1p.setIntegral_halfDisc_inner_gradient_mul_value_eq_neg_of_flatTraceZero`: the
  same identity with a Sobolev test of the conjugate exponent on the full disc.
-/

public noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace

namespace TauCeti

local notation "Plane" => WithLp 2 (ℝ × ℝ)
local notation "H" => normalHalfSpace (E := ℝ) 0

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem continuous_halfDiscBoundaryPairing (hp : p ≠ ∞) (r : ℝ)
    {χ : Plane → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    Continuous fun w : W1p volume (halfDisc r) p ↦
      ∫ x, W1p.halfDiscFlatTrace hp r w x * χ x
        ∂((μHE[1] : Measure Plane).restrict (halfDiscFlatSegment r)) := by
  let ν := ((μHE[finrank ℝ ℝ] : Measure Plane).restrict
    (frontier (halfDisc r : Set Plane))).restrict (halfDiscFlatSegment r)
  have hν : ν = (μHE[1] : Measure Plane).restrict (halfDiscFlatSegment r) :=
    restrict_frontier_restrict_halfDiscFlatSegment r
  let _ : IsFiniteMeasure ν := ⟨by
    rw [hν, Measure.restrict_apply_univ, euclideanHausdorffMeasure_halfDiscFlatSegment]
    exact ENNReal.ofReal_lt_top⟩
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hT : MemLp χ p.conjExponent ν := hχ.memLp_of_hasCompactSupport hc
  let T := (ContinuousLinearMap.mul ℝ ℝ).lpPairing ν p.conjExponent p (hT.toLp _)
  have hR (w : W1p volume (halfDisc r) p) :
      ∫ x, W1p.halfDiscFlatTrace hp r w x * χ x
        ∂((μHE[1] : Measure Plane).restrict (halfDiscFlatSegment r)) =
      T (W1p.halfDiscFlatTrace hp r w) := by
    rw [← hν]
    simp only [T, ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply']
    apply integral_congr_ae
    filter_upwards [hT.coeFn_toLp] with x hx
    rw [hx, mul_comm]
  simp_rw [hR]
  exact T.continuous.comp (W1p.halfDiscFlatTrace hp r).continuous

private theorem integral_normalAxis_eq_halfDiscFlatSegment {r : ℝ} {g : Plane → ℝ}
    (hg : Continuous g) (hs : tsupport g ⊆ ball 0 r) :
    ∫ t : ℝ, g (WithLp.toLp 2 (0, t)) =
      ∫ x, g x ∂((μHE[1] : Measure Plane).restrict (halfDiscFlatSegment r)) := by
  let ι : ℝ → Plane := fun t => WithLp.toLp 2 ((0 : ℝ), t)
  have hm : Measurable ι :=
    (WithLp.isometry_toLp_prodMk_left 2 (β := ℝ) (0 : ℝ)).continuous.measurable
  rw [euclideanHausdorffMeasure_restrict_halfDiscFlatSegment r,
    integral_map hm.aemeasurable hg.aestronglyMeasurable]
  apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
  intro t ht
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hb := mem_ball_zero_iff.1 (hs h)
  change ‖WithLp.toLp 2 ((0 : ℝ), t)‖ < r at hb
  rw [WithLp.norm_toLp_snd, Real.norm_eq_abs] at hb
  exact ht (abs_le.1 hb.le)

private theorem setIntegral_halfDisc_fderiv_apply {g : Plane → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) {r : ℝ} (hs : tsupport g ⊆ ball 0 r) (v : Plane) :
    ∫ x in (halfDisc r : Set Plane), fderiv ℝ g x v =
      -(v.fst * ∫ x, g x ∂((μHE[1] : Measure Plane).restrict (halfDiscFlatSegment r))) := by
  have hsub : halfDisc r ≤ H :=
    fun x hx ↦ (mem_normalHalfSpace 0 x).2 (mem_halfDisc.1 hx).2
  calc
    _ = ∫ x in (H : Set Plane), fderiv ℝ g x v := by
      apply (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (normalHalfSpace (E := ℝ) 0).isOpen.measurableSet hsub fun x hx ↦ ?_).symm
      have hn : x ∉ tsupport g := fun hxg ↦
        hx.2 (mem_halfDisc.2 ⟨mem_ball_zero_iff.1 (hs hxg), (mem_normalHalfSpace 0 x).1 hx.1⟩)
      simp only [fderiv_of_notMem_tsupport ℝ hn, zero_apply]
    _ = _ := by
      rw [setIntegral_normalHalfSpace_fderiv_apply hg hc 0 v,
        integral_normalAxis_eq_halfDiscFlatSegment hg.continuous hs]

/-- The half-space Gauss–Green formula on a half-disc with a test supported inside the full
disc. The boundary term is the native trace on the flat segment. This formula applies to all
finite `1 ≤ p < ∞`. -/
theorem W1p.setIntegral_halfDisc_fderiv_mul_value_add_mul_inner_gradient (hp : p ≠ ∞) {r : ℝ}
    (u : W1p volume (halfDisc r) p) {χ : Plane → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ ball 0 r) (v : Plane) :
    ∫ x in (halfDisc r : Set Plane), (fderiv ℝ χ x v * W1p.value u x +
      χ x * ⟪v, W1p.gradient u x⟫_ℝ) =
      -(v.fst * ∫ x, W1p.halfDiscFlatTrace hp r u x * χ x
        ∂((μHE[1] : Measure Plane).restrict (halfDiscFlatSegment r))) := by
  have hL := W1p.continuous_setIntegral_fderiv_mul_value_add_mul_inner_gradient
    (p := p) (halfDisc r) hχ hc v
  have hR : Continuous fun w : W1p volume (halfDisc r) p ↦
      -(v.fst * ∫ x, W1p.halfDiscFlatTrace hp r w x * χ x
        ∂((μHE[1] : Measure Plane).restrict (halfDiscFlatSegment r))) :=
    (continuous_const.mul (continuous_halfDiscBoundaryPairing hp r hχ.continuous hc)).neg
  refine (W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain
    (mu := volume) (p := p) hp (isLipschitzDomain_halfDisc r)
    (isBounded_halfDisc r)).induction_on u (isClosed_eq hL hR) fun ψ ↦ ?_
  let w := W1p.restrictL (le_top : halfDisc r ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p ψ)
  have hψ : ContDiff ℝ 1 (ψ : Plane → ℝ) := ψ.contDiff.of_le (by simp)
  have hval := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p)
    (le_top : halfDisc r ≤ ⊤) ψ
  have hgrad := W1p.gradient_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p)
    (le_top : halfDisc r ≤ ⊤) ψ
  have htr := W1p.halfDiscFlatTrace_ae_eq_of_continuousOn hp ψ.continuous.continuousOn hval
  change ∫ x in (halfDisc r : Set Plane), (fderiv ℝ χ x v * W1p.value w x +
      χ x * ⟪v, W1p.gradient w x⟫_ℝ) = _
  calc
    _ = ∫ x in (halfDisc r : Set Plane), fderiv ℝ (fun x ↦ χ x * ψ x) x v := by
      apply integral_congr_ae
      filter_upwards [hval, hgrad] with x hv hg
      rw [hv, hg,
        fderiv_fun_mul (hχ.differentiable one_ne_zero x) (hψ.differentiable one_ne_zero x),
        real_inner_comm, inner_gradient_left]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    _ = -(v.fst * ∫ x, χ x * ψ x
        ∂((μHE[1] : Measure Plane).restrict (halfDiscFlatSegment r))) :=
      setIntegral_halfDisc_fderiv_apply (hχ.mul hψ) hc.mul_right
        (tsupport_mul_subset_left.trans hs) v
    _ = _ := by
      congr 2
      apply integral_congr_ae
      filter_upwards [htr] with x hx
      rw [hx]
      exact _root_.mul_comm (χ x) (ψ x)

/-- A vanishing flat trace removes the boundary term from integration by parts against a test
supported inside the full disc, including when `p = 1`. -/
theorem W1p.setIntegral_halfDisc_fderiv_mul_value_eq_neg_of_flatTraceZero (hp : p ≠ ∞) {r : ℝ}
    {u : W1p volume (halfDisc r) p} (hu : u ∈ W1p.halfDiscFlatTraceZeroSubmodule hp r)
    {χ : Plane → ℝ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ ball 0 r) (v : Plane) :
    ∫ x in (halfDisc r : Set Plane), fderiv ℝ χ x v * W1p.value u x =
      -(∫ x in (halfDisc r : Set Plane), χ x * ⟪v, W1p.gradient u x⟫_ℝ) := by
  have hgreen := W1p.setIntegral_halfDisc_fderiv_mul_value_add_mul_inner_gradient hp u hχ hc hs v
  let μ := volume.restrict (halfDisc r : Set Plane)
  have hd : MemLp (fun x => fderiv ℝ χ x v) p.conjExponent μ :=
    (((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) v)).restrict _
  have hg : MemLp (fun x => χ x • v) p.conjExponent μ :=
    ((hχ.continuous.smul continuous_const).memLp_of_hasCompactSupport hc.smul_right).restrict _
  have hi₁ : Integrable (fun x => fderiv ℝ χ x v * W1p.value u x) μ :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hd
      (Lp.memLp (W1p.value u)))
  have hi₂ : Integrable (fun x => χ x * ⟪v, W1p.gradient u x⟫_ℝ) μ := by
    have hi := memLp_one_iff_integrable.1 <|
      (innerSL ℝ).memLp_of_bilin 1 hg (Lp.memLp (W1p.gradient u))
    change Integrable (fun x => ⟪χ x • v, W1p.gradient u x⟫_ℝ) μ at hi
    simpa only [real_inner_smul_left] using hi
  rw [W1p.mem_halfDiscFlatTraceZeroSubmodule_iff_halfDiscFlatTrace_eq_zero] at hu
  have hν := restrict_frontier_restrict_halfDiscFlatSegment r
  have hzero :
      (W1p.halfDiscFlatTrace hp r u : Plane → ℝ) =ᵐ[
        (μHE[1] : Measure Plane).restrict (halfDiscFlatSegment r)] 0 :=
    hν ▸ Lp.eq_zero_iff_ae_eq_zero.1 hu
  have hb : ∫ x, W1p.halfDiscFlatTrace hp r u x * χ x
      ∂((μHE[1] : Measure Plane).restrict (halfDiscFlatSegment r)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hzero] with x hx
    change W1p.halfDiscFlatTrace hp r u x = 0 at hx
    change W1p.halfDiscFlatTrace hp r u x * χ x = 0
    rw [hx]
    exact MulZeroClass.zero_mul (χ x)
  rw [integral_add hi₁ hi₂, hb, MulZeroClass.mul_zero, neg_zero] at hgreen
  exact eq_neg_of_add_eq_zero_left hgreen

/-- Integration by parts with a zero flat trace also holds for a full-disc Sobolev test of the
conjugate exponent in the closure of compactly supported tests. No smoothness of the
Sobolev test is needed, and the conjugate-pairing formulation includes the endpoint `p = 1`. -/
theorem W1p.setIntegral_halfDisc_inner_gradient_mul_value_eq_neg_of_flatTraceZero
    {q : ℝ≥0∞} [Fact (1 ≤ q)] [ENNReal.HolderConjugate q p] (hp : p ≠ ∞) {r : ℝ}
    {u : W1p volume (halfDisc r) p} (hu : u ∈ W1p.halfDiscFlatTraceZeroSubmodule hp r)
    {χ : W1p (volume : Measure Plane) ⟨ball 0 r, isOpen_ball⟩ q}
    (hχ : χ ∈ w1p0Submodule volume ⟨ball 0 r, isOpen_ball⟩ q) (v : Plane) :
    let hsub : halfDisc r ≤ (⟨ball 0 r, isOpen_ball⟩ : Opens Plane) :=
      fun _ hx ↦ mem_ball_zero_iff.2 (mem_halfDisc.1 hx).1
    ∫ x in (halfDisc r : Set Plane),
      ⟪v, W1p.gradient (W1p.restrictL hsub χ) x⟫_ℝ * W1p.value u x =
      -(∫ x in (halfDisc r : Set Plane),
        W1p.value (W1p.restrictL hsub χ) x * ⟪v, W1p.gradient u x⟫_ℝ) := by
  let V : Opens Plane := ⟨ball 0 r, isOpen_ball⟩
  let hsub : halfDisc r ≤ V := fun _ hx ↦ mem_ball_zero_iff.2 (mem_halfDisc.1 hx).1
  change _ = _
  let μ := volume.restrict (halfDisc r : Set Plane)
  let R : W1p volume V q →L[ℝ] W1p volume (halfDisc r) q :=
    W1p.restrictL hsub
  let L : Plane →L[ℝ] ℝ := innerSL ℝ v
  let B : Lp ℝ q μ →L[ℝ] Lp ℝ p μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p
  let D : W1p volume V q →L[ℝ] ℝ :=
    (B.flip (W1p.value u)).comp ((L.compLpL q μ).comp (W1p.gradientL.comp R))
  let G : W1p volume V q →L[ℝ] ℝ :=
    (B.flip (L.compLpL p μ (W1p.gradient u))).comp (W1p.valueL.comp R)
  have hD (w : W1p volume V q) : D w =
      ∫ x, ⟪v, W1p.gradient (R w) x⟫_ℝ * W1p.value u x ∂μ := by
    simp only [D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      W1p.gradientL_apply, B, ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [L.coeFn_compLpL (W1p.gradient (R w))] with x hx
    simp only [ContinuousLinearMap.mul_apply']
    exact congrArg (fun t : ℝ => t * W1p.value u x) hx
  have hG (w : W1p volume V q) : G w =
      ∫ x, W1p.value (R w) x * ⟪v, W1p.gradient u x⟫_ℝ ∂μ := by
    simp only [G, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      W1p.valueL_apply, B, ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [L.coeFn_compLpL (W1p.gradient u)] with x hx
    simp only [ContinuousLinearMap.mul_apply']
    exact congrArg (fun t : ℝ => W1p.value (R w) x * t) hx
  have hDG : D χ = -G χ := by
    refine w1p0Submodule_subset_of_isClosed (isClosed_eq D.continuous G.continuous.neg)
      (fun ψ => ?_) hχ
    let w := W1p.ofTestFunctionₗ volume V q ψ
    change D w = -G w
    rw [hD, hG]
    have hd : (fun x => ⟪v, W1p.gradient (R w) x⟫_ℝ * W1p.value u x) =ᵐ[μ]
        fun x => fderiv ℝ (ψ : Plane → ℝ) x v * W1p.value u x := by
      filter_upwards [W1p.gradient_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := q)
        hsub ψ]
        with x hx
      rw [hx, real_inner_comm, inner_gradient_left]
    have hg : (fun x => W1p.value (R w) x * ⟪v, W1p.gradient u x⟫_ℝ) =ᵐ[μ]
        fun x => ψ x * ⟪v, W1p.gradient u x⟫_ℝ := by
      filter_upwards [W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := q)
        hsub ψ]
        with x hx
      rw [hx]
    rw [integral_congr_ae hd, integral_congr_ae hg]
    exact W1p.setIntegral_halfDisc_fderiv_mul_value_eq_neg_of_flatTraceZero hp hu
      (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport ψ.tsupport_subset v
  rw [hD, hG] at hDG
  exact hDG

end TauCeti
