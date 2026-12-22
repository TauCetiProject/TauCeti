/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary
public import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.InnerProductSpace.Trace.Projection
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Tilt Caccioppoli inequality for stationary Euclidean varifolds

For a locally finite stationary varifold and a compactly supported C¹ cutoff `χ`, the
one-direction estimate is `∫ χ² ‖Pν‖² ≤ 4 ∫ ⟪ν, x - a⟫² ‖P∇χ‖²`, where `P` is the tangent
projection. Summing over an orthonormal basis of `Sᗮ` gives
`∫ χ² tr(P P_{Sᗮ}) ≤ 4 ∫ ‖P_{Sᗮ}(x - a)‖² ‖P∇χ‖²` for the affine plane `a + S`, in arbitrary
codimension. These weighted estimates convert height control into local tilt control for
interior regularity.

## References

* L. Simon, *Lectures on geometric measure theory*, Proceedings of the Centre for Mathematical
  Analysis, Australian National University 3 (1983), Lemma 22.2.
* Adapted from Riccardo Brasca's `Excess/Caccioppoli.lean` in ColdingMinicozziTheory
  at commit `9962432ce5cb`.
  https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/9962432ce5cb
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti
open scoped Distributions Gradient InnerProductSpace

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ} {W : Opens E} [MeasurableSpace E] [BorelSpace E]
  {V : Measure (W × grassmannian ℝ E k)}

local notation "G" => grassmannian ℝ E k

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_point : Continuous (fun q : W × G ↦ (q.1 : E)) :=
  continuous_subtypeVal.comp continuous_fst

omit [MeasurableSpace E] [BorelSpace E] in
private theorem tangentialDivergence_sq_smul_height (a ν : E) {χ : E → ℝ} {x : E}
    (P : G) (hχ : DifferentiableAt ℝ χ x) :
    tangentialDivergence (fun y ↦ (χ y ^ 2 * ⟪ν, y - a⟫_ℝ) • ν) x P =
      χ x ^ 2 * ‖(P : E →L[ℝ] E) ν‖ ^ 2 +
        2 * χ x * ⟪ν, x - a⟫_ℝ * fderiv ℝ χ x ((P : E →L[ℝ] E) ν) := by
  have hh : HasFDerivAt (fun y : E ↦ ⟪ν, y - a⟫_ℝ) (innerSL ℝ ν) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq, innerSL_apply_apply] using
      (innerSL ℝ ν).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
  have hg := (hχ.hasFDerivAt.pow 2).mul hh
  simp only [Pi.mul_def] at hg
  have hconst : tangentialDivergence (fun _ : E ↦ ν) x P = 0 := by
    simp [tangentialDivergence_def]
  rw [tangentialDivergence_smul (X := fun _ ↦ ν) hg.differentiableAt (differentiableAt_const ν),
    hconst, mul_zero, zero_add, hg.fderiv]
  obtain ⟨_, hP⟩ := grassmannian.eq_starProjection_range P.property
  have hinner : ⟪ν, (P : E →L[ℝ] E) ν⟫_ℝ = ‖(P : E →L[ℝ] E) ν‖ ^ 2 := by
    rw [hP, real_inner_comm, ← Submodule.norm_sq_starProjection_eq_inner]
  simp only [add_apply, smul_apply, Nat.reduceSub, pow_one, two_nsmul, smul_eq_mul,
    innerSL_apply_apply, hinner]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem sq_projected_normal_le (a ν : E) {χ : E → ℝ} {x : E} (P : G)
    (hχ : DifferentiableAt ℝ χ x) :
    χ x ^ 2 * ‖(P : E →L[ℝ] E) ν‖ ^ 2 ≤
      2 * tangentialDivergence (fun x ↦ (χ x ^ 2 * ⟪ν, x - a⟫_ℝ) • ν) x P +
        4 * (⟪ν, x - a⟫_ℝ ^ 2 * ‖(P : E →L[ℝ] E) (∇ χ x)‖ ^ 2) := by
  let u := |χ x| * ‖(P : E →L[ℝ] E) ν‖
  let v := |⟪ν, x - a⟫_ℝ| * ‖(P : E →L[ℝ] E) (∇ χ x)‖
  let cross := 2 * χ x * ⟪ν, x - a⟫_ℝ * fderiv ℝ χ x ((P : E →L[ℝ] E) ν)
  have hcross : -cross ≤ 2 * u * v := calc
    -cross ≤ |cross| := neg_le_abs _
    _ = 2 * |χ x| * |⟪ν, x - a⟫_ℝ| *
        |fderiv ℝ χ x ((P : E →L[ℝ] E) ν)| := by
      simp only [cross, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * |χ x| * |⟪ν, x - a⟫_ℝ| *
        (‖(P : E →L[ℝ] E) (∇ χ x)‖ * ‖(P : E →L[ℝ] E) ν‖) :=
      mul_le_mul_of_nonneg_left (by
        obtain ⟨_, hP⟩ := grassmannian.eq_starProjection_range P.property
        rw [hP]
        exact Submodule.abs_fderiv_apply_starProjection_le _ χ x ν) (by positivity)
    _ = 2 * u * v := by
      dsimp only [u, v]
      ring
  have hYoung : 2 * u * v ≤
      χ x ^ 2 * ‖(P : E →L[ℝ] E) ν‖ ^ 2 / 2 +
        2 * (⟪ν, x - a⟫_ℝ ^ 2 * ‖(P : E →L[ℝ] E) (∇ χ x)‖ ^ 2) := calc
    2 * u * v ≤ u ^ 2 / 2 + 2 * v ^ 2 := by
      simpa only [one_div, inv_inv, inv_mul_eq_div] using
        (two_mul_le_add_mul_sq (a := u) (b := v) (ε := (1 / 2 : ℝ)) (by norm_num))
    _ = _ := by simp only [u, v, mul_pow, sq_abs]
  rw [tangentialDivergence_sq_smul_height a ν P hχ]
  have hbound := hcross.trans hYoung
  dsimp only [cross] at hbound
  linarith only [hbound]

private theorem integrable_sq_cutoff_mul (χ : 𝓓^{1}(W, ℝ)) {F : W × G → ℝ}
    (hF : Continuous F) [IsFiniteMeasureOnCompacts V] :
    Integrable (fun q : W × G ↦ χ q.1 ^ 2 * F q) V := by
  refine (((χ.continuous.comp continuous_point).pow 2).mul hF).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro
    (isProperMap_fst_of_compactSpace.isCompact_preimage_of_codRestrict
      χ.hasCompactSupport χ.tsupport_subset) fun q hq ↦ ?_
  simp [image_eq_zero_of_notMem_tsupport hq]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_sq_projected_normal (ν : E) :
    Continuous (fun q : W × G ↦ ‖(q.2 : E →L[ℝ] E) ν‖ ^ 2) :=
  (((continuous_subtypeVal.comp continuous_snd).clm_apply continuous_const).norm.pow 2)

private theorem integrable_sq_height_mul_sq_projected_gradient (χ : 𝓓^{1}(W, ℝ))
    (a ν : E) [IsFiniteMeasureOnCompacts V] :
    Integrable (fun q : W × G ↦
      ⟪ν, (q.1 : E) - a⟫_ℝ ^ 2 * ‖(q.2 : E →L[ℝ] E) (∇ χ q.1)‖ ^ 2) V := by
  have hP : Continuous (fun q : W × G ↦ (q.2 : E →L[ℝ] E)) :=
    continuous_subtypeVal.comp continuous_snd
  have hheight : Continuous (fun q : W × G ↦ ⟪ν, (q.1 : E) - a⟫_ℝ) :=
    continuous_const.inner (continuous_point.sub continuous_const)
  have hgrad := χ.contDiff.continuous_gradient one_ne_zero
  refine ((hheight.pow 2).mul
    ((hP.clm_apply (hgrad.comp continuous_point)).norm.pow 2)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro
    (isProperMap_fst_of_compactSpace.isCompact_preimage_of_codRestrict
      χ.hasCompactSupport χ.tsupport_subset) fun q hq ↦ ?_
  simp [gradient_of_notMem_tsupport hq]

/-- Tilt Caccioppoli inequality in one normal direction. The right-hand side uses the squared
tangential gradient of the cutoff. The normal need not have unit length. -/
theorem IsStationary.integral_sq_mul_sq_norm_apply_le [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (a ν : E) (χ : 𝓓^{1}(W, ℝ)) :
    (∫ q : W × G, χ q.1 ^ 2 * ‖(q.2 : E →L[ℝ] E) ν‖ ^ 2 ∂V) ≤
      4 * ∫ q : W × G, ⟪ν, (q.1 : E) - a⟫_ℝ ^ 2 *
        ‖(q.2 : E →L[ℝ] E) (∇ χ q.1)‖ ^ 2 ∂V := by
  have hheight : ContDiff ℝ 1 (fun x : E ↦ ⟪ν, x - a⟫_ℝ) :=
    (innerSL ℝ ν).contDiff.comp (contDiff_id.sub contDiff_const)
  let X : 𝓓^{1}(W, E) := TestFunction.postcompCLM
    (ContinuousLinearMap.toSpanSingleton ℝ ν)
    (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) (χ.contDiff.mul hheight) χ)
  have hX : ⇑X = fun x ↦ (χ x ^ 2 * ⟪ν, x - a⟫_ℝ) • ν := by
    simp only [X, TestFunction.postcompCLM_apply, TestFunction.bilinLeftCLM_apply,
      Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.mul_apply', pow_two, mul_assoc]
  have hδ : (∫ q : W × G, tangentialDivergence X q.1 q.2 ∂V) = 0 := by
    simpa only [firstVariation_apply] using isStationary_iff.mp hV X
  have hleft := integrable_sq_cutoff_mul χ (continuous_sq_projected_normal ν) (V := V)
  have hheightGradient := integrable_sq_height_mul_sq_projected_gradient χ a ν (V := V)
  have hdiv := integrable_tangentialDivergence (V := V) X
  have hle := integral_mono hleft ((hdiv.const_mul 2).add (hheightGradient.const_mul 4))
    (fun q ↦ by
      rw [hX]
      exact sq_projected_normal_le a ν q.2 (χ.contDiff.differentiable one_ne_zero (q.1 : E)))
  simp only [Pi.add_apply] at hle
  rwa [integral_add (hdiv.const_mul 2) (hheightGradient.const_mul 4),
    integral_const_mul, integral_const_mul, hδ, mul_zero, zero_add] at hle

/-- Tilt Caccioppoli inequality relative to the affine plane `a + S`, valid in arbitrary
codimension. The trace is the sum of squared tangent projections of an orthonormal basis of
the normal space. -/
theorem IsStationary.integral_sq_mul_trace_mul_starProjection_orthogonal_le
    [IsFiniteMeasureOnCompacts V] (hV : IsStationary V) (a : E) (S : Submodule ℝ E)
    (χ : 𝓓^{1}(W, ℝ)) :
    (∫ q : W × G, χ q.1 ^ 2 *
        LinearMap.trace ℝ E ((q.2 : E →L[ℝ] E) * Sᗮ.starProjection).toLinearMap ∂V) ≤
      4 * ∫ q : W × G, ‖Sᗮ.starProjection ((q.1 : E) - a)‖ ^ 2 *
        ‖(q.2 : E →L[ℝ] E) (∇ χ q.1)‖ ^ 2 ∂V := by
  let b := stdOrthonormalBasis ℝ Sᗮ
  have hheight (x : E) : ‖Sᗮ.starProjection (x - a)‖ ^ 2 =
      ∑ i, ⟪(b i : E), x - a⟫_ℝ ^ 2 := by
    simpa only [Function.comp_apply, Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype,
      Real.norm_eq_abs, sq_abs] using
      (b.orthonormal.comp_linearIsometry Sᗮ.subtypeₗᵢ).norm_starProjection_sq_eq_sum
        b.toBasis.span_range_coe (x - a)
  have htrace (P : G) :
      LinearMap.trace ℝ E ((P : E →L[ℝ] E) * Sᗮ.starProjection).toLinearMap =
        ∑ i, ‖(P : E →L[ℝ] E) (b i : E)‖ ^ 2 := by
    obtain ⟨_, hP⟩ := grassmannian.eq_starProjection_range P.property
    rw [hP]
    simpa only [RCLike.re_to_real] using
      Submodule.re_trace_starProjection_mul_starProjection_eq_sum _ Sᗮ b
  simp_rw [htrace, hheight, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_sq_cutoff_mul χ
      (continuous_sq_projected_normal (b i : E))),
    integral_finsetSum _ (fun i _ ↦
      integrable_sq_height_mul_sq_projected_gradient χ a (b i : E)), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hV.integral_sq_mul_sq_norm_apply_le a (b i : E) χ

end Euclidean
