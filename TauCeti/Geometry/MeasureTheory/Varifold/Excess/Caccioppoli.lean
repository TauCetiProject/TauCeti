/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary
public import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Trace.Projection

/-!
# Tilt Caccioppoli inequality for stationary Euclidean varifolds

Testing the first variation against a fixed normal multiplied by a squared cutoff and the
signed height in that normal direction controls the squared tilt by the squared height.
Summing in an orthonormal basis of the normal space gives the estimate relative to an
arbitrary affine plane.

## References

* L. Simon, *Lectures on geometric measure theory*, Proceedings of the Centre for Mathematical
  Analysis, Australian National University 3 (1983), Lemma 22.2.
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
private theorem inner_projection_eq_norm_sq (P : G) (ν : E) :
    ⟪ν, (P : E →L[ℝ] E) ν⟫_ℝ = ‖(P : E →L[ℝ] E) ν‖ ^ 2 := by
  obtain ⟨_, hP⟩ := grassmannian.eq_starProjection_range P.property
  rw [hP]
  rw [real_inner_comm, Submodule.norm_sq_starProjection_eq_inner]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem tangentialDivergence_sq_smul_height (a ν : E) {χ : E → ℝ} {x : E}
    (P : G) (hχ : DifferentiableAt ℝ χ x) :
    tangentialDivergence (fun y ↦ (χ y ^ 2 * ⟪ν, y - a⟫_ℝ) • ν) x P =
      χ x ^ 2 * ‖(P : E →L[ℝ] E) ν‖ ^ 2 +
        2 * χ x * ⟪ν, x - a⟫_ℝ * fderiv ℝ χ x ((P : E →L[ℝ] E) ν) := by
  have hh : HasFDerivAt (fun y : E ↦ ⟪ν, y - a⟫_ℝ) (innerSL ℝ ν) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq, innerSL_apply_apply] using
      (innerSL ℝ ν).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
  have h := (hχ.hasFDerivAt.pow 2).mul hh
  change HasFDerivAt (fun y ↦ χ y ^ 2 * ⟪ν, y - a⟫_ℝ) _ _ at h
  rw [tangentialDivergence_def, (h.smul_const ν).fderiv]
  have hcomp (L : E →L[ℝ] ℝ) :
      (P : E →L[ℝ] E) ∘L L.smulRight ν = L.smulRight ((P : E →L[ℝ] E) ν) := by
    ext y
    simp
  rw [hcomp]
  simp only [ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight,
    ContinuousLinearMap.coe_coe, add_apply, smul_apply,
    Nat.reduceSub, pow_one, two_nsmul, smul_eq_mul, innerSL_apply_apply,
    inner_projection_eq_norm_sq]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem abs_fderiv_apply_projection_le (χ : E → ℝ) (x : E) (P : G) (ν : E) :
    |fderiv ℝ χ x ((P : E →L[ℝ] E) ν)| ≤
      ‖(P : E →L[ℝ] E) (∇ χ x)‖ * ‖(P : E →L[ℝ] E) ν‖ := by
  obtain ⟨_, hP⟩ := grassmannian.eq_starProjection_range P.property
  rw [← inner_gradient_left, hP]
  let S := (P : E →L[ℝ] E).range
  have hinner : ⟪∇ χ x, S.starProjection ν⟫_ℝ =
      ⟪S.starProjection (∇ χ x), S.starProjection ν⟫_ℝ := by
    rw [S.inner_starProjection_left_eq_right,
      S.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem ν)]
  rw [hinner]
  exact abs_real_inner_le_norm _ _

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
      mul_le_mul_of_nonneg_left (abs_fderiv_apply_projection_le χ x P ν) (by positivity)
    _ = 2 * u * v := by
      dsimp only [u, v]
      ring
  have hYoung : 2 * u * v ≤
      χ x ^ 2 * ‖(P : E →L[ℝ] E) ν‖ ^ 2 / 2 +
        2 * (⟪ν, x - a⟫_ℝ ^ 2 * ‖(P : E →L[ℝ] E) (∇ χ x)‖ ^ 2) := calc
    2 * u * v ≤ u ^ 2 / 2 + 2 * v ^ 2 := by nlinarith only [sq_nonneg (u - 2 * v)]
    _ = _ := by simp only [u, v, mul_pow, sq_abs]
  rw [tangentialDivergence_sq_smul_height a ν P hχ]
  change _ ≤ 2 * (χ x ^ 2 * ‖(P : E →L[ℝ] E) ν‖ ^ 2 + cross) + _
  linarith only [hcross.trans hYoung]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem isCompact_preimage_fst {K : Set E} (hK : IsCompact K)
    (hKW : K ⊆ W) : IsCompact {q : W × G | (q.1 : E) ∈ K} :=
  isProperMap_fst_of_compactSpace.isCompact_preimage
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKW))

private theorem integrable_sq_cutoff_mul (χ : 𝓓^{1}(W, ℝ)) {F : W × G → ℝ}
    (hF : Continuous F) [IsFiniteMeasureOnCompacts V] :
    Integrable (fun q : W × G ↦ χ q.1 ^ 2 * F q) V := by
  refine (((χ.continuous.comp continuous_point).pow 2).mul hF).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_preimage_fst χ.hasCompactSupport χ.tsupport_subset)
    fun q hq ↦ ?_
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
  refine HasCompactSupport.intro (isCompact_preimage_fst χ.hasCompactSupport χ.tsupport_subset)
    fun q hq ↦ ?_
  simp [gradient_of_notMem_tsupport hq]

/-- Tilt Caccioppoli inequality in one normal direction. The right-hand side uses the squared
tangential gradient of the cutoff. The normal need not have unit length. -/
theorem IsStationary.integral_sq_projected_normal_le [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (a ν : E) (χ : 𝓓^{1}(W, ℝ)) :
    (∫ q : W × G, χ q.1 ^ 2 * ‖(q.2 : E →L[ℝ] E) ν‖ ^ 2 ∂V) ≤
      4 * ∫ q : W × G, ⟪ν, (q.1 : E) - a⟫_ℝ ^ 2 *
        ‖(q.2 : E →L[ℝ] E) (∇ χ q.1)‖ ^ 2 ∂V := by
  let f : E → E := fun x ↦ (χ x ^ 2 * ⟪ν, x - a⟫_ℝ) • ν
  have hf_support : Function.support f ⊆ Function.support χ := by
    intro x hx
    by_contra hχ
    exact hx (by simp [f, Function.notMem_support.mp hχ])
  have hheight : ContDiff ℝ 1 (fun x : E ↦ ⟪ν, x - a⟫_ℝ) :=
    (innerSL ℝ ν).contDiff.comp (contDiff_id.sub contDiff_const)
  let X : 𝓓^{1}(W, E) :=
    ⟨f, ((χ.contDiff.pow 2).mul hheight).smul_const ν,
      χ.hasCompactSupport.mono hf_support, (closure_mono hf_support).trans χ.tsupport_subset⟩
  have hδ : (∫ q : W × G, tangentialDivergence X q.1 q.2 ∂V) = 0 := by
    simpa only [firstVariation_apply] using isStationary_iff.mp hV X
  have hleft := integrable_sq_cutoff_mul χ (continuous_sq_projected_normal ν) (V := V)
  have hheightGradient := integrable_sq_height_mul_sq_projected_gradient χ a ν (V := V)
  have hdiv := integrable_tangentialDivergence (V := V) X
  have hle := integral_mono hleft ((hdiv.const_mul 2).add (hheightGradient.const_mul 4))
    (fun q ↦ sq_projected_normal_le a ν q.2 (χ.contDiff.differentiable one_ne_zero (q.1 : E)))
  simp only [Pi.add_apply] at hle
  rwa [integral_add (hdiv.const_mul 2) (hheightGradient.const_mul 4),
    integral_const_mul, integral_const_mul, hδ, mul_zero, zero_add] at hle

omit [MeasurableSpace E] [BorelSpace E] in
/-- The trace of the tangent projection composed with projection onto `S` is the sum of the
squared tangent projections of the vectors of an orthonormal basis of `S`. -/
theorem trace_projection_mul_starProjection_eq_sum
    (S : Submodule ℝ E) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ S) (P : G) :
    LinearMap.trace ℝ E ((P : E →L[ℝ] E) * S.starProjection).toLinearMap =
      ∑ i, ‖(P : E →L[ℝ] E) (b i : E)‖ ^ 2 := by
  calc
    _ = LinearMap.trace ℝ S ((S.orthogonalProjectionOnto : E →ₗ[ℝ] S) ∘ₗ
          (P : E →L[ℝ] E).toLinearMap ∘ₗ S.subtype) := by
      rw [ContinuousLinearMap.mul_def]
      change LinearMap.trace ℝ E
        (((P : E →L[ℝ] E).toLinearMap ∘ₗ S.subtype) ∘ₗ
          (S.orthogonalProjectionOnto : E →ₗ[ℝ] S)) = _
      rw [LinearMap.trace_comp_comm']
    _ = ∑ i, ⟪(b i : E), (P : E →L[ℝ] E) (b i : E)⟫_ℝ :=
      LinearMap.trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner _ S b
    _ = _ := Finset.sum_congr rfl fun i _ ↦ inner_projection_eq_norm_sq P (b i)

/-- Tilt Caccioppoli inequality relative to the affine plane `a + S`, valid in arbitrary
codimension. The trace is the sum of squared tangent projections of an orthonormal basis of
the normal space. -/
theorem IsStationary.integral_trace_normalProjection_le [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (a : E) (S : Submodule ℝ E) (χ : 𝓓^{1}(W, ℝ)) :
    (∫ q : W × G, χ q.1 ^ 2 *
        LinearMap.trace ℝ E ((q.2 : E →L[ℝ] E) * Sᗮ.starProjection).toLinearMap ∂V) ≤
      4 * ∫ q : W × G, ‖Sᗮ.starProjection ((q.1 : E) - a)‖ ^ 2 *
        ‖(q.2 : E →L[ℝ] E) (∇ χ q.1)‖ ^ 2 ∂V := by
  let b := stdOrthonormalBasis ℝ Sᗮ
  have hheight (x : E) : ‖Sᗮ.starProjection (x - a)‖ ^ 2 =
      ∑ i, ⟪(b i : E), x - a⟫_ℝ ^ 2 := by
    change ‖Sᗮ.orthogonalProjectionOnto (x - a)‖ ^ 2 = _
    rw [← b.sum_sq_inner_right]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  simp_rw [trace_projection_mul_starProjection_eq_sum Sᗮ b, hheight, Finset.mul_sum,
    Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_sq_cutoff_mul χ
      (continuous_sq_projected_normal (b i : E))),
    integral_finsetSum _ (fun i _ ↦
      integrable_sq_height_mul_sq_projected_gradient χ a (b i : E)), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hV.integral_sq_projected_normal_le a (b i : E) χ

end Euclidean
