/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Parametrization
public import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Measure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection

/-!
# Tangency of varifolds of locally bounded first variation

Let `V` be a `k`-varifold of locally bounded first variation on an open subset `W` of a Euclidean
space, for instance a stationary varifold.

* `Euclidean.HasLocallyBoundedFirstVariation.ae_fderiv_comp_eq_zero`: if a `C²` map `f` vanishes
  `‖V‖`-almost everywhere on an open set `O`, then almost every plane of `V` over `O` lies in the
  kernel of `Df`.
* `Euclidean.HasLocallyBoundedFirstVariation.ae_range_eq_range_fderiv`: if `‖V‖` is carried on `O`
  by a `C²` submanifold with a local parametrization `ψ`, then almost every plane of `V` over `O` is
  the range of `Dψ`.
* `Euclidean.HasLocallyBoundedFirstVariation.ae_coe_range_eq_tangentConeAt`: if `‖V‖` is carried by
  a `C²` embedded `k`-submanifold `S`, then almost every plane of `V` is the tangent space of `S`.

For the first statement, the test fields `χ ε sin (f / ε) ∇f` have tangential divergence
`χ |P ∇f|²` where `f = 0`, and they tend uniformly to `0` as `ε → 0`. The other two follow by taking
for `f` the difference of the identity and the retraction to the submanifold.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §41.
-/

public section

open Filter Function MeasureTheory Measure Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {W : Opens E} {V : Measure (W × grassmannian ℝ E k)}
  {O S : Set E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- At a point where `g = 0` and `Dg = Df`, the field `χ g ∇f` has tangential divergence
`χ |P ∇f|²`. -/
private theorem tangentialDivergence_smul_smul_gradient (P : grassmannian ℝ E k) {f g χ : E → ℝ}
    {x : E} (hg : HasFDerivAt g (fderiv ℝ f x) x) (hf : DifferentiableAt ℝ (∇ f) x)
    (hχ : DifferentiableAt ℝ χ x) (h0 : g x = 0) :
    tangentialDivergence (fun y ↦ χ y • g y • ∇ f y) x P =
      χ x * ‖(P : E →L[ℝ] E) (∇ f x)‖ ^ 2 := by
  have hP := ((ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.1
    (grassmannian.isStarProjection P.property)).inner_self_apply_eq_norm_sq (∇ f x))
  simp only [ContinuousLinearMap.coe_coe, RCLike.ofReal_real_eq_id, id] at hP
  simp_rw [smul_comm (χ _)]
  rw [tangentialDivergence_smul hg.differentiableAt (hχ.fun_smul hf), h0, zero_mul, zero_add,
    hg.fderiv, map_smul, map_smul, smul_eq_mul, ← inner_gradient_left, hP]

/-- If a `C²` function `f` vanishes `‖V‖`-almost everywhere on `O` and `χ` is a `C¹` cut-off
function in `O ∩ W`, then `χ |P ∇f|²` is integrable with integral `0` with respect to a varifold `V`
of locally bounded first variation. It is the tangential divergence of the test fields
`χ ε sin (f / ε) ∇f`, which tend uniformly to `0` as `ε → 0`. -/
private theorem HasLocallyBoundedFirstVariation.integral_mul_norm_sq_gradient_eq_zero
    [IsFiniteMeasureOnCompacts V] (hV : HasLocallyBoundedFirstVariation V) (hO : IsOpen O)
    {f χ : E → ℝ} (hf : ContDiffOn ℝ 2 f O) (h0 : ∀ᵐ x ∂weight V, x ∈ O → f x = 0)
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O ∩ W) :
    Integrable (fun q ↦ χ q.1 * ‖(q.2 : E →L[ℝ] E) (∇ f q.1)‖ ^ 2) V ∧
      ∫ q, χ q.1 * ‖(q.2 : E →L[ℝ] E) (∇ f q.1)‖ ^ 2 ∂V = 0 := by
  have hG : ContDiffOn ℝ 1 (∇ f) O := hf.gradient_of_isOpen hO (by norm_num)
  have hχO' : tsupport χ ⊆ O := hχO.trans inter_subset_left
  let g (ε : ℝ) (x : E) : ℝ := ε * Real.sin (ε⁻¹ * f x)
  have hgG (ε : ℝ) : ContDiffOn ℝ 1 (fun x ↦ g ε x • ∇ f x) O :=
    (contDiffOn_const.mul (contDiffOn_const.mul (hf.of_le (by norm_num))).sin).smul hG
  -- The test fields `X ε = χ ε sin (f / ε) ∇f`.
  let X (ε : ℝ) : 𝓓^{1}(W, E) := ⟨fun x ↦ χ x • g ε x • ∇ f x,
    (hgG ε).contDiff_smul_of_tsupport_subset hO hχ.contDiffOn hχO', hχc.smul_right,
    (tsupport_smul_subset_left _ _).trans (hχO.trans inter_subset_right)⟩
  have hdiv {ε : ℝ} (hε : 0 < ε) : ∀ᵐ q ∂V, tangentialDivergence (X ε) q.1 q.2 =
      χ q.1 * ‖(q.2 : E →L[ℝ] E) (∇ f q.1)‖ ^ 2 := by
    filter_upwards [ae_of_ae_weight h0] with q hq
    by_cases hqO : (q.1 : E) ∈ O
    · have hdf := ((hf.contDiffAt (hO.mem_nhds hqO)).differentiableAt two_ne_zero).hasFDerivAt
      have hdg : HasFDerivAt (g ε) (fderiv ℝ f q.1) q.1 := by
        refine ((hdf.const_mul ε⁻¹).sin.const_mul ε).congr_fderiv ?_
        simp [hq hqO, smul_smul, hε.ne']
      exact tangentialDivergence_smul_smul_gradient q.2 hdg
        ((hG.contDiffAt (hO.mem_nhds hqO)).differentiableAt one_ne_zero)
        (hχ.differentiable one_ne_zero _) (by simp [g, hq hqO])
    · have hqX : (q.1 : E) ∉ tsupport (X ε) := fun h ↦
        hqO (hχO' (tsupport_smul_subset_left χ (fun x ↦ g ε x • ∇ f x) h))
      rw [tangentialDivergence_eq_zero_of_notMem_tsupport hqX,
        image_eq_zero_of_notMem_tsupport fun h ↦ hqO (hχO' h), zero_mul]
  refine ⟨(integrable_tangentialDivergence (X 1)).congr (hdiv one_pos), ?_⟩
  obtain ⟨U, hU, hχU, hUW, hUc⟩ := exists_open_between_and_isCompact_closure hχc.isCompact W.isOpen
    (hχO.trans inter_subset_right)
  have hUV := hasLocallyBoundedFirstVariation_iff.1 hV U hU hUc hUW
  obtain ⟨M, hM⟩ := (hG.contDiff_smul_of_tsupport_subset hO hχ.contDiffOn hχO'
    ).continuous.bounded_above_of_compact_support hχc.smul_right
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |∫ q, χ q.1 * ‖(q.2 : E →L[ℝ] E) (∇ f q.1)‖ ^ 2 ∂V| ≤
        ε * M * (firstVariationMass V U).toReal := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← integral_congr_ae (hdiv hε), ← firstVariation_apply]
    refine abs_firstVariation_le_mul_firstVariationMass hUV
      ((tsupport_smul_subset_left _ _).trans hχU) fun x ↦ ?_
    calc ‖χ x • g ε x • ∇ f x‖ = |g ε x| * ‖χ x • ∇ f x‖ := by
          rw [smul_comm, norm_smul, Real.norm_eq_abs]
      _ ≤ ε * M := mul_le_mul (by
          rw [abs_mul, abs_of_pos hε]
          exact mul_le_of_le_one_right hε.le (Real.abs_sin_le_one _)) (hM x) (norm_nonneg _) hε.le
  refine abs_nonpos_iff.1 (ge_of_tendsto ?_ hbound)
  simpa using ((tendsto_id.mul_const M).mul_const (firstVariationMass V U).toReal).mono_left
    (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))

/-- The scalar case of `Euclidean.HasLocallyBoundedFirstVariation.ae_fderiv_comp_eq_zero`, at every
point of the support of `V`. -/
private theorem HasLocallyBoundedFirstVariation.fderiv_comp_eq_zero_of_mem_support
    [IsFiniteMeasureOnCompacts V] (hV : HasLocallyBoundedFirstVariation V) (hO : IsOpen O)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f O) (h0 : ∀ᵐ x ∂weight V, x ∈ O → f x = 0)
    {q : W × grassmannian ℝ E k} (hq : q ∈ V.support) (hqO : (q.1 : E) ∈ O) :
    fderiv ℝ f q.1 ∘L (q.2 : E →L[ℝ] E) = 0 := by
  obtain ⟨χ, hχ, hχr, hχ1, hχc, hχO⟩ :=
    (isCompact_singleton (x := (q.1 : E))).exists_contDiff_cutoff_eventuallyEq_one
      (hO.inter W.isOpen) (singleton_subset_iff.2 ⟨hqO, q.1.property⟩)
  obtain ⟨hint, hzero⟩ := hV.integral_mul_norm_sq_gradient_eq_zero hO hf h0 (hχ.of_le (by simp))
    hχc hχO
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun q ↦ mul_nonneg (hχr (mem_range_self _)).1 (sq_nonneg _)) hint).1 hzero
  -- The integrand is continuous at `q`, so it vanishes there.
  have hG : ContinuousAt (∇ f) q.1 :=
    ((hf.contDiffAt (hO.mem_nhds hqO)).gradient_right (m := 1) (by norm_num)).continuousAt
  have hc : ContinuousAt (fun q : W × grassmannian ℝ E k ↦
      χ q.1 * ‖(q.2 : E →L[ℝ] E) (∇ f q.1)‖ ^ 2) q := by
    have hq₁ : ContinuousAt (fun q : W × grassmannian ℝ E k ↦ (q.1 : E)) q := by fun_prop
    have hq₂ : ContinuousAt (fun q : W × grassmannian ℝ E k ↦ (q.2 : E →L[ℝ] E)) q := by fun_prop
    exact (hχ.continuous.continuousAt.comp hq₁).mul
      ((hq₂.clm_apply (hG.comp (f := fun q : W × grassmannian ℝ E k ↦ (q.1 : E)) hq₁)).norm.pow 2)
  have hP : (q.2 : E →L[ℝ] E) (∇ f q.1) = 0 := by
    by_contra hne
    refine ((Measure.mem_support_iff_forall q).1 hq _ (hc.eventually_ne (y := 0) ?_)).ne' hae
    simpa [(hχ1 _ rfl).self_of_nhds] using hne
  ext v
  have hsymm : ⟪(q.2 : E →L[ℝ] E) (∇ f q.1), v⟫_ℝ = ⟪∇ f q.1, (q.2 : E →L[ℝ] E) v⟫_ℝ :=
    (grassmannian.isStarProjection q.2.property).isSelfAdjoint.isSymmetric _ _
  rw [ContinuousLinearMap.comp_apply, ← inner_gradient_left, ← hsymm, hP, inner_zero_left,
    zero_apply]

/-- **The planes of a varifold are tangent to the level sets that carry it.** Let `V` have locally
bounded first variation in `W`, for instance let it be stationary, and let `f` be a `C²` map on an
open set `O` that vanishes at `‖V‖`-almost every point of `O`. Then for `V`-almost every `(x, P)`
with `x ∈ O` the plane `P` lies in the kernel of `Df(x)` (Simon, *Lectures on Geometric Measure
Theory*, §41, for stationary varifolds). -/
theorem HasLocallyBoundedFirstVariation.ae_fderiv_comp_eq_zero [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation V) (hO : IsOpen O) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hf : ContDiffOn ℝ 2 f O)
    (h0 : ∀ᵐ x ∂weight V, x ∈ O → f x = 0) :
    ∀ᵐ q ∂V, (q.1 : E) ∈ O → fderiv ℝ f q.1 ∘L (q.2 : E →L[ℝ] E) = 0 := by
  filter_upwards [Measure.support_mem_ae] with q hq hqO
  have hdf := ((hf.contDiffAt (hO.mem_nhds hqO)).differentiableAt two_ne_zero).hasFDerivAt
  ext v
  -- The scalar case holds on the support of `V` for every continuous linear functional of `f`.
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ ↦ ?_
  have h := hV.fderiv_comp_eq_zero_of_mem_support hO (ℓ.contDiff.comp_contDiffOn hf)
    (h0.mono fun x hx hxO ↦ by rw [Function.comp_apply, hx hxO, map_zero]) hq hqO
  rw [(ℓ.hasFDerivAt.comp (q.1 : E) hdf).fderiv] at h
  exact congr($h v)

/-- If the weight of a varifold of locally bounded first variation is carried on `O` by a `C²`
submanifold parametrized by `ψ` with retraction `ρ`, then over `O` almost every plane is the range
of the derivative of `ψ`. -/
theorem HasLocallyBoundedFirstVariation.ae_range_eq_range_fderiv [IsFiniteMeasureOnCompacts V]
    {ψ : EuclideanSpace ℝ (Fin k) → E} {ρ : E → EuclideanSpace ℝ (Fin k)}
    {T : Set (EuclideanSpace ℝ (Fin k))}
    (hV : HasLocallyBoundedFirstVariation V) (h : IsLocalParametrization ℝ 2 ψ ρ T O S)
    (hS : ∀ᵐ x ∂weight V, x ∈ O → x ∈ S) :
    ∀ᵐ q ∂V, (q.1 : E) ∈ O → (q.2 : E →L[ℝ] E).range = (fderiv ℝ ψ (ρ q.1)).range := by
  have hf : ContDiffOn ℝ 2 (fun y ↦ y - ψ (ρ y)) O :=
    contDiffOn_id.sub (h.contDiffOn.comp h.contDiffOn_retraction h.mapsTo_retraction)
  filter_upwards [ae_of_ae_weight hS, hV.ae_fderiv_comp_eq_zero h.isOpen_target hf
    (hS.mono fun x hx hxO ↦ sub_eq_zero.2 (h.apply_retraction ⟨hx hxO, hxO⟩).symm)]
    with q hqS hq hqO
  have hq' := hq hqO
  have hker := h.ker_one_sub_fderiv_comp_fderiv_eq_range_fderiv two_ne_zero
    (h.mapsTo_retraction hqO)
  rw [h.apply_retraction ⟨hqS hqO, hqO⟩] at hker
  rw [(h.hasFDerivAt_sub_comp_retraction two_ne_zero hqO).fderiv] at hq'
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact hker.le congr($hq' v)
  · rw [grassmannian.finrank_range q.2.property, LinearMap.finrank_range_of_inj
      (h.injective_fderiv two_ne_zero (h.mapsTo_retraction hqO)), finrank_euclideanSpace_fin]

/-- **The planes of a varifold carried by a `C²` submanifold are its tangent spaces**, if the
varifold has locally bounded first variation, for instance if it is stationary. -/
theorem HasLocallyBoundedFirstVariation.ae_coe_range_eq_tangentConeAt [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation V) (hS : ∀ x ∈ S, IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) 2 k S x)
    (hVS : ∀ᵐ x ∂weight V, x ∈ S) :
    ∀ᵐ q ∂V, ((q.2 : E →L[ℝ] E).range : Set E) = tangentConeAt ℝ S (q.1 : E) := by
  obtain ⟨I, ψ, ρ, O, ε, -, hI, hcover, -, hψ⟩ := exists_countable_cover_isLocalParametrization hS
  filter_upwards [ae_of_ae_weight hVS, (ae_ball_iff hI).2 fun x hx ↦
    hV.ae_range_eq_range_fderiv (hψ x hx) (hVS.mono fun y hy _ ↦ hy)] with q hqS hq
  obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (hcover hqS)
  have hψq := (hψ x hx).apply_retraction ⟨hqS, hqx⟩
  rw [hq x hx hqx, (hψ x hx).coe_range_fderiv_eq_tangentConeAt two_ne_zero
    ((hψ x hx).mapsTo_retraction hqx), hψq]

end Euclidean
