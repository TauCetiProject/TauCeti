/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.DeGiorgi
public import TauCeti.Analysis.BoundedVariation.HausdorffMeasure
public import TauCeti.Geometry.MeasureTheory.ApproximateTangentSpace
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.BoundedVariation.Rectifiable
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.LowDimension
import TauCeti.Analysis.Convex.Cone.InfDist
import TauCeti.MeasureTheory.Measure.Vague

/-!
# The approximate tangent of the reduced boundary

At every reduced-boundary point in ambient dimension at least two, the reduced boundary has
density zero outside every cone about the hyperplane orthogonal to the measured outer normal
(`TauCeti.isApproximateTangentPlane_reducedBoundary`). The proof compares the perimeter in the cone
after rescaling with the perimeter in the unit ball.

The perimeter measure itself has the same tangent in the integral sense: at every point `x` of the
reduced boundary, with outer normal `ν`, the perimeter measure `|Dχ_s|` has approximate tangent
space `ν^⊥` with multiplicity one (`TauCeti.hasApproxTangentSpace_map_variationMeasure`). That is,
the rescaled perimeter measures `r^(1-n) |Dχ_s|(x + r ·)` converge vaguely to `Hⁿ⁻¹` on `ν^⊥` as
`r → 0⁺`, in every dimension. In dimension `n ≥ 2` this follows from the open-set criterion
`MeasureTheory.Measure.tendsto_integral_of_forall_isOpen_le_liminf_of_support_subset`: on bounded
open sets the rescaled masses are the perimeters of the blow-ups `(s - x) / r`, which converge to
the half-space `{y | ⟪y, ν⟫ < 0}`, so lower semicontinuity of the perimeter bounds them below by
`Hⁿ⁻¹` of the hyperplane; on balls the density of the perimeter measure
(`TauCeti.tendsto_variationMeasure_closedBall_div_volume_closedBall`) bounds them above. In
dimension one the perimeter measure is the Dirac mass at `x` near `x`.

## References

* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Chapter 15 (blow-ups
  of sets of finite perimeter and of their perimeter measures at the reduced boundary).
* L. Simon, *Lectures on Geometric Measure Theory*, §14 (Theorem 14.3).
-/

public noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {Ω : Opens E} {s : Set E} {x : E}

private def tangentWindow (P : Submodule ℝ E) (ε : ℝ) (x : E) (r : ℝ) : Opens E :=
  ⟨ball x r ∩ {y | infDist (y - x) (P : Set E) < ε * ‖y - x‖},
    isOpen_ball.inter (isOpen_lt
      ((continuous_infDist_pt _).comp (continuous_id.sub continuous_const))
      (continuous_const.mul (continuous_id.sub continuous_const).norm))⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
@[simp] private theorem mem_tangentWindow {P : Submodule ℝ E} {ε r : ℝ} {y : E} :
    y ∈ tangentWindow P ε x r ↔
      dist y x < r ∧ infDist (y - x) (P : Set E) < ε * ‖y - x‖ := Iff.rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem tangentWindow_subset_closedBall {P : Submodule ℝ E} {ε r : ℝ} :
    (tangentWindow P ε x r : Set E) ⊆ closedBall x r :=
  fun _ hy ↦ ball_subset_closedBall hy.1

private theorem perimeter_blowup_tangentWindow {P : Submodule ℝ E} {ε r : ℝ} (hr : 0 < r)
    (hn : 1 ≤ finrank ℝ E) :
    perimeter volume (tangentWindow P ε 0 1) ((fun y ↦ x + r • y) ⁻¹' s) =
      perimeter volume (tangentWindow P ε x r) s / ENNReal.ofReal (r ^ (finrank ℝ E - 1)) := by
  have hw : Opens.comap ⟨fun y ↦ x + r • y, by fun_prop⟩ (tangentWindow P ε x r) =
      tangentWindow P ε 0 1 := by
    apply SetLike.ext
    intro y
    simp [dist_eq_norm, norm_smul, abs_of_pos hr,
      infDist_smul_of_smul_mem (fun t _ _ hv ↦ P.smul_mem t hv) hr, mul_left_comm ε,
      mul_lt_mul_iff_right₀ hr, mul_lt_iff_lt_one_right hr]
  rw [← hw, perimeter_comap_add_smul, ENNReal.div_eq_inv_mul, abs_of_pos hr,
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 2
  obtain ⟨d, hd⟩ : ∃ d, finrank ℝ E = d + 1 := ⟨_, (Nat.sub_add_cancel hn).symm⟩
  rw [hd, Nat.add_sub_cancel, pow_succ]
  field_simp

private theorem perimeter_tangentWindow_halfSpace {ν : E} (hν : ‖ν‖ = 1)
    {ε : ℝ} (hε : 0 < ε) (hn : 2 ≤ finrank ℝ E) :
    perimeter volume (tangentWindow (ℝ ∙ ν)ᗮ ε 0 1) {y | ⟪y, ν⟫_ℝ < 0} =
      perimeter volume ⟨ball 0 1, isOpen_ball⟩ {y | ⟪y, ν⟫_ℝ < 0} := by
  rw [perimeter_setOf_inner_lt hν, perimeter_setOf_inner_lt hν]
  set S := ball (0 : E) 1 ∩ {y | ⟪y, ν⟫_ℝ = 0} with hS
  have heq : (tangentWindow (ℝ ∙ ν)ᗮ ε 0 1 : Set E) ∩ {y | ⟪y, ν⟫_ℝ = 0} = S \ {0} := by
    apply Set.ext
    intro y
    simp only [mem_inter_iff, SetLike.mem_coe, mem_tangentWindow, hS, Set.mem_sdiff, mem_ball,
      mem_ofPred_eq, sub_zero, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hy, hlt⟩, hperp⟩
      refine ⟨⟨hy, hperp⟩, fun h ↦ ?_⟩
      subst y
      exact (not_lt_of_ge infDist_nonneg) (by simpa using hlt)
    · rintro ⟨⟨hy, hperp⟩, hne⟩
      refine ⟨⟨hy, ?_⟩, hperp⟩
      rw [infDist_zero_of_mem (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hperp :
        y ∈ (ℝ ∙ ν)ᗮ)]
      exact mul_pos hε (norm_pos_iff.mpr hne)
  have hzero : μHE[finrank ℝ E - 1] ({0} : Set E) = 0 := by
    have := Measure.nullSingletonClass_hausdorff (X := E)
      (Nat.cast_pos.2 (by omega : 0 < finrank ℝ E - 1))
    exact Measure.euclideanHausdorffMeasure_eq_zero_iff.mpr (measure_singleton _)
  rw [heq, measure_sdiff_null hzero, hS, Opens.coe_mk]

private theorem tendsto_reducedBoundary_tangentWindow_div {ε : ℝ} (hε : 0 < ε)
    (hn : 2 ≤ finrank ℝ E) (hx : x ∈ reducedBoundary volume Ω s) :
    Tendsto (fun r ↦
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s))
        (tangentWindow (ℝ ∙ outerNormal volume Ω s x)ᗮ ε x r : Set E) /
        ENNReal.ofReal (r ^ (finrank ℝ E - 1))) (𝓝[>] 0)
      (𝓝 (perimeter volume ⟨ball 0 1, isOpen_ball⟩ {y | ⟪y, outerNormal volume Ω s x⟫_ℝ < 0})) := by
  let ν := outerNormal volume Ω s x
  let P := (ℝ ∙ ν)ᗮ
  let W := tangentWindow P ε
  obtain ⟨δ, hδ, hδΩ⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds (reducedBoundary_subset hx))
  obtain ⟨hint, hfin⟩ := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · have hl := perimeter_setOf_inner_lt_le_liminf (μ := volume) hn hx
        (V := W 0 1) (isBounded_closedBall.subset tangentWindow_subset_closedBall)
    rw [perimeter_tangentWindow_halfSpace (norm_outerNormal hx) hε hn] at hl
    refine hl.trans_eq (liminf_congr ?_)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hw : W x r ≤ Ω := fun y hy ↦ hδΩ ((ball_subset_ball hr.2.le) hy.1)
    rw [perimeter_blowup_tangentWindow hr.1 (by omega), restrict_reducedBoundary_apply
      (W x r).isOpen.measurableSet, variationMeasure_preimage_coe hint hfin hw, perimeter_def]
  · refine (limsup_le_limsup (Eventually.of_forall fun r ↦ ?_)).trans
        (tendsto_variationMeasure_closedBall_div hn hx).limsup_eq.le
    rw [restrict_reducedBoundary_apply (W x r).isOpen.measurableSet]
    exact ENNReal.div_le_div_right
      (measure_mono (preimage_mono tangentWindow_subset_closedBall)) _

private theorem tendsto_reducedBoundary_outside_tangentWindow_div {ε : ℝ} (hε : 0 < ε)
    (hn : 2 ≤ finrank ℝ E) (hx : x ∈ reducedBoundary volume Ω s) :
    Tendsto (fun r ↦
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s))
        (closedBall x r \ (tangentWindow (ℝ ∙ outerNormal volume Ω s x)ᗮ ε x r : Set E)) /
        ENNReal.ofReal (r ^ (finrank ℝ E - 1))) (𝓝[>] 0) (𝓝 0) := by
  let k := finrank ℝ E - 1
  let μ := μHE[k].restrict (reducedBoundary volume Ω s)
  let W := tangentWindow (ℝ ∙ outerNormal volume Ω s x)ᗮ ε x
  let ω := perimeter volume ⟨ball 0 1, isOpen_ball⟩ {y | ⟪y, outerNormal volume Ω s x⟫_ℝ < 0}
  have hω : ω ≠ ∞ := by
    have := perimeter_ball_setOf_inner_lt (norm_outerNormal hx) (0 : E) one_pos
    simpa [ω] using this.trans_ne (by simp [measure_ball_lt_top.ne])
  have htot : Tendsto (fun r ↦ μ (closedBall x r) / ENNReal.ofReal (r ^ k)) (𝓝[>] 0) (𝓝 ω) := by
    simpa only [μ, k, restrict_reducedBoundary_apply isClosed_closedBall.measurableSet] using
      tendsto_variationMeasure_closedBall_div hn hx
  have hgood : Tendsto (fun r ↦ μ (W r) / ENNReal.ofReal (r ^ k)) (𝓝[>] 0) (𝓝 ω) :=
    tendsto_reducedBoundary_tangentWindow_div hε hn hx
  have h := ENNReal.Tendsto.sub htot hgood (Or.inl hω)
  rw [tsub_self] at h
  refine h.congr' ?_
  filter_upwards [hgood.eventually (gt_mem_nhds hω.lt_top), self_mem_nhdsWithin]
    with r hfinite (hr : 0 < r)
  have hc : ENNReal.ofReal (r ^ k) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr k)).ne'
  have hwfin : μ (W r) ≠ ∞ := by
    intro ht
    simp [ht, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at hfinite
  -- Unfold the local measure and window abbreviations to apply measure_sdiff.
  change μ (closedBall x r) / _ - μ (W r) / _ = μ (closedBall x r \ (W r : Set E)) / _
  rw [measure_sdiff tangentWindow_subset_closedBall
    (W r).isOpen.measurableSet.nullMeasurableSet hwfin]
  simp only [div_eq_mul_inv]
  exact (ENNReal.sub_mul (fun _ _ ↦ ENNReal.inv_ne_top.mpr hc)).symm

/-- At every reduced-boundary point, the reduced boundary has density zero outside every
cone about its measured normal hyperplane. -/
private theorem densityZeroOutsideCones_reducedBoundary (hn : 2 ≤ finrank ℝ E)
    (hx : x ∈ reducedBoundary volume Ω s) :
    DensityZeroOutsideCones (finrank ℝ E - 1) (reducedBoundary volume Ω s) x
      (ℝ ∙ outerNormal volume Ω s x)ᗮ := by
  rw [densityZeroOutsideCones_iff]
  intro ε hε
  let k := finrank ℝ E - 1
  let S := reducedBoundary volume Ω s
  let P := (ℝ ∙ outerNormal volume Ω s x)ᗮ
  let W := tangentWindow P ε x
  let ω := volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)
  have hω : ω ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have h := ENNReal.Tendsto.div_const (tendsto_reducedBoundary_outside_tangentWindow_div hε hn hx)
    (Or.inr hω)
  rw [ENNReal.zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hsub : {z ∈ S ∩ closedBall x r | ε * dist z x < infDist (z - x) (P : Set E)} ⊆
      (closedBall x r \ (W r : Set E)) ∩ S := by
    rintro z ⟨⟨hz, hball⟩, hbad⟩
    exact ⟨⟨hball, fun hg ↦ hbad.not_ge (by simpa only [dist_eq_norm] using hg.2.le)⟩, hz⟩
  have hmeas : MeasurableSet (closedBall x r \ (W r : Set E)) :=
    isClosed_closedBall.measurableSet.diff (W r).isOpen.measurableSet
  -- Expand the density normalization and the local abbreviations to compare the measures.
  change μHE[k] _ / volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) ≤
    (μHE[k].restrict S) _ / ENNReal.ofReal (r ^ k) / ω
  rw [Measure.restrict_apply hmeas, Measure.addHaar_closedBall volume _ hr.le,
    finrank_euclideanSpace_fin]
  simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inr measure_ball_lt_top.ne)
    (Or.inl ENNReal.ofReal_ne_top), mul_assoc]
  exact mul_le_mul_left (measure_mono (μ := μHE[k]) hsub) _

/-- The measured normal hyperplane is an approximate tangent plane to the reduced boundary at
each of its points in ambient dimension at least two. -/
theorem isApproximateTangentPlane_reducedBoundary (hn : 2 ≤ finrank ℝ E)
    (hx : x ∈ reducedBoundary volume Ω s) :
    IsApproximateTangentPlane (finrank ℝ E - 1) (reducedBoundary volume Ω s) x
      (ℝ ∙ outerNormal volume Ω s x)ᗮ := by
  have hν : outerNormal volume Ω s x ≠ 0 := norm_ne_zero_iff.mp
    ((norm_outerNormal hx).trans_ne one_ne_zero)
  refine ⟨Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hν, ?_,
    densityZeroOutsideCones_reducedBoundary hn hx⟩
  have hd := tendsto_variationMeasure_closedBall_div_volume_closedBall hn hx
  have heq (r : ℝ) := restrict_reducedBoundary_apply (Ω := Ω) (s := s)
    (isClosed_closedBall (x := x) (ε := r)).measurableSet
  simp only [Measure.restrict_apply isClosed_closedBall.measurableSet] at heq
  -- Expand the density and right-neighborhood notation to use the perimeter density limit.
  change 0 < limsup (fun r ↦ μHE[finrank ℝ E - 1] (reducedBoundary volume Ω s ∩ closedBall x r) /
    volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) r)) (𝓝[>] 0)
  simp_rw [inter_comm (reducedBoundary volume Ω s), heq]
  rw [hd.limsup_eq]
  exact zero_lt_one

/-- Almost everywhere on the reduced boundary, the canonical approximate tangent plane is the
orthogonal complement of the outer normal. In dimension one this is the zero plane. -/
theorem ae_approximateTangentPlane_reducedBoundary :
    ∀ᵐ x ∂μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s),
      approximateTangentPlane (finrank ℝ E - 1) (reducedBoundary volume Ω s) x =
        (ℝ ∙ outerNormal volume Ω s x)ᗮ := by
  rw [ae_restrict_iff' measurableSet_reducedBoundary]
  have hS := countablyRectifiable_reducedBoundary (μ := volume) (Ω := Ω) (s := s)
  -- Surface measure may fail to be locally finite outside Ω. Compare both planes on finite pieces.
  refine hS.ae_of_forall_finite measurableSet_reducedBoundary.nullMeasurableSet
    fun A hA hAm hAfin ↦ ?_
  have : IsFiniteMeasure (μHE[finrank ℝ E - 1].restrict A) := isFiniteMeasure_restrict.2 hAfin
  filter_upwards [(hS.mono hA).ae_existsUnique_isApproximateTangentPlane hAm,
    (hS.mono hA).ae_isApproximateTangentPlane_of_subset hAm hAfin hA] with x hu hsub hxA
  have hx := hA hxA
  by_cases hn : 2 ≤ finrank ℝ E
  · have hp := isApproximateTangentPlane_reducedBoundary hn hx
    exact hp.approximateTangentPlane_eq fun _ hq ↦
      (hu hxA).unique (hsub hxA _ hq) (hsub hxA _ hp)
  · have hν : outerNormal volume Ω s x ≠ 0 :=
      norm_ne_zero_iff.mp ((norm_outerNormal hx).trans_ne one_ne_zero)
    rw [show finrank ℝ E - 1 = 0 by omega, approximateTangentPlane_zero, eq_comm,
      ← Submodule.finrank_eq_zero,
      Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hν]
    omega

/-! ### The approximate tangent space of the perimeter measure -/

/-- **Blow-ups of the perimeter measure on open sets.** For a bounded open set `G` and every small
`r > 0`, the `(n - 1)`-dimensional blow-up at `x` of the perimeter measure `|Dχ_s|`, viewed on the
ambient space, gives `G` the perimeter in `G` of the blown-up set `(s - x) / r`. -/
private theorem eventually_blowUp_map_variationMeasure_apply_eq_perimeter
    (hx : x ∈ reducedBoundary volume Ω s) {G : Set E} (hG : IsOpen G)
    (hGb : Bornology.IsBounded G) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ((variationMeasure volume Ω (s.indicator 1)).map ((↑) : Ω → E)).blowUp
          (finrank ℝ E - 1) x r G =
        perimeter volume ⟨G, hG⟩ ((fun y ↦ x + r • y) ⁻¹' s) := by
  obtain ⟨R, hR, hGR⟩ := hGb.subset_ball_lt 0 0
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x (reducedBoundary_subset hx)
  filter_upwards [Ioo_mem_nhdsGT (div_pos hε hR)] with r ⟨hr, hrε⟩
  have hrR : ball x (r * R) ⊆ Ω := (ball_subset_ball ((lt_div_iff₀ hR).1 hrε).le).trans hεΩ
  -- The blow-up factor `r ^ (1 - n)` cancels the factor `r ^ (n - 1)` of the rescaled identity.
  have hcancel : (ENNReal.ofReal r)⁻¹ ^ (finrank ℝ E - 1) *
      ENNReal.ofReal (r ^ (finrank ℝ E - 1)) = 1 := by
    rw [ENNReal.ofReal_pow hr.le, ← mul_pow, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top, one_pow]
  have h := variationMeasure_preimage_eq_mul_perimeter hx hr hrR (V := ⟨G, hG⟩) hGR
  rw [Opens.coe_mk] at h
  rw [Measure.blowUp_apply hG.measurableSet,
    Measure.map_apply measurable_subtypeVal (hG.measurableSet.preimage (by fun_prop)), h,
    ← mul_assoc, hcancel, one_mul]

/-- **Lower bound for the blow-ups of the perimeter measure.** In dimension `n ≥ 2`, at a point `x`
of the reduced boundary with outer normal `ν`, every bounded open set `G` satisfies
`Hⁿ⁻¹(G ∩ ν^⊥) ≤ liminf_{r → 0⁺} r^(1-n) |Dχ_s|(x + r G)`, by lower semicontinuity of the
perimeter along the blow-ups. -/
private theorem le_liminf_blowUp_map_variationMeasure (hn : 2 ≤ finrank ℝ E)
    (hx : x ∈ reducedBoundary volume Ω s) {G : Set E} (hG : IsOpen G)
    (hGb : Bornology.IsBounded G) :
    μHE[finrank ℝ E - 1].restrict ((ℝ ∙ outerNormal volume Ω s x)ᗮ : Set E) G ≤
      liminf (fun r ↦ ((variationMeasure volume Ω (s.indicator 1)).map ((↑) : Ω → E)).blowUp
        (finrank ℝ E - 1) x r G) (𝓝[>] 0) := by
  rw [liminf_congr (eventually_blowUp_map_variationMeasure_apply_eq_perimeter hx hG hGb)]
  refine le_of_eq_of_le ?_ (perimeter_setOf_inner_lt_le_liminf hn hx (V := ⟨G, hG⟩) hGb)
  rw [perimeter_setOf_inner_lt (norm_outerNormal hx), Measure.restrict_apply hG.measurableSet]
  congr 1
  ext y
  simp [Submodule.mem_orthogonal_singleton_iff_inner_left]

/-- **Upper bound for the blow-ups of the perimeter measure.** In dimension `n ≥ 2`, at a point `x`
of the reduced boundary, the blow-ups `r^(1-n) |Dχ_s|(x + r B)` of a ball `B = ball 0 R` have limit
superior as `r → 0⁺` at most the volume of the closed ball of radius `R` in `ℝ^(n-1)`, by the
density of the perimeter measure at `x`. -/
private theorem limsup_blowUp_map_variationMeasure_ball_le (hn : 2 ≤ finrank ℝ E)
    (hx : x ∈ reducedBoundary volume Ω s) {R : ℝ} (hR : 0 < R) :
    limsup (fun r ↦ ((variationMeasure volume Ω (s.indicator 1)).map ((↑) : Ω → E)).blowUp
        (finrank ℝ E - 1) x r (ball 0 R)) (𝓝[>] 0) ≤
      volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) R) := by
  have h0 : Tendsto (fun r : ℝ ↦ r * R) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const R
  have hρ : Tendsto (fun r : ℝ ↦ r * R) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h0.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ mul_pos hr hR)
  -- The density ratios at the radii `r R` tend to one.
  have hlim := ENNReal.Tendsto.mul_const
    ((tendsto_variationMeasure_closedBall_div_volume_closedBall hn hx).comp hρ)
    (.inr (measure_closedBall_lt_top (μ := volume)
      (x := (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1)))) (r := R)).ne)
  rw [one_mul] at hlim
  refine (limsup_le_limsup (Eventually.of_forall fun r ↦ measure_mono ball_subset_closedBall)).trans
    (le_of_eq ((hlim.congr' ?_).limsup_eq))
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  set V := volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) R) with hV
  set M := variationMeasure volume Ω (s.indicator 1) (((↑) : Ω → E) ⁻¹' closedBall x (r * R))
  set a := ENNReal.ofReal r ^ (finrank ℝ E - 1)
  have ha : a ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hr).ne'
  have ha' : a ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  -- Scaling the radius by `r` multiplies the volume of a ball in `ℝ^(n-1)` by `r ^ (n - 1)`.
  have hvol : volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) (r * R)) =
      a * V := by
    rw [Measure.addHaar_closedBall _ _ (mul_pos hr hR).le, hV, Measure.addHaar_closedBall _ _ hR.le,
      finrank_euclideanSpace_fin, mul_pow, ENNReal.ofReal_mul (pow_nonneg hr.le _),
      ENNReal.ofReal_pow hr.le, mul_assoc]
  -- The blow-up mass of `closedBall 0 R` is the density ratio at `r R` times `V`.
  rw [Function.comp_apply, hvol]
  calc M / (a * V) * V = a⁻¹ * M * (V⁻¹ * V) := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inl ha) (.inl ha')]
        ring
    _ = a⁻¹ * M := by
        rw [ENNReal.inv_mul_cancel (measure_closedBall_pos _ _ hR).ne'
          measure_closedBall_lt_top.ne, mul_one]
    _ = _ := by
        rw [Measure.blowUp_apply_closedBall hr,
          Measure.map_apply measurable_subtypeVal measurableSet_closedBall, ENNReal.inv_pow]

/-- The approximate tangent space of the perimeter measure in dimension `n ≥ 2`, by lower
semicontinuity of the perimeter on open sets and the density of the perimeter measure on balls. -/
private theorem hasApproxTangentSpace_map_variationMeasure_of_two_le_finrank (hn : 2 ≤ finrank ℝ E)
    (hx : x ∈ reducedBoundary volume Ω s) :
    ((variationMeasure volume Ω (s.indicator 1)).map ((↑) : Ω → E)).HasApproxTangentSpace x
      (ℝ ∙ outerNormal volume Ω s x)ᗮ 1 := by
  set T := (ℝ ∙ outerNormal volume Ω s x)ᗮ
  have hν : outerNormal volume Ω s x ≠ 0 := norm_ne_zero_iff.mp
    ((norm_outerNormal hx).trans_ne one_ne_zero)
  have hk : finrank ℝ T = finrank ℝ E - 1 :=
    Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hν
  refine ⟨one_ne_zero, fun f ↦ ?_⟩
  rw [NNReal.coe_one, one_mul]
  obtain ⟨R, hR, hfR⟩ := f.hasCompactSupport.isCompact.isBounded.subset_ball_lt 0 0
  refine Measure.tendsto_integral_of_forall_isOpen_le_liminf_of_support_subset isOpen_ball
    measure_ball_lt_top.ne (fun G hG hGR ↦ ?_) ?_ f.toBoundedContinuousFunction
    ((subset_tsupport f).trans hfR)
  · rw [hk]
    exact le_liminf_blowUp_map_variationMeasure hn hx hG (isBounded_ball.subset hGR)
  · calc _ ≤ μHE[finrank ℝ T].restrict (T : Set E) (closedBall 0 R) := by
          rw [Submodule.euclideanHausdorffMeasure_restrict_apply_closedBall T.zero_mem, hk]
          exact limsup_blowUp_map_variationMeasure_ball_le hn hx hR
      _ ≤ _ := by
          rw [← ball_union_sphere]
          refine (measure_union_le _ _).trans ?_
          rw [Submodule.euclideanHausdorffMeasure_restrict_apply_sphere T.zero_mem hR.ne',
            add_zero]

/-- The approximate tangent space of the perimeter measure in dimension one: near `x` the perimeter
measure is the Dirac mass at `x`, which is counting measure on the point `{x}`. -/
private theorem hasApproxTangentSpace_map_variationMeasure_of_finrank_eq_one
    (hn : finrank ℝ E = 1) (hx : x ∈ reducedBoundary volume Ω s) :
    ((variationMeasure volume Ω (s.indicator 1)).map ((↑) : Ω → E)).HasApproxTangentSpace x
      (ℝ ∙ outerNormal volume Ω s x)ᗮ 1 := by
  have hs := nullMeasurableSet_restrict_of_mem_reducedBoundary hx
  obtain ⟨-, hfin⟩ := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx
  simp only [← perimeter_def] at hfin
  obtain ⟨ρ, hρ, -, hF⟩ :=
    exists_ball_essentialBoundary_inter_subset_of_finrank_eq_one hn hs hfin
      (reducedBoundary_subset hx)
  have hν : outerNormal volume Ω s x ≠ 0 := norm_ne_zero_iff.mp
    ((norm_outerNormal hx).trans_ne one_ne_zero)
  -- The perimeter measure is `H⁰` on the reduced boundary, which meets `ball x ρ` only in `x`.
  have hM : (variationMeasure volume Ω (s.indicator 1)).map ((↑) : Ω → E) =
      μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s) := by
    ext A hA
    rw [Measure.map_apply measurable_subtypeVal hA, restrict_reducedBoundary_apply hA]
  have hRx : ball x ρ ∩ reducedBoundary volume Ω s = {x} :=
    Subset.antisymm (fun y hy ↦ hF ⟨reducedBoundary_subset_essentialBoundary_of_finrank_le_one
      hn.le hy.2, hy.1⟩) (singleton_subset_iff.2 ⟨mem_ball_self hρ, hx⟩)
  -- The normal hyperplane is the zero subspace, the direction of the point `{x}`.
  have hk : finrank ℝ (ℝ ∙ outerNormal volume Ω s x)ᗮ = finrank ℝ E - 1 :=
    Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hν
  have hT : (ℝ ∙ outerNormal volume Ω s x)ᗮ = (affineSpan ℝ {x}).direction := by
    rw [direction_affineSpan, vectorSpan_singleton]
    exact Submodule.finrank_eq_zero.1 (by rw [hk, hn])
  -- Near `x` the reduced boundary is the point `{x}`.
  have hball : (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)).restrict (ball x ρ) =
      (μHE[finrank ℝ E - 1].restrict ({x} : Set E)).restrict (ball x ρ) := by
    rw [Measure.restrict_restrict measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      hRx, inter_eq_right.2 (singleton_subset_iff.2 (mem_ball_self hρ))]
  rw [hT, Measure.hasApproxTangentSpace_congr_restrict (ball_mem_nhds x hρ) (ν := (1 : ℝ≥0) •
    μHE[finrank ℝ (affineSpan ℝ {x}).direction].restrict (affineSpan ℝ {x} : Set E))]
  · exact AffineSubspace.hasApproxTangentSpace_smul_euclideanHausdorffMeasure_restrict
      (mem_affineSpan ℝ (mem_singleton x)) one_ne_zero
  · rw [hM, one_smul, ← hT, hk, AffineSubspace.affineSpan_singleton, AffineSubspace.coe_singleton,
      hball]

/-- **Weak convergence of the blow-ups of the perimeter measure.** Let `E` carry Lebesgue measure,
and let `x` be a point of the reduced boundary of `s` in `Ω`, with outer normal `ν = ν_s x`. The
perimeter measure `|Dχ_s|`, viewed on the ambient space, has approximate tangent space `ν^⊥` with
multiplicity one at `x`: for every compactly supported continuous `φ`, with `n = dim E`,

`r^(1-n) ∫ φ((y - x) / r) d|Dχ_s|(y) → ∫_{ν^⊥} φ dHⁿ⁻¹`     as `r → 0⁺`.

That is, the rescaled perimeter measures of the blow-ups `(s - x) / r` converge vaguely to `Hⁿ⁻¹`
on the hyperplane `ν^⊥`, the perimeter measure of the limiting half-space `{y | ⟪y, ν⟫ < 0}`. In
dimension one the limit is the Dirac mass at the origin. By De Giorgi's theorem `|Dχ_s|` is `Hⁿ⁻¹`
restricted to the reduced boundary (`TauCeti.variationMeasure_eq_comap_restrict_reducedBoundary`).
-/
theorem hasApproxTangentSpace_map_variationMeasure (hx : x ∈ reducedBoundary volume Ω s) :
    ((variationMeasure volume Ω (s.indicator 1)).map ((↑) : Ω → E)).HasApproxTangentSpace x
      (ℝ ∙ outerNormal volume Ω s x)ᗮ 1 := by
  rcases lt_or_ge 1 (finrank ℝ E) with hn | hn
  · exact hasApproxTangentSpace_map_variationMeasure_of_two_le_finrank hn hx
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with hn | hn
  · simp [reducedBoundary_eq_empty_of_finrank_eq_zero hn] at hx
  · exact hasApproxTangentSpace_map_variationMeasure_of_finrank_eq_one hn hx

end TauCeti
