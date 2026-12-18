/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.LevelSurface
import TauCeti.Analysis.BoundedVariation.LowerDensityEstimates
import TauCeti.Analysis.BoundedVariation.Poincare
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.MeasureTheory.LevelSet
import TauCeti.MeasureTheory.Covering.EssentialBoundary.LevelSet
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace

/-!
# The reduced boundary of a regular superlevel set

Let `u` be a real function of class `C¹` on an open set `Ω` of a finite-dimensional real inner
product space `E` of dimension `n ≥ 2`, and let `t` be a regular level of `u` on `Ω`: `u` has
nonzero derivative at every point of `Ω` where `u = t`. Then the reduced boundary of the
superlevel set `{u > t}` in `Ω` is the whole level set `{u = t} ∩ Ω`
(`ContDiffOn.reducedBoundary_setOf_lt`), and its outer normal there is `-∇u / ‖∇u‖`
(`ContDiffOn.outerNormal_setOf_lt`). Together with
`ContDiffOn.perimeter_setOf_lt_eq_euclideanHausdorffMeasure` this is the description of a
regular superlevel set as a set with `C¹` boundary in `Ω`.

The proof has three steps.

* *Blow-ups.* If `u` has a nonzero derivative `L` at `x`, the blow-ups
  `(fun y => x + r • y) ⁻¹' {y | u x < u y}` converge locally in measure, as `r → 0⁺`, to the
  half-space `{y | 0 < L y}`
  (`HasFDerivAt.tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_inter`): on a compact set
  the symmetric difference lies, for small `r`, in a thin slab around the kernel of `L`, which
  is null.
* *The normal.* By the blow-up theorem, at a point `x` of the reduced boundary the same blow-ups
  converge to `{y | ⟪y, ν⟫ < 0}`, where `ν` is the outer normal. A half-space through the origin
  determines its unit normal, so `ν = -∇u(x) / ‖∇u(x)‖` (`HasGradientAt.outerNormal_setOf_lt`).
* *Every level point.* The reduced boundary lies in the level set, and the perimeter measure is
  concentrated on it, so the polar density of `Dχ` is the continuous field `∇u / ‖∇u‖` almost
  everywhere for the perimeter measure. The superlevel set has locally finite perimeter, since
  its perimeter in an open set is the surface measure of the level set there. At a level point
  `x`, both `{u > t}` and its complement charge every ball around `x`, so by the Poincaré
  inequality the perimeter measure charges every closed ball around `x`. The averages of the polar
  density over these balls are averages of a field continuous at `x`, so they converge to the
  unit vector `∇u(x) / ‖∇u(x)‖` (`TauCeti.tendsto_setAverage_polarDensity_of_ae_eq`), and `x` is
  in the reduced boundary.

## Main results

* `HasFDerivAt.tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_inter`: blow-ups of a superlevel
  set at a point of nonzero derivative converge to a half-space.
* `HasGradientAt.outerNormal_setOf_lt`: at a point of the reduced boundary of `{y | u x < u y}`
  where `u` has nonzero gradient `g`, the outer normal is `-g / ‖g‖`.
* `ContinuousOn.reducedBoundary_setOf_lt_subset`: for `u` continuous on `Ω`, the reduced boundary
  of `{u > t}` in `Ω` lies in the level set.
* `ContDiffOn.reducedBoundary_setOf_lt`: at a regular level of a `C¹` function, the reduced
  boundary of `{u > t}` in `Ω` is `{u = t} ∩ Ω`.
* `ContDiffOn.outerNormal_setOf_lt`: its outer normal there is `-∇u / ‖∇u‖`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Proc. Centre Math. Anal. 3, 1983, §14 (sets
  whose boundary is a `C¹` hypersurface, with the inner normal).
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Chapter 15.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set Filter TopologicalSpace InnerProductSpace TauCeti
open scoped ENNReal Topology RealInnerProductSpace Gradient symmDiff

section Blowup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ}
  {L : E →L[ℝ] ℝ} {x : E}

/-- The slabs `{y ∈ closedBall 0 R | |L y| ≤ δ}` around the kernel of a nonzero linear form have
measure tending to zero as `δ → 0⁺`. -/
private theorem tendsto_measure_closedBall_inter_abs_le (hL : L ≠ 0) (R : ℝ) :
    Tendsto (fun δ : ℝ => μ (closedBall (0 : E) R ∩ {y | |L y| ≤ δ})) (𝓝[>] 0) (𝓝 0) := by
  have hker : LinearMap.ker (L : E →ₗ[ℝ] ℝ) ≠ ⊤ := fun h =>
    hL (ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.1 h))
  have hlim := tendsto_measure_biInter_gt (μ := μ) (a := (0 : ℝ))
    (s := fun δ => closedBall (0 : E) R ∩ {y | |L y| ≤ δ})
    (fun δ _ => (isClosed_closedBall.inter
      (isClosed_le (continuous_abs.comp L.continuous) continuous_const)).nullMeasurableSet)
    (fun i j _ hij => inter_subset_inter_right _ fun y hy => le_trans hy hij)
    ⟨1, one_pos, ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne⟩
  -- The intersection of the slabs lies in the kernel, which is null.
  have hnull : μ (⋂ δ > (0 : ℝ), closedBall (0 : E) R ∩ {y | |L y| ≤ δ}) = 0 := by
    refine measure_mono_null (fun y hy => ?_) (Measure.addHaar_submodule μ _ hker)
    simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq] at hy
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => by simpa using (hy ε hε).2)
  rw [hnull] at hlim
  exact hlim

/-- **Blow-ups of a superlevel set at a regular point.** Against an additive Haar measure, if `u`
has a nonzero derivative `L` at `x`, the blow-ups `(fun y => x + r • y) ⁻¹' {y | u x < u y}`
converge locally in measure, as `r → 0⁺`, to the half-space `{y | 0 < L y}`: for every compact
set `K`, the measure of their symmetric difference inside `K` tends to zero. -/
theorem HasFDerivAt.tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_inter
    (hu : HasFDerivAt u L x) (hL : L ≠ 0) {K : Set E} (hK : IsCompact K) :
    Tendsto (fun r : ℝ =>
      μ ((((fun y => x + r • y) ⁻¹' {y | u x < u y}) ∆ {y | 0 < L y}) ∩ K)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- A slab of measure at most `ε`.
  obtain ⟨δ, hδε, hδ⟩ := ((ENNReal.tendsto_nhds_zero.1
    (tendsto_measure_closedBall_inter_abs_le (μ := μ) hL R) ε hε).and
    self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ
  -- Near `x`, `u` agrees with its linearization up to an error `δ / (|R| + 1) • ‖h‖`.
  have hR : 0 < |R| + 1 := by positivity
  obtain ⟨η, hη, hηu⟩ := Metric.eventually_nhds_iff.1
    ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hu).def (div_pos hδ hR))
  filter_upwards [Ioo_mem_nhdsGT (div_pos hη hR)] with r hr
  refine (measure_mono fun y hy => ?_).trans hδε
  have hyR : ‖y‖ ≤ |R| := (mem_closedBall_zero_iff.1 (hKR hy.2)).trans (le_abs_self R)
  have hry : ‖r • y‖ < η := by
    rw [norm_smul, Real.norm_of_nonneg hr.1.le]
    calc r * ‖y‖ ≤ r * |R| := by gcongr; exact hr.1.le
      _ < η / (|R| + 1) * (|R| + 1) := by
        nlinarith [hr.1, hr.2, abs_nonneg R]
      _ = η := div_mul_cancel₀ η hR.ne'
  have hlin := hηu (by simpa using hry)
  rw [Real.norm_eq_abs, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.1.le] at hlin
  -- The linearization error at `r • y` is less than `r δ`.
  have herr : |u (x + r • y) - u x - r * L y| < r * δ := by
    calc |u (x + r • y) - u x - r * L y| ≤ δ / (|R| + 1) * (r * ‖y‖) := hlin
      _ ≤ δ / (|R| + 1) * (r * |R|) := by gcongr; exact hr.1.le
      _ < r * δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hR]
        nlinarith [hr.1, hδ, abs_nonneg R]
  rw [abs_lt] at herr
  refine ⟨hKR hy.2, ?_⟩
  simp only [mem_ofPred_eq]
  rw [abs_le]
  rcases hy.1 with ⟨hys, hyH⟩ | ⟨hyH, hys⟩
  · simp only [mem_preimage, mem_ofPred_eq, not_lt] at hys hyH
    exact ⟨by nlinarith [hr.1], by linarith⟩
  · simp only [mem_preimage, mem_ofPred_eq, not_lt] at hys hyH
    exact ⟨by linarith, by nlinarith [hr.1]⟩

end Blowup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ}
  {Ω : Opens E} {t : ℝ} {g x : E}

/-- **The outer normal at a regular point.** Let `E` have dimension `n ≥ 2` and let `μ` be an
additive Haar measure. If `u` has a nonzero gradient `g` at a point `x` of the reduced boundary of
`{y | u x < u y}` in `Ω`, then the outer normal there is `-g / ‖g‖`. -/
theorem HasGradientAt.outerNormal_setOf_lt (hn : 2 ≤ finrank ℝ E) (hu : HasGradientAt u g x)
    (hg : g ≠ 0) (hx : x ∈ reducedBoundary μ Ω {y | u x < u y}) :
    outerNormal μ Ω {y | u x < u y} x = -(‖g‖⁻¹ • g) := by
  have hL : toDual ℝ E g ≠ 0 := by simpa using hg
  have hH : {y : E | 0 < toDual ℝ E g y} = {y | ⟪y, -(‖g‖⁻¹ • g)⟫ < 0} := by
    ext y
    simp only [mem_ofPred_eq, toDual_apply_apply, inner_neg_right, inner_smul_right,
      real_inner_comm g y, neg_lt_zero]
    exact (mul_pos_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 hg))).symm
  have hconv (K : Set E) (hK : IsCompact K) : Tendsto (fun r : ℝ =>
      μ ((((fun y => x + r • y) ⁻¹' {y | u x < u y}) ∆ {y | ⟪y, -(‖g‖⁻¹ • g)⟫ < 0}) ∩ K))
      (𝓝[>] 0) (𝓝 0) := by
    rw [← hH]
    exact HasFDerivAt.tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_inter
      (hasGradientAt_iff_hasFDerivAt.1 hu) hL hK
  have hae := ae_eq_setOf_inner_lt_of_tendsto_measure_symmDiff_inter (r := fun r : ℝ => r) hn hx
    tendsto_id (measurableSet_lt (by fun_prop) measurable_const).nullMeasurableSet hconv
  have hunit : ‖-(‖g‖⁻¹ • g)‖ = 1 := by
    rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hg)]
  exact ((setOf_inner_lt_zero_ae_eq_iff hunit (norm_outerNormal hx)).1 hae).symm

/-- **The reduced boundary of a superlevel set lies in the level set.** If `u` is continuous on
`Ω`, the reduced boundary of `{u > t}` in `Ω` lies in `{u = t} ∩ Ω`. -/
theorem ContinuousOn.reducedBoundary_setOf_lt_subset (hu : ContinuousOn u Ω) :
    reducedBoundary μ Ω {x | t < u x} ⊆ {x | u x = t} ∩ Ω := by
  intro x hx
  have hxΩ := reducedBoundary_subset hx
  have hcont := hu.continuousAt (Ω.isOpen.mem_nhds hxΩ)
  have hfr := reducedBoundary_subset_frontier hx
  refine ⟨?_, hxΩ⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- Below the level, a neighbourhood of `x` misses the superlevel set.
    obtain ⟨y, hys, hyt⟩ := ((mem_closure_iff_frequently.1 hfr.1).and_eventually
      (hcont.eventually (gt_mem_nhds hlt))).exists
    exact lt_asymm hys hyt
  · -- Above the level, a neighbourhood of `x` lies in the superlevel set.
    exact hfr.2 (mem_interior_iff_mem_nhds.2 (hcont.eventually (lt_mem_nhds hgt)))

namespace ContDiffOn

/-- A regular superlevel set of a `C¹` function has locally finite perimeter in `Ω`: its perimeter
in an open set with compact closure in `Ω` is the surface measure of the level set there. -/
private theorem forall_isCompact_exists_totalVariationOn_indicator_setOf_lt_ne_top
    (hn : 2 ≤ finrank ℝ E) (hu : ContDiffOn ℝ 1 u Ω)
    (hreg : ∀ x ∈ Ω, u x = t → fderiv ℝ u x ≠ 0) (K : Set E) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : ∃ U : Opens E, K ⊆ (U : Set E) ∧
      totalVariationOn volume U ({x | t < u x}.indicator 1) ≠ ∞ := by
  obtain ⟨V, hVo, hKV, hVΩ, hV⟩ := exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  refine ⟨⟨V, hVo⟩, hKV, ?_⟩
  rw [← perimeter_def, perimeter_setOf_lt_eq_euclideanHausdorffMeasure (Ω := ⟨V, hVo⟩) hn
    (hu.mono (subset_closure.trans hVΩ)) fun y hy => hreg y (hVΩ (subset_closure hy))]
  exact ne_top_of_le_ne_top (hu.euclideanHausdorffMeasure_setOf_eq_inter_ne_top Ω.isOpen hreg hV
    hVΩ) (measure_mono (inter_subset_inter_right _ subset_closure))

/-- The indicator of a superlevel set of a function continuous on `Ω` is locally integrable on
`Ω`. -/
private theorem locallyIntegrableOn_indicator_setOf_lt (hu : ContinuousOn u Ω) :
    LocallyIntegrableOn ({x | t < u x}.indicator (1 : E → ℝ)) Ω volume := by
  have hs : NullMeasurableSet ({x | t < u x} ∩ Ω) volume := by
    have : {x | t < u x} ∩ (Ω : Set E) = (Ω : Set E) ∩ u ⁻¹' Ioi t := by
      ext
      simp [and_comm]
    rw [this]
    exact (hu.isOpen_inter_preimage Ω.isOpen isOpen_Ioi).nullMeasurableSet
  exact locallyIntegrableOn_indicator_const
    ((nullMeasurableSet_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 hs) 1

/-- At a point of the reduced boundary of a regular superlevel set, the outer normal is
`-∇u / ‖∇u‖`. -/
private theorem outerNormal_eq_of_mem_reducedBoundary (hn : 2 ≤ finrank ℝ E)
    (hu : ContDiffOn ℝ 1 u Ω) (hreg : ∀ x ∈ Ω, u x = t → fderiv ℝ u x ≠ 0)
    (hx : x ∈ reducedBoundary μ Ω {y | t < u y}) :
    outerNormal μ Ω {y | t < u y} x = -(‖∇ u x‖⁻¹ • ∇ u x) := by
  obtain ⟨hxt, hxΩ⟩ := hu.continuousOn.reducedBoundary_setOf_lt_subset hx
  have hd := (hu.differentiableOn one_ne_zero x hxΩ).differentiableAt (Ω.isOpen.mem_nhds hxΩ)
  have hg : ∇ u x ≠ 0 := gradient_eq_zero_iff.not.2 (hreg x hxΩ hxt)
  subst hxt
  exact hd.hasGradientAt.outerNormal_setOf_lt hn hg hx

/-- Every closed ball around a point of a regular level, inside `Ω`, has positive perimeter
measure for the superlevel set: the superlevel set and its complement both charge the ball, so by
the Poincaré inequality the perimeter of the superlevel set in the ball is positive. -/
private theorem variationMeasure_closedBall_ne_zero (hu : ContinuousOn u Ω)
    (hreg : ∀ x ∈ Ω, u x = t → fderiv ℝ u x ≠ 0) (hxΩ : x ∈ Ω) (hxt : u x = t)
    (hloc : LocallyIntegrableOn ({y | t < u y}.indicator (1 : E → ℝ)) Ω volume)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U ({y | t < u y}.indicator 1) ≠ ∞)
    {ρ : ℝ} (hρ : 0 < ρ) (hρΩ : ball x ρ ⊆ Ω) :
    variationMeasure volume Ω ({y | t < u y}.indicator 1)
      (((↑) : Ω → E) ⁻¹' closedBall x ρ) ≠ 0 := by
  set s := {y | t < u y}
  -- `x` is an essential boundary point of `s`.
  have hx : x ∈ essentialBoundary volume s := by
    exact ((hu.essentialBoundary_setOf_lt_inter_eq_of_fderiv_ne_zero (μ := volume) Ω.isOpen
      hreg).ge ⟨hxt, hxΩ⟩).1
  have hin : volume (s ∩ ball x ρ) ≠ 0 := fun h =>
    (mem_essentialBoundary.1 hx).2 (subset_essentialExterior_of_measure_inter_eq_zero isOpen_ball h
      (mem_ball_self hρ))
  have hout : volume (ball x ρ \ s) ≠ 0 := fun h =>
    (mem_essentialBoundary.1 hx).1
      (subset_essentialInterior_of_measure_sdiff_eq_zero isOpen_ball h (mem_ball_self hρ))
  refine fun h0 => ?_
  have hP := (perimeter_ball_le_variationMeasure_closedBall hloc hfin hρΩ).trans_eq h0
  -- By the Poincaré inequality the indicator is almost everywhere constant on `ball x ρ`.
  have hae := ae_eq_setAverage_of_totalVariationOn_eq_zero (Ω := ⟨ball x ρ, isOpen_ball⟩)
    (S := ball x ρ) (μ := volume) (convex_ball x ρ) (hloc.mono_set hρΩ) subset_rfl
    (measure_ball_pos (volume : Measure E) x hρ).ne' measure_ball_lt_top.ne
    (by rw [← perimeter_def]; exact nonpos_iff_eq_zero.1 hP)
  rw [Opens.coe_mk, ae_restrict_iff' measurableSet_ball] at hae
  set c := ⨍ y in ball x ρ, s.indicator (1 : E → ℝ) y
  have hc (b : ℝ) (A : Set E) (hA : A ⊆ ball x ρ) (hAb : ∀ y ∈ A, s.indicator 1 y = b)
      (hA0 : volume A ≠ 0) : b = c := by
    by_contra hbc
    refine hA0 (measure_mono_null (fun y hy => ?_) (ae_iff.1 hae))
    simp only [mem_ofPred_eq, not_imp]
    exact ⟨hA hy, fun h => hbc ((hAb y hy).symm.trans h)⟩
  have h1 := hc 1 (s ∩ ball x ρ) inter_subset_right (fun y hy => by simp [hy.1]) hin
  have h0 := hc 0 (ball x ρ \ s) sdiff_subset (fun y hy => by simp [hy.2]) hout
  exact one_ne_zero (h1.trans h0.symm)

/-- **The reduced boundary of a regular superlevel set is the level set.** In dimension `n ≥ 2`,
if `u` is `C¹` on an open set `Ω` and `t` is a regular level of `u` on `Ω`, so that `u` has
nonzero derivative at every point of `Ω` where `u = t`, then the reduced boundary of `{u > t}` in
`Ω` is `{u = t} ∩ Ω`. -/
theorem reducedBoundary_setOf_lt (hn : 2 ≤ finrank ℝ E) (hu : ContDiffOn ℝ 1 u Ω)
    (hreg : ∀ x ∈ Ω, u x = t → fderiv ℝ u x ≠ 0) :
    reducedBoundary volume Ω {x | t < u x} = {x | u x = t} ∩ Ω := by
  refine Subset.antisymm hu.continuousOn.reducedBoundary_setOf_lt_subset fun x ⟨hxt, hxΩ⟩ => ?_
  set s := {y | t < u y}
  have hloc := locallyIntegrableOn_indicator_setOf_lt (t := t) hu.continuousOn
  have hfin := forall_isCompact_exists_totalVariationOn_indicator_setOf_lt_ne_top hn hu hreg
  set V := variationMeasure volume Ω (s.indicator 1)
  set N : E → E := fun y => ‖∇ u y‖⁻¹ • ∇ u y
  -- The polar density is `∇u / ‖∇u‖` almost everywhere for the perimeter measure.
  have hpol : ∀ᵐ y ∂V, polarDensity volume Ω (s.indicator 1) y = N y := by
    filter_upwards [ae_mem_reducedBoundary, ae_outerNormal_eq] with y hy h1
    rw [← neg_neg (polarDensity _ _ _ _), ← h1, outerNormal_eq_of_mem_reducedBoundary hn hu hreg hy,
      neg_neg]
  -- The field `∇u / ‖∇u‖` is continuous at `x`, with norm one there.
  have hg : ∇ u x ≠ 0 := gradient_eq_zero_iff.not.2 (hreg x hxΩ hxt)
  have hgc : ContinuousAt (∇ u) x :=
    ((hu.gradient_of_isOpen (m := 0) Ω.isOpen (by simp)).continuousOn).continuousAt
      (Ω.isOpen.mem_nhds hxΩ)
  have hN : ‖N x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hg)]
  -- The perimeter measure charges every small closed ball around `x`.
  have hpos : ∀ᶠ ρ in 𝓝[>] 0, variationMeasure volume Ω (s.indicator 1)
      (((↑) : Ω → E) ⁻¹' closedBall x ρ) ≠ 0 := by
    obtain ⟨η, hη, hηΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
    filter_upwards [Ioo_mem_nhdsGT hη] with ρ hρ
    exact variationMeasure_closedBall_ne_zero hu.continuousOn hreg hxΩ hxt hloc hfin hρ.1
      ((ball_subset_ball hρ.2.le).trans hηΩ)
  exact mem_reducedBoundary.2 ⟨hxΩ, N x, hN, tendsto_setAverage_polarDensity_of_ae_eq hxΩ hpol
    ((hgc.norm.inv₀ (norm_ne_zero_iff.2 hg)).smul hgc) hpos⟩

/-- **The outer normal of a regular superlevel set.** In dimension `n ≥ 2`, if `u` is `C¹` on an
open set `Ω` and `t` is a regular level of `u` on `Ω`, then at every point `x ∈ Ω` with `u x = t`
the outer normal of `{u > t}` in `Ω` is `-∇u(x) / ‖∇u(x)‖`. -/
theorem outerNormal_setOf_lt (hn : 2 ≤ finrank ℝ E) (hu : ContDiffOn ℝ 1 u Ω)
    (hreg : ∀ x ∈ Ω, u x = t → fderiv ℝ u x ≠ 0) (hxΩ : x ∈ Ω) (hxt : u x = t) :
    outerNormal volume Ω {y | t < u y} x = -(‖∇ u x‖⁻¹ • ∇ u x) :=
  outerNormal_eq_of_mem_reducedBoundary hn hu hreg
    ((reducedBoundary_setOf_lt hn hu hreg).ge ⟨hxt, hxΩ⟩)

end ContDiffOn

end
