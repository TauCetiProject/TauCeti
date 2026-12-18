/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.LevelSurface
import TauCeti.Analysis.BoundedVariation.RelativeIsoperimetric
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Covering.EssentialBoundary.LevelSet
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
  (`HasFDerivAt.tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_inter`).
* *The normal.* By the blow-up theorem, at a point `x` of the reduced boundary the same blow-ups
  converge to `{y | ⟪y, ν⟫ < 0}`, where `ν` is the outer normal. A half-space through the origin
  determines its unit normal, so `ν = -∇u(x) / ‖∇u(x)‖` (`HasGradientAt.outerNormal_setOf_lt`).
* *Every level point.* The reduced boundary lies in the level set, and the perimeter measure is
  concentrated on it, so the polar density of `Dχ` is the continuous field `∇u / ‖∇u‖` almost
  everywhere for the perimeter measure. The superlevel set has locally finite perimeter
  (`ContDiffOn.forall_isCompact_exists_totalVariationOn_indicator_setOf_lt_ne_top`). At a level
  point `x`, both `{u > t}` and its complement charge every ball around `x`, so by the Poincaré
  inequality
  (`TauCeti.perimeter_ball_ne_zero_of_measure_inter_ne_zero_of_measure_sdiff_ne_zero`) the
  perimeter measure charges every small closed ball around `x`. The averages of the polar
  density over these balls are averages of a field continuous at `x`, so they converge to the
  unit vector `∇u(x) / ‖∇u(x)‖` (`TauCeti.tendsto_setAverage_polarDensity_of_ae_eq`), and `x` is
  in the reduced boundary.

## Main results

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

/-- **The reduced boundary of a regular superlevel set is the level set.** In dimension `n ≥ 2`,
if `u` is `C¹` on an open set `Ω` and `t` is a regular level of `u` on `Ω`, so that `u` has
nonzero derivative at every point of `Ω` where `u = t`, then the reduced boundary of `{u > t}` in
`Ω` is `{u = t} ∩ Ω`. -/
theorem reducedBoundary_setOf_lt (hn : 2 ≤ finrank ℝ E) (hu : ContDiffOn ℝ 1 u Ω)
    (hreg : ∀ x ∈ Ω, u x = t → fderiv ℝ u x ≠ 0) :
    reducedBoundary volume Ω {x | t < u x} = {x | u x = t} ∩ Ω := by
  refine Subset.antisymm hu.continuousOn.reducedBoundary_setOf_lt_subset fun x ⟨hxt, hxΩ⟩ => ?_
  set s := {y | t < u y}
  have hloc := hu.continuousOn.locallyIntegrableOn_indicator_setOf_lt (μ := volume) Ω.isOpen t
  have hfin := hu.forall_isCompact_exists_totalVariationOn_indicator_setOf_lt_ne_top hreg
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
  -- `x` is an essential boundary point of `s`, so `s` and its complement charge every ball
  -- around `x`; by the Poincaré inequality the perimeter measure charges every small closed ball
  -- around `x`.
  have hx : x ∈ essentialBoundary volume s :=
    ((hu.continuousOn.essentialBoundary_setOf_lt_inter_eq_of_fderiv_ne_zero (μ := volume)
      Ω.isOpen hreg).ge ⟨hxt, hxΩ⟩).1
  have hpos : ∀ᶠ ρ in 𝓝[>] 0, V (((↑) : Ω → E) ⁻¹' closedBall x ρ) ≠ 0 := by
    obtain ⟨η, hη, hηΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
    filter_upwards [Ioo_mem_nhdsGT hη] with ρ hρ h0
    have hρΩ := (ball_subset_ball hρ.2.le).trans hηΩ
    refine perimeter_ball_ne_zero_of_measure_inter_ne_zero_of_measure_sdiff_ne_zero
      ((aemeasurable_indicator_const_iff (1 : ℝ)).1
        (hloc.mono_set hρΩ).aestronglyMeasurable.aemeasurable)
      (fun h => (mem_essentialBoundary.1 hx).2
        (subset_essentialExterior_of_measure_inter_eq_zero isOpen_ball h (mem_ball_self hρ.1)))
      (fun h => (mem_essentialBoundary.1 hx).1
        (subset_essentialInterior_of_measure_sdiff_eq_zero isOpen_ball h (mem_ball_self hρ.1)))
      (nonpos_iff_eq_zero.1
        ((perimeter_ball_le_variationMeasure_closedBall hloc hfin hρΩ).trans_eq h0))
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
