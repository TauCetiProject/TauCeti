/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.EssentialBoundary
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterNormal
import TauCeti.Analysis.BoundedVariation.RelativeIsoperimetric
import TauCeti.Analysis.BoundedVariation.Slicing.Criterion
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Topology.Frontier

/-!
# Perimeter, reduced boundary and outer normal of regular superlevel sets

Let `u` be a real function of class `C¹` on an open set `Ω` of a finite-dimensional real inner
product space `E` of dimension `n`, and let `t` be a regular level of `u` on `Ω`: the derivative of
`u` vanishes at no point of `Ω ∩ {u = t}`. This file identifies the measure-theoretic boundary
quantities of the superlevel set `{u > t}` in `Ω` with the classical ones of the level surface
`{u = t}`:

* `TauCeti.hasDensityAt_setOf_lt_of_hasFDerivAt`: at a point `x` where `u` has a nonzero
  derivative, the superlevel set `{u > u x}` has density `1 / 2`, since its blow-ups converge to
  a half-space;
* `ContinuousOn.essentialBoundary_setOf_lt_inter_eq`: the essential boundary of `{u > t}` in `Ω`
  is `Ω ∩ {u = t}`, for `u` merely continuous on `Ω` with nonzero derivative on the level set;
* `ContDiffOn.euclideanHausdorffMeasure_inter_preimage_singleton_lt_top`: the level set has
  locally finite `Hⁿ⁻¹` measure in `Ω`, because near each of its points it is the graph of a
  Lipschitz function over the hyperplane orthogonal to the gradient;
* `ContDiffOn.perimeter_setOf_lt_eq_euclideanHausdorffMeasure`: in dimension `n ≥ 2`,
  `P({u > t}; Ω) = Hⁿ⁻¹(Ω ∩ {u = t})`, finite or infinite;
* `ContDiffOn.reducedBoundary_setOf_lt_eq`: in dimension `n ≥ 2`, the reduced boundary of
  `{u > t}` in `Ω` is exactly `Ω ∩ {u = t}`; for `u` merely continuous on `Ω` it lies in the level
  set (`ContinuousOn.reducedBoundary_setOf_lt_subset`);
* `TauCeti.outerNormal_setOf_lt_eq`: at each point of the reduced boundary where `u` has gradient
  `g ≠ 0`, the outer normal of `{u > t}` is `-g / ‖g‖`, pointing into the sublevel set.

The perimeter identity follows from Federer's description of the perimeter as `Hⁿ⁻¹` of the
essential boundary (`TauCeti.perimeter_eq_euclideanHausdorffMeasure_essentialBoundary_inter`),
once Federer's criterion
(`exists_perimeter_ne_top_of_euclideanHausdorffMeasure_essentialBoundary_inter_ne_top`) gives
`{u > t}` locally finite perimeter. The local finiteness of `Hⁿ⁻¹` on the level set needs no
implicit function theorem: where the derivative of `u` stays within half its norm of its value at
`x`, two points `z, z'` of one level set satisfy `‖z' - z‖ ≤ 2 ‖π (z' - z)‖` for the orthogonal
projection `π` onto the hyperplane orthogonal to `∇u(x)`, so the level set is a Lipschitz image of
a bounded part of that hyperplane. For the reduced boundary, the outer normal `-∇u / ‖∇u‖` at
almost every point of the perimeter measure makes the polar density agree almost everywhere with
the continuous field `∇u / ‖∇u‖`, whose averages converge at every point
(`TauCeti.tendsto_setAverage_polarDensity_of_ae_eq`); the relative isoperimetric inequality gives
every ball around a point of the level set positive perimeter measure.

The affine case is `TauCeti.perimeter_setOf_inner_lt`. Every level of a function locally Lipschitz
on `Ω` satisfies the perimeter identity for almost every `t`
(`LocallyLipschitzOn.ae_perimeter_setOf_lt_eq_euclideanHausdorffMeasure`); the regularity of the
level is what makes it hold at the given `t`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Proc. Centre Math. Anal. Austral. Nat. Univ.
  **3** (1983), §14.
-/

public section

open MeasureTheory Metric Module Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace Gradient symmDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {t : ℝ}

namespace TauCeti

/-! ### Density and essential boundary at regular points -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A frontier point of the superlevel set `{u > t}` at which `u` is continuous lies on the level
set `{u = t}`. -/
private theorem apply_eq_of_mem_frontier_setOf_lt {x : E} (hu : ContinuousAt u x)
    (hx : x ∈ frontier {y | t < u y}) : u x = t := by
  have h := eq_of_mem_frontier_of_mem_iff_le (D := {y | t < u y}ᶜ) (a := 0)
    (f := fun y => t - u y) (U := univ) isOpen_univ (fun y _ => by simp [sub_nonneg])
    (mem_univ x) (continuousAt_const.sub hu) (by rwa [frontier_compl])
  linarith

/-- **A superlevel set has density one half at a regular point.** Let `μ` be an additive Haar
measure. If `u` has a nonzero derivative at `x`, then the superlevel set `{y | u x < u y}` has
density `1 / 2` at `x`: its blow-ups at `x` converge to a half-space. -/
theorem hasDensityAt_setOf_lt_of_hasFDerivAt {μ : Measure E} [μ.IsAddHaarMeasure] {x : E}
    {L : E →L[ℝ] ℝ} (hu : HasFDerivAt u L x) (hL : L ≠ 0) :
    HasDensityAt μ {y | u x < u y} x (1 / 2) := by
  set g := (InnerProductSpace.toDual ℝ E).symm L
  have hg : -g ≠ 0 := neg_ne_zero.2 fun h => hL (by simpa [g] using h)
  have hH : {z : E | ⟪z, -g⟫ < 0} = {z | 0 < L z} := by
    ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, inner_neg_right, neg_lt_zero, real_inner_comm,
      InnerProductSpace.toDual_symm_apply]
  refine hasDensityAt_of_tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter hg ?_
  rw [hH]
  exact tendsto_measure_preimage_add_smul_symmDiff_setOf_pos_inter (hu.sub_const (u x))
    (sub_self _) hL (Eventually.of_forall fun z => by simp) (isCompact_closedBall 0 1)

end TauCeti

open TauCeti

/-- **The essential boundary of a regular superlevel set.** Let `μ` be an additive Haar measure,
let `u` be continuous on an open set `U`, and let `t` be a level at which `u` has a nonzero
derivative at every point of `U ∩ {u = t}`. In `U`, the essential boundary of the superlevel set
`{u > t}` is the level set: `∂ᵉ{u > t} ∩ U = U ∩ {u = t}`. -/
theorem ContinuousOn.essentialBoundary_setOf_lt_inter_eq {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hu : ContinuousOn u U) (hU : IsOpen U)
    (ht : ∀ x ∈ U, u x = t → fderiv ℝ u x ≠ 0) :
    essentialBoundary μ {x | t < u x} ∩ U = U ∩ u ⁻¹' {t} := by
  ext x
  refine ⟨fun ⟨hxs, hxU⟩ => ⟨hxU, ?_⟩, fun ⟨hxU, hxt⟩ => ⟨?_, hxU⟩⟩
  · -- `x` lies in the frontier of `{u > t}`, near which `u` is continuous.
    exact apply_eq_of_mem_frontier_setOf_lt (hu.continuousAt (hU.mem_nhds hxU))
      (essentialBoundary_subset_frontier hxs)
  · rw [mem_preimage, mem_singleton_iff] at hxt
    have hdiff : DifferentiableAt ℝ u x := by
      by_contra h
      exact ht x hxU hxt (fderiv_zero_of_not_differentiableAt h)
    have hd := hasDensityAt_setOf_lt_of_hasFDerivAt (μ := μ) hdiff.hasFDerivAt (ht x hxU hxt)
    rw [hxt] at hd
    rw [mem_essentialBoundary, mem_essentialInterior, mem_essentialExterior]
    exact ⟨fun h1 => (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top).ne' (h1.unique hd),
      fun h0 => (ENNReal.half_pos one_ne_zero).ne (h0.unique hd)⟩

/-! ### Level sets at regular values have locally finite `Hⁿ⁻¹` measure -/

namespace TauCeti

omit [MeasurableSpace E] [BorelSpace E] in
/-- Near a point `x` where the derivative of `u` is nonzero and stays within half its norm of its
value at `x`, the level sets of `u` are steep in the direction of the gradient: two points `z, z'`
of one level set satisfy `|⟪ν, z' - z⟫| ≤ ‖z' - z‖ / 2` for the unit vector
`ν = ∇u(x) / ‖∇u(x)‖`. -/
private theorem abs_inner_sub_le_of_apply_eq {x : E} {r : ℝ}
    (hu : ∀ y ∈ ball x r, DifferentiableAt ℝ u y)
    (hD : ∀ y ∈ ball x r, ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ ‖fderiv ℝ u x‖ / 2)
    (hx : fderiv ℝ u x ≠ 0) {z z' : E} (hz : z ∈ ball x r) (hz' : z' ∈ ball x r)
    (huz : u z = u z') :
    |⟪‖∇ u x‖⁻¹ • ∇ u x, z' - z⟫| ≤ ‖z' - z‖ / 2 := by
  have hg : ‖∇ u x‖ = ‖fderiv ℝ u x‖ := by simp [gradient]
  have hpos : 0 < ‖∇ u x‖ := hg ▸ norm_pos_iff.2 hx
  have h := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le' hu hD hz hz'
  rw [huz, sub_self, zero_sub, norm_neg, Real.norm_eq_abs] at h
  have hL : fderiv ℝ u x (z' - z) = ⟪∇ u x, z' - z⟫ := by simp [gradient]
  rw [real_inner_smul_left, abs_mul, abs_inv, abs_norm, ← hL, inv_mul_le_iff₀ hpos, hg]
  exact h.trans_eq (by ring)

/-- Near a point `x` where the derivative of `u` is nonzero and stays within half its norm of its
value at `x`, every level set of `u` has finite `Hⁿ⁻¹` measure: the orthogonal projection onto the
hyperplane orthogonal to `∇u(x)` maps it with a `2`-Lipschitz inverse onto a bounded part of that
hyperplane. -/
private theorem euclideanHausdorffMeasure_ball_inter_preimage_singleton_lt_top {x : E} {r : ℝ}
    (hu : ∀ y ∈ ball x r, DifferentiableAt ℝ u y)
    (hD : ∀ y ∈ ball x r, ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ ‖fderiv ℝ u x‖ / 2)
    (hx : fderiv ℝ u x ≠ 0) (t : ℝ) :
    μHE[finrank ℝ E - 1] (ball x r ∩ u ⁻¹' {t}) < ∞ := by
  set S := ball x r ∩ u ⁻¹' {t}
  set ν : E := ‖∇ u x‖⁻¹ • ∇ u x
  have hg0 : ∇ u x ≠ 0 := fun h => hx (by simpa [gradient] using h)
  have hν1 : ‖ν‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hg0)]
  -- The orthogonal projection `π` onto the hyperplane `ν^⊥`.
  set π : E → E := fun w => w - ⟪ν, w⟫ • ν
  have hπ (w w' : E) : π w - π w' = π (w - w') := by
    simp only [π, inner_sub_right, sub_smul]
    abel
  have hπν (w : E) : ⟪ν, π w⟫ = 0 := by
    simp [π, inner_sub_right, real_inner_smul_right, hν1]
  have hdecomp (w : E) : ‖w‖ ≤ |⟪ν, w⟫| + ‖π w‖ := by
    calc ‖w‖ = ‖⟪ν, w⟫ • ν + π w‖ := by simp [π]
      _ ≤ ‖⟪ν, w⟫ • ν‖ + ‖π w‖ := norm_add_le _ _
      _ = |⟪ν, w⟫| + ‖π w‖ := by rw [norm_smul, hν1, mul_one, Real.norm_eq_abs]
  -- On `S`, the projection `π` is injective with `2`-Lipschitz inverse.
  have hanti : AntilipschitzWith 2 (S.domRestrict π) := by
    refine AntilipschitzWith.of_le_mul_dist fun z z' => ?_
    have h := abs_inner_sub_le_of_apply_eq hu hD hx z'.property.1 z.property.1
      (z'.property.2.trans z.property.2.symm)
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, domRestrict_apply, domRestrict_apply, hπ,
      NNReal.coe_ofNat]
    linarith [hdecomp ((z : E) - z')]
  -- `π '' S` is a bounded part of the hyperplane `ν^⊥`, of dimension `n - 1`.
  set T : Submodule ℝ E := (ℝ ∙ ν)ᗮ
  have hT : finrank ℝ T = finrank ℝ E - 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ν)
    rw [finrank_span_singleton (norm_ne_zero_iff.1 (by rw [hν1]; exact one_ne_zero))] at h
    rw [← h, Nat.add_sub_cancel_left]
  have hπS : π '' S ⊆ closedBall (π x) (2 * r) ∩ T := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hπν z)⟩
    rw [mem_closedBall, dist_eq_norm, hπ]
    have hzx : ‖z - x‖ < r := mem_ball_iff_norm.1 hz.1
    have hinner : |⟪ν, z - x⟫| ≤ ‖z - x‖ := by
      simpa [hν1] using abs_real_inner_le_norm ν (z - x)
    calc ‖π (z - x)‖ ≤ ‖z - x‖ + ‖⟪ν, z - x⟫ • ν‖ := norm_sub_le _ _
      _ ≤ 2 * r := by
        rw [norm_smul, hν1, mul_one, Real.norm_eq_abs]
        linarith
  have hfin : μHE[finrank ℝ E - 1] (closedBall (π x) (2 * r) ∩ T) < ∞ := by
    rw [← hT, ← Measure.restrict_apply' T.isClosed_of_finiteDimensional.measurableSet]
    exact measure_closedBall_lt_top
  exact (hanti.le_euclideanHausdorffMeasure_image_of_domRestrict _).trans_lt
    (ENNReal.mul_lt_top (by simp) ((measure_mono hπS).trans_lt hfin))

end TauCeti

/-- **Level sets at a regular value have locally finite `Hⁿ⁻¹` measure.** Let `u` be `C¹` on an
open set `U` of an `n`-dimensional space, and let `t` be a level at which the derivative of `u`
vanishes at no point of `U ∩ {u = t}`. Then `Hⁿ⁻¹(K ∩ {u = t}) < ∞` for every compact `K ⊆ U`. -/
theorem ContDiffOn.euclideanHausdorffMeasure_inter_preimage_singleton_lt_top {U : Set E}
    (hu : ContDiffOn ℝ 1 u U) (hU : IsOpen U) (ht : ∀ x ∈ U, u x = t → fderiv ℝ u x ≠ 0)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    μHE[finrank ℝ E - 1] (K ∩ u ⁻¹' {t}) < ∞ := by
  have hKt : IsCompact (K ∩ u ⁻¹' {t}) := hK.of_isClosed_subset
    ((hu.continuousOn.mono hKU).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
    inter_subset_left
  refine hKt.measure_lt_top_of_nhdsWithin fun x hx => ?_
  have hxU := hKU hx.1
  have hL : 0 < ‖fderiv ℝ u x‖ / 2 := half_pos (norm_pos_iff.2 (ht x hxU hx.2))
  -- Near `x`, `u` is differentiable and its derivative stays within half its norm at `x`.
  have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    eventually_of_mem (hU.mem_nhds hxU) fun y hy =>
      (hu.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)
  have hD : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ ‖fderiv ℝ u x‖ / 2 :=
    (((hu.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hxU)).eventually
      (closedBall_mem_nhds _ hL)).mono fun y hy => by rwa [dist_eq_norm] at hy
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hdiff.and hD)
  have hsub : K ∩ u ⁻¹' {t} ∩ ball x r ⊆ ball x r ∩ u ⁻¹' {t} := fun z hz => ⟨hz.2, hz.1.2⟩
  exact ⟨K ∩ u ⁻¹' {t} ∩ ball x r, inter_mem_nhdsWithin _ (ball_mem_nhds x hr),
    (measure_mono hsub).trans_lt
      (euclideanHausdorffMeasure_ball_inter_preimage_singleton_lt_top (fun y hy => (hball y hy).1)
        (fun y hy => (hball y hy).2) (ht x hxU hx.2) t)⟩

/-! ### Perimeter, reduced boundary and outer normal -/

/-- **The reduced boundary of a superlevel set lies in the level set.** If `u` is continuous on
`Ω`, then the reduced boundary of `{u > t}` in `Ω` is contained in `Ω ∩ {u = t}`. -/
theorem ContinuousOn.reducedBoundary_setOf_lt_subset {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} (hu : ContinuousOn u Ω) :
    reducedBoundary μ Ω {x | t < u x} ⊆ (Ω : Set E) ∩ u ⁻¹' {t} := by
  intro x hx
  exact ⟨reducedBoundary_subset hx, apply_eq_of_mem_frontier_setOf_lt
    (hu.continuousAt (Ω.isOpen.mem_nhds (reducedBoundary_subset hx)))
    (reducedBoundary_subset_frontier hx)⟩

namespace TauCeti

/-- **The outer normal of a superlevel set.** Let `E` have dimension `n ≥ 2` and let `x` be a point
of the reduced boundary of `{u > t}` in `Ω` at which `u` has gradient `g ≠ 0`. Then the outer
normal of `{u > t}` at `x` is `-g / ‖g‖`, pointing into the sublevel set. -/
theorem outerNormal_setOf_lt_eq {μ : Measure E} [μ.IsAddHaarMeasure] (hn : 2 ≤ finrank ℝ E)
    {Ω : Opens E} {x g : E} (hx : x ∈ reducedBoundary μ Ω {y | t < u y})
    (hu : HasGradientAt u g x) (hg : g ≠ 0) :
    outerNormal μ Ω {y | t < u y} x = -‖g‖⁻¹ • g :=
  outerNormal_eq_neg_smul_of_hasGradientAt (μ := μ) hn hx (w := fun y => u y - t)
    (hu.sub_const t) hg (Eventually.of_forall fun z => by simp)

end TauCeti

namespace ContDiffOn

variable {Ω : Opens E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The superlevel set `{u > t}` cut by `Ω` is open when `u` is continuous on `Ω`. -/
private theorem isOpen_setOf_lt_inter (hu : ContinuousOn u Ω) :
    IsOpen ({x | t < u x} ∩ (Ω : Set E)) := by
  rw [inter_comm]
  exact hu.isOpen_inter_preimage Ω.isOpen isOpen_Ioi

/-- For `u` of class `C¹` on `Ω` and a regular level `t`, the essential boundary of `{u > t} ∩ Ω` in
`Ω` is the level set. -/
private theorem essentialBoundary_setOf_lt_inter_inter_eq (hu : ContDiffOn ℝ 1 u Ω)
    (ht : ∀ x ∈ Ω, u x = t → fderiv ℝ u x ≠ 0) :
    essentialBoundary volume ({x | t < u x} ∩ Ω) ∩ Ω = (Ω : Set E) ∩ u ⁻¹' {t} := by
  rw [← hu.continuousOn.essentialBoundary_setOf_lt_inter_eq (μ := volume) Ω.isOpen ht]
  ext x
  refine and_congr_left fun hx => ?_
  exact mem_essentialBoundary_inter_iff_of_mem_nhds (Ω.isOpen.mem_nhds hx)

/-- For `u` of class `C¹` on `Ω` and a regular level `t`, the superlevel set `{u > t}` cut by `Ω`
has locally finite perimeter in `Ω`, by Federer's criterion. -/
private theorem exists_totalVariationOn_indicator_setOf_lt_inter_ne_top
    (hu : ContDiffOn ℝ 1 u Ω) (ht : ∀ x ∈ Ω, u x = t → fderiv ℝ u x ≠ 0) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ U : Opens E, K ⊆ (U : Set E) ∧
      TauCeti.totalVariationOn volume U (({x | t < u x} ∩ Ω).indicator 1) ≠ ∞ := by
  have hs := isOpen_setOf_lt_inter hu.continuousOn (t := t)
  simp_rw [← TauCeti.perimeter_def]
  refine exists_perimeter_ne_top_of_euclideanHausdorffMeasure_essentialBoundary_inter_ne_top
    hs.measurableSet.nullMeasurableSet (fun K' hK' hK'Ω => ?_) hK hKΩ
  refine ne_top_of_le_ne_top
    (hu.euclideanHausdorffMeasure_inter_preimage_singleton_lt_top Ω.isOpen ht hK' hK'Ω).ne
    (measure_mono fun x ⟨hxs, hxK⟩ => ?_)
  have hx : x ∈ essentialBoundary volume ({x | t < u x} ∩ Ω) ∩ Ω := ⟨hxs, hK'Ω hxK⟩
  rw [essentialBoundary_setOf_lt_inter_inter_eq hu ht] at hx
  exact ⟨hxK, hx.2⟩

/-- **The perimeter of a regular superlevel set.** Let `E` have dimension `n ≥ 2`, let `u` be of
class `C¹` on an open set `Ω`, and let `t` be a level at which the derivative of `u` vanishes at no
point of `Ω ∩ {u = t}`. Then the perimeter of the superlevel set `{u > t}` in `Ω` is the
`(n - 1)`-dimensional Hausdorff measure of the level set in `Ω`,

`P({u > t}; Ω) = Hⁿ⁻¹(Ω ∩ {u = t})`,

finite or infinite. -/
theorem perimeter_setOf_lt_eq_euclideanHausdorffMeasure (hn : 2 ≤ finrank ℝ E)
    (hu : ContDiffOn ℝ 1 u Ω) (ht : ∀ x ∈ Ω, u x = t → fderiv ℝ u x ≠ 0) :
    TauCeti.perimeter volume Ω {x | t < u x} =
      μHE[finrank ℝ E - 1] ((Ω : Set E) ∩ u ⁻¹' {t}) := by
  have hs := isOpen_setOf_lt_inter hu.continuousOn (t := t)
  rw [TauCeti.perimeter_congr_of_inter_eq (t := {x | t < u x} ∩ Ω)
      (by rw [inter_assoc, inter_self]),
    TauCeti.perimeter_eq_euclideanHausdorffMeasure_essentialBoundary_inter hn
      (locallyIntegrableOn_indicator_const hs.measurableSet.nullMeasurableSet 1)
      (fun _ hK hKΩ => exists_totalVariationOn_indicator_setOf_lt_inter_ne_top hu ht hK hKΩ),
    essentialBoundary_setOf_lt_inter_inter_eq hu ht]

/-- For `u` of class `C¹` on `Ω` and a regular level `t`, the polar density of the derivative of the
indicator of `{u > t} ∩ Ω` is the unit normal field `∇u / ‖∇u‖` at almost every point of the
perimeter measure. -/
private theorem ae_polarDensity_indicator_setOf_lt_inter_eq (hn : 2 ≤ finrank ℝ E)
    (hu : ContDiffOn ℝ 1 u Ω) (ht : ∀ x ∈ Ω, u x = t → fderiv ℝ u x ≠ 0) :
    ∀ᵐ y ∂TauCeti.variationMeasure volume Ω (({x | t < u x} ∩ Ω).indicator 1),
      TauCeti.polarDensity volume Ω (({x | t < u x} ∩ Ω).indicator 1) y =
        ‖∇ u y‖⁻¹ • ∇ u y := by
  filter_upwards [TauCeti.ae_mem_reducedBoundary, TauCeti.ae_outerNormal_eq] with y hy hν
  have hyt := (hu.continuousOn.reducedBoundary_setOf_lt_subset
    (by rwa [← TauCeti.reducedBoundary_inter_opens])).2
  rw [mem_preimage, mem_singleton_iff] at hyt
  have hs : ∀ᶠ z in 𝓝 (y : E), z ∈ {x | t < u x} ∩ (Ω : Set E) ↔ 0 < u z - t := by
    filter_upwards [Ω.isOpen.mem_nhds y.property] with z hz
    simp [hz, sub_pos]
  have hg : ∇ u y ≠ 0 := fun h => ht y y.property hyt (by simpa [gradient] using h)
  have hdiff : DifferentiableAt ℝ u y :=
    (hu.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds y.property)
  rw [← neg_neg (TauCeti.polarDensity volume Ω _ y), ← hν,
    outerNormal_eq_neg_smul_of_hasGradientAt hn hy (hdiff.hasGradientAt.sub_const t) hg hs,
    neg_smul, neg_neg]

/-- For `u` of class `C¹` on `Ω` and a regular level `t`, every closed ball around a point of
`Ω ∩ {u = t}` has positive perimeter measure for `{u > t} ∩ Ω`: the set and its complement both
charge every ball around this essential boundary point, so the relative isoperimetric inequality
bounds the perimeter in the ball from below. -/
private theorem variationMeasure_indicator_setOf_lt_inter_closedBall_ne_zero
    (hn : 2 ≤ finrank ℝ E) (hu : ContDiffOn ℝ 1 u Ω) (ht : ∀ x ∈ Ω, u x = t → fderiv ℝ u x ≠ 0)
    {x : E} (hxΩ : x ∈ Ω) (hxt : u x = t) {r : ℝ} (hr : 0 < r) :
    TauCeti.variationMeasure volume Ω (({x | t < u x} ∩ Ω).indicator 1)
      (((↑) : Ω → E) ⁻¹' closedBall x r) ≠ 0 := by
  have hs' := isOpen_setOf_lt_inter hu.continuousOn (t := t)
  set s' := {x | t < u x} ∩ (Ω : Set E)
  have hxe : x ∈ essentialBoundary volume s' :=
    ((essentialBoundary_setOf_lt_inter_inter_eq hu ht).symm ▸ ⟨hxΩ, hxt⟩ :
      x ∈ essentialBoundary volume s' ∩ Ω).1
  intro h0
  obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
  have hρ' : 0 < min r ρ := lt_min hr hρ
  have h1 : volume (s' ∩ ball x (min r ρ)) ≠ 0 := fun h => (mem_essentialBoundary.1 hxe).2
    (subset_essentialExterior_of_measure_inter_eq_zero isOpen_ball h (mem_ball_self hρ'))
  have h2 : volume (ball x (min r ρ) \ s') ≠ 0 := fun h => (mem_essentialBoundary.1 hxe).1
    (subset_essentialInterior_of_measure_sdiff_eq_zero isOpen_ball h (mem_ball_self hρ'))
  have hP : TauCeti.perimeter volume ⟨ball x (min r ρ), isOpen_ball⟩ s' = 0 :=
    nonpos_iff_eq_zero.1 ((TauCeti.perimeter_ball_le_variationMeasure_closedBall
      (locallyIntegrableOn_indicator_const hs'.measurableSet.nullMeasurableSet 1)
      (fun _ hK hKΩ => exists_totalVariationOn_indicator_setOf_lt_inter_ne_top hu ht hK hKΩ)
      ((ball_subset_ball (min_le_right _ _)).trans hρΩ)).trans ((measure_mono (preimage_mono
        (closedBall_subset_closedBall (min_le_left _ _)))).trans_eq h0))
  have hiso := TauCeti.min_measure_inter_measure_sdiff_rpow_le_perimeter (μ := volume)
    (Ω := ⟨ball x (min r ρ), isOpen_ball⟩) hn hs'.measurableSet.nullMeasurableSet subset_rfl
  rw [hP, mul_zero, nonpos_iff_eq_zero] at hiso
  exact (ENNReal.rpow_pos (lt_min (pos_iff_ne_zero.2 h1) (pos_iff_ne_zero.2 h2))
    ((min_le_right _ _).trans_lt ((measure_mono sdiff_subset).trans_lt
      measure_ball_lt_top)).ne).ne' hiso

/-- **The reduced boundary of a regular superlevel set.** Let `E` have dimension `n ≥ 2`, let `u`
be of class `C¹` on an open set `Ω`, and let `t` be a level at which the derivative of `u` vanishes
at no point of `Ω ∩ {u = t}`. Then the reduced boundary of `{u > t}` in `Ω` is the level set
`Ω ∩ {u = t}`. -/
theorem reducedBoundary_setOf_lt_eq (hn : 2 ≤ finrank ℝ E) (hu : ContDiffOn ℝ 1 u Ω)
    (ht : ∀ x ∈ Ω, u x = t → fderiv ℝ u x ≠ 0) :
    TauCeti.reducedBoundary volume Ω {x | t < u x} = (Ω : Set E) ∩ u ⁻¹' {t} := by
  refine Subset.antisymm hu.continuousOn.reducedBoundary_setOf_lt_subset fun x ⟨hxΩ, hxt⟩ => ?_
  rw [mem_preimage, mem_singleton_iff] at hxt
  rw [← TauCeti.reducedBoundary_inter_opens]
  have hg0 : ∇ u x ≠ 0 := fun h => ht x hxΩ hxt (by simpa [gradient] using h)
  -- The polar density is almost everywhere the unit normal field `∇u / ‖∇u‖`, continuous at `x`.
  have hgc : ContinuousAt (∇ u) x :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp
      ((hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).continuousAt (Ω.isOpen.mem_nhds hxΩ))
  have hn1 : ‖‖∇ u x‖⁻¹ • ∇ u x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hg0)]
  -- Small closed balls around `x` lie in `Ω`, so they have finite perimeter measure.
  have hfinV : ∀ᶠ r in 𝓝[>] 0, TauCeti.variationMeasure volume Ω
      (({x | t < u x} ∩ Ω).indicator 1) (((↑) : Ω → E) ⁻¹' closedBall x r) ≠ ∞ := by
    obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    exact (Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
      (isCompact_closedBall x r) (by simpa only [Subtype.range_coe] using
        (closedBall_subset_ball hr.2).trans hρΩ)).measure_lt_top
      (μ := TauCeti.variationMeasure volume Ω (({x | t < u x} ∩ Ω).indicator 1)) |>.ne
  exact TauCeti.mem_reducedBoundary.2 ⟨hxΩ, _, hn1,
    TauCeti.tendsto_setAverage_polarDensity_of_ae_eq (n := fun y => ‖∇ u y‖⁻¹ • ∇ u y)
      ((hgc.norm.inv₀ (norm_ne_zero_iff.2 hg0)).smul hgc)
      (fun _ hr => variationMeasure_indicator_setOf_lt_inter_closedBall_ne_zero hn hu ht hxΩ hxt hr)
      hfinV (ae_polarDensity_indicator_setOf_lt_inter_eq hn hu ht)⟩

end ContDiffOn
