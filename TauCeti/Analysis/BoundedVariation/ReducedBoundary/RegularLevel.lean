/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.ContinuousNormal
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.LevelSurface
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterNormal
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Covering.EssentialBoundary.LevelSet
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace
import TauCeti.Topology.Frontier
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The reduced boundary of a regular superlevel set

Let `u` be a real function of class `C¹` on an open set `Ω` of a finite-dimensional real inner
product space `E`, and let `t` be a regular level of `u` on `Ω`: `u` has nonzero derivative at
every point of `Ω` where `u = t`. Then the reduced boundary of the superlevel set `{u > t}` in `Ω`
is the whole level set `{u = t} ∩ Ω` (`ContDiffOn.reducedBoundary_setOf_lt`), and its outer normal
there is `-∇u / ‖∇u‖` (`ContDiffOn.outerNormal_setOf_lt`). Together with
`ContDiffOn.perimeter_setOf_lt_eq_euclideanHausdorffMeasure` this is the description of a
regular superlevel set as a set with `C¹` boundary in `Ω`.

The proof has three steps.

* *Blow-ups.* If `u` has a nonzero derivative `L` at `x`, the blow-ups
  `(fun y => x + r • y) ⁻¹' {y | u x < u y}` converge locally in measure, as `r → 0⁺`, to the
  half-space `{y | 0 < L y}`
  (`HasFDerivAt.tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_inter`).
* *The normal.* By the blow-up theorem, in dimension at least two, at a point `x` of the reduced
  boundary the same blow-ups converge to `{y | ⟪y, ν⟫ < 0}`, where `ν` is the outer normal. A
  half-space through the origin determines its unit normal, so `ν = -∇u(x) / ‖∇u(x)‖`
  (`HasGradientAt.outerNormal_setOf_lt`). In dimension one, `{y | u x < u y}` is itself a half-line
  near `x`, and its outer normal is known
  (`TauCeti.outerNormal_eq_of_eventually_mem_iff_inner_sub_lt`).
* *Every level point.* The reduced boundary lies in the level set, and at each of its points the
  outer normal is the field `-∇u / ‖∇u‖`, which is continuous at every level point. The
  superlevel set has locally finite perimeter
  (`ContDiffOn.forall_isCompact_exists_totalVariationOn_indicator_setOf_lt_ne_top`), and every
  level point is an essential boundary point of `{u > t}`, so every level point is in the reduced
  boundary (`TauCeti.mem_reducedBoundary_and_outerNormal_eq_of_continuousAt`).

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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- In dimension one, near a point `x` where `u` has a nonzero gradient `g`, the superlevel set
`{z | u x < u z}` is the open half-line from `x` in the direction of `g`. -/
private theorem HasGradientAt.eventually_lt_iff_inner_sub_lt_of_finrank_eq_one [CompleteSpace E]
    (hn : finrank ℝ E = 1) (hu : HasGradientAt u g x) (hg : g ≠ 0) :
    ∀ᶠ z in 𝓝 x, u x < u z ↔ ⟪z - x, -(‖g‖⁻¹ • g)⟫ < 0 := by
  set n := ‖g‖⁻¹ • g
  have hn1 : ‖n‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hg
  -- Along the unit vector `n`, the function `u` has derivative `‖g‖ > 0`.
  have hd : HasDerivAt (fun c : ℝ => u (x + c • n) - u x) ‖g‖ 0 := by
    have hline : HasDerivAt (fun c : ℝ => x + c • n) n 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add x
    have hu' : HasFDerivAt u (toDual ℝ E g) (x + (0 : ℝ) • n) := by
      simpa using hu.hasFDerivAt
    have hgn : toDual ℝ E g n = ‖g‖ := by
      rw [toDual_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_mul_norm,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hg)]
    exact hgn ▸ (hu'.comp_hasDerivAt 0 hline).sub_const (u x)
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos (hd.deriv ▸ norm_pos_iff.2 hg)
    (by simp)
  have hcoord : Tendsto (fun z => ⟪n, z - x⟫) (𝓝 x) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [hcoord.eventually hsign] with z hz
  -- In dimension one, `z = x + ⟪n, z - x⟫ • n`.
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' n (norm_ne_zero_iff.1 (by simp [hn1]))).1 hn
    (z - x)
  have hcz : ⟪n, z - x⟫ = c := by
    rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, hn1, one_pow, mul_one]
  rw [hcz, hc, add_sub_cancel, sub_zero] at hz
  rw [inner_neg_right, neg_lt_zero, real_inner_comm, hcz, ← sub_pos, ← sign_eq_one_iff, hz,
    sign_eq_one_iff]

/-- **The outer normal at a regular point.** Let `μ` be an additive Haar measure. If `u` has a
nonzero gradient `g` at a point `x` of the reduced boundary of `{y | u x < u y}` in `Ω`, then the
outer normal there is `-g / ‖g‖`. -/
theorem HasGradientAt.outerNormal_setOf_lt (hu : HasGradientAt u g x) (hg : g ≠ 0)
    (hx : x ∈ reducedBoundary μ Ω {y | u x < u y}) :
    outerNormal μ Ω {y | u x < u y} x = -(‖g‖⁻¹ • g) := by
  have hunit : ‖-(‖g‖⁻¹ • g)‖ = 1 := by
    rw [norm_neg]
    exact norm_smul_inv_norm (𝕜 := ℝ) hg
  rcases Nat.lt_or_ge 1 (finrank ℝ E) with hn | hn
  swap
  · have : Nontrivial E := ⟨g, 0, hg⟩
    exact outerNormal_eq_of_eventually_mem_iff_inner_sub_lt hunit hx
      (hu.eventually_lt_iff_inner_sub_lt_of_finrank_eq_one (hn.antisymm finrank_pos) hg)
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
  exact ((setOf_inner_lt_zero_ae_eq_iff hunit (norm_outerNormal hx)).1 hae).symm

/-- **The reduced boundary of a superlevel set lies in the level set.** If `u` is continuous on
`Ω`, the reduced boundary of `{u > t}` in `Ω` lies in `{u = t} ∩ Ω`. -/
theorem ContinuousOn.reducedBoundary_setOf_lt_subset (hu : ContinuousOn u Ω) :
    reducedBoundary μ Ω {x | t < u x} ⊆ {x | u x = t} ∩ Ω := by
  intro x hx
  have hxΩ := reducedBoundary_subset hx
  -- Near `x`, the complement of `{u > t}` is the superlevel set `{-t ≤ -u}`.
  refine ⟨neg_inj.1 (eq_of_mem_frontier_of_mem_iff_le (D := {y | t < u y}ᶜ) (f := fun y => -u y)
    (a := -t) Ω.isOpen (fun y _ => by simp [not_lt]) hxΩ
    (hu.continuousAt (Ω.isOpen.mem_nhds hxΩ)).neg
    (frontier_compl {y | t < u y} ▸ reducedBoundary_subset_frontier hx)), hxΩ⟩

namespace ContDiffOn

/-- At a point of the reduced boundary of a regular superlevel set, the outer normal is
`-∇u / ‖∇u‖`. -/
private theorem outerNormal_eq_of_mem_reducedBoundary (hu : ContDiffOn ℝ 1 u Ω)
    (hreg : ∀ x ∈ Ω, u x = t → fderiv ℝ u x ≠ 0)
    (hx : x ∈ reducedBoundary μ Ω {y | t < u y}) :
    outerNormal μ Ω {y | t < u y} x = -(‖∇ u x‖⁻¹ • ∇ u x) := by
  obtain ⟨hxt, hxΩ⟩ := hu.continuousOn.reducedBoundary_setOf_lt_subset hx
  have hd := (hu.differentiableOn one_ne_zero x hxΩ).differentiableAt (Ω.isOpen.mem_nhds hxΩ)
  have hg : ∇ u x ≠ 0 := gradient_eq_zero_iff.not.2 (hreg x hxΩ hxt)
  subst hxt
  exact hd.hasGradientAt.outerNormal_setOf_lt hg hx

/-- **The reduced boundary of a regular superlevel set is the level set.** If `u` is `C¹` on an
open set `Ω` and `t` is a regular level of `u` on `Ω`, so that `u` has nonzero derivative at every
point of `Ω` where `u = t`, then the reduced boundary of `{u > t}` in `Ω` is `{u = t} ∩ Ω`. -/
theorem reducedBoundary_setOf_lt (hu : ContDiffOn ℝ 1 u Ω)
    (hreg : ∀ x ∈ Ω, u x = t → fderiv ℝ u x ≠ 0) :
    reducedBoundary volume Ω {x | t < u x} = {x | u x = t} ∩ Ω := by
  refine Subset.antisymm hu.continuousOn.reducedBoundary_setOf_lt_subset fun x ⟨hxt, hxΩ⟩ => ?_
  -- The field `-∇u / ‖∇u‖` is continuous at `x`.
  have hg : ∇ u x ≠ 0 := gradient_eq_zero_iff.not.2 (hreg x hxΩ hxt)
  have hgc : ContinuousAt (∇ u) x :=
    ((hu.gradient_of_isOpen (m := 0) Ω.isOpen (by simp)).continuousOn).continuousAt
      (Ω.isOpen.mem_nhds hxΩ)
  -- It is the outer normal at every reduced-boundary point, and `x` is an essential boundary
  -- point of `{u > t}`.
  exact (mem_reducedBoundary_and_outerNormal_eq_of_continuousAt
    (N := fun y => -(‖∇ u y‖⁻¹ • ∇ u y))
    (hu.continuousOn.locallyIntegrableOn_indicator_setOf_lt Ω.isOpen t)
    (hu.forall_isCompact_exists_totalVariationOn_indicator_setOf_lt_ne_top hreg) hxΩ
    ((hu.continuousOn.essentialBoundary_setOf_lt_inter_eq_of_fderiv_ne_zero Ω.isOpen hreg).ge
      ⟨hxt, hxΩ⟩).1
    ((hgc.norm.inv₀ (norm_ne_zero_iff.2 hg)).smul hgc).neg
    ⟨univ, univ_mem, ae_mem_reducedBoundary.mono fun _ hy _ =>
      outerNormal_eq_of_mem_reducedBoundary hu hreg hy⟩).1

/-- **The outer normal of a regular superlevel set.** If `u` is `C¹` on an open set `Ω` and `t`
is a regular level of `u` on `Ω`, then at every point `x ∈ Ω` with `u x = t` the outer normal of
`{u > t}` in `Ω` is `-∇u(x) / ‖∇u(x)‖`. -/
theorem outerNormal_setOf_lt (hu : ContDiffOn ℝ 1 u Ω)
    (hreg : ∀ x ∈ Ω, u x = t → fderiv ℝ u x ≠ 0) (hxΩ : x ∈ Ω) (hxt : u x = t) :
    outerNormal volume Ω {y | t < u y} x = -(‖∇ u x‖⁻¹ • ∇ u x) :=
  outerNormal_eq_of_mem_reducedBoundary hu hreg
    ((reducedBoundary_setOf_lt hu hreg).ge ⟨hxt, hxΩ⟩)

end ContDiffOn

end
