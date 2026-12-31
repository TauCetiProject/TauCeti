/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MeanWidth
public import TauCeti.Probability.Distributions.Uniform.Sphere.AbsInner
public import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Data.Finset.Sort
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.DirectedConvergence
import TauCeti.Topology.EMetricSpace.BoundedVariation.Diameter

/-!
# Crofton's formula for curves

Averaging the variations of the scalar projections of a curve over the unit sphere gives
its length times `TauCeti.Probability.sphereAbsMean` of the dimension. In the plane this
factor is `2 / π`. The length here is the extended total variation, so the identity also
applies to curves of infinite length.

On finite sets of parameters the formula follows by averaging each increment separately
using `TauCeti.Probability.integral_abs_inner_uniformSphereMeasure`. These finite variations
are continuous in the direction and increase under refinement. Directed monotone convergence
and `eVariationOn.eq_iSup_finset` therefore give the formula without any regularity assumption
on the parametrization.

For a closed curve each projected variation is at least twice the width in that direction.
Averaging bounds the mean width of the trace, equivalently of its convex hull
(`TauCeti.ofReal_two_mul_meanWidth_image_le`). In the plane, the length of a closed curve is at
least `π` times the mean width of its trace (`TauCeti.ofReal_pi_mul_meanWidth_image_le`), and at
least `π w` if the trace has width at least `w` in every direction
(`TauCeti.ofReal_pi_mul_le_eVariationOn`).

## References

* M. Ghomi, *The length, width, and inradius of space curves*, arXiv:1605.01144v3,
  Lemma 2.3 (Cauchy–Crofton in the plane) and Corollary 2.4 (minimum width bound).
-/

public section

open MeasureTheory Metric Module Set TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {α E : Type*} [LinearOrder α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem lintegral_edist_inner (x y : E) :
    ∫⁻ u : sphere (0 : E) 1, edist ⟪(u : E), x⟫ ⟪(u : E), y⟫ ∂uniformSphereMeasure E =
      ENNReal.ofReal (sphereAbsMean (finrank ℝ E)) * edist x y := by
  have hc : Continuous (fun u : E ↦ |⟪x - y, u⟫|) := by fun_prop
  simp_rw [edist_dist, Real.dist_eq, ← inner_sub_right, real_inner_comm (x - y)]
  rw [← ofReal_integral_eq_lintegral_ofReal hc.integrable_uniformSphereMeasure
    (.of_forall fun _ ↦ abs_nonneg _), integral_abs_inner_uniformSphereMeasure,
    ENNReal.ofReal_mul (sphereAbsMean_nonneg _), dist_eq_norm]

/-- **Crofton's formula**. The mean variation of the scalar projections of a map on a
linearly ordered set is its variation times the mean absolute coordinate on the unit sphere.
For a continuous curve on `Icc a b` the variation is its length. -/
theorem ofReal_mul_eVariationOn_eq_lintegral (γ : α → E) (s : Set α) :
    ENNReal.ofReal (sphereAbsMean (finrank ℝ E)) * eVariationOn γ s =
      ∫⁻ u : sphere (0 : E) 1, eVariationOn (fun t ↦ ⟪(u : E), γ t⟫) s
        ∂uniformSphereMeasure E := by
  let P := {p : Finset α // (p : Set α) ⊆ s}
  let V (p : P) (u : sphere (0 : E) 1) :=
    eVariationOn (fun t ↦ ⟪(u : E), γ t⟫) (p.val : Set α)
  have hd : Directed (· ≤ ·) V := by
    intro p q
    refine ⟨⟨p.val ∪ q.val, by simpa using union_subset p.property q.property⟩,
      fun u ↦ eVariationOn.mono _ ?_, fun u ↦ eVariationOn.mono _ ?_⟩
    · simp
    · simp
  have hfin (p : P) : Continuous (V p) ∧
      ∫⁻ u, V p u ∂uniformSphereMeasure E =
        ENNReal.ofReal (sphereAbsMean (finrank ℝ E)) * eVariationOn γ (p.val : Set α) := by
    rcases p.val.eq_empty_or_nonempty with hp | hp
    · simp [V, hp, continuous_const]
    obtain ⟨τ, hτ, -, -, heq, -⟩ := p.val.exists_strictMonoOn_Iic_surj hp
    simp only [V, ← heq, eVariationOn.image_range_of_monotone _ hτ]
    constructor
    · fun_prop
    · rw [lintegral_finsetSum _ (by intros; fun_prop), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ lintegral_edist_inner _ _
  simp_rw [eVariationOn.eq_iSup_finset _ s]
  rw [ENNReal.mul_iSup, lintegral_iSup_directed_of_lowerSemicontinuous
    (fun p ↦ (hfin p).1.lowerSemicontinuous) hd]
  exact iSup_congr fun p ↦ (hfin p).2.symm

/-- Twice the mean width of a closed curve's trace is at most its variation times the mean
absolute coordinate on the unit sphere. By `Set.meanWidth_convexHull` the same bound holds
for the convex hull. The planar case is `TauCeti.ofReal_pi_mul_meanWidth_image_le`. -/
theorem ofReal_two_mul_meanWidth_image_le {γ : α → E} {a b : α} (hγ : γ a = γ b) :
    ENNReal.ofReal (2 * meanWidth (γ '' Icc a b)) ≤
      ENNReal.ofReal (sphereAbsMean (finrank ℝ E)) * eVariationOn γ (Icc a b) := by
  rw [ofReal_mul_eVariationOn_eq_lintegral, meanWidth_def, ← integral_const_mul]
  refine MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans (lintegral_mono fun u ↦ ?_)
  have h := two_mul_ediam_image_Icc_le_eVariationOn (f := fun t ↦ ⟪(u : E), γ t⟫)
    (congrArg (fun x ↦ ⟪(u : E), x⟫) hγ)
  refine le_trans ?_ h
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  apply mul_le_mul_right
  rw [widthFunction_eq_sSup_sub_sInf, image_image]
  simp_rw [real_inner_comm (u : E)]
  by_cases hb : Bornology.IsBounded ((fun t ↦ ⟪(u : E), γ t⟫) '' Icc a b)
  · exact (Real.ediam_eq hb).symm.le
  · rw [ediam_of_unbounded hb]
    exact le_top

/-- In a two-dimensional real inner product space, the length of a closed curve is at least `π`
times the mean width of its trace. By `Set.meanWidth_convexHull` the same bound holds for the convex
hull of the trace. -/
theorem ofReal_pi_mul_meanWidth_image_le (hE : finrank ℝ E = 2) {γ : α → E} {a b : α}
    (hγ : γ a = γ b) :
    ENNReal.ofReal (Real.pi * meanWidth (γ '' Icc a b)) ≤ eVariationOn γ (Icc a b) := by
  have h := ofReal_two_mul_meanWidth_image_le hγ
  rw [hE, sphereAbsMean_two] at h
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  calc ENNReal.ofReal (Real.pi * meanWidth (γ '' Icc a b))
      = ENNReal.ofReal (Real.pi / 2) * ENNReal.ofReal (2 * meanWidth (γ '' Icc a b)) := by
        rw [← ENNReal.ofReal_mul hpi]
        ring_nf
    _ ≤ ENNReal.ofReal (Real.pi / 2) *
          (ENNReal.ofReal (2 / Real.pi) * eVariationOn γ (Icc a b)) := by gcongr
    _ = eVariationOn γ (Icc a b) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hpi, div_mul_div_cancel₀ two_ne_zero,
          div_self Real.pi_ne_zero, ENNReal.ofReal_one, one_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- In a two-dimensional real inner product space, a closed curve whose trace has width at least `w`
in every direction has length at least `π w`. -/
theorem ofReal_pi_mul_le_eVariationOn (hE : finrank ℝ E = 2) {γ : α → E} {a b : α}
    (hγ : γ a = γ b) {w : ℝ}
    (hw : ∀ u ∈ sphere (0 : E) 1, w ≤ widthFunction (γ '' Icc a b) u) :
    ENNReal.ofReal (Real.pi * w) ≤ eVariationOn γ (Icc a b) := by
  by_cases hV : BoundedVariationOn γ (Icc a b)
  · borelize E
    have hb := hV.isBounded_image
    have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
    have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
    refine le_trans ?_ (ofReal_pi_mul_meanWidth_image_le hE hγ)
    gcongr
    calc w = ∫ _u : sphere (0 : E) 1, w ∂uniformSphereMeasure E := by simp
      _ ≤ meanWidth (γ '' Icc a b) := by
        rw [meanWidth_def]
        exact integral_mono (integrable_const _)
          (integrable_widthFunction_uniformSphereMeasure hb) fun u ↦ hw u u.property
  · exact le_top.trans_eq (not_not.1 hV).symm

end TauCeti
