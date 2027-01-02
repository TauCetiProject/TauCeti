/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.Convex.MeanWidth
public import TauCeti.Geometry.Euclidean.Volume.Measure
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.Analysis.Convex.Hyperplane
import TauCeti.Analysis.Convex.MeanWidth.Complex
import TauCeti.Analysis.Convex.Radial.Planar
import TauCeti.Analysis.Convex.Zonotope.MeanWidth
import TauCeti.Analysis.InnerProductSpace.Lipschitz
import TauCeti.Analysis.Normed.Affine.Collinear
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.Probability.Distributions.Uniform.Sphere.AbsInner
import TauCeti.Topology.Algebra.Affine.Span
import TauCeti.Topology.EMetricSpace.CurveLength

/-!
# Cauchy's perimeter formula and Barbier's theorem

Let `K` be a bounded convex set in a two-dimensional real inner product space. If `K` has nonempty
interior, the length of its boundary is `π` times its mean width:

`μHE[1] (frontier K) = π * meanWidth K` (`Convex.euclideanHausdorffMeasure_frontier`).

In the complex plane this is `μHE[1] (frontier K) = ∫₀^{2π} h_K(exp (θ i)) dθ`, the integral of the
support function over the angles (`Convex.euclideanHausdorffMeasure_frontier_eq_integral_exp`).

The interior cannot be dropped: a segment of length `ℓ` is its own frontier, while `π` times its
mean width is `2 ℓ`. A bounded convex set with empty interior is empty or, up to closure, a segment,
so its boundary has half the length given by the formula
(`Convex.two_mul_euclideanHausdorffMeasure_frontier_of_interior_eq_empty`). The inequality `≤`
therefore holds for all bounded convex sets
(`Convex.euclideanHausdorffMeasure_frontier_le_pi_mul_meanWidth`).

If the width of `K` is the same number `w` in every direction, then the length of the boundary is
`π w`, the perimeter of a disc of diameter `w`
(`Convex.euclideanHausdorffMeasure_frontier_of_widthFunction_eq`, **Barbier's theorem**).

The proof projects the boundary onto lines. A line that meets the interior of `K` meets the frontier
in two points, so by Banach's indicatrix formula the projection to a direction `u` of any simple
parametrization of the frontier has variation twice the width of `K` in the direction `u`
(`Convex.eVariationOn_inner_eq_ofReal_two_mul_widthFunction`). For a Lipschitz parametrization `γ`
this variation is the integral of `|⟪γ' t, u⟫|`, whose average over the unit directions `u` is
`2 / π` times the integral of `‖γ' t‖`, the length of the frontier.

## Main statements

* `Convex.eVariationOn_inner_eq_ofReal_two_mul_widthFunction`: the projection of the boundary
  curve to the direction `u` has variation `2 * widthFunction K u`.
* `Convex.euclideanHausdorffMeasure_frontier`: Cauchy's perimeter formula.
* `Convex.two_mul_euclideanHausdorffMeasure_frontier_of_interior_eq_empty`: its form for sets with
  empty interior.
* `Convex.euclideanHausdorffMeasure_frontier_le_pi_mul_meanWidth`: the boundary is at most `π`
  times the mean width, with no condition on the interior.
* `Convex.euclideanHausdorffMeasure_frontier_eq_integral_exp`: Cauchy's perimeter formula in `ℂ`,
  as an integral of the support function over the angles.
* `Convex.euclideanHausdorffMeasure_frontier_of_widthFunction_eq`: Barbier's theorem.

## References

* H. L. Resnikoff, *On curves and surfaces of constant width*, arXiv:1504.06733, §2.2.2 (both
  statements, for smooth ovals).
* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University
  Press, 2014, §1.7 (support and width functions).
-/

public section

open Bornology MeasureTheory Metric Module Set TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

/-- **The projections of the boundary of a planar convex body.** Let `K` be a bounded convex set
with nonempty interior in a two-dimensional real inner product space, and let `γ` be a curve on
`[a, b]`, injective on `(a, b)`, whose trace is the frontier of `K`. Then `t ↦ ⟪γ t, u⟫` has
variation twice the width of `K` in the direction `u`: the projection of the boundary runs back
and forth once over the projection of `K`. -/
theorem Convex.eVariationOn_inner_eq_ofReal_two_mul_widthFunction (hK : Convex ℝ K)
    (hE : finrank ℝ E = 2) (hb : IsBounded K) (hint : (interior K).Nonempty) {γ : ℝ → E} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Ioo a b)) (himg : γ '' Icc a b = frontier K)
    (u : E) :
    eVariationOn (fun t ↦ ⟪γ t, u⟫) (Icc a b) = ENNReal.ofReal (2 * widthFunction K u) := by
  set f : ℝ → ℝ := fun t ↦ ⟪γ t, u⟫
  set A : Set ℝ := (fun x ↦ ⟪x, u⟫) '' K
  have hA : A.Nonempty := (hint.mono interior_subset).image _
  have hAb : IsBounded A := hb.image_inner u
  have hu : Continuous fun x : E ↦ ⟪x, u⟫ := by fun_prop
  have hf : ContinuousOn f (Icc a b) := hu.comp_continuousOn hγ
  -- Away from the endpoint values, the fibre of `f` over `y` is the part of the frontier at
  -- level `y`: two points if `y` is strictly between the extreme values, and none beyond them.
  have hfib : ∀ᵐ y : ℝ, ((Icc a b ∩ f ⁻¹' {y}).encard : ℝ≥0∞) =
      (Ioo (sInf A) (sSup A)).indicator (fun _ ↦ 2) y := by
    filter_upwards [Measure.ae_ne volume (f a), Measure.ae_ne volume (f b),
      Measure.ae_ne volume (sInf A), Measure.ae_ne volume (sSup A)] with y hya hyb hyi hys
    have hIoo : Icc a b ∩ f ⁻¹' {y} ⊆ Ioo a b := fun t ht ↦
      ⟨ht.1.1.lt_of_ne fun h ↦ hya (h ▸ ht.2.symm), ht.1.2.lt_of_ne fun h ↦ hyb (h ▸ ht.2.symm)⟩
    have hcard : (Icc a b ∩ f ⁻¹' {y}).encard = (frontier K ∩ {x | ⟪x, u⟫ = y}).encard := by
      rw [← himg, ← image_inter_preimage]
      exact ((hinj.mono hIoo).encard_image).symm
    rw [hcard]
    by_cases hy : y ∈ Ioo (sInf A) (sSup A)
    · obtain ⟨_, ⟨x₁, hx₁, rfl⟩, h₁⟩ := exists_lt_of_csInf_lt hA hy.1
      obtain ⟨_, ⟨x₂, hx₂, rfl⟩, h₂⟩ := exists_lt_of_lt_csSup hA hy.2
      have happ (x : E) : (innerₗ E).flip u x = ⟪x, u⟫ := by
        rw [LinearMap.flip_apply, innerₗ_apply_apply]
      have hu0 : (innerₗ E).flip u ≠ 0 := fun h ↦ (h₁.trans h₂).ne <| by
        simp only [← happ, h, LinearMap.zero_apply]
      have h2 := hK.encard_frontier_inter_setOf_apply_eq hE hb hu0 (t := y) <| by
        simpa only [happ] using
          hK.exists_mem_interior_eq hint hu ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
      simp only [happ] at h2
      rw [indicator_of_mem hy, h2, ENat.toENNReal_ofNat]
    · have hempty : frontier K ∩ {x | ⟪x, u⟫ = y} = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro x ⟨hx, rfl⟩
        have hKA : K ⊆ (fun x ↦ ⟪x, u⟫) ⁻¹' Icc (sInf A) (sSup A) :=
          image_subset_iff.1 hAb.subset_Icc_sInf_sSup
        have hxA : ⟪x, u⟫ ∈ Icc (sInf A) (sSup A) :=
          closure_minimal hKA (isClosed_Icc.preimage hu) (frontier_subset_closure hx)
        exact hy ⟨hxA.1.lt_of_ne' hyi, hxA.2.lt_of_ne hys⟩
      simp [hempty, indicator_of_notMem hy]
  rw [hf.eVariationOn_eq_lintegral_encard, hausdorffMeasure_real,
    lintegral_congr_ae hfib, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo,
    ← widthFunction_eq_sSup_sub_sInf, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Cauchy's perimeter formula.** In a two-dimensional real inner product space, the length of
the boundary of a bounded convex set with nonempty interior is `π` times its mean width. -/
theorem Convex.euclideanHausdorffMeasure_frontier (hK : Convex ℝ K) (hE : finrank ℝ E = 2)
    (hb : IsBounded K) (hint : (interior K).Nonempty) :
    μHE[1] (frontier K) = ENNReal.ofReal (Real.pi * meanWidth K) := by
  obtain ⟨γ, C, hγ, -, hinj, himg⟩ := hK.exists_lipschitzWith_injOn_image_eq_frontier hE hb hint
  have hinj' : InjOn γ (Ioo 0 (2 * Real.pi)) := hinj.mono Ioo_subset_Ico_self
  have huIcc : uIcc 0 (2 * Real.pi) = Icc 0 (2 * Real.pi) := uIcc_of_le Real.two_pi_pos.le
  have hac := hγ.lipschitzOnWith.absolutelyContinuousOnInterval (a := 0) (b := 2 * Real.pi)
  -- The length of the frontier is the integral of the speed of `γ`.
  have hlen : ∫⁻ t in uIoc 0 (2 * Real.pi), ‖deriv γ t‖ₑ = μHE[1] (frontier K) := by
    rw [← hac.eVariationOn_eq_lintegral_enorm_deriv, huIcc,
      hγ.continuous.continuousOn.eVariationOn_eq_euclideanHausdorffMeasure_image hinj', himg]
  -- The variation of the projection to the direction `u` is the integral of the projected speed.
  have hdir (u : E) : eVariationOn (fun t ↦ ⟪γ t, u⟫) (uIcc 0 (2 * Real.pi)) =
      ∫⁻ t in uIoc 0 (2 * Real.pi), ‖⟪deriv γ t, u⟫‖ₑ := by
    have hu := (hγ.lipschitzOnWith.inner_const (𝕜 := ℝ) u).absolutelyContinuousOnInterval
      (a := 0) (b := 2 * Real.pi)
    rw [hu.eVariationOn_eq_lintegral_enorm_deriv]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hγ.ae_differentiableAt_real] with t ht
    rw [(ht.hasDerivAt.inner ℝ (hasDerivAt_const t u)).deriv, inner_zero_right, zero_add]
  -- Average the variations of the projections over the unit directions in two ways.
  have havg : ENNReal.ofReal (2 / Real.pi) * μHE[1] (frontier K) =
      ENNReal.ofReal (2 * meanWidth K) := by
    rw [← sphereAbsMean_two, ← hE, ← hlen,
      ← lintegral_lintegral_enorm_inner_uniformSphereMeasure (measurable_deriv γ).aemeasurable,
      meanWidth_def, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
        ((integrable_widthFunction_uniformSphereMeasure hb).const_mul 2)
        (.of_forall fun u ↦ mul_nonneg zero_le_two (widthFunction_nonneg hb _))]
    refine lintegral_congr fun u ↦ ?_
    rw [← hdir, huIcc, hK.eVariationOn_inner_eq_ofReal_two_mul_widthFunction hE hb hint
      hγ.continuous.continuousOn hinj' himg]
  calc μHE[1] (frontier K)
      = ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal (2 / Real.pi) * μHE[1] (frontier K)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_div_cancel₀ two_ne_zero,
          div_self Real.pi_ne_zero, ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (Real.pi * meanWidth K) := by
        rw [havg, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- In a two-dimensional real inner product space, twice the length of the boundary of a bounded
convex set with empty interior is `π` times its mean width. Such a set is empty or, up to closure,
a segment. Traversing the segment once in each direction gives a closed curve whose length is twice
the Hausdorff measure of the segment. -/
theorem Convex.two_mul_euclideanHausdorffMeasure_frontier_of_interior_eq_empty (hK : Convex ℝ K)
    (hE : finrank ℝ E = 2) (hb : IsBounded K) (hint : interior K = ∅) :
    2 * μHE[1] (frontier K) = ENNReal.ofReal (Real.pi * meanWidth K) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  -- The affine span of `K` is not the whole plane, so `closure K` lies on a line.
  have hcol : Collinear ℝ (closure K) := by
    rw [collinear_iff_finrank_le_one, ← direction_affineSpan, TauCeti.affineSpan_closure]
    have hdir : (affineSpan ℝ K).direction ≠ ⊤ := by
      rw [Ne, AffineSubspace.direction_eq_top_iff_of_nonempty (hne.affineSpan ℝ),
        ← hK.interior_nonempty_iff_affineSpan_eq_top, hint]
      exact not_nonempty_empty
    have := Submodule.finrank_lt hdir
    omega
  obtain ⟨x, -, y, -, hxy⟩ :=
    hcol.exists_eq_segment hK.closure hb.isCompact_closure hne.closure
  have hfr : μHE[1] (frontier K) = ENNReal.ofReal ‖x - y‖ := by
    simp [frontier, hint, hxy, Measure.euclideanHausdorffMeasure_one, edist_dist, dist_eq_norm]
  have hmean : meanWidth K = 2 / Real.pi * ‖x - y‖ := by
    rw [← meanWidth_closure, hxy, meanWidth_segment, hE, sphereAbsMean_two]
  calc 2 * μHE[1] (frontier K) = ENNReal.ofReal (2 * ‖x - y‖) := by
        rw [hfr, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    _ = ENNReal.ofReal (Real.pi * meanWidth K) := by
        rw [hmean]
        congr 1
        field_simp

/-- In a two-dimensional real inner product space, the length of the boundary of a bounded convex
set is at most `π` times its mean width. Equality holds if the interior is nonempty, by
`Convex.euclideanHausdorffMeasure_frontier`. -/
theorem Convex.euclideanHausdorffMeasure_frontier_le_pi_mul_meanWidth (hK : Convex ℝ K)
    (hE : finrank ℝ E = 2) (hb : IsBounded K) :
    μHE[1] (frontier K) ≤ ENNReal.ofReal (Real.pi * meanWidth K) := by
  rcases (interior K).eq_empty_or_nonempty with hint | hint
  · rw [← hK.two_mul_euclideanHausdorffMeasure_frontier_of_interior_eq_empty hE hb hint, two_mul]
    exact le_self_add
  · exact (hK.euclideanHausdorffMeasure_frontier hE hb hint).le

/-- **Cauchy's perimeter formula in the complex plane.** The length of the boundary of a bounded
convex set `K ⊆ ℂ` with nonempty interior is `∫₀^{2π} h_K(exp (θ i)) dθ`. -/
theorem Convex.euclideanHausdorffMeasure_frontier_eq_integral_exp {K : Set ℂ} (hK : Convex ℝ K)
    (hb : IsBounded K) (hint : (interior K).Nonempty) :
    μHE[1] (frontier K) = ENNReal.ofReal
      (∫ θ in 0..2 * Real.pi, realSupportFunction K (Complex.exp (θ * Complex.I))) := by
  rw [hK.euclideanHausdorffMeasure_frontier Complex.finrank_real_complex hb hint,
    meanWidth_eq_integral_exp hb, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]

/-- **Barbier's theorem.** In a two-dimensional real inner product space, a bounded convex set of
constant width `w` has boundary length `π w`. The set may be empty or a point, with `w = 0`. -/
theorem Convex.euclideanHausdorffMeasure_frontier_of_widthFunction_eq (hK : Convex ℝ K)
    (hE : finrank ℝ E = 2) (hb : IsBounded K) {w : ℝ}
    (hw : ∀ u ∈ sphere (0 : E) 1, widthFunction K u = w) :
    μHE[1] (frontier K) = ENNReal.ofReal (Real.pi * w) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rcases (interior K).eq_empty_or_nonempty with hint | hint
  · -- Without interior the width vanishes in some direction, so in all, and `K` is at most a point.
    obtain ⟨u, hu, hu0⟩ := hK.exists_widthFunction_eq_zero_of_interior_eq_empty hint
    obtain rfl : w = 0 := (hw u hu).symm.trans hu0
    obtain ⟨v, hv, hdiam⟩ := hb.isCompact_closure.isGreatest_widthFunction_sphere.1
    rw [widthFunction_closure, hw v hv] at hdiam
    have hsub : (closure K).Subsingleton := fun x hx y hy ↦
      dist_le_zero.1 <| hdiam ▸ dist_le_diam_of_mem hb.closure hx hy
    rw [mul_zero, ENNReal.ofReal_zero]
    exact (hsub.anti frontier_subset_closure).countable.euclideanHausdorffMeasure_eq_zero
      one_ne_zero
  · have hmean : meanWidth K = w := by
      rw [meanWidth_def, integral_congr_ae (.of_forall fun u : sphere (0 : E) 1 ↦ hw u u.property)]
      simp
    rw [hK.euclideanHausdorffMeasure_frontier hE hb hint, hmean]
