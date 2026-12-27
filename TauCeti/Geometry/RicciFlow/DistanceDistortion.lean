/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance
public import TauCeti.Geometry.RicciFlow.Equation
import TauCeti.Analysis.Calculus.UpperSupport
import TauCeti.Geometry.Manifold.Riemannian.Distance.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
import TauCeti.Geometry.Manifold.Riemannian.IndexForm.RicciIntegral
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.RicciFlow.MetricComparison
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
import TauCeti.Geometry.RicciFlow.Curve.Length
import TauCeti.Geometry.RicciFlow.MetricComparison.Completeness

/-!
# Additive distance distortion under Ricci flow

The length of a fixed minimizing geodesic is a touching upper support for the evolving distance.
An index-form estimate bounds its time derivative from below using an upper Ricci bound on a ball
containing the geodesic. Comparing these supports in reversed time gives an additive bound for
distance loss.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Claim 3.23,
  Corollary 3.26, and Claim 9.47.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set TauCeti.Manifold TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T3Space M] [PreconnectedSpace M]
  [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {S : Set ℝ} {a b t K scale : ℝ}

omit [I.Boundaryless] [T3Space M] [PreconnectedSpace M] in
private theorem exists_distance_upper_support_self (hK : 0 ≤ K) (hscale : 0 < scale) (x : M) :
    ∃ f : ℝ → ℝ, ∃ d : ℝ, HasDerivAt f d t ∧
      f t = (Manifold.riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) x)).toReal ∧
      (∀ u, (Manifold.riemannianEDist I (toWithMetric (g u) x) (toWithMetric (g u) x)).toReal ≤
        f u) ∧ -(2 * (Module.finrank ℝ E : ℝ) * scale + 4 * K / scale) ≤ d := by
  refine ⟨fun _ ↦ 0, 0, hasDerivAt_const _ _, ?_, ?_, neg_nonpos.mpr (by positivity)⟩
  · simp only [Manifold.riemannianEDist_self, ENNReal.toReal_zero]
  · intro u
    simp only [Manifold.riemannianEDist_self, ENNReal.toReal_zero, le_refl]

omit [I.Boundaryless] in
/-- Convert the bound on a metric-copy ball to the intrinsic ball used in the index form. -/
private theorem ricciTensor_le_mul_norm_sq_of_ball
    (g₀ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (x : M) {r : ℝ}
    (hRic : ∀ z : M,
      (Manifold.riemannianEDist I (toWithMetric g₀ x) (toWithMetric g₀ z)).toReal < r →
      ∀ v : TangentSpace I z, g₀.ricciTensor z v v ≤ K * g₀.inner z v v) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
      ⟨g₀.inner, g₀.contMDiff, g₀.inner_eq⟩
    letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := (TangentSpace I : M → Type _))
    letI : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
    ∀ z ∈ Metric.ball x r, ∀ v : TangentSpace I z,
      (leviCivitaConnection I M).ricciTensor z v v ≤ K * ‖v‖ ^ 2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, g₀.contMDiff, g₀.inner_eq⟩
  let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := (TangentSpace I : M → Type _))
  let : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  intro z hz v
  have h := hRic z (by
    rw [g₀.toReal_riemannianEDist_toWithMetric_eq_dist, dist_comm]
    exact Metric.mem_ball.mp hz) v
  rwa [g₀.ricciTensor_def, ← g₀.norm_sq] at h

private theorem IsRicciFlowOn.exists_distance_upper_support
    (hflow : IsRicciFlowOn g S) (ht : t ∈ interior S) (hK : 0 ≤ K) (hscale : 0 < scale)
    (x y : M)
    (hcomplete :
      letI : PseudoEMetricSpace (WithMetric (g t)) := .ofRiemannianMetric I (WithMetric (g t))
      CompleteSpace (WithMetric (g t)))
    (hRic : ∃ r : ℝ,
      (Manifold.riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y)).toReal < r ∧
      ∀ z : M,
        (Manifold.riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) z)).toReal < r →
        ∀ v : TangentSpace I z, (g t).ricciTensor z v v ≤ K * (g t).inner z v v) :
    ∃ f : ℝ → ℝ, ∃ d : ℝ, HasDerivAt f d t ∧
      f t = (Manifold.riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y)).toReal ∧
      (∀ u, (Manifold.riemannianEDist I (toWithMetric (g u) x) (toWithMetric (g u) y)).toReal ≤
        f u) ∧ -(2 * (Module.finrank ℝ E : ℝ) * scale + 4 * K / scale) ≤ d := by
  by_cases hxy : x = y
  · subst y
    exact exists_distance_upper_support_self hK hscale x
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g t).inner, (g t).contMDiff, (g t).inner_eq⟩
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := (TangentSpace I : M → Type _))
  let : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace (WithMetric (g t)) := .ofRiemannianMetric I (WithMetric (g t))
  have : CompleteSpace M :=
    (riemannianIsometry (g t) : WithMetric (g t) ≃ᵢ M).completeSpace_iff.mp hcomplete
  obtain ⟨γ, hgeo, _, h₀, h₁, hspeed⟩ :=
    exists_isGeodesicCurve_norm_curveVelocity_eq_dist_div (I := I) zero_lt_one x y
  have hgeoOn := isGeodesicCurveOn_univ.mpr hgeo
  have hγd : ContMDiff 𝓘(ℝ) I 2 γ := contMDiffOn_univ.mp hgeoOn.contMDiffOn
  have hspeed' (u : ℝ) : ‖curveVelocity I γ u‖ = dist x y := by
    simpa only [sub_zero, div_one] using hspeed u
  have hvel (u : ℝ) : curveVelocity I γ u ≠ 0 := by
    rw [← norm_ne_zero_iff, hspeed']
    exact (dist_pos.mpr hxy).ne'
  obtain ⟨r, hr, hR⟩ := hRic
  rw [(g t).toReal_riemannianEDist_toWithMetric_eq_dist] at hr
  have hnormal := hgeoOn.integral_ricciTensor_div_le_of_ball
    (by simp) h₀ h₁ (fun u _ ↦ hspeed' u) hr hK hscale (ricciTensor_le_mul_norm_sq_of_ball _ x hR)
  -- Differentiate the length of this fixed curve with respect to the flowing metric.
  have hder := ContMDiffRiemannianMetric.hasDerivAt_toReal_pathELength_of_ricciFlow (g := g)
    zero_le_one (fun u _ ↦ hγd.contMDiffAt) (fun u _ ↦
      (hflow.isSmoothMetricFamilyOn.contMDiffAt
        (mem_interior_iff_mem_nhds.mp ht) (γ u)).of_le (by simp))
    (fun u _ ↦ hvel u)
    (fun u _ ↦ by
      simpa only [(g t).ricciTensor_def] using (hflow.isRicciFlowAt ht).hasDerivAt (γ u)
        (curveVelocity I γ u) (curveVelocity I γ u))
  let d := -(∫ u in (0 : ℝ)..1, (leviCivitaConnection I M).ricciTensor (γ u)
    (curveVelocity I γ u) (curveVelocity I γ u) / dist x y)
  have hsqrt (u : ℝ) : Real.sqrt ((g t).inner (γ u) (curveVelocity I γ u)
      (curveVelocity I γ u)) = dist x y := by
    rw [← (g t).norm_sq, hspeed', Real.sqrt_sq dist_nonneg]
  refine ⟨_, d, hder.congr_deriv ?_, ?_, ?_, ?_⟩
  · simp only [d, hsqrt, neg_div, intervalIntegral.integral_neg]
  · rw [(g t).toReal_pathELength_toWithMetric_eq_integral zero_le_one
      (fun u _ ↦ (hγd.of_le one_le_two).contMDiffAt),
      (g t).toReal_riemannianEDist_toWithMetric_eq_dist]
    simp only [hsqrt, intervalIntegral.integral_const, sub_zero, one_smul]
  · intro u
    rw [← h₀, ← h₁]
    exact toReal_riemannianEDist_le_toReal_pathELength
      ((contMDiff_toWithMetric (g := g u)).comp (hγd.of_le one_le_two)).contMDiffOn zero_le_one
  · exact neg_le_neg hnormal

/-- An upper Ricci bound on an open ball centered at `x` and containing `y` at each interior
time bounds additive distance loss on the closed time interval. The interior slices must be
complete, and the fixed-endpoint distance must be continuous on the closed interval. -/
theorem IsRicciFlowOn.toReal_riemannianEDist_le_add_of_ricciTensor_le_on_balls
    (hflow : IsRicciFlowOn g S) (hab : a ≤ b) (hS : Ioo a b ⊆ interior S)
    (hK : 0 ≤ K) (hscale : 0 < scale) (x y : M)
    (hcont : ContinuousOn (fun t ↦
      (Manifold.riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y)).toReal) (Icc a b))
    (hcomplete : ∀ t ∈ Ioo a b,
      letI : PseudoEMetricSpace (WithMetric (g t)) := .ofRiemannianMetric I (WithMetric (g t))
      CompleteSpace (WithMetric (g t)))
    (hRic : ∀ t ∈ Ioo a b, ∃ r : ℝ,
      (Manifold.riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y)).toReal < r ∧
      ∀ z : M,
        (Manifold.riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) z)).toReal < r →
        ∀ v : TangentSpace I z, (g t).ricciTensor z v v ≤ K * (g t).inner z v v) :
    (Manifold.riemannianEDist I (toWithMetric (g a) x) (toWithMetric (g a) y)).toReal ≤
      (Manifold.riemannianEDist I (toWithMetric (g b) x) (toWithMetric (g b) y)).toReal +
        (2 * (Module.finrank ℝ E : ℝ) * scale + 4 * K / scale) * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let D (t : ℝ) := (Manifold.riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y)).toReal
  let C := 2 * (Module.finrank ℝ E : ℝ) * scale + 4 * K / scale
  have hbefore (c : ℝ) (hc : c ∈ Ioo a b) : D a ≤ D c + C * (c - a) := by
    have hrev : ContinuousOn (fun t ↦ D (-t)) (Icc (-c) (-a)) :=
      hcont.comp continuous_neg.continuousOn fun t ht ↦
        ⟨by linarith [ht.2], by linarith [ht.1, hc.2]⟩
    have h := sub_le_mul_of_upper_supports (C := C) (neg_le_neg hc.1.le) hrev fun t ht ↦ by
      have ht' : -t ∈ Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1, hc.2]⟩
      obtain ⟨f, d, hd, heq, hle, hbnd⟩ :=
        hflow.exists_distance_upper_support (hS ht') hK hscale x y (hcomplete _ ht') (hRic _ ht')
      refine ⟨fun t ↦ f (-t), -d, ?_, heq, Eventually.of_forall fun u ↦ hle (-u), ?_⟩
      swap
      · simpa only [neg_neg] using neg_le_neg hbnd
      simpa only [Function.comp_def, mul_neg_one] using
        (hd.comp t (hasDerivAt_neg' t)).hasDerivWithinAt
    simpa only [neg_neg, neg_sub_neg, sub_le_iff_le_add, add_comm] using h
  have hclosed : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  have hC : Continuous (fun t : ℝ ↦ C * (t - a)) := by fun_prop
  have hcont' : ContinuousOn (fun t ↦ D t + C * (t - a)) (closure (Ioo a b)) := by
    rw [hclosed]
    exact hcont.add hC.continuousOn
  exact le_on_closure hbefore continuousOn_const hcont'
    (hclosed ▸ right_mem_Icc.mpr hab.le)

/-- On a convex time set with a uniform absolute Ricci bound and one complete slice, distance
loss between two included times is at most the stated multiple of elapsed time. -/
theorem IsRicciFlowOn.toReal_riemannianEDist_le_add_of_abs_ricciTensor_le
    (hflow : IsRicciFlowOn g S) (hS : Convex ℝ S) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≤ b) (hK : 0 ≤ K) (hscale : 0 < scale) {c : ℝ} (hc : c ∈ S)
    (hcomplete : letI : MetricSpace (WithMetric (g c)) := TauCeti.MetricSpace.ofRiemannianMetric I _
      CompleteSpace (WithMetric (g c)))
    (hRic : ∀ t ∈ S, ∀ x (v : TangentSpace I x),
      |(g t).ricciTensor x v v| ≤ K * (g t).inner x v v)
    (x y : M) :
    (Manifold.riemannianEDist I (toWithMetric (g a) x) (toWithMetric (g a) y)).toReal ≤
      (Manifold.riemannianEDist I (toWithMetric (g b) x) (toWithMetric (g b) y)).toReal +
        (2 * (Module.finrank ℝ E : ℝ) * scale + 4 * K / scale) * (b - a) := by
  have hsub : Icc a b ⊆ S := hS.ordConnected.out ha hb
  have hdist := Manifold.continuousOn_riemannianEDist_of_ricci_bound g hS
    (fun t ht x v ↦ by simpa only [(g t).ricciTensor_def] using hflow.hasDerivWithinAt t ht x v v)
    K (fun t ht x v ↦ by simpa only [(g t).ricciTensor_def] using hRic t ht x v)
  have hcompleteAt (t : ℝ) (ht : t ∈ Ioo a b) :
      letI : MetricSpace (WithMetric (g t)) := TauCeti.MetricSpace.ofRiemannianMetric I _
      CompleteSpace (WithMetric (g t)) :=
    hflow.completeSpace_withMetric_of_ricci_bound_on_balls hS hc
      (hsub (Ioo_subset_Icc_self ht)) hcomplete one_pos fun _ ↦ ⟨K, fun u hu z _ v ↦ hRic u hu z v⟩
  have hcont : ContinuousOn (fun t ↦
      Manifold.riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y)) (Icc a b) :=
    hdist.comp (f := fun t ↦ (t, x, y))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ ht ↦ ⟨hsub ht, mem_univ _⟩)
  have hcont' : ContinuousOn (fun t ↦
      (Manifold.riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y)).toReal)
      (Icc a b) :=
    ENNReal.continuousOn_toReal.comp hcont fun _ _ ↦ Manifold.riemannianEDist_ne_top I _ _
  refine hflow.toReal_riemannianEDist_le_add_of_ricciTensor_le_on_balls hab
    (interior_maximal (Ioo_subset_Icc_self.trans hsub) isOpen_Ioo) hK hscale x y hcont'
    hcompleteAt ?_
  intro t ht
  exact ⟨_, lt_add_one _, fun z _ v ↦
    (le_abs_self _).trans (hRic t (hsub (Ioo_subset_Icc_self ht)) z v)⟩

end TauCeti
