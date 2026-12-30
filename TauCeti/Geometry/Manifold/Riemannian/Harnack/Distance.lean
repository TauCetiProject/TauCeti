/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
import TauCeti.Geometry.Manifold.Riemannian.RicciFlow.MetricComparison
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
import TauCeti.Order.Filter.AtTopBot.Field
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Harnack.Trace
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Basic

/-!
# Intrinsic distance in trace Harnack comparisons

A complete first time slice supplies a curve whose evolving kinetic integral is bounded by
`C * d_{g(a)}(p,q)^2 / (b - a)`, where `g(t) ≤ C * g(a)` as quadratic forms.
The trace Harnack inequalities use this bound for their intrinsic-distance cost. Under
the diagonal Ricci flow equation, trace Harnack gives nonnegative Ricci curvature and
allows `C = 1`.

## Main results

* `scalarCurvature_mul_sub_exp_le_of_trace_harnack_distance`: finite-origin comparison.
* `scalarCurvature_mul_exp_le_of_ancient_trace_harnack_distance`: ancient comparison.
* `scalarCurvature_le_mul_exp_of_ancient_trace_harnack_ricci_flow`: the Ricci flow estimate
  with comparison factor one.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 41.2 and Appendix F.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Manifold MeasureTheory Set TauCeti TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold Topology intervalIntegral

namespace TauCeti.Manifold

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- Transport the constant-speed geodesic from the first metric copy to the underlying manifold. -/
private theorem exists_slice_curve_inner_eq_distance_sq
    {a b : ℝ} (hab : a < b) (p q : M)
    (hcomplete : letI : MetricSpace (WithMetric (g a)) := .ofRiemannianMetric I _
      CompleteSpace (WithMetric (g a))) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ) I 2 γ ∧ γ a = p ∧ γ b = q ∧
      ∀ t, (g a).inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t) =
        (riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) q)).toReal ^ 2 /
          (b - a) ^ 2 := by
  let : MetricSpace (WithMetric (g a)) := .ofRiemannianMetric I _
  have : CompleteSpace (WithMetric (g a)) := hcomplete
  let p' := toWithMetric (g a) p
  let q' := toWithMetric (g a) q
  obtain ⟨θ, _, hθ, hp, hq, hspeed⟩ :=
    exists_isGeodesicCurve_norm_curveVelocity_eq_dist_div (I := I) hab p' q'
  let γ := ofWithMetric ∘ θ
  refine ⟨γ, contMDiff_ofWithMetric.comp hθ, ?_, ?_, fun t ↦ ?_⟩
  · simp only [γ, Function.comp_apply, hp, p', ofWithMetric_toWithMetric]
  · simp only [γ, Function.comp_apply, hq, q', ofWithMetric_toWithMetric]
  have hmap : MDifferentiable I I (ofWithMetric : WithMetric (g a) → M) :=
    contMDiff_ofWithMetric.mdifferentiable (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hvel : curveVelocity I γ t =
      mfderiv I I (ofWithMetric : WithMetric (g a) → M) (θ t) (curveVelocity I θ t) :=
    curveVelocity_map (hmap (θ t)) (hθ.mdifferentiable (by norm_num) t)
  have hdist : (riemannianEDist I p' q').toReal = dist p' q' := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  simp only [γ, Function.comp_apply] at hvel ⊢
  rw [hvel, ← inner_def (x := θ t), real_inner_self_eq_norm_sq, hspeed, div_pow, ← hdist]

/-- There is a `C²` curve from `p` at time `a` to `q` at time `b` with continuous evolving
kinetic energy on `[a, b]`. Its kinetic integral is at most `C` times the squared `g a` distance
divided by `b - a`. -/
theorem exists_curve_kinetic_integral_le_of_inner_le
    {a b C : ℝ} (hab : a < b) (p q : M)
    (hcomplete : letI : MetricSpace (WithMetric (g a)) := .ofRiemannianMetric I _
      CompleteSpace (WithMetric (g a)))
    (hg : IsSmoothMetricFamilyOn g (Icc a b))
    (hC : ∀ t ∈ Ioo a b, ∀ x (v : TangentSpace I x),
      (g t).inner x v v ≤ C * (g a).inner x v v) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ) I 2 γ ∧ γ a = p ∧ γ b = q ∧
      ContinuousOn (fun t ↦ (g t).inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t))
        (Icc a b) ∧
      (∫ t in a..b, (g t).inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) ≤
        C * (riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) q)).toReal ^ 2 /
          (b - a) := by
  obtain ⟨γ, hγ, hp, hq, hspeed⟩ := exists_slice_curve_inner_eq_distance_sq g hab p q hcomplete
  have hv : ContMDiff 𝓘(ℝ) I.tangent 0
      (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t)) := by
    simp only [← curveVelocityLift_apply γ]
    exact hγ.contMDiff_curveVelocityLift (show (0 : ℕ∞ω) + 1 ≤ 2 by norm_num)
  have hcont := (hg.contMDiffOn_inner_comp (by simp)
    (contMDiff_id.contMDiffOn) (mapsTo_id _) hv.contMDiffOn hv.contMDiffOn).continuousOn
  refine ⟨γ, hγ, hp, hq, hcont, ?_⟩
  let d := (riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) q)).toReal
  have hint := hcont.intervalIntegrable_of_Icc (μ := volume) hab.le
  calc
    _ ≤ ∫ _ in a..b, C * (d ^ 2 / (b - a) ^ 2) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hab.le hint intervalIntegrable_const
        fun t ht ↦ (hC t ht _ _).trans_eq (congrArg (C * ·) (hspeed t))
    _ = C * d ^ 2 / (b - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      field_simp

/-- Finite-origin trace Harnack between points, with its exponent bounded by the intrinsic
distance of the earlier time slice. When the metrics decrease, take the factor `C = 1`. -/
theorem scalarCurvature_mul_sub_exp_le_of_trace_harnack_distance
    {T a b C : ℝ} (hTa : T ≤ a) (hab : a < b) (p q : M)
    (hcomplete : letI : MetricSpace (WithMetric (g a)) := .ofRiemannianMetric I _
      CompleteSpace (WithMetric (g a)))
    (hg : IsSmoothMetricFamilyOn g (Icc a b))
    (hC : ∀ t ∈ Ioo a b, ∀ x (v : TangentSpace I x),
      (g t).inner x v v ≤ C * (g a).inner x v v)
    (hRcont : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (Icc a b ×ˢ univ))
    (hR : ∀ t ∈ Ioo a b, ∀ x : M, MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ)
      (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (t, x))
    (hfinite : ∀ t ∈ Ioo a b, ∀ x (v : TangentSpace I x),
      0 ≤ deriv (fun s ↦ (g s).scalarCurvature x) t + (g t).scalarCurvature x / (t - T) +
        2 * mvfderiv I (g t).scalarCurvature x v +
        2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g t).toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v)) :
    (g a).scalarCurvature p * (a - T) * Real.exp
      (-(C * (riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) q)).toReal ^ 2) /
        (2 * (b - a))) ≤ (g b).scalarCurvature q * (b - T) := by
  obtain ⟨γ, hγ, hp, hq, hcont, henergy⟩ :=
    exists_curve_kinetic_integral_le_of_inner_le g hab p q hcomplete hg hC
  have hRic (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :=
    (g t).ricci_bounds_of_ricci_nonneg x ((g t).ricciTensor_self_nonneg_of_trace_harnack x
      (hfinite t ht x))
  have hRa : 0 ≤ (g a).scalarCurvature p := by
    refine le_on_closure (fun t ht ↦ (hRic t ht p).1) continuousOn_const ?_ ?_
    · rw [closure_Ioo hab.ne]
      exact hRcont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ ht ↦ ⟨ht, mem_univ _⟩)
    · rw [closure_Ioo hab.ne]
      exact ⟨le_rfl, hab.le⟩
  have hpath := scalarCurvature_mul_sub_exp_le_of_path_inequality g hTa hab.le γ
    (hγ.contMDiffOn.mdifferentiableOn (by norm_num))
    (hRcont.comp (continuousOn_id.prodMk hγ.continuous.continuousOn)
      (fun _ ht ↦ ⟨ht, mem_univ _⟩))
    (fun t ht ↦ hR t ht (γ t))
    (hcont.mono Ioo_subset_Icc_self) (hcont.intervalIntegrable_of_Icc hab.le)
    (fun t ht ↦ (g t).scalarCurvature_path_inequality_of_trace_harnack (curveVelocity I γ t)
      (hfinite t ht (γ t)))
  rw [hp, hq] at hpath
  apply le_trans ?_ hpath
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hRa (sub_nonneg.mpr hTa))
  rw [mul_comm 2, ← div_div, neg_div]
  exact div_le_div_of_nonneg_right (neg_le_neg henergy) (by norm_num)

/-- Trace Harnack inequalities with origins tending to negative infinity give an
intrinsic-distance comparison between any two included times. -/
theorem scalarCurvature_mul_exp_le_of_ancient_trace_harnack_distance
    {a b C : ℝ} (hab : a < b) (p q : M)
    (hcomplete : letI : MetricSpace (WithMetric (g a)) := .ofRiemannianMetric I _
      CompleteSpace (WithMetric (g a)))
    (hg : IsSmoothMetricFamilyOn g (Icc a b))
    (hC : ∀ t ∈ Ioo a b, ∀ x (v : TangentSpace I x),
      (g t).inner x v v ≤ C * (g a).inner x v v)
    (hRcont : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (Icc a b ×ˢ univ))
    (hR : ∀ t ∈ Ioo a b, ∀ x : M, MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ)
      (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (t, x))
    (hfinite : ∃ᶠ T : ℝ in atBot, ∀ t ∈ Ioo a b, ∀ x (v : TangentSpace I x),
      0 ≤ deriv (fun s ↦ (g s).scalarCurvature x) t + (g t).scalarCurvature x / (t - T) +
        2 * mvfderiv I (g t).scalarCurvature x v +
        2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g t).toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v)) :
    (g a).scalarCurvature p * Real.exp
      (-(C * (riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) q)).toReal ^ 2) /
        (2 * (b - a))) ≤ (g b).scalarCurvature q := by
  apply le_of_frequently_mul_sub_le (a := a) (b := b)
  apply (hfinite.and_eventually (eventually_le_atBot a)).mono
  intro T hT
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    scalarCurvature_mul_sub_exp_le_of_trace_harnack_distance g hT.2 hab p q hcomplete hg
      hC hRcont hR hT.1

/-- Frequently valid finite-origin trace Harnack inequalities along the Ricci flow equation
give the point-to-point ancient comparison with the actual distance of the earlier metric.
The terminal time `b` is included. -/
theorem scalarCurvature_le_mul_exp_of_ancient_trace_harnack_ricci_flow
    {a b : ℝ} (hab : a < b) (p q : M)
    (hcomplete : letI : MetricSpace (WithMetric (g a)) := .ofRiemannianMetric I _
      CompleteSpace (WithMetric (g a)))
    (hg : IsSmoothMetricFamilyOn g (Icc a b))
    (hRcont : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (Icc a b ×ˢ univ))
    (hR : ∀ t ∈ Ioo a b, ∀ x : M, MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ)
      (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (t, x))
    (hflow : ∀ t ∈ Ioo a b, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s ↦ (g s).inner x v v)
        (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g t).toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v)) (Icc a b) t)
    (hfinite : ∃ᶠ T : ℝ in atBot, ∀ t ∈ Ioo a b, ∀ x (v : TangentSpace I x),
      0 ≤ deriv (fun s ↦ (g s).scalarCurvature x) t + (g t).scalarCurvature x / (t - T) +
        2 * mvfderiv I (g t).scalarCurvature x v +
        2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g t).toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v)) :
    (g a).scalarCurvature p ≤ (g b).scalarCurvature q * Real.exp
      ((riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) q)).toReal ^ 2 /
        (2 * (b - a))) := by
  obtain ⟨T, hT⟩ := hfinite.exists
  have hC (t : ℝ) (ht : t ∈ Ioo a b) (x : M) (v : TangentSpace I x) :
      (g t).inner x v v ≤ 1 * (g a).inner x v v := by
    rw [one_mul]
    exact antitoneOn_inner_self_of_ricci_flow g (convex_Icc a b) x v
      (hg.contDiffOn_inner x v v).continuousOn
      (fun s hs ↦ hflow s (by simpa only [interior_Icc] using hs) x v)
      (fun s hs ↦ (g s).ricciTensor_self_nonneg_of_trace_harnack x
        (hT s (by simpa only [interior_Icc] using hs) x) v)
      ⟨le_rfl, hab.le⟩ (Ioo_subset_Icc_self ht) ht.1.le
  have h := scalarCurvature_mul_exp_le_of_ancient_trace_harnack_distance g hab p q
    hcomplete hg hC hRcont hR hfinite
  apply (div_le_iff₀ (Real.exp_pos _)).mp
  simpa only [one_mul, neg_div, Real.exp_neg, ← div_eq_mul_inv] using h

end TauCeti.Manifold
