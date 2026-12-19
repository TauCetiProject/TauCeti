/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Ricci
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.MeasureTheory.Integral.Dilation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Relative volume comparison on normal balls

For nonnegative Ricci curvature, the exponential density decreases along normal rays.
Dilating the tangent ball compares the volumes at two radii inside a normal domain.
In particular, the smaller ball has the Euclidean lower fraction of the volume of the
larger ball. The normalized volume is antitone through the specified normal radius.
A ball at another center gives a lower bound when it fits inside the larger ball.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 11.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace TauCeti.Manifold.IsNormalDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {p : M} {U : Set (TangentSpace I p)}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **Relative volume comparison before the cut locus.** If the tangent ball of radius `t`
lies in a normal domain and Ricci curvature is nonnegative on the geodesic ball of radius
`t`, shrinking the radius to `s` retains at least the Euclidean fraction of its volume. -/
theorem ofReal_div_pow_mul_riemannianVolume_ball_le_of_ricci_nonneg
    (h : IsNormalDomain I M p U) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hsub : Metric.ball (0 : TangentSpace I p) t ⊆ U)
    (hRic : ∀ q ∈ Metric.ball p t, ∀ v : TangentSpace I q,
      0 ≤ (leviCivitaConnection I M).ricciTensor q v v) :
    ENNReal.ofReal ((s / t) ^ Module.finrank ℝ E) * riemannianVolume I M (Metric.ball p t) ≤
      riemannianVolume I M (Metric.ball p s) := by
  have ht := hs.trans_le hst
  have hc : 0 < s / t := div_pos hs ht
  have hc₁ : s / t ≤ 1 := (div_le_one ht).mpr hst
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let A := tangentEuclideanEquiv (I := I) p
  let g : F → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (LinearMap.normDet (U := TangentSpace I p)
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (A x)).toLinearMap)
  have hdensity (x : F) (hx : x ∈ Metric.ball 0 t) : g x ≤ g ((s / t) • x) := by
    have hAx : A x ∈ Metric.ball (0 : TangentSpace I p) t := by
      rwa [mem_ball_zero_iff, A.norm_map, ← mem_ball_zero_iff]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm := h.antitoneOn_normDet_mfderiv_riemannianExp_smul_of_ricci_nonneg
      (hsub hAx) (fun u hu ↦ ?_) ⟨hc, hc₁⟩ ⟨zero_lt_one, le_rfl⟩ hc₁
    · rw [A.map_smul]
      dsimp only at hm
      rwa [one_smul] at hm
    · refine hRic _ ?_ _
      rw [← h.image_riemannianExp_ball_eq_ball hsub]
      exact mem_image_of_mem _
        (((convex_ball _ t).starConvex (Metric.mem_ball_self ht)).smul_mem hAx hu.1.le hu.2.le)
  have hpre : (fun x : F ↦ (s / t) • x) ⁻¹' Metric.ball 0 s = Metric.ball 0 t := by
    simpa only [smul_zero, Real.norm_eq_abs, abs_of_pos hc, div_mul_cancel₀ _ ht.ne'] using
      TauCeti.preimage_smul_ball_smul_norm (0 : F) (c := s / t) (norm_pos_iff.mpr hc.ne') t
  have hscale := (volume : Measure F).setLIntegral_comp_add_smul g 0 hc.ne' (Metric.ball 0 s)
  simp only [zero_add, hpre, F, finrank_euclideanSpace_fin,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le _))] at hscale
  have hle := setLIntegral_mono' (μ := (volume : Measure F)) measurableSet_ball hdensity
  rw [hscale] at hle
  rw [h.riemannianVolume_ball_eq_setLIntegral_normDet A hsub,
    h.riemannianVolume_ball_eq_setLIntegral_normDet A ((ball_subset_ball hst).trans hsub)]
  apply (ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.mpr (pow_pos hc _)).ne'
    ENNReal.ofReal_ne_top).2
  simpa only [ENNReal.ofReal_inv_of_pos (pow_pos hc _)] using hle

/-- **Normal-ball Bishop–Gromov comparison for nonnegative Ricci curvature.** The
volume of a ball divided by its radius to the dimension is antitone on the positive
radii up to a specified normal radius. -/
theorem antitoneOn_riemannianVolume_ball_div_pow_of_ricci_nonneg
    (h : IsNormalDomain I M p U) {R : ℝ}
    (hsub : Metric.ball (0 : TangentSpace I p) R ⊆ U)
    (hRic : ∀ q ∈ Metric.ball p R, ∀ v : TangentSpace I q,
      0 ≤ (leviCivitaConnection I M).ricciTensor q v v) :
    AntitoneOn (fun r ↦ riemannianVolume I M (Metric.ball p r) /
      ENNReal.ofReal (r ^ Module.finrank ℝ E)) (Ioc 0 R) := by
  intro s hs t ht hst
  have hball : Metric.ball (0 : TangentSpace I p) t ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball ht.2
  have hm := h.ofReal_div_pow_mul_riemannianVolume_ball_le_of_ricci_nonneg hs.1 hst
    (hball.trans hsub) (fun q hq ↦ hRic q (Metric.ball_subset_ball ht.2 hq))
  rw [div_pow, ENNReal.ofReal_div_of_pos (pow_pos ht.1 _)] at hm
  dsimp only
  apply (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr (pow_pos hs.1 _)).ne')
    (.inl ENNReal.ofReal_ne_top)).2
  calc
    _ = ENNReal.ofReal (s ^ Module.finrank ℝ E) /
        ENNReal.ofReal (t ^ Module.finrank ℝ E) *
        riemannianVolume I M (Metric.ball p t) := by
      simp only [ENNReal.div_eq_inv_mul]
      ac_rfl
    _ ≤ _ := hm

/-- **Relative volume comparison after moving the center.** If the distance between the
centers plus the original radius is at most the outer normal radius, the small ball at the
new center retains at least the indicated fraction of the original ball's volume. -/
theorem ofReal_div_pow_mul_riemannianVolume_ball_le_of_add_dist_le_of_ricci_nonneg
    (h : IsNormalDomain I M p U) {q : M} {r s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hcontain : r + dist q p ≤ t)
    (hsub : Metric.ball (0 : TangentSpace I p) t ⊆ U)
    (hRic : ∀ x ∈ Metric.ball p t, ∀ v : TangentSpace I x,
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v) :
    ENNReal.ofReal ((s / t) ^ Module.finrank ℝ E) * riemannianVolume I M (Metric.ball q r) ≤
      riemannianVolume I M (Metric.ball p s) :=
  (mul_le_mul_right (measure_mono (Metric.ball_subset_ball' hcontain)) _).trans
    (h.ofReal_div_pow_mul_riemannianVolume_ball_le_of_ricci_nonneg hs hst hsub hRic)

end TauCeti.Manifold.IsNormalDomain
