/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.CriticalHessian
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Topology.Order.Sublevel

/-!
# Sublevel sets near an isotropic minimum

At a critical point where the Hessian is a scalar multiple of the metric, the increment of
the function is asymptotic to that scalar times half the squared distance. On a compact
manifold, sublevel sets approaching a unique minimum are therefore squeezed between two
geodesic balls with asymptotically sharp radii.

## References

* [frenzymath/lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions)
* [frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Asymptotics Bundle Filter Manifold Metric Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {f : M → ℝ} {p : M} {a : ℝ}

/-- At an isotropic critical point, the quadratic term of the function is a multiple of the
squared Riemannian distance. -/
theorem isLittleO_sub_half_mul_dist_sq_of_hessian_eq_mul_norm_sq
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f p) (hp : p ∈ criticalPoints I f)
    (hhess : ∀ v : TangentSpace I p, hessian I f p v v = a * ‖v‖ ^ 2) :
    (fun x ↦ f x - f p - a / 2 * dist p x ^ 2) =o[𝓝 p] fun x ↦ dist p x ^ 2 := by
  obtain ⟨r, hr, hnormal⟩ := exists_isNormalDomain_ball (I := I) p
  let e := riemannianExp I M p
  have he : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I 2 e 0 :=
    (contMDiffAt_riemannianExp (zero_mem_expDomain p)).of_le (by simp)
  have he0 : e 0 = p := riemannianExp_zero p
  have hcomp : ContDiffAt ℝ 2 (f ∘ e) 0 :=
    (contMDiffAt_iff_contDiffAt.mp ((he0.symm ▸ hf).comp 0 he))
  have hderiv : fderiv ℝ (f ∘ e) 0 = 0 := by
    rw [(hasFDerivAt_comp_riemannianExp_zero (hf.mdifferentiableAt two_ne_zero)).fderiv]
    exact mem_criticalPoints.mp hp
  have hsecond (v : TangentSpace I p) :
      fderiv ℝ (fderiv ℝ (f ∘ e)) 0 v v = a * ‖v‖ ^ 2 := by
    have h := criticalHessian_comp_apply he0 hf he hp v v
    simp only [criticalHessian_modelSpace, e, mfderiv_riemannianExp_apply_zero] at h
    exact h.trans ((hessian_eq_criticalHessian hf BoundarylessManifold.isInteriorPoint
      (mem_criticalPoints.mp hp) v v).symm.trans (hhess v))
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hTaylor := hcomp.isLittleO_sub_taylor_two.bound hε
  obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff_ball.mp hTaylor
  let s := min r δ
  have hs : 0 < s := lt_min hr hδ
  have hsr : Metric.ball (0 : TangentSpace I p) s ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball (min_le_left r δ)
  filter_upwards [Metric.ball_mem_nhds p hs] with x hx
  rw [← hnormal.image_riemannianExp_ball_eq_ball hsr] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  have hdist := hnormal.dist_riemannianExp_eq_of_mem_ball hsr hv
  have hvδ := Metric.ball_subset_ball (min_le_right r δ) hv
  have hlinear : fderiv ℝ (f ∘ e) 0 v = 0 := by simp [hderiv]
  have hquad : (2⁻¹ : ℝ) * (a * ‖v‖ ^ 2) = a / 2 * ‖v‖ ^ 2 := by ring
  have habs : |‖v‖ ^ 2| = ‖v‖ ^ 2 := abs_of_nonneg (sq_nonneg ‖v‖)
  have hv' : |f (e v) - f p - a / 2 * ‖v‖ ^ 2| ≤ ε * ‖v‖ ^ 2 := by
    simpa only [Function.comp_apply, sub_zero, hlinear, he0, hsecond, smul_eq_mul, hquad,
      Real.norm_eq_abs, habs] using hδbound v hvδ
  rw [hdist]
  simpa only [Real.norm_eq_abs, habs] using hv'

/-- On a compact manifold, sublevels of a function with a unique isotropic minimum eventually
contain the ball from any larger quadratic coefficient and are contained in the ball from any
smaller positive coefficient. -/
theorem eventually_ball_subset_strictSublevel_subset_ball_of_hessian_eq_mul_norm_sq
    [CompactSpace M]
    (hf : Continuous f) (hfp : ContMDiffAt I 𝓘(ℝ) 2 f p)
    (hmin : ∀ x, f p ≤ f x) (huniq : ∀ x, f x = f p → x = p)
    (hhess : ∀ v : TangentSpace I p, hessian I f p v v = a * ‖v‖ ^ 2)
    {l u : ℝ} (hl : 0 < l) (hla : l < a / 2) (hau : a / 2 < u) :
    ∀ᶠ t in 𝓝[>] f p,
      Metric.ball p (Real.sqrt ((t - f p) / u)) ⊆ {x | f x < t} ∧
      {x | f x < t} ⊆ Metric.ball p (Real.sqrt ((t - f p) / l)) := by
  have hu : 0 < u := hl.trans (hla.trans hau)
  have hlocal := (isMinOn_univ_iff.mpr hmin).isLocalMin Filter.univ_mem
  have hp := hlocal.mem_criticalPoints (I := I) BoundarylessManifold.isInteriorPoint
  have hTaylor := isLittleO_sub_half_mul_dist_sq_of_hessian_eq_mul_norm_sq hfp hp hhess
  have hcoeff : ∀ᶠ x in 𝓝 p, l * dist p x ^ 2 ≤ f x - f p ∧ f x - f p ≤ u * dist p x ^ 2 := by
    filter_upwards [hTaylor.bound (lt_min (sub_pos.mpr hla) (sub_pos.mpr hau))] with x hx
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), abs_le] at hx
    have hlow := mul_le_mul_of_nonneg_right (min_le_left (a / 2 - l) (u - a / 2))
      (sq_nonneg (dist p x))
    have hupp := mul_le_mul_of_nonneg_right (min_le_right (a / 2 - l) (u - a / 2))
      (sq_nonneg (dist p x))
    exact ⟨by nlinarith only [hlow, hx.1], by nlinarith only [hupp, hx.2]⟩
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp hcoeff
  obtain ⟨ε, hε, hloc⟩ := exists_pos_sublevel_subset_of_unique_min
    (isClosed_Iic.preimage hf).isCompact hf.continuousOn (lt_add_one (f p))
    (fun x hx ↦ huniq x (hx.antisymm (hmin x))) (Metric.ball_mem_nhds p hr)
  have hc : Continuous (fun t : ℝ ↦ Real.sqrt ((t - f p) / u)) := by fun_prop
  have hsmall : ∀ᶠ t in 𝓝[>] f p, Real.sqrt ((t - f p) / u) < r :=
    (hc.continuousAt.eventually_lt_const (by simpa using hr)).filter_mono nhdsWithin_le_nhds
  have hnear : ∀ᶠ t in 𝓝[>] f p, t < f p + ε :=
    (gt_mem_nhds (lt_add_of_pos_right _ hε)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hnear, hsmall, self_mem_nhdsWithin] with t htnear htsmall ht
  have ht' : 0 < t - f p := sub_pos.mpr ht
  constructor
  · intro x hx
    have hdist : dist p x < Real.sqrt ((t - f p) / u) := by
      simpa [Metric.mem_ball, dist_comm] using hx
    have hsq := (sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mpr hdist
    rw [Real.sq_sqrt (div_nonneg ht'.le hu.le)] at hsq
    have hlt := (lt_div_iff₀ hu).mp hsq
    have hupper := (hb x (Metric.ball_subset_ball htsmall.le hx)).2
    rw [mul_comm (dist p x ^ 2) u] at hlt
    exact (sub_lt_sub_iff_right (f p)).mp (hupper.trans_lt hlt)
  · intro x hx
    rw [Metric.mem_ball, dist_comm]
    apply (sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (div_nonneg ht'.le hl.le)]
    exact (lt_div_iff₀ hl).mpr (by
      rw [mul_comm]
      exact (hb x (hloc (hx.trans htnear).le)).1.trans_lt (sub_lt_sub_right hx _))

end TauCeti.Manifold
