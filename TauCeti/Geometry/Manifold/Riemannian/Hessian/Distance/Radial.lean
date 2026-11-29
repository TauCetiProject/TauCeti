/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Distance
public import TauCeti.Analysis.InnerProductSpace.Sphere.Curve
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.IntegralCurve
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Radial Hessian endomorphisms and exponential Jacobi fields

On a metric normal ball, the distance gradient is the unit radial velocity. Its covariant
derivative restricts to a symmetric endomorphism of the orthogonal complement of that radial
direction. For a smooth family of unit initial directions `e(u)`, the transverse variation
is the actual exponential Jacobi field

`J(s) = d(exp_p)_(s e(u)) (s e'(u))`.

Torsion-free mixed differentiation gives `D_s J = ∇_J grad r`. Pairing this identity gives
the distance Hessian directly in terms of the native Jacobi field and its native along-curve
covariant derivative. All results retain actual metric normal-ball hypotheses.

See J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 11.
-/

public noncomputable section

open ModelWithCorners (hessian_eq_inner_leviCivitaConnection_mgradient)
open Bundle CovariantDerivative Filter Metric Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold.IsNormalDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {p q : M} {U : Set (TangentSpace I p)} {R t : ℝ}

/-- The radial Hessian endomorphism of the orthogonal complement of the unit distance gradient,
obtained by restricting the native Levi–Civita derivative of that gradient. -/
def radialHessian (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    (hq : q ∈ Metric.ball p R) (hne : q ≠ p) :
    (ℝ ∙ mgradient I (fun x ↦ dist p x) q)ᗮ →L[ℝ]
      (ℝ ∙ mgradient I (fun x ↦ dist p x) q)ᗮ :=
  (leviCivitaConnection I M (mgradient I (fun x ↦ dist p x)) q).restrict (fun v _ ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
      ← hessian_eq_inner_leviCivitaConnection_mgradient,
      hessian_symm q ((h.contMDiffAt_dist hU hq hne).of_le (by simp))]
    exact h.hessian_dist_mgradient_eq_zero hU hq v)

/-- The radial Hessian acts by the covariant derivative of the distance gradient. -/
theorem radialHessian_apply (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    (hq : q ∈ Metric.ball p R) (hne : q ≠ p)
    (v : (ℝ ∙ mgradient I (fun x ↦ dist p x) q)ᗮ) :
    (h.radialHessian hU hq hne v : TangentSpace I q) =
      leviCivitaConnection I M (mgradient I (fun x ↦ dist p x)) q v := by rfl

/-- Pairing the radial Hessian endomorphism is the native scalar distance Hessian. -/
theorem inner_radialHessian (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    (hq : q ∈ Metric.ball p R) (hne : q ≠ p)
    (v w : (ℝ ∙ mgradient I (fun x ↦ dist p x) q)ᗮ) :
    ⟪h.radialHessian hU hq hne v, w⟫_ℝ = hessian I (fun x ↦ dist p x) q v w := by
  change ⟪(h.radialHessian hU hq hne v : TangentSpace I q), (w : TangentSpace I q)⟫_ℝ = _
  rw [radialHessian_apply, hessian_eq_inner_leviCivitaConnection_mgradient]

/-- The radial Hessian endomorphism is symmetric. -/
theorem inner_radialHessian_comm (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    (hq : q ∈ Metric.ball p R) (hne : q ≠ p)
    (v w : (ℝ ∙ mgradient I (fun x ↦ dist p x) q)ᗮ) :
    ⟪h.radialHessian hU hq hne v, w⟫_ℝ = ⟪v, h.radialHessian hU hq hne w⟫_ℝ := by
  rw [inner_radialHessian, real_inner_comm, inner_radialHessian,
    hessian_symm q ((h.contMDiffAt_dist hU hq hne).of_le (by simp))]


/-- Unit-speed radial geodesics are integral curves of the distance gradient on a metric
normal ball away from its centre. -/
theorem curveVelocity_riemannianExp_smul_eq_mgradient_dist
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    {v : TangentSpace I p} (hv : ‖v‖ = 1) (ht : 0 < t) (htR : t < R) :
    curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t =
      mgradient I (fun x ↦ dist p x) (riemannianExp I M p (t • v)) := by
  have hnorm : ‖t • v‖ = t := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  have hball : t • v ∈ Metric.ball 0 R := by rwa [mem_ball_zero_iff, hnorm]
  rw [curveVelocity_riemannianExp_smul (h.subset_expDomain (hU hball)),
    h.mgradient_dist_riemannianExp hU hball, hnorm]
  erw [map_smul]
  rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- The variational equation of the distance gradient along a family of unit radial geodesics,
using the native along-curve derivative and the native Levi–Civita connection. -/
theorem alongCurve_radialVariation_eq_covariantDerivative_mgradient
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    {e : ℝ → TangentSpace I p} (he : ContDiff ℝ 2 e) (henorm : ∀ u, ‖e u‖ = 1)
    (u : ℝ) (ht : 0 < t) (htR : t < R) :
    alongCurve (leviCivitaConnection I M)
      (fun s : ℝ ↦ riemannianExp I M p (s • e u))
      (fun s ↦ curveVelocity I (fun a : ℝ ↦ riemannianExp I M p (s • e a)) u) t =
    leviCivitaConnection I M (mgradient I (fun x ↦ dist p x))
      (riemannianExp I M p (t • e u))
      (curveVelocity I (fun a : ℝ ↦ riemannianExp I M p (t • e a)) u) := by
  let F := fun a s : ℝ ↦ riemannianExp I M p (s • e a)
  have hnorm : ‖t • e u‖ = t := by
    rw [norm_smul, henorm, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  have hball : t • e u ∈ Metric.ball 0 R := by rwa [mem_ball_zero_iff, hnorm]
  have hq : F u t ∈ Metric.ball p R := by
    rw [mem_ball', h.dist_riemannianExp_eq_of_mem_ball hU hball, hnorm]
    exact htR
  have hne : F u t ≠ p := by
    intro heq
    have hd := h.dist_riemannianExp_eq_of_mem_ball hU hball
    change dist p (F u t) = _ at hd
    rw [heq, dist_self, hnorm] at hd
    exact ht.ne' hd.symm
  have hvec : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ z.2 • e z.1) :=
    contDiff_snd.smul (he.comp contDiff_fst)
  have hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (u, t) :=
    ((contMDiffAt_riemannianExp (h.subset_expDomain (hU hball))).of_le (by simp)).comp
      (u, t) hvec.contMDiff.contMDiffAt
  have : IsManifold I (1 + 1) M := .of_le (n := ∞) (by norm_cast)
  have hX : MDiffAt (T% (mgradient I (fun x ↦ dist p x))) (F u t) :=
    (contMDiffAt_mgradient (n := 1)
      ((h.contMDiffAt_dist hU hq hne).of_le (by simp))).mdifferentiableAt (by simp)
  exact alongCurve_curveVelocity_eq_covariantDerivative (leviCivitaConnection I M)
    ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I))
    hF hX (Filter.Eventually.of_forall fun a ↦
      h.curveVelocity_riemannianExp_smul_eq_mgradient_dist hU (henorm a) ht htR)

/-- The distance Hessian paired with an exponential Jacobi field is its covariant radial
derivative paired with the second argument. -/
theorem inner_alongCurve_radialJacobi_eq_hessian_dist
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    {e : ℝ → TangentSpace I p} (he : ContDiff ℝ 2 e) (henorm : ∀ a, ‖e a‖ = 1)
    {u : ℝ} {w : TangentSpace I p} (he' : HasDerivAt e w u)
    (ht : 0 < t) (htR : t < R)
    (z : TangentSpace I (riemannianExp I M p (t • e u))) :
    ⟪alongCurve (leviCivitaConnection I M)
      (fun s : ℝ ↦ riemannianExp I M p (s • e u))
      (fun s ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
        (s • e u) (s • w)) t, z⟫_ℝ =
      hessian I (fun x ↦ dist p x) (riemannianExp I M p (t • e u))
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • e u) (t • w)) z := by
  have hfield : ∀ᶠ s in 𝓝 t,
      curveVelocity I (fun a : ℝ ↦ riemannianExp I M p (s • e a)) u =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • e u) (s • w) := by
    filter_upwards [Ioo_mem_nhds ht htR] with s hs
    have hball : s • e u ∈ Metric.ball 0 R := by
      rw [mem_ball_zero_iff, norm_smul, henorm, mul_one, Real.norm_eq_abs, abs_of_pos hs.1]
      exact hs.2
    exact curveVelocity_riemannianExp_comp (he'.const_smul s)
      (h.subset_expDomain (hU hball))
  have hbridge := h.alongCurve_radialVariation_eq_covariantDerivative_mgradient hU he henorm
    u ht htR
  rw [alongCurve_congr (leviCivitaConnection I M) _ _ hfield,
    hfield.self_of_nhds] at hbridge
  rw [hessian_eq_inner_leviCivitaConnection_mgradient]
  exact congrArg (fun v : TangentSpace I (riemannianExp I M p (t • e u)) ↦ ⟪v, z⟫_ℝ) hbridge

/-- Every transverse initial vector gives a native exponential Jacobi field whose covariant
radial derivative is the distance Hessian applied to that field. -/
theorem inner_alongCurve_radialJacobi_eq_hessian_dist_of_inner_eq_zero
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    {v w : TangentSpace I p} (hv : ‖v‖ = 1) (hw : ⟪v, w⟫_ℝ = 0)
    (ht : 0 < t) (htR : t < R)
    (z : TangentSpace I (riemannianExp I M p (t • v))) :
    ⟪alongCurve (leviCivitaConnection I M)
      (fun s : ℝ ↦ riemannianExp I M p (s • v))
      (fun s ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) (s • w)) t,
      z⟫_ℝ = hessian I (fun x ↦ dist p x) (riemannianExp I M p (t • v))
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w)) z := by
  obtain ⟨e, he, henorm, he0, he'⟩ := TauCeti.exists_contDiff_norm_eq_one_hasDerivAt hv hw
  have hh := h.inner_alongCurve_radialJacobi_eq_hessian_dist hU
    (he.of_le (by simp)) henorm he' ht htR z
  erw [he0] at hh
  exact hh

end TauCeti.Manifold.IsNormalDomain
