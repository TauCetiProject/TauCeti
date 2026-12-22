/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Scalar Hessians along curves

Twice differentiating a scalar function along a curve gives its Hessian on the velocity and
its differential on the acceleration. In particular the second derivative along a geodesic
is exactly the diagonal scalar Hessian. The formula also holds for derivatives taken within a
parameter set with unique derivatives, such as `[0, ε)`
(`TauCeti.Manifold.hasDerivWithinAt_derivWithin_comp_curve`): on a manifold with boundary this
gives the one-sided second derivatives along a geodesic which starts at a boundary point. So a
function with `df(v) ≤ 0` and `Hess f(v, v) < 0` strictly decreases just after time `0` along a
geodesic with initial velocity `v`
(`TauCeti.Manifold.IsGeodesicCurveOnFrom.eventually_nhdsGT_lt_of_hessian_neg`).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold Set
open scoped ContDiff InnerProductSpace Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ}

section Curve

variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {t : ℝ}

variable {s : Set ℝ}

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private theorem eventuallyEq_derivWithin_comp_curve_inner_mgradient (hs : UniqueDiffOn ℝ s)
    (ht : t ∈ s) (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t)) (hγ : ContMDiffOn 𝓘(ℝ) I 2 γ s) :
    derivWithin (f ∘ γ) s =ᶠ[𝓝[s] t]
      fun r ↦ inner ℝ (mgradient I f (γ r)) (curveVelocityWithin I γ s r) := by
  have hfn := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hf
  filter_upwards [(hγ t ht).continuousWithinAt.tendsto.eventually hfn, self_mem_nhdsWithin]
    with r hfr hr
  rw [(hasDerivWithinAt_comp_curve (hfr.mdifferentiableAt two_ne_zero)
    (hasMFDerivWithinAt_curveVelocityWithin
      ((hγ r hr).mdifferentiableWithinAt two_ne_zero))).derivWithin (hs r hr),
    inner_mgradient]

/-- The scalar second derivative along a curve which is `C²` on a parameter set `s` with unique
derivatives, read within `s`, is the Hessian on the velocity within `s` plus the differential on
the covariant acceleration within `s`. On a manifold with boundary this computes one-sided second
derivatives, such as those of a curve on `[0, ε)` starting at a boundary point. -/
theorem hasDerivWithinAt_derivWithin_comp_curve (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t)) (hγ : ContMDiffOn 𝓘(ℝ) I 2 γ s) :
    HasDerivWithinAt (derivWithin (f ∘ γ) s)
      (hessian I f (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) +
        mvfderiv I f (γ t) (accelerationWithin (leviCivitaConnection I M) γ s t)) s t := by
  let _ : IsManifold I (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hgrad := contMDiffAt_mgradient (I := I) (f := f) (n := 1)
    (by simpa only [one_add_one_eq_two] using hf)
  have hγd := (hγ t ht).mdifferentiableWithinAt two_ne_zero
  have hG := (hgrad.mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt t hγd
  have hGcoord := differentiableWithinAt_sectionCoord γ (fun r ↦ mgradient I f (γ r)) hG
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hVcoord := differentiableWithinAt_sectionCoord_curveVelocityWithin γ hs hγ ht
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hd := (isMetricCompatible_leviCivitaConnection I).hasDerivWithinAt_inner_alongCurveWithin
    hγd hGcoord hVcoord
  rw [alongCurveWithin_pullback_curveVelocityWithin _ _ _ (hs t ht) hγd
      (hgrad.mdifferentiableAt (by simp)), ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
    ← accelerationWithin_def, inner_mgradient] at hd
  exact hd.congr_of_eventuallyEq_of_mem
    (eventuallyEq_derivWithin_comp_curve_inner_mgradient hs ht hf hγ) ht

/-- The scalar second derivative along a `C²` curve is its Hessian on the velocity plus its
differential on the acceleration. -/
theorem hasDerivAt_deriv_comp_curve
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t)) (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    HasDerivAt (deriv (f ∘ γ))
      (hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t) +
        mvfderiv I f (γ t) (acceleration (leviCivitaConnection I M) γ t)) t := by
  -- Apply the within-set formula on an open ball about `t` on which `γ` is `C²`.
  obtain ⟨u, hu, hγu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hγ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
  have hB : Metric.ball t ε ∈ 𝓝 t := Metric.ball_mem_nhds t hε
  have h := hasDerivWithinAt_derivWithin_comp_curve Metric.isOpen_ball.uniqueDiffOn
    (Metric.mem_ball_self hε) hf (hγu.mono hball)
  rw [curveVelocityWithin_of_mem_nhds hB, accelerationWithin_of_mem_nhds _ _ hB] at h
  refine (h.hasDerivAt hB).congr_of_eventuallyEq ?_
  filter_upwards [hB] with r hr
  exact (derivWithin_of_isOpen Metric.isOpen_ball hr).symm

/-- At a point where the acceleration vanishes, the diagonal Hessian is the ordinary second
derivative along the curve. -/
theorem deriv_deriv_comp_curve_of_acceleration_eq_zero
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t)) (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t)
    (ha : acceleration (leviCivitaConnection I M) γ t = 0) :
    deriv (deriv (f ∘ γ)) t =
      hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t) := by
  simpa only [ha, map_zero, add_zero] using (hasDerivAt_deriv_comp_curve hf hγ).deriv

/-- Along a geodesic on a parameter set `s`, the scalar second derivative read within `s` is the
diagonal Hessian on the velocity within `s`. -/
theorem IsGeodesicCurveOn.hasDerivWithinAt_derivWithin_comp
    (hγ : IsGeodesicCurveOn I γ s) (ht : t ∈ s) (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t)) :
    HasDerivWithinAt (derivWithin (f ∘ γ) s)
      (hessian I f (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t)) s t := by
  simpa only [hγ.accelerationWithin_eq_zero t ht, map_zero, add_zero] using
    hasDerivWithinAt_derivWithin_comp_curve hγ.uniqueDiffOn ht hf hγ.contMDiffOn

/-- **A function decreases along a geodesic where its Hessian is negative.** Let `γ` be a geodesic
on a parameter set `s` which is a neighbourhood of `0` within `[0, ∞)`, starting at `p` with
velocity `v`, and let `f` be `C²` at `p` with `df_p(v) ≤ 0` and `Hess f_p(v, v) < 0`. Then
`f (γ r) < f p` for every `r > 0` close to `0`. Only the one-sided derivatives of `f ∘ γ` at `0`
enter, so `p` may be a boundary point. -/
theorem IsGeodesicCurveOnFrom.eventually_nhdsGT_lt_of_hessian_neg {p : M}
    {v : TangentSpace I p} (hγ : IsGeodesicCurveOnFrom I γ s p v) (hs : s ∈ 𝓝[≥] 0)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f p) (hd : mvfderiv I f p v ≤ 0)
    (hH : hessian I f p v v < 0) : ∀ᶠ r in 𝓝[>] 0, f (γ r) < f p := by
  -- Restrict to a parameter interval `[0, u) ⊆ s`.
  obtain ⟨u, hu, hus⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hs
  have h0u : (0 : ℝ) ∈ Ico 0 u := ⟨le_rfl, hu⟩
  replace hγ := hγ.mono (uniqueDiffOn_Ico 0 u) hus h0u
  have hgeo := hγ.isGeodesicCurveOn
  have hp : γ 0 = p := hγ.base_eq
  subst hp
  have hv : curveVelocityWithin I γ (Ico 0 u) 0 = v := eq_of_heq hγ.velocity_heq
  subst hv
  have hI : Ico 0 u ∈ 𝓝[≥] (0 : ℝ) := Ico_mem_nhdsGE hu
  -- Near `0`, `f ∘ γ` has a derivative within `[0, ∞)`, its derivative within `[0, u)`.
  have hnear : ∀ᶠ r in 𝓝[≥] 0, HasDerivWithinAt (f ∘ γ) (derivWithin (f ∘ γ) (Ico 0 u) r)
      (Ici 0) r := by
    filter_upwards [hI, nhdsWithin_le_of_mem hI ((hgeo.continuousOn 0 h0u).tendsto.eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hf))] with r hr hfr
    refine (hasDerivWithinAt_comp_curve (hfr.mdifferentiableAt two_ne_zero)
      (hasMFDerivWithinAt_curveVelocityWithin (hgeo.mdifferentiableOn r hr))
      ).differentiableWithinAt.hasDerivWithinAt.mono_of_mem_nhdsWithin ?_
    rw [← Ici_inter_Iio]
    exact inter_mem_nhdsWithin _ (Iio_mem_nhds hr.2)
  have hd0 := (hasDerivWithinAt_comp_curve (hf.mdifferentiableAt two_ne_zero)
    (hasMFDerivWithinAt_curveVelocityWithin (hgeo.mdifferentiableOn 0 h0u))).derivWithin
    (uniqueDiffOn_Ico 0 u 0 h0u)
  exact eventually_nhdsGT_gt_of_hasDerivWithinAt_Ici_neg hnear (hd0 ▸ hd)
    ((hgeo.hasDerivWithinAt_derivWithin_comp h0u hf).mono_of_mem_nhdsWithin hI) hH

end Curve

section Exponential

variable [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {x : M}

/-- A differentiable scalar function has directional derivative along the radial exponential
curve at its base point. -/
theorem hasDerivAt_comp_riemannianExp_smul (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (v : TangentSpace I x) :
    HasDerivAt (fun s : ℝ ↦ f (riemannianExp I M x (s • v))) (mvfderiv I f x v) 0 := by
  simpa only [Function.comp_def, id_eq, one_smul] using
    (hasFDerivAt_comp_riemannianExp_zero hf).comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id (0 : ℝ)).smul_const v) (by simp)

/-- A continuously differentiable scalar function composed with a radial exponential
curve is differentiable for parameters near zero. -/
theorem eventually_differentiableAt_comp_riemannianExp_smul
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f x) (v : TangentSpace I x) :
    ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t ↦ f (riemannianExp I M x (t • v))) s := by
  let c := fun s : ℝ ↦ riemannianExp I M x (s • v)
  have hc : ContMDiffAt 𝓘(ℝ) I 1 c 0 :=
    (contMDiffAt_riemannianExp_smul_zero x v).of_le (by simp)
  have hz : c 0 = x := by simp [c]
  have hfc : ContMDiffAt I 𝓘(ℝ) 1 f (c 0) := hz ▸ hf
  have h := contMDiffAt_iff_contDiffAt.mp (hfc.comp 0 hc)
  exact (h.eventually (by norm_num)).mono fun _ ht ↦ ht.differentiableAt one_ne_zero

/-- The derivative of the first derivative along a radial exponential curve at zero is the
diagonal Hessian of the scalar function at the base point. -/
theorem hasDerivAt_deriv_comp_riemannianExp (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (v : TangentSpace I x) :
    HasDerivAt (deriv (fun s : ℝ ↦ f (riemannianExp I M x (s • v))))
      (hessian I f x v v) 0 := by
  let c := fun s : ℝ ↦ riemannianExp I M x (s • v)
  have hc : ContMDiffAt 𝓘(ℝ) I 2 c 0 :=
    (contMDiffAt_riemannianExp_smul_zero x v).of_le (by simp)
  have hceq : c = maximalGeodesic I M x v := funext fun s ↦ riemannianExp_smul x v s
  have ha : acceleration (leviCivitaConnection I M) c 0 = 0 := by
    rw [hceq]
    exact acceleration_maximalGeodesic_eq_zero (zero_mem_geodesicInterval (I := I) (v := v))
  have hz : c 0 = x := by simp [c]
  have hv : curveVelocity I c 0 = v := curveVelocity_riemannianExp_smul_zero x v
  have h := hasDerivAt_deriv_comp_curve (by simpa only [hz] using hf) hc
  rw [ha, map_zero, add_zero, hz, hv] at h
  simpa only [c, Function.comp_def] using h

/-- The second derivative of `s ↦ f (riemannianExp I M x (s • v))` at `s = 0` equals
the diagonal Hessian of `f` at the base point `x`. -/
theorem deriv_deriv_comp_riemannianExp (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (v : TangentSpace I x) :
    deriv (deriv (fun s : ℝ ↦ f (riemannianExp I M x (s • v)))) 0 =
      hessian I f x v v :=
  (hasDerivAt_deriv_comp_riemannianExp hf v).deriv

end Exponential

end TauCeti.Manifold
