/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential

/-!
# Scalar Hessians along curves

Twice differentiating a scalar function along a curve gives its Hessian on the velocity and
its differential on the acceleration. In particular the second derivative along a geodesic
is exactly the diagonal scalar Hessian.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold
open scoped ContDiff InnerProductSpace Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {γ : ℝ → M} {t : ℝ}

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private theorem eventually_derivWithin_comp_curve_eq_inner_mgradient
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t)) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) :
    derivWithin (f ∘ γ) s =ᶠ[𝓝[s] t]
      fun r ↦ inner ℝ (mgradient I f (γ r)) (curveVelocityWithin I γ s r) := by
  have hfn := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hf
  have hγt := (hγ.continuousOn t ht).tendsto
  filter_upwards [eventually_mem_nhdsWithin, hγt.eventually hfn] with r hrs hfr
  rw [(hasDerivWithinAt_comp_curve (hfr.mdifferentiableAt two_ne_zero)
    (hasMFDerivWithinAt_curveVelocityWithin
      (hγ.mdifferentiableOn two_ne_zero r hrs))).derivWithin (hs r hrs),
    inner_mgradient]

/-- The scalar second within-derivative along a `C²` curve on a parameter set with unique
derivatives is its Hessian on the within-set velocity plus its differential on the covariant
acceleration. -/
theorem hasDerivWithinAt_derivWithin_comp_curve
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t)) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) :
    HasDerivWithinAt (derivWithin (f ∘ γ) s)
      (hessian I f (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) +
        mvfderiv I f (γ t) (accelerationWithin (leviCivitaConnection I M) γ s t)) s t := by
  let _ : IsManifold I (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hgrad := contMDiffAt_mgradient (I := I) (f := f) (n := 1)
    (by simpa only [one_add_one_eq_two] using hf)
  have hγd := hγ.mdifferentiableOn two_ne_zero t ht
  have hG := (hgrad.mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt t hγd
  have hGcoord := differentiableWithinAt_sectionCoord γ (fun r ↦ mgradient I f (γ r)) hG
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hVcoord := differentiableWithinAt_sectionCoord_curveVelocityWithin γ hs hγ ht
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hd := (isMetricCompatible_leviCivitaConnection I).hasDerivWithinAt_inner_alongCurveWithin
    hγd hGcoord hVcoord
  rw [alongCurveWithin_pullback_curveVelocityWithin _ _ _ (hs t ht) hγd
      (hgrad.mdifferentiableAt (by simp)),
    ← I.hessian_eq_inner_leviCivitaConnection_mgradient, ← accelerationWithin_def,
    inner_mgradient] at hd
  have hev := eventually_derivWithin_comp_curve_eq_inner_mgradient hs ht hf hγ
  exact hd.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ht)

/-- At a point of a parameter set with unique derivatives where the covariant acceleration vanishes,
the diagonal Hessian is the second within-derivative along the curve. -/
theorem derivWithin_derivWithin_comp_curve_of_accelerationWithin_eq_zero
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t)) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s)
    (ha : accelerationWithin (leviCivitaConnection I M) γ s t = 0) :
    derivWithin (derivWithin (f ∘ γ) s) s t =
      hessian I f (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) := by
  simpa only [ha, map_zero, add_zero] using
    (hasDerivWithinAt_derivWithin_comp_curve hs ht hf hγ).derivWithin (hs t ht)

/-- The scalar second derivative along a `C²` curve is its Hessian on the velocity plus its
differential on the acceleration. -/
theorem hasDerivAt_deriv_comp_curve
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t)) (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    HasDerivAt (deriv (f ∘ γ))
      (hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t) +
        mvfderiv I f (γ t) (acceleration (leviCivitaConnection I M) γ t)) t := by
  obtain ⟨s, hs, hγs⟩ := hγ.contMDiffOn le_rfl (by simp)
  rw [Set.insert_eq_of_mem (Set.mem_univ t), nhdsWithin_univ] at hs
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hmem : Metric.ball t r ∈ 𝓝 t := Metric.ball_mem_nhds t hr
  have hd := hasDerivWithinAt_derivWithin_comp_curve Metric.isOpen_ball.uniqueDiffOn
    (Metric.mem_ball_self hr) hf (hγs.2.mono hball)
  rw [curveVelocityWithin_of_mem_nhds hmem, accelerationWithin_of_mem_nhds _ _ hmem] at hd
  exact (hd.hasDerivAt hmem).congr_of_eventuallyEq
    ((eventually_mem_nhds_iff.mpr hmem).mono fun _ hx ↦ (derivWithin_of_mem_nhds hx).symm)

/-- At a point where the acceleration vanishes, the diagonal Hessian is the ordinary second
derivative along the curve. -/
theorem deriv_deriv_comp_curve_of_acceleration_eq_zero
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t)) (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t)
    (ha : acceleration (leviCivitaConnection I M) γ t = 0) :
    deriv (deriv (f ∘ γ)) t =
      hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t) := by
  simpa only [ha, map_zero, add_zero] using (hasDerivAt_deriv_comp_curve hf hγ).deriv

/-- Along a geodesic on a parameter set `s`, the first within-derivative of a `C²` function `f` has
within-derivative equal to the diagonal Hessian of `f` on the geodesic velocity. -/
theorem IsGeodesicCurveOn.hasDerivWithinAt_derivWithin_comp
    {s : Set ℝ} (hγ : IsGeodesicCurveOn I γ s) (ht : t ∈ s)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t)) :
    HasDerivWithinAt (derivWithin (f ∘ γ) s)
      (hessian I f (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t)) s t := by
  simpa only [hγ.accelerationWithin_eq_zero t ht, map_zero, add_zero] using
    hasDerivWithinAt_derivWithin_comp_curve hγ.uniqueDiffOn ht hf hγ.contMDiffOn

/-- Along a geodesic on a parameter set `s`, the second within-derivative of a `C²` function `f`
is its diagonal Hessian on the geodesic velocity. -/
theorem IsGeodesicCurveOn.derivWithin_derivWithin_comp
    {s : Set ℝ} (hγ : IsGeodesicCurveOn I γ s) (ht : t ∈ s)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t)) :
    derivWithin (derivWithin (f ∘ γ) s) s t =
      hessian I f (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) :=
  (hγ.hasDerivWithinAt_derivWithin_comp ht hf).derivWithin (hγ.uniqueDiffOn t ht)

/-- Along an all-time geodesic, the derivative of `deriv (f ∘ γ)` is the diagonal Hessian of `f`
on the geodesic velocity. -/
theorem IsGeodesicCurve.hasDerivAt_deriv_comp (hγ : IsGeodesicCurve I γ) (t : ℝ)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t)) :
    HasDerivAt (deriv (f ∘ γ))
      (hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) t := by
  simpa only [derivWithin_univ, curveVelocityWithin_univ, hasDerivWithinAt_univ] using
    (isGeodesicCurveOn_univ.mpr hγ).hasDerivWithinAt_derivWithin_comp (Set.mem_univ t) hf

/-- Along an all-time geodesic, `(f ∘ γ)'' = Hess f(γ', γ')`. -/
theorem IsGeodesicCurve.deriv_deriv_comp (hγ : IsGeodesicCurve I γ) (t : ℝ)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t)) :
    deriv (deriv (f ∘ γ)) t = hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t) :=
  (hγ.hasDerivAt_deriv_comp t hf).deriv

section Exponential

variable [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {x : M}

/-- The second derivative of `s ↦ f (riemannianExp I M x (s • v))` at `s = 0` equals
the diagonal Hessian of `f` at the base point `x`. -/
theorem deriv_deriv_comp_riemannianExp (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (v : TangentSpace I x) :
    deriv (deriv (fun s : ℝ ↦ f (riemannianExp I M x (s • v)))) 0 =
      hessian I f x v v := by
  let c := fun s : ℝ ↦ riemannianExp I M x (s • v)
  have hc : ContMDiffAt 𝓘(ℝ) I 2 c 0 :=
    (contMDiffAt_riemannianExp_smul_zero x v).of_le (by simp)
  have hceq : c = maximalGeodesic I M x v := funext fun s ↦ riemannianExp_smul x v s
  have ha : acceleration (leviCivitaConnection I M) c 0 = 0 := by
    rw [hceq]
    exact acceleration_maximalGeodesic_eq_zero (zero_mem_geodesicInterval (I := I) (v := v))
  have hz : c 0 = x := by simp [c]
  have hv : curveVelocity I c 0 = v := curveVelocity_riemannianExp_smul_zero x v
  have h := deriv_deriv_comp_curve_of_acceleration_eq_zero (by simpa only [hz] using hf) hc ha
  rw [hz, hv] at h
  simpa only [c, Function.comp_def] using h

end Exponential

end TauCeti.Manifold
