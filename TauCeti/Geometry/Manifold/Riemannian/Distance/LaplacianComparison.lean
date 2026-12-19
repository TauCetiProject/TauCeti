/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.Riemannian.Distance.DirectionalSupport
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Geodesic

/-!
# Distance Laplacian comparison at lower tests

At a point distinct from the pole, the distance function need not be smooth. A smooth
lower test is bounded by every directional squared-distance upper support. Tracing the
resulting second derivative inequalities gives the Laplacian upper bound. Taking the
square subtracts the radial contribution from the full index-form trace.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Manifold intervalIntegral

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

private theorem IsSqDistUpperSupport.derivative_conditions {p x : M} {f : M → ℝ}
    {w T : TangentSpace I x} {q : ℝ → ℝ} {B : ℝ} (hpx : p ≠ x)
    (hq : IsSqDistUpperSupport I p x w q (2 * dist p x * inner ℝ w T) B)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (heq : f x = dist p x)
    (hle : ∀ᶠ y in 𝓝 x, f y ≤ dist p y) :
    mvfderiv I f x w = inner ℝ w T ∧
      2 * dist p x * hessian I f x w w + 2 * inner ℝ w T ^ 2 ≤ B := by
  let c (t : ℝ) := riemannianExp I M x (t • w)
  let u (t : ℝ) := f (c t) ^ 2
  have hc0 : c 0 = x := by simp [c]
  have hc : Tendsto c (𝓝 0) (𝓝 x) := by
    rw [← hc0]
    exact (contMDiffAt_riemannianExp_smul_zero x w).continuousAt.tendsto
  have hr : 0 < dist p x := dist_pos.mpr hpx
  have hnonneg : ∀ᶠ y in 𝓝 x, 0 ≤ f y :=
    (hf.continuousAt.eventually (lt_mem_nhds (heq.symm ▸ hr))).mono fun _ hy ↦ hy.le
  have hmin : IsLocalMin (q - u) 0 := by
    filter_upwards [hq.eventually_le, hc.eventually hle, hc.eventually hnonneg] with t ht hft hn
    have hu0 : u 0 = dist p x ^ 2 := by simp only [u, hc0, heq]
    rw [Pi.sub_apply, Pi.sub_apply, hu0, hq.eq_at_zero, sub_self, sub_nonneg]
    exact (pow_le_pow_left₀ hn hft 2).trans ht
  have hf₂ : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ f y ^ 2) x := hf.pow 2
  have hu₁ : HasDerivAt u (2 * dist p x * mvfderiv I f x w) 0 := by
    simpa only [u, c, hc0, heq, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (hasDerivAt_comp_riemannianExp_smul (hf.mdifferentiableAt two_ne_zero) w).fun_pow 2
  have hfirst := (hq.hasDerivAt.sub hu₁).deriv.symm.trans hmin.deriv_eq_zero
  have heq' : mvfderiv I f x w = inner ℝ w T := by
    exact (mul_right_inj' (mul_ne_zero two_ne_zero hr.ne')).mp (sub_eq_zero.mp hfirst).symm
  have hu₂ := hasDerivAt_deriv_comp_riemannianExp hf₂ w
  have hdu : deriv (q - u) =ᶠ[𝓝 0] deriv q - deriv u := by
    filter_upwards [hq.eventually_differentiableAt,
      eventually_differentiableAt_comp_riemannianExp_smul (hf₂.of_le (by norm_num)) w] with t ht hu
    exact (ht.hasDerivAt.sub hu.hasDerivAt).deriv
  have hsecond := deriv_deriv_nonneg_of_isLocalMin
    (hq.hasDerivAt.sub hu₁).continuousAt hmin
  rw [((hq.hasDerivAt_deriv.sub hu₂).congr_of_eventuallyEq hdu).deriv,
    hessian_sq hf, heq, heq'] at hsecond
  exact ⟨heq', by nlinarith only [hsecond]⟩

variable [IsRiemannianManifold I M]

private theorem IsGeodesicCurveOn.laplaceBeltrami_le_of_touching_dist {γ : ℝ → M}
    {r : ℝ} (hr : 0 < r) (hγ : IsGeodesicCurveOn I γ univ)
    (hspeed : ∀ t ∈ Icc 0 r, ‖curveVelocity I γ t‖ = 1)
    (hdist : dist (γ 0) (γ r) = r)
    (hRic : ∀ t ∈ Icc 0 r, 0 ≤ (leviCivitaConnection I M).ricciTensor (γ t)
      (curveVelocity I γ t) (curveVelocity I γ t)) {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ r)) (heq : f (γ r) = dist (γ 0) (γ r))
    (hle : ∀ᶠ y in 𝓝 (γ r), f y ≤ dist (γ 0) y) :
    laplaceBeltrami I f (γ r) ≤ ((Module.finrank ℝ E : ℝ) - 1) / r := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I (γ r))
  let φ (t : ℝ) := t / r
  have hφ : ContDiff ℝ 3 φ := contDiff_id.div_const r
  obtain ⟨q, A, hq, hA⟩ := hγ.exists_sq_dist_upper_support_basis isOpen_univ hr
    (subset_univ _) hspeed (by simpa only [sub_zero] using hdist) b hφ.contDiffOn
    (zero_div _) (div_self hr.ne')
  have hne : γ 0 ≠ γ r := dist_pos.mp (by rwa [hdist])
  have hterms (i : Fin (Module.finrank ℝ (TangentSpace I (γ r)))) :=
    (IsSqDistUpperSupport.derivative_conditions (T := curveVelocity I γ r) hne
      (by simpa only [hdist, sub_zero] using hq i) hf heq hle).2
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterms i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← laplaceBeltrami_eq_sum_hessian,
    b.sum_sq_inner_right, hspeed r (right_mem_Icc.mpr hr.le), one_pow, hdist] at hsum
  have hderiv : ∀ t, deriv φ t = r⁻¹ := fun t ↦ by
    simpa only [φ, one_div] using ((hasDerivAt_id' t).div_const r).deriv
  have hcard : Fintype.card (Fin (Module.finrank ℝ (TangentSpace I (γ r)))) =
      Module.finrank ℝ E := Fintype.card_fin _
  have hbound : (∑ i, A i) ≤ 2 * r * ((Module.finrank ℝ E : ℝ) / r) := by
    rw [hA, sub_zero, hcard]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∫ _t in (0 : ℝ)..r, (Module.finrank ℝ E : ℝ) * r⁻¹ ^ 2 := by
        apply intervalIntegral.integral_mono_on hr.le _ (intervalIntegrable_const) _
        · have hRicContinuous :=
            (leviCivitaConnection I M).continuousOn_ricciTensor_curveVelocity
              (hγ.contMDiffOn.of_le one_le_two) isOpen_univ
          simp only [hderiv]
          exact ((continuousOn_const.sub (hφ.continuous.continuousOn.pow 2 |>.mul
            hRicContinuous)).mono (subset_univ _)).intervalIntegrable_of_Icc hr.le
        · intro t ht
          rw [hderiv]
          exact sub_le_self _ (mul_nonneg (sq_nonneg _) (hRic t ht))
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        field_simp
  apply (le_div_iff₀ hr).2
  have hcancel : 2 * r * ((Module.finrank ℝ E : ℝ) / r) =
      2 * (Module.finrank ℝ E : ℝ) := by field_simp
  rw [hcancel] at hbound
  nlinarith only [hsum, hbound]

/-- A `C²` lower test touching the distance to `p` at `x ≠ p` has Laplacian at most
`(dim M - 1) / dist p x` under nonnegative Ricci curvature. This applies also at
points where the distance function is not differentiable. -/
theorem laplaceBeltrami_le_of_touching_dist [CompleteSpace M] {p x : M} (hpx : p ≠ x)
    (hRic : ∀ (y : M) (v : TangentSpace I y),
      0 ≤ (leviCivitaConnection I M).ricciTensor y v v) {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (heq : f x = dist p x)
    (hle : ∀ᶠ y in 𝓝 x, f y ≤ dist p y) :
    laplaceBeltrami I f x ≤ ((Module.finrank ℝ E : ℝ) - 1) / dist p x := by
  let r := dist p x
  have hr : 0 < r := dist_pos.mpr hpx
  obtain ⟨γ, hγ, _, hp, hx, hspeed⟩ :=
    exists_isGeodesicCurve_norm_curveVelocity_eq_dist_div (I := I) hr p x
  have hspeed' : ∀ t ∈ Icc 0 r, ‖curveVelocity I γ t‖ = 1 := by
    intro t _
    rw [hspeed, sub_zero, div_self hr.ne']
  have hdist : dist (γ 0) (γ r) = r := by rw [hp, hx]
  have h := (isGeodesicCurveOn_univ.mpr hγ).laplaceBeltrami_le_of_touching_dist hr hspeed'
    hdist (fun t _ ↦ hRic (γ t) _) (hx ▸ hf) (by rwa [hp, hx]) (by rwa [hp, hx])
  simpa only [hx, r] using h

end TauCeti.Manifold
