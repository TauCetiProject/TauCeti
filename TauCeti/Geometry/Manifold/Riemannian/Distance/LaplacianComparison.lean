/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.Riemannian.Distance.DirectionalSupport
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Distance Laplacian comparison at lower tests

In a complete boundaryless Riemannian manifold with nonnegative Ricci curvature,
a `C²` function touching `dist p` from below at `x ≠ p` has Laplacian at most
`(dim M - 1) / dist p x`. For a geodesic on an open subset of `ℝ` containing `[a,b]`, the
weighted segment estimate keeps its Ricci integral along the unit-speed minimizing restriction
to `[a,b]`. A linear profile gives the nonnegative Ricci bound, with the curvature requirement
only on the segment in its velocity direction. These bounds for lower tests of distance give
Laplacian bounds for upper tests of the Busemann approximants.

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

variable [IsRiemannianManifold I M]

/-- Along a unit-speed minimizing segment `[a,b]`, any `C³` profile whose endpoint values
are `0` and `1` bounds the Laplacian of a `C²` lower distance test by its weighted Ricci
integral minus `1 / (b - a)`. The geodesic is defined on an open subset of `ℝ` containing
`[a,b]`. -/
theorem IsGeodesicCurveOn.laplaceBeltrami_le_integral_of_touching_dist_from_below
    {γ : ℝ → M} {s : Set ℝ} {a b : ℝ} (hab : a < b) (hγ : IsGeodesicCurveOn I γ s)
    (hs : IsOpen s) (hsub : Icc a b ⊆ s)
    (hspeed : ∀ t ∈ Icc a b, ‖curveVelocity I γ t‖ = 1)
    (hdist : dist (γ a) (γ b) = b - a) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 φ (uIcc a b)) (hφa : φ a = 0) (hφb : φ b = 1)
    {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ b)) (heq : f (γ b) = dist (γ a) (γ b))
    (hle : ∀ᶠ y in 𝓝 (γ b), f y ≤ dist (γ a) y) :
    laplaceBeltrami I f (γ b) ≤ (∫ t in a..b, (Module.finrank ℝ E : ℝ) * deriv φ t ^ 2 -
      φ t ^ 2 * (leviCivitaConnection I M).ricciTensor (γ t)
        (curveVelocity I γ t) (curveVelocity I γ t)) - 1 / (b - a) := by
  let d := stdOrthonormalBasis ℝ (TangentSpace I (γ b))
  obtain ⟨q, A, hq, hA⟩ := hγ.exists_sq_dist_upper_support_basis hs hab
    hsub hspeed hdist d hφ hφa hφb
  have hne : γ a ≠ γ b := dist_pos.mp (by rw [hdist]; exact sub_pos.mpr hab)
  have hterms (i : Fin (Module.finrank ℝ (TangentSpace I (γ b)))) :=
    (IsSqDistUpperSupport.mvfderiv_eq_and_hessian_le_of_touching_dist_from_below
      (T := curveVelocity I γ b) hne (by simpa only [hdist] using hq i) hf heq hle).2
  have hsum : 2 * (b - a) * laplaceBeltrami I f (γ b) + 2 ≤ ∑ i, A i := by
    have hunit := hspeed b (right_mem_Icc.mpr hab.le)
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, ← laplaceBeltrami_eq_sum_hessian,
      d.sum_sq_inner_right, hunit, one_pow, mul_one, hdist] using
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterms i)
  have hcard : Fintype.card (Fin (Module.finrank ℝ (TangentSpace I (γ b)))) =
      Module.finrank ℝ E := d.toBasis.card_tangentSpace_eq_finrank_model
  rw [hA, hcard] at hsum
  apply (le_sub_iff_add_le).mpr
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * (b - a) by positivity)).mp
  have hcancel : 2 * (b - a) * (1 / (b - a)) = 2 := by
    field_simp [sub_ne_zero.mpr hab.ne']
  rw [mul_add, hcancel]
  exact hsum

/-- A `C²` lower test touching distance at the end of a unit-speed minimizing segment
has Laplacian at most `(dim M - 1) / (b - a)`. The geodesic is defined on an open
subset of `ℝ` containing `[a,b]`. Unit speed and nonnegative Ricci curvature in the
velocity direction are required on `[a,b]`. -/
theorem IsGeodesicCurveOn.laplaceBeltrami_le_of_touching_dist_from_below {γ : ℝ → M} {s : Set ℝ}
    {a b : ℝ} (hab : a < b) (hγ : IsGeodesicCurveOn I γ s) (hs : IsOpen s)
    (hsub : Icc a b ⊆ s)
    (hspeed : ∀ t ∈ Icc a b, ‖curveVelocity I γ t‖ = 1)
    (hdist : dist (γ a) (γ b) = b - a)
    (hRic : ∀ t ∈ Icc a b, 0 ≤ (leviCivitaConnection I M).ricciTensor (γ t)
      (curveVelocity I γ t) (curveVelocity I γ t)) {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ b)) (heq : f (γ b) = dist (γ a) (γ b))
    (hle : ∀ᶠ y in 𝓝 (γ b), f y ≤ dist (γ a) y) :
    laplaceBeltrami I f (γ b) ≤ ((Module.finrank ℝ E : ℝ) - 1) / (b - a) := by
  let φ (t : ℝ) := (t - a) / (b - a)
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hφ : ContDiff ℝ 3 φ := (contDiff_id.sub contDiff_const).div_const (b - a)
  have hprofile := hγ.laplaceBeltrami_le_integral_of_touching_dist_from_below hab hs hsub hspeed
    hdist hφ.contDiffOn (by simp [φ]) (div_self hlen.ne') hf heq hle
  have hderiv : ∀ t, deriv φ t = (b - a)⁻¹ := fun t ↦ by
    simpa only [φ, one_div] using (((hasDerivAt_id' t).sub_const a).div_const (b - a)).deriv
  have hbound : (∫ t in a..b, (Module.finrank ℝ E : ℝ) * deriv φ t ^ 2 -
      φ t ^ 2 * (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t)
        (curveVelocity I γ t)) ≤ (Module.finrank ℝ E : ℝ) / (b - a) := by
    calc
      _ ≤ ∫ _t in a..b, (Module.finrank ℝ E : ℝ) * (b - a)⁻¹ ^ 2 := by
        apply intervalIntegral.integral_mono_on hab.le _ (intervalIntegrable_const) _
        · have hRicContinuous :=
            (leviCivitaConnection I M).continuousOn_ricciTensor_curveVelocity
              (hγ.contMDiffOn.of_le one_le_two) hs
          simp only [hderiv]
          exact ((continuousOn_const.sub (hφ.continuous.continuousOn.pow 2 |>.mul
            hRicContinuous)).mono hsub).intervalIntegrable_of_Icc hab.le
        · intro t ht
          rw [hderiv]
          exact sub_le_self _ (mul_nonneg (sq_nonneg _) (hRic t ht))
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp
  rw [sub_div]
  exact hprofile.trans (sub_le_sub_right hbound _)

/-- A `C²` lower test touching the distance to `p` at `x ≠ p` has Laplacian at most
`(dim M - 1) / dist p x` under nonnegative Ricci curvature. The hypotheses specify the
lower contact and do not require distance to be differentiable. -/
theorem laplaceBeltrami_le_of_touching_dist_from_below [CompleteSpace M] {p x : M} (hpx : p ≠ x)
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
  have h := (isGeodesicCurveOn_univ.mpr hγ).laplaceBeltrami_le_of_touching_dist_from_below hr
    isOpen_univ (subset_univ _) hspeed'
    (by simpa only [sub_zero] using hdist) (fun t _ ↦ hRic (γ t) _)
    (hx ▸ hf) (by rwa [hp, hx]) (by rwa [hp, hx])
  simpa only [hx, sub_zero, r] using h

end TauCeti.Manifold
