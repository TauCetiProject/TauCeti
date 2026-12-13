/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Geometry.Euclidean.Volume.Polar
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball

/-!
# The divergence theorem on spherical shells

Let `E` be a finite-dimensional real inner product space of dimension `n`, and let `V : E → E` be
a vector field of class `C¹` near the closed shell `r₁ ≤ ‖x - c‖ ≤ r₂`, `0 ≤ r₁ ≤ r₂`. This file
proves the **divergence theorem** on the open shell `ball c r₂ \ closedBall c r₁`:

`∫_{r₁ < ‖x - c‖ < r₂} div V = ∫_{‖x - c‖ = r₂} ⟪V, ν⟫ dS - ∫_{‖x - c‖ = r₁} ⟪V, ν⟫ dS`,

where `div V x = tr (DV x)`, `ν x = (x - c) / ‖x - c‖` is the outward radial unit normal of the
spheres, and `dS` is the `(n - 1)`-dimensional Hausdorff measure `μHE[n - 1]`. Both boundary
spheres are oriented by the radial normal, so the inner sphere enters with a minus sign. The
spheres are boundaries of the shells exhausting an exterior region, which is how flux
integrals at infinity are compared: the difference of the fluxes of `V` through two large spheres
is the integral of `div V` over the shell between them. For `r₁ = 0` the shell is the ball minus
its centre, and the inner flux vanishes.

## The argument

This is the divergence theorem on a shell with Mathlib's polar-coordinate surface measure
(`TauCeti.setIntegral_ball_sdiff_closedBall_trace_fderiv`), whose flux through the sphere of
radius `s` is `s ^ (n - 1) ∫_{θ ∈ S} ⟪V (c + s θ), θ⟫ dvolume.toSphere`. On a sphere of positive
radius, Hausdorff measure is the transported surface measure
(`TauCeti.setIntegral_sphere_eq_smul_integral_toSphere`), and `⟪V x, ν x⟫` at `x = c + s θ` is
`⟪V (c + s θ), θ⟫`, so the two fluxes agree. On the sphere of radius zero both fluxes vanish: the
integrand `⟪V x, x - c⟫ / ‖x - c‖` is zero at `c`, and the surface measure has barycentre zero
(`MeasureTheory.Measure.integral_inner_coe_toSphere`).

## Main results

* `TauCeti.integral_divergence_ball_sdiff_closedBall`: **the divergence theorem on a spherical
  shell**.
* `TauCeti.integral_divergence_ball_sdiff_closedBall_of_add_dist_le`: **the divergence theorem on
  a non-concentric spherical shell** `ball c₂ r₂ \ closedBall c₁ r₁`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Appendix C.2 (the Gauss–Green theorem)
  and Appendix C.3 (polar coordinates).
-/

public section

open MeasureTheory Measure Metric Set Module
open scoped InnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {c : E} {r₁ r₂ : ℝ}

/-- The flux of `V` through `sphere c s`, `s ≥ 0`, against Hausdorff measure is its flux in
Mathlib's polar-coordinate surface measure on the unit sphere. -/
private lemma setIntegral_sphere_inner_div_norm {V : E → E} {s : ℝ} (hs : 0 ≤ s) :
    ∫ x in sphere c s, ⟪V x, x - c⟫_ℝ / ‖x - c‖ ∂μHE[finrank ℝ E - 1] =
      s ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1, ⟪V (c + s • (θ : E)), θ⟫_ℝ
        ∂(volume : Measure E).toSphere := by
  rcases hs.eq_or_lt with rfl | hs
  · -- Both fluxes vanish: the integrand is zero at `c`, and the surface measure has barycentre
    -- zero.
    simp [Measure.integral_inner_coe_toSphere]
  rw [setIntegral_sphere_eq_smul_integral_toSphere c hs, smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  simp only [add_sub_cancel_left, inner_smul_right, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
    Real.norm_of_nonneg hs.le]
  field_simp

/-- **The divergence theorem on a spherical shell.** Let `V : E → E` be a vector field of class
`C¹` near the closed shell `r₁ ≤ ‖x - c‖ ≤ r₂`, where `0 ≤ r₁ ≤ r₂`. Then the integral of its
divergence `tr (DV)` over the open shell `ball c r₂ \ closedBall c r₁` is the flux of `V` through
the outer sphere minus its flux through the inner sphere, both for the radial unit normal
`(x - c) / ‖x - c‖` and `(n - 1)`-dimensional Hausdorff measure. For `r₁ = 0` the inner flux is
zero. -/
theorem integral_divergence_ball_sdiff_closedBall {V : E → E} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hV : ∀ x ∈ closedBall c r₂ \ ball c r₁, ContDiffAt ℝ 1 V x) :
    ∫ x in ball c r₂ \ closedBall c r₁, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) =
      (∫ x in sphere c r₂, ⟪V x, x - c⟫_ℝ / ‖x - c‖ ∂μHE[finrank ℝ E - 1]) -
        ∫ x in sphere c r₁, ⟪V x, x - c⟫_ℝ / ‖x - c‖ ∂μHE[finrank ℝ E - 1] := by
  rw [setIntegral_ball_sdiff_closedBall_trace_fderiv c hr₁ hr hV,
    setIntegral_sphere_inner_div_norm (hr₁.trans hr), setIntegral_sphere_inner_div_norm hr₁]

/-- **The divergence theorem on a ball.** For a vector field `V` of class `C¹` near `closedBall c r`
with `0 ≤ r`, the integral of `div V` over `ball c r` is its flux through `sphere c r`. -/
private lemma integral_divergence_ball [Nontrivial E] {c : E} {r : ℝ} {V : E → E} (hr : 0 ≤ r)
    (hV : ∀ x ∈ closedBall c r, ContDiffAt ℝ 1 V x) :
    ∫ x in ball c r, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) =
      ∫ x in sphere c r, ⟪V x, x - c⟫_ℝ / ‖x - c‖ ∂μHE[finrank ℝ E - 1] := by
  have h := integral_divergence_ball_sdiff_closedBall (c := c) (r₁ := 0) (r₂ := r) le_rfl hr
    fun x hx ↦ hV x hx.1
  have hzero : ∫ x in sphere c 0, ⟪V x, x - c⟫_ℝ / ‖x - c‖ ∂μHE[finrank ℝ E - 1] = 0 := by
    rw [sphere_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [mem_singleton_iff.1 hx]
  have hae : (ball c r \ closedBall c 0 : Set E) =ᵐ[volume] ball c r := by
    rw [closedBall_zero]
    exact sdiff_ae_eq_self.2 (measure_mono_null inter_subset_right (measure_singleton c))
  rw [setIntegral_congr_set hae, hzero, sub_zero] at h
  exact h

omit [MeasurableSpace E] [BorelSpace E] in
/-- Extend a vector field `V` of class `C¹` on the closed shell `closedBall c₂ r₂ \ ball c₁ r₁`
(with `0 < r₁` and `r₁ + dist c₁ c₂ ≤ r₂`) to a vector field `W` of class `C¹` on `closedBall c₂ r₂`
that agrees with `V` on a neighbourhood of `{x | r₁ ≤ dist x c₁}`. -/
private lemma exists_contDiffAt_closedBall_of_sdiff {c₁ c₂ : E} {r₁ r₂ : ℝ} {V : E → E}
    (hr₁ : 0 < r₁) (hsub : r₁ + dist c₁ c₂ ≤ r₂)
    (hV : ∀ x ∈ closedBall c₂ r₂ \ ball c₁ r₁, ContDiffAt ℝ 1 V x) :
    ∃ W : E → E, (∀ x ∈ closedBall c₂ r₂, ContDiffAt ℝ 1 W x) ∧
      ∀ x, r₁ ≤ dist x c₁ → W =ᶠ[𝓝 x] V := by
  have hK : IsCompact (closedBall c₂ r₂ \ ball c₁ r₁) :=
    (isCompact_closedBall c₂ r₂).diff isOpen_ball
  have hU : IsOpen {x : E | ContDiffAt ℝ 1 V x} :=
    isOpen_iff_mem_nhds.2 fun x hx ↦ hx.eventually (by simp)
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU hV
  set ε : ℝ := min (δ / 3) (r₁ / 3)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεr : 2 * ε < r₁ := by linarith [min_le_right (δ / 3) (r₁ / 3)]
  have hεδ : 2 * ε < δ := by linarith [min_le_left (δ / 3) (r₁ / 3)]
  let b : ContDiffBump c₁ := ⟨r₁ - 2 * ε, r₁ - ε, by linarith, by linarith⟩
  refine ⟨fun x ↦ (1 - b x) • V x, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hxb : dist x c₁ < r₁ - 2 * ε
    · refine contDiffAt_const (c := (0 : E)) |>.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hxb)] with y hy
      simp [b.one_of_mem_closedBall (ball_subset_closedBall hy)]
    · push Not at hxb
      have hxU : ContDiffAt ℝ 1 V x := by
        by_cases hxr : r₁ ≤ dist x c₁
        · exact hV x ⟨hx, by rwa [mem_ball, not_lt]⟩
        · push Not at hxr
          have hxpos : 0 < dist x c₁ := by linarith
          let y : E := c₁ + (r₁ / dist x c₁) • (x - c₁)
          have hyc₁ : dist y c₁ = r₁ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
              ← dist_eq_norm, div_mul_cancel₀ _ hxpos.ne']
          have hyK : y ∈ closedBall c₂ r₂ \ ball c₁ r₁ :=
            ⟨mem_closedBall.2 ((dist_triangle y c₁ c₂).trans (by rw [hyc₁]; exact hsub)),
              by rw [mem_ball, hyc₁]; exact lt_irrefl _⟩
          have hxy : dist x y < δ := by
            have : x - y = (1 - r₁ / dist x c₁) • (x - c₁) := by
              simp only [y, sub_smul, one_smul]; abel
            rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, ← dist_eq_norm,
              abs_of_nonpos (sub_nonpos.2 ((one_le_div hxpos).2 hxr.le))]
            have h1 : -(1 - r₁ / dist x c₁) * dist x c₁ = r₁ - dist x c₁ := by field_simp; ring
            linarith
          exact hthick (mem_thickening_iff.2 ⟨y, hyK, hxy⟩)
      exact (contDiffAt_const.sub b.contDiffAt).smul hxU
  · filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
      (show r₁ - ε < dist x c₁ by linarith)] with y hy
    have hb0 : b y = 0 := b.zero_of_le_dist (le_of_lt hy)
    simp [hb0]

/-- Removing a closed ball or the corresponding open ball from a ball yields a.e. equal sets,
since spheres have Lebesgue measure zero. -/
private lemma ball_sdiff_closedBall_ae_eq_sdiff_ball [Nontrivial E] (c₁ c₂ : E) (r₁ r₂ : ℝ) :
    (ball c₂ r₂ \ closedBall c₁ r₁ : Set E) =ᵐ[volume] ball c₂ r₂ \ ball c₁ r₁ := by
  have hsub : ball c₂ r₂ \ closedBall c₁ r₁ ⊆ ball c₂ r₂ \ ball c₁ r₁ :=
    sdiff_subset_sdiff_right ball_subset_closedBall
  have hsd : (ball c₂ r₂ \ ball c₁ r₁) \ (ball c₂ r₂ \ closedBall c₁ r₁) ⊆ sphere c₁ r₁ := by
    intro x ⟨⟨hx₂, hnb⟩, hnc⟩
    rw [mem_sphere]
    refine le_antisymm ?_ (not_lt.1 (mt mem_ball.2 hnb))
    by_contra hlt
    exact hnc ⟨hx₂, mt mem_closedBall.1 hlt⟩
  exact ae_eq_set.2 ⟨measure_mono_null (sdiff_eq_empty.2 hsub ▸ subset_rfl) measure_empty,
    measure_mono_null hsd (Measure.addHaar_sphere volume c₁ r₁)⟩

/-- **The divergence theorem on a non-concentric spherical shell.** Let `c₁, c₂ : E` and
`0 ≤ r₁` satisfy `r₁ + dist c₁ c₂ ≤ r₂`, so that `closedBall c₁ r₁ ⊆ closedBall c₂ r₂`. For a
vector field `V` of class `C¹` near the closed shell `closedBall c₂ r₂ \ ball c₁ r₁`, the integral
of `tr (DV)` over `ball c₂ r₂ \ closedBall c₁ r₁` is the flux of `V` through `sphere c₂ r₂` minus
its flux through `sphere c₁ r₁`. -/
theorem integral_divergence_ball_sdiff_closedBall_of_add_dist_le {c₁ c₂ : E} {r₁ r₂ : ℝ} {V : E → E}
    (hr₁ : 0 ≤ r₁) (hsub : r₁ + dist c₁ c₂ ≤ r₂)
    (hV : ∀ x ∈ closedBall c₂ r₂ \ ball c₁ r₁, ContDiffAt ℝ 1 V x) :
    ∫ x in ball c₂ r₂ \ closedBall c₁ r₁, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) =
      (∫ x in sphere c₂ r₂, ⟪V x, x - c₂⟫_ℝ / ‖x - c₂‖ ∂μHE[finrank ℝ E - 1]) -
        ∫ x in sphere c₁ r₁, ⟪V x, x - c₁⟫_ℝ / ‖x - c₁‖ ∂μHE[finrank ℝ E - 1] := by
  by_cases hE : Subsingleton E
  · have h1 : ball c₂ r₂ \ closedBall c₁ r₁ = ∅ := by
      ext x; simp [Subsingleton.elim x c₁, hr₁]
    have hs (c : E) (r : ℝ) :
        ∫ x in sphere c r, ⟪V x, x - c⟫_ℝ / ‖x - c‖ ∂μHE[finrank ℝ E - 1] = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by simp [Subsingleton.elim x c]
    rw [h1, setIntegral_empty, hs, hs, sub_zero]
  have : Nontrivial E := not_subsingleton_iff_nontrivial.1 hE
  have hr₂ : 0 ≤ r₂ := by linarith [dist_nonneg (x := c₁) (y := c₂)]
  rcases hr₁.eq_or_lt with rfl | hr₁pos
  · have hzero : ∫ x in sphere c₁ 0, ⟪V x, x - c₁⟫_ℝ / ‖x - c₁‖ ∂μHE[finrank ℝ E - 1] = 0 := by
      rw [sphere_zero]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [mem_singleton_iff.1 hx]
    have hae : (ball c₂ r₂ \ closedBall c₁ 0 : Set E) =ᵐ[volume] ball c₂ r₂ := by
      rw [closedBall_zero]
      exact sdiff_ae_eq_self.2 (measure_mono_null inter_subset_right (measure_singleton c₁))
    rw [setIntegral_congr_set hae, hzero, sub_zero]
    exact integral_divergence_ball hr₂ fun x hx ↦ hV x ⟨hx, by simp⟩
  obtain ⟨W, hW, hWV⟩ := exists_contDiffAt_closedBall_of_sdiff hr₁pos hsub hV
  have hball : ball c₁ r₁ ⊆ ball c₂ r₂ := fun x hx ↦
    mem_ball.2 ((dist_triangle x c₁ c₂).trans_lt (by linarith [mem_ball.1 hx]))
  have hcb : closedBall c₁ r₁ ⊆ closedBall c₂ r₂ := fun x hx ↦
    mem_closedBall.2 ((dist_triangle x c₁ c₂).trans (by linarith [mem_closedBall.1 hx]))
  have hint₂ : IntegrableOn (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E))
      (ball c₂ r₂) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall c₂ r₂) fun x hx ↦
      (((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
        |>.continuousAt.comp ((hW x hx).fderiv_right (m := 0) (by norm_num)).continuousAt
        ).continuousWithinAt).mono_set ball_subset_closedBall
  have hdiff : ∫ x in ball c₂ r₂ \ ball c₁ r₁, LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) =
      (∫ x in ball c₂ r₂, LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E)) -
        ∫ x in ball c₁ r₁, LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) := by
    have h := setIntegral_union disjoint_sdiff_self_left measurableSet_ball
      (hint₂.mono_set sdiff_subset) (hint₂.mono_set hball)
    rw [sdiff_union_of_subset hball] at h; linarith
  rw [setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall)
      (f := fun x ↦ LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E))
      (g := fun x ↦ LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E)) fun x hx ↦ by
      dsimp only; rw [(hWV x (le_of_lt (not_le.1 (mt mem_closedBall.2 hx.2)))).fderiv_eq],
    setIntegral_congr_set (ball_sdiff_closedBall_ae_eq_sdiff_ball c₁ c₂ r₁ r₂), hdiff,
    integral_divergence_ball hr₂ hW, integral_divergence_ball hr₁pos.le fun x hx ↦ hW x (hcb hx)]
  exact congrArg₂ (· - ·)
    (setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by
      rw [(hWV x (by linarith [dist_triangle x c₁ c₂, mem_sphere.1 hx])).eq_of_nhds])
    (setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by
      rw [(hWV x (mem_sphere.1 hx).ge).eq_of_nhds])

end TauCeti
