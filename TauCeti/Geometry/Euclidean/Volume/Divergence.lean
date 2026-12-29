/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Geometry.Euclidean.Volume.Polar
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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

As a consequence, if `V` is `C¹` and orthogonal to the radial vector `x - c` near `sphere c r`,
then the integral of `div V` over every thin shell around `sphere c r` vanishes, and
differentiating the polar radial integral at `r` shows that `∫_{sphere c r} div V dS = 0`
(`TauCeti.setIntegral_sphere_trace_fderiv_eq_zero_of_inner_sub_eq_zero`).

## Main results

* `TauCeti.integral_divergence_ball_sdiff_closedBall`: **the divergence theorem on a spherical
  shell**.
* `TauCeti.setIntegral_sphere_trace_fderiv_eq_zero_of_inner_sub_eq_zero`: **vanishing sphere
  integral of the divergence of a radially tangential field**.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Appendix C.2 (the Gauss–Green theorem)
  and Appendix C.3 (polar coordinates).
-/

public section

open MeasureTheory Measure Metric Set Module Filter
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

omit [MeasurableSpace E] [BorelSpace E] in
/-- In a one-dimensional real inner product space, a `C¹` vector field orthogonal to `x - c`
near `c` vanishes near `c`, so its divergence at `c` is zero. -/
private lemma trace_fderiv_eq_zero_of_finrank_eq_one {V : E → E}
    (h1 : finrank ℝ E = 1) (hV : ContDiffAt ℝ 1 V c)
    (htan : ∀ᶠ x in 𝓝 c, ⟪V x, x - c⟫_ℝ = 0) :
    LinearMap.trace ℝ E (fderiv ℝ V c : E →ₗ[ℝ] E) = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (h1.symm ▸ one_pos)
  have hzero : ∀ᶠ x in 𝓝[≠] c, V x = 0 := by
    filter_upwards [nhdsWithin_le_nhds htan, self_mem_nhdsWithin] with x hxt hx
    have hne : x - c ≠ 0 := sub_ne_zero.2 hx
    have hspan : Submodule.span ℝ ({x - c} : Set E) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hne).trans h1.symm)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hspan.symm ▸ Submodule.mem_top : V x ∈ _)
    rw [← ht, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real] at hxt
    have ht0 : t = 0 := (mul_eq_zero.1 hxt).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))
    rw [← ht, ht0, zero_smul]
  have hVc : V c = 0 := tendsto_nhds_unique hV.continuousAt.continuousWithinAt.tendsto
    (tendsto_const_nhds.congr' (hzero.mono fun _ hx ↦ hx.symm))
  have hev : V =ᶠ[𝓝 c] 0 := by
    filter_upwards [eventually_nhdsWithin_iff.1 hzero] with x hx
    exact (eq_or_ne x c).elim (fun h ↦ h ▸ hVc) hx
  simp [hev.fderiv_eq]

/-- On a closed spherical shell `a ≤ ‖x - c‖ ≤ b` with `0 < a < r < b`, if `V` is `C¹` and
orthogonal to `x - c`, then the integral of `tr (DV)` over `sphere c r` vanishes. -/
private lemma setIntegral_sphere_trace_fderiv_eq_zero_of_shell {V : E → E} {a r b : ℝ}
    (ha : 0 < a) (har : a < r) (hrb : r < b)
    (hV : ∀ x ∈ closedBall c b \ ball c a, ContDiffAt ℝ 1 V x)
    (htan : ∀ x ∈ closedBall c b \ ball c a, ⟪V x, x - c⟫_ℝ = 0) :
    ∫ x in sphere c r, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)
      ∂μHE[finrank ℝ E - 1] = 0 := by
  have hcont : ContinuousOn (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E))
      (closedBall c b \ ball c a) := continuousOn_trace_fderiv hV
  have hflux (s : ℝ) (hsa : a ≤ s) (hsb : s ≤ b) :
      ∫ x in sphere c s, ⟪V x, x - c⟫_ℝ / ‖x - c‖ ∂μHE[finrank ℝ E - 1] = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      have hmem : x ∈ closedBall c b \ ball c a :=
        ⟨mem_closedBall.2 ((mem_sphere.1 hx).le.trans hsb),
          fun hb ↦ not_lt.2 hsa ((mem_sphere.1 hx) ▸ mem_ball.1 hb)⟩
      rw [htan x hmem, zero_div]
  have hderiv : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
      (∫ x in sphere c r, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ∂μHE[finrank ℝ E - 1])
      r := by
    refine (hcont.setIntegral_sphere ha).hasDerivAt_of_eq_add_integral ⟨har, hrb⟩ fun t ht ↦ ?_
    have hint : IntegrableOn (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E))
        (ball c t \ closedBall c a) :=
      (hcont.integrableOn_compact ((isCompact_closedBall c b).diff isOpen_ball)).mono_set
        (sdiff_subset_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall ht.2.le))
          ball_subset_closedBall)
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
      ← setIntegral_ball_sdiff_closedBall_eq_integral_Ioo_setIntegral_sphere c ha.le hint,
      integral_divergence_ball_sdiff_closedBall ha.le ht.1.le fun x hx ↦
        hV x (sdiff_subset_sdiff (closedBall_subset_closedBall ht.2.le) Subset.rfl hx),
      hflux t ht.1.le ht.2.le, hflux a le_rfl (har.le.trans hrb.le), sub_self, add_zero]
  exact hderiv.unique (hasDerivAt_const r (0 : ℝ))

/-- **Vanishing sphere integral of the divergence of a radially tangential field.** If a vector
field `V : E → E` is `C¹` near `sphere c r` and orthogonal to the radial vector `x - c` on a
neighborhood of `sphere c r`, then the integral of its divergence `tr (DV)` over `sphere c r`
against `(n - 1)`-dimensional Hausdorff measure vanishes. -/
theorem setIntegral_sphere_trace_fderiv_eq_zero_of_inner_sub_eq_zero {V : E → E} {r : ℝ}
    (hV : ∀ x ∈ sphere c r, ContDiffAt ℝ 1 V x)
    (htan : ∀ᶠ x in 𝓝ˢ (sphere c r), ⟪V x, x - c⟫_ℝ = 0) :
    ∫ x in sphere c r, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)
      ∂μHE[finrank ℝ E - 1] = 0 := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [sphere_eq_empty_of_neg hr, Measure.restrict_empty, integral_zero_measure]
  · rcases lt_trichotomy (finrank ℝ E) 1 with h0 | h1 | h2
    · have : Subsingleton E := Module.finrank_zero_iff.1 (Nat.lt_one_iff.1 h0)
      exact setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
        rw [Subsingleton.elim (fderiv ℝ V x : E →ₗ[ℝ] E) 0, map_zero]
    · exact setIntegral_sphere_eq_zero_of_nonpos _ _ le_rfl <|
        trace_fderiv_eq_zero_of_finrank_eq_one h1 (hV c (by simp)) (by simpa using htan)
    · have := Measure.nullSingletonClass_hausdorff E (Nat.cast_pos.2 (Nat.sub_pos_of_lt h2))
      have hμ : μHE[finrank ℝ E - 1] {c} = 0 :=
        Measure.euclideanHausdorffMeasure_eq_zero_iff.2 (measure_singleton c)
      rw [sphere_zero, setIntegral_measure_zero _ hμ]
  have hfib := (isClosedMap_dist c).eventually_nhds_fiber r fun x hx ↦
    have hx' : x ∈ sphere c r := by rw [mem_sphere, dist_comm]; exact hx
    ((hV x hx').eventually (by simp)).and (nhds_le_nhdsSet hx' htan)
  obtain ⟨δ₀, hδ₀, hshell₀⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hfib
  set δ := min δ₀ (r / 2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hr)
  have hδr : δ ≤ r / 2 := min_le_right _ _
  have hshell : ∀ x ∈ closedBall c (r + δ) \ ball c (r - δ),
      ContDiffAt ℝ 1 V x ∧ ⟪V x, x - c⟫_ℝ = 0 := fun x hx ↦
    hshell₀ (x := dist x c) (by
      rw [Real.closedBall_eq_Icc]
      exact ⟨by linarith [not_lt.1 (by simpa [mem_ball] using hx.2 : ¬dist x c < r - δ),
          min_le_left δ₀ (r / 2)],
        by linarith [mem_closedBall.1 hx.1, min_le_left δ₀ (r / 2)]⟩) x (dist_comm c x)
  exact setIntegral_sphere_trace_fderiv_eq_zero_of_shell (by linarith) (by linarith) (by linarith)
    (fun x hx ↦ (hshell x hx).1) (fun x hx ↦ (hshell x hx).2)

end TauCeti
