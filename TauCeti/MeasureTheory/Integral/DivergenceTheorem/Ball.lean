/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Calculus.FDeriv.Integrable.Basic
import TauCeti.Analysis.Normed.Group.CompactSupport
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Topology.Algebra.Module.Trace

/-!
# The divergence theorem on a ball and on a spherical shell

Let `E` be a finite-dimensional real inner product space of dimension `n` with an additive Haar
measure `μ`, and let `V : E → E` be a vector field which is `C¹` near the closed shell
`r ≤ ‖x - c‖ ≤ R`, `0 ≤ r ≤ R`. This file proves the **divergence theorem on the shell**:

`∫_{ball c R \ closedBall c r} tr (DV) dμ = Φ R - Φ r`,

with the flux `Φ s = s ^ (n - 1) ∫_{θ ∈ S} ⟪V (c + s θ), θ⟫ dμ.toSphere`, where `S` is the unit
sphere with Mathlib's polar-coordinate surface measure `μ.toSphere`, so that
`s ^ (n - 1) dμ.toSphere` is the surface measure of the sphere of radius `s`, and `θ` is the outward
unit normal at `c + s θ` (`TauCeti.setIntegral_ball_sdiff_closedBall_trace_fderiv`). For `r = 0`
the shell is the ball up to its null centre and `Φ 0 = 0`, which is the **divergence theorem on the
ball** (`TauCeti.setIntegral_ball_trace_fderiv`).

Take `c = 0` and write `g s = s ^ (n - 1) ∫ tr (DV (s θ))`, so that in polar coordinates the
integral of `tr (DV)` over the shell is `∫_r^R g`
(`TauCeti.setIntegral_ball_sdiff_closedBall_zero_eq_integral_Ioo`). The proof shows that `Φ` has
the distributional derivative `g` on `(r, R)`, without any tangential calculus on the sphere. For
a test function `ψ` on `(r, R)`, the radial function `χ x = ψ ‖x‖` is a test function on the open
shell with gradient `ψ' (‖x‖) x / ‖x‖`. The classical derivative of `V` is a weak one, so
`∫ ⟪∇χ, V⟫ = -∫ χ tr (DV)`
(`TauCeti.HasWeakFDerivOn.integral_inner_gradient_eq_neg_integral_smul_trace`), which in polar
coordinates reads `∫ ψ' Φ = -∫ ψ g`: `g` is the weak derivative of `Φ`. So
`Φ R - Φ r = ∫_r^R g` by the fundamental theorem of calculus for weak derivatives
(`TauCeti.HasWeakLineDerivOn.integral_eq_sub`, which rests on the du Bois-Reymond lemma). For the
ball, `Φ 0 = 0` because the surface measure has barycenter zero
(`MeasureTheory.Measure.integral_inner_coe_toSphere`). This is the radial test-function argument
of the mean-value property for harmonic functions
(`InnerProductSpace.HarmonicOnNhd.integral_toSphere_eq`), applied to the flux instead of the
sphere average.

If `div V` is integrable, the flux through expanding spheres tends to the integral of `div V`.
In dimension `n`, a `C¹` field equal to `k x / ‖x‖ⁿ` outside a ball has total flux
`k n μ(B₁)` for the additive Haar measure `μ`.

## Main results

* `TauCeti.setIntegral_ball_sdiff_closedBall_trace_fderiv`: the divergence theorem on a spherical
  shell.
* `TauCeti.flux_sphere_eq_of_trace_fderiv_eq_zero`: a divergence-free field on a punctured ball
  has the same flux through all spheres about the centre.
* `TauCeti.setIntegral_ball_trace_fderiv` gives the divergence theorem on a ball.
* `TauCeti.tendsto_flux_sphere_of_integrable_trace_fderiv` gives the flux limit at infinity.
* `TauCeti.hasCompactSupport_trace_fderiv_of_coulomb` shows that a Coulomb tail gives
  compactly supported divergence.
* `TauCeti.integral_trace_fderiv_of_coulomb` computes its integral from the tail coefficient.

## References

* L. C. Evans, *Partial Differential Equations*, Appendix C.2 (the Gauss–Green theorem).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology Module
open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### The distributional derivative of the flux -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a function `ψ` supported in `(r, R)`, the radial function `x ↦ ψ ‖x‖` has compact
support. This specializes `HasCompactSupport.comp_norm`. -/
private lemma hasCompactSupport_comp_norm {r R : ℝ} {ψ : ℝ → ℝ} (hψs : tsupport ψ ⊆ Ioo r R) :
    HasCompactSupport (fun x : E ↦ ψ ‖x‖) :=
  HasCompactSupport.comp_norm <|
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `0 ≤ r` and a smooth function `ψ` supported in `(r, R)`, the radial function
`x ↦ ψ ‖x‖` is smooth. -/
private lemma contDiff_comp_norm {r R : ℝ} (hr : 0 ≤ r) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψs : tsupport ψ ⊆ Ioo r R) : ContDiff ℝ ∞ (fun x : E ↦ ψ ‖x‖) :=
  hψ.comp_norm fun h ↦ hr.not_gt (hψs h).1

/-- For `0 ≤ r`, a field `V` that is `C¹` on the open shell `ball 0 R \ closedBall 0 r`, and a
test function `ψ` on `(r, R)`, the derivative of the radial test function `χ x = ψ ‖x‖` applied
to `V` is integrable. -/
private lemma integrable_fderiv_comp_norm_apply {r R : ℝ} (hr : 0 ≤ r) {V : E → E}
    (hV : ∀ x ∈ ball (0 : E) R \ closedBall 0 r, ContDiffAt ℝ 1 V x) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Ioo r R) :
    Integrable (fun x ↦ fderiv ℝ (fun y ↦ ψ ‖y‖) x (V x)) μ := by
  have hχc := hasCompactSupport_comp_norm (E := E) hψs
  have hVc : ContinuousOn V (tsupport fun x : E ↦ ψ ‖x‖) := fun x hx ↦
    (hV x (tsupport_comp_norm_subset hψs hx)).continuousAt.continuousWithinAt
  exact integrable_fderiv_apply_of_tsupport_subset (G := id)
    ((contDiff_comp_norm hr hψ hψs).of_le (by simp)) hχc subset_rfl
    aestronglyMeasurable_id ((integrable_indicator_iff (isClosed_tsupport _).measurableSet).mpr
      (hVc.integrableOn_compact hχc))

/-- For `0 ≤ r`, a field `V` that is `C¹` on the open shell `ball 0 R \ closedBall 0 r`, and a
test function `ψ` on `(r, R)`, the product of the radial test function `χ x = ψ ‖x‖` with
`tr (DV)` is integrable. -/
private lemma integrable_comp_norm_mul_trace_fderiv {r R : ℝ} (hr : 0 ≤ r) {V : E → E}
    (hV : ∀ x ∈ ball (0 : E) R \ closedBall 0 r, ContDiffAt ℝ 1 V x) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Ioo r R) :
    Integrable (fun x ↦ ψ ‖x‖ * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) μ :=
  integrable_mul_trace_fderiv
    (contDiff_comp_norm hr hψ hψs).continuous (hasCompactSupport_comp_norm hψs)
    (tsupport_comp_norm_subset hψs) hV

/-- **The weak divergence identity against a radial test function.** For `0 ≤ r`, a field `V`
that is `C¹` on the open shell `ball 0 R \ closedBall 0 r`, and a test function `ψ` on `(r, R)`,
the radial test function `χ x = ψ ‖x‖` satisfies `∫ Dχ (V) = -∫ χ tr (DV)`. -/
private lemma integral_fderiv_comp_norm_apply_eq_neg {r R : ℝ} (hr : 0 ≤ r) {V : E → E}
    (hV : ∀ x ∈ ball (0 : E) R \ closedBall 0 r, ContDiffAt ℝ 1 V x) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Ioo r R) :
    ∫ x, fderiv ℝ (fun y ↦ ψ ‖y‖) x (V x) ∂μ =
      -∫ x, ψ ‖x‖ * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ∂μ := by
  have hparts := (ContDiffOn.hasWeakFDerivOn_fderiv (μ := μ)
    (Ω := ⟨_, isOpen_ball.sdiff isClosed_closedBall⟩)
    fun x hx ↦ (hV x hx).contDiffWithinAt).integral_inner_gradient_eq_neg_integral_smul_trace
      ⟨fun x ↦ ψ ‖x‖, contDiff_comp_norm hr hψ hψs, hasCompactSupport_comp_norm hψs,
        tsupport_comp_norm_subset hψs⟩
  simpa only [TestFunction.coe_mk, inner_gradient_left, smul_eq_mul] using hparts

/-- **The flux has distributional derivative `g`.** For `0 ≤ r`, a field `V` that is `C¹` on the
open shell `ball 0 R \ closedBall 0 r`, and a test function `ψ` on `(r, R)`,
`∫ ψ' (s) s ^ (n - 1) ∫ ⟪V (s θ), θ⟫ = -∫ ψ (s) s ^ (n - 1) ∫ tr (DV (s θ))`. This is the weak
divergence identity `∫ ⟪∇χ, V⟫ = -∫ χ tr (DV)` for the radial test function `χ x = ψ ‖x‖`, in
polar coordinates. -/
private lemma integral_deriv_mul_flux_eq_neg [Nontrivial E] {r R : ℝ} (hr : 0 ≤ r) {V : E → E}
    (hV : ∀ x ∈ ball (0 : E) R \ closedBall 0 r, ContDiffAt ℝ 1 V x) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Ioo r R) :
    ∫ s, deriv ψ s • (s ^ (finrank ℝ E - 1) •
        ∫ θ : sphere (0 : E) 1, ⟪V (s • (θ : E)), θ⟫ ∂μ.toSphere) =
      -∫ s, ψ s • (s ^ (finrank ℝ E - 1) • ∫ θ : sphere (0 : E) 1,
        LinearMap.trace ℝ E (fderiv ℝ V (s • (θ : E)) : E →ₗ[ℝ] E) ∂μ.toSphere) := by
  have hψ0 : 0 ∉ tsupport ψ := fun h ↦ hr.not_gt (hψs h).1
  have hχd : ∀ x, fderiv ℝ (fun y : E ↦ ψ ‖y‖) x = (deriv ψ ‖x‖ / ‖x‖) • innerSL ℝ x := fun x ↦
    ((hψ.differentiable (by simp) ‖x‖).hasFDerivAt_comp_norm hψ0).fderiv
  -- Polar coordinates for both sides.
  have hψ_out : ∀ s ∉ Ioi (0 : ℝ), ψ s = 0 ∧ deriv ψ s = 0 := fun s hs ↦
    ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hs (hr.trans_lt (hψs h).1),
      image_eq_zero_of_notMem_tsupport fun h ↦ hs (hr.trans_lt (hψs (tsupport_deriv_subset h)).1)⟩
  have hnorm : ∀ s ∈ Ioi (0 : ℝ), ∀ θ : sphere (0 : E) 1, ‖s • (θ : E)‖ = s := fun s hs θ ↦
    norm_smul_of_mem_sphere (le_of_lt hs) θ
  have h₁ : ∫ x, ψ ‖x‖ * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ∂μ =
      ∫ s, ψ s • (s ^ (finrank ℝ E - 1) • ∫ θ : sphere (0 : E) 1,
        LinearMap.trace ℝ E (fderiv ℝ V (s • (θ : E)) : E →ₗ[ℝ] E) ∂μ.toSphere) := by
    refine (integral_eq_integral_Ioi_integral_toSphere _
      (integrable_comp_norm_mul_trace_fderiv hr hV hψ hψs)).trans <| Eq.trans ?_
      (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) fun s hs ↦ by
        simp [(hψ_out s hs).1])
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    simp only [hnorm s hs, smul_eq_mul, integral_const_mul]
    ring
  -- `Dχ (V) = ψ' (‖x‖) ⟪x, V x⟫ / ‖x‖`.
  have h₂ : ∫ x, fderiv ℝ (fun y ↦ ψ ‖y‖) x (V x) ∂μ = ∫ s, deriv ψ s • (s ^ (finrank ℝ E - 1) •
      ∫ θ : sphere (0 : E) 1, ⟪V (s • (θ : E)), θ⟫ ∂μ.toSphere) := by
    refine (integral_eq_integral_Ioi_integral_toSphere _
      (integrable_fderiv_comp_norm_apply hr hV hψ hψs)).trans <| Eq.trans ?_
      (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) fun s hs ↦ by
        simp [(hψ_out s hs).2])
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs' : (s : ℝ) ≠ 0 := (mem_Ioi.mp hs).ne'
    have hθ : ∀ θ : sphere (0 : E) 1, fderiv ℝ (fun y ↦ ψ ‖y‖) (s • (θ : E)) (V (s • (θ : E))) =
        deriv ψ s * ⟪V (s • (θ : E)), θ⟫ := fun θ ↦ by
      simp only [hχd, hnorm s hs, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
        inner_smul_left, real_inner_comm (θ : E), smul_eq_mul, RCLike.conj_to_real]
      field_simp
    simp only [hθ, smul_eq_mul, integral_const_mul]
    ring
  rw [← h₁, ← h₂, integral_fderiv_comp_norm_apply_eq_neg hr hV hψ hψs]

/-! ### The divergence theorem -/

/-- The divergence theorem on shells about the origin. -/
private lemma setIntegral_ball_sdiff_closedBall_zero_trace_fderiv [Nontrivial E] {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) {V : E → E}
    (hV : ∀ x ∈ closedBall (0 : E) R \ ball 0 r, ContDiffAt ℝ 1 V x) :
    ∫ x in ball (0 : E) R \ closedBall 0 r, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ∂μ =
      R ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1, ⟪V (R • (θ : E)), θ⟫ ∂μ.toSphere -
        r ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1, ⟪V (r • (θ : E)), θ⟫ ∂μ.toSphere := by
  have htr := continuousOn_trace_fderiv hV
  -- The flux `s ↦ ∫ ⟪V (s θ), θ⟫` and the sphere integrals of `tr (DV)` are continuous in the
  -- radius.
  have hVc : ContinuousOn V (closedBall (0 : E) R \ ball 0 r) := fun x hx ↦
    (hV x hx).continuousAt.continuousWithinAt
  have hflux : ContinuousOn (fun s : ℝ ↦ ∫ θ : sphere (0 : E) 1, ⟪V (s • (θ : E)), θ⟫ ∂μ.toSphere)
      (Icc r R) :=
    ContinuousOn.integral_toSphere_smul_uncurry hr (g := fun x u ↦ ⟪V x, u⟫)
      ((hVc.comp continuousOn_fst fun _ hp ↦ (mem_prod.mp hp).1).inner continuousOn_snd)
  -- The flux `Φ` has weak derivative `g` on `(r, R)`, so `∫_r^R g = Φ R - Φ r`.
  set Φ : ℝ → ℝ := fun s ↦
    s ^ (finrank ℝ E - 1) • ∫ θ : sphere (0 : E) 1, ⟪V (s • (θ : E)), θ⟫ ∂μ.toSphere with hΦ
  set g : ℝ → ℝ := fun s ↦ s ^ (finrank ℝ E - 1) • ∫ θ : sphere (0 : E) 1,
    LinearMap.trace ℝ E (fderiv ℝ V (s • (θ : E)) : E →ₗ[ℝ] E) ∂μ.toSphere
  have hΦc : ContinuousOn Φ (Icc r R) := ((continuous_pow _).continuousOn).smul hflux
  have hgc : ContinuousOn g (Icc r R) :=
    ((continuous_pow _).continuousOn).smul (ContinuousOn.integral_toSphere_smul_uncurry (μ := μ)
      hr (g := fun x _ ↦ LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E))
      (htr.comp continuousOn_fst fun _ hp ↦ (mem_prod.mp hp).1))
  have hd {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Ioo r R) :
      ∫ s, deriv ψ s • Φ s = -∫ s, ψ s • g s :=
    integral_deriv_mul_flux_eq_neg hr
      (fun x hx ↦ hV x (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall hx)) hψ hψs
  have hweak : HasWeakLineDerivOn volume ⟨Ioo r R, isOpen_Ioo⟩ Φ g 1 :=
    hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance,
      (hΦc.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo,
      (hgc.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo,
      fun φ ↦ by simpa only [lineDeriv_one] using hd φ.contDiff φ.tsupport_subset⟩
  have h := hweak.integral_eq_sub (hgc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hΦc
    EventuallyEq.rfl ⟨le_rfl, hrR⟩ ⟨hrR, le_rfl⟩
  rw [setIntegral_ball_sdiff_closedBall_zero_eq_integral_Ioo hr ((htr.integrableOn_compact
    ((isCompact_closedBall _ _).diff isOpen_ball)).mono_set
      (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrR, h]
  simp only [hΦ, smul_eq_mul]

/-- **The divergence theorem on a spherical shell.** Let `V : E → E` be `C¹` near the closed shell
`r ≤ ‖x - c‖ ≤ R`, where `0 ≤ r ≤ R`. The integral of its divergence `tr (DV)` over the open shell
`ball c R \ closedBall c r` is the flux of `V` through the outer sphere minus its flux through the
inner sphere: with the unit sphere `S` and its surface measure `μ.toSphere`,

`∫_{ball c R \ closedBall c r} tr (DV) dμ = Φ R - Φ r`, where
`Φ s = s ^ (n - 1) ∫_{θ ∈ S} ⟪V (c + s θ), θ⟫ dμ.toSphere`

where `n` is the dimension of `E`. -/
theorem setIntegral_ball_sdiff_closedBall_trace_fderiv (c : E) {r R : ℝ} (hr : 0 ≤ r)
    (hrR : r ≤ R) {V : E → E} (hV : ∀ x ∈ closedBall c R \ ball c r, ContDiffAt ℝ 1 V x) :
    ∫ x in ball c R \ closedBall c r, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ∂μ =
      R ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1, ⟪V (c + R • (θ : E)), θ⟫ ∂μ.toSphere -
        r ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1, ⟪V (c + r • (θ : E)), θ⟫ ∂μ.toSphere := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space every endomorphism is zero and the unit sphere is empty.
    simp [Subsingleton.elim (fderiv ℝ V _ : E →ₗ[ℝ] E) 0, integral_of_isEmpty]
  have hpre : (· + c) ⁻¹' (ball c R \ closedBall c r) = ball (0 : E) R \ closedBall 0 r := by
    ext y
    simp [dist_eq_norm]
  have h := setIntegral_ball_sdiff_closedBall_zero_trace_fderiv (μ := μ) hr hrR
    (V := fun y ↦ V (y + c)) fun y hy ↦ (hV (y + c) (by simpa [dist_eq_norm] using hy)).comp y
      (contDiffAt_id.add contDiffAt_const)
  simp only [fderiv_comp_add_right] at h
  rw [← (measurePreserving_add_right μ c).setIntegral_preimage_emb
    (measurableEmbedding_addRight c), hpre, h]
  simp [add_comm]

/-- **Flux conservation on a punctured ball.** A vector field `V` that is `C¹` and divergence free
on `ball c R \ {c}` has the same flux `s ^ (n - 1) ∫_{θ ∈ S} ⟪V (c + s θ), θ⟫ dμ.toSphere`
through every sphere `‖x - c‖ = s`, `0 < s < R`, where `n` is the dimension of `E`. -/
theorem flux_sphere_eq_of_trace_fderiv_eq_zero (c : E) {R : ℝ} {V : E → E}
    (hV : ∀ x ∈ ball c R \ {c}, ContDiffAt ℝ 1 V x)
    (hdiv : ∀ x ∈ ball c R \ {c}, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) = 0)
    {s t : ℝ} (hs : s ∈ Ioo 0 R) (ht : t ∈ Ioo 0 R) :
    s ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1, ⟪V (c + s • (θ : E)), θ⟫ ∂μ.toSphere =
      t ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1, ⟪V (c + t • (θ : E)), θ⟫ ∂μ.toSphere := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  have hsub {x : E} (hx : s ≤ dist x c) (hxt : dist x c < R) : x ∈ ball c R \ {c} :=
    ⟨hxt, fun h ↦ (hs.1.trans_le hx).ne' (by rw [mem_singleton_iff.1 h, dist_self])⟩
  have h := setIntegral_ball_sdiff_closedBall_trace_fderiv (μ := μ) c hs.1.le hst
    fun x hx ↦ hV x (hsub (not_lt.1 hx.2) ((mem_closedBall.1 hx.1).trans_lt ht.2))
  rw [setIntegral_eq_zero_of_forall_eq_zero fun x (hx : x ∈ ball c t \ closedBall c s) ↦ hdiv x
    (hsub (not_le.1 hx.2).le ((mem_ball.1 hx.1).trans ht.2))] at h
  linarith

/-- **The divergence theorem on a ball.** Let `V : E → E` be `C¹` near the closed ball of radius
`R ≥ 0` about `c`. The integral of its divergence `tr (DV)` over the open ball is the flux of `V`
through the boundary sphere: with the unit sphere `S` and its surface measure `μ.toSphere`,

`∫_{ball c R} tr (DV) dμ = R ^ (n - 1) ∫_{θ ∈ S} ⟪V (c + R θ), θ⟫ dμ.toSphere`,

where `n` is the dimension of `E`. -/
theorem setIntegral_ball_trace_fderiv (c : E) {R : ℝ} (hR : 0 ≤ R) {V : E → E}
    (hV : ∀ x ∈ closedBall c R, ContDiffAt ℝ 1 V x) :
    ∫ x in ball c R, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ∂μ =
      R ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1, ⟪V (c + R • (θ : E)), θ⟫ ∂μ.toSphere := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space every endomorphism is zero and the unit sphere is empty.
    simp [Subsingleton.elim (fderiv ℝ V _ : E →ₗ[ℝ] E) 0, integral_of_isEmpty]
  -- The ball is the shell of inner radius `0`, up to the null centre.
  have h := setIntegral_ball_sdiff_closedBall_trace_fderiv (μ := μ) c le_rfl hR
    fun x hx ↦ hV x hx.1
  rw [closedBall_zero, setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton c))] at h
  -- The flux through the sphere of radius zero vanishes: the surface measure has barycentre zero.
  simp [h, Measure.integral_inner_coe_toSphere]

/-- For a `C¹` field with integrable divergence, the flux through expanding spheres
tends to the total divergence, independently of the centre. -/
theorem tendsto_flux_sphere_of_integrable_trace_fderiv (c : E) {V : E → E}
    (hV : ContDiff ℝ 1 V)
    (hi : Integrable (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) μ) :
    Tendsto (fun r : ℝ ↦ r ^ (finrank ℝ E - 1) *
      ∫ u : sphere (0 : E) 1, ⟪V (c + r • (u : E)), u⟫ ∂μ.toSphere)
      atTop (𝓝 (∫ x, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ∂μ)) := by
  have ht := (aecover_ball (μ := μ) (x := c) tendsto_id).integral_tendsto_of_countably_generated hi
  exact ht.congr' ((eventually_ge_atTop 0).mono fun _ hr ↦
    setIntegral_ball_trace_fderiv c hr fun _ _ ↦ hV.contDiffAt)

variable {P : E → E} {R k : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A Coulomb tail has zero divergence outside the closed ball of radius `max R 0`.
No regularity of the field inside that ball is needed for compact support. -/
theorem hasCompactSupport_trace_fderiv_of_coulomb
    (ht : ∀ x, R < ‖x‖ → P x = k • (‖x‖ ^ (-(finrank ℝ E : ℝ)) • x)) :
    HasCompactSupport fun x ↦ LinearMap.trace ℝ E (fderiv ℝ P x : E →ₗ[ℝ] E) := by
  refine .of_support_subset_isCompact (isCompact_closedBall 0 (max R 0)) ?_
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  by_contra! h
  obtain ⟨hr, hpos⟩ := max_lt_iff.mp h
  have he : P =ᶠ[𝓝 x] k • (fun y : E ↦ ‖y‖ ^ (-(finrank ℝ E : ℝ)) • y) :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hr)).mono ht
  have hd := (hasFDerivAt_norm_rpow_smul_self_of_ne (-(finrank ℝ E : ℝ))
    (norm_pos_iff.mp hpos)).const_smul k
  apply Function.mem_support.mp hx
  rw [he.fderiv_eq, hd.fderiv,
    ContinuousLinearMap.toLinearMap_smul, map_smul, trace_rpow_smul_id_add_smulRight]
  simp

/-- The integral of the divergence of a `C¹` vector field with a Coulomb tail is the
tail coefficient times the surface area of the unit sphere for the chosen Haar measure. -/
theorem integral_trace_fderiv_of_coulomb (hP : ContDiff ℝ 1 P)
    (ht : ∀ x, R < ‖x‖ → P x = k • (‖x‖ ^ (-(finrank ℝ E : ℝ)) • x)) :
    Integrable (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ P x : E →ₗ[ℝ] E)) μ ∧
      (∫ x, LinearMap.trace ℝ E (fderiv ℝ P x : E →ₗ[ℝ] E) ∂μ) =
        k * (finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1) := by
  have hi : Integrable (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ P x : E →ₗ[ℝ] E)) μ :=
    (continuous_trace.comp (hP.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
      (hasCompactSupport_trace_fderiv_of_coulomb ht)
  refine ⟨hi, tendsto_nhds_unique (tendsto_flux_sphere_of_integrable_trace_fderiv 0 hP hi) ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (max R 0)] with r hr
  obtain ⟨hrR, hr₀⟩ := max_lt_iff.mp hr
  have h (θ : sphere (0 : E) 1) : ⟪P (0 + r • (θ : E)), θ⟫ =
      k * (r ^ finrank ℝ E)⁻¹ * r := by
    have hn : ‖(θ : E)‖ = 1 := norm_eq_of_mem_sphere θ
    have hnr := norm_smul_of_mem_sphere hr₀.le θ
    rw [zero_add, ht _ (hnr.symm ▸ hrR), hnr, Real.rpow_neg hr₀.le]
    simp [real_inner_smul_left, hn, mul_assoc]
  simp_rw [h]
  rw [integral_const, Measure.toSphere_real_apply_univ, smul_eq_mul]
  by_cases hn : finrank ℝ E = 0
  · simp [hn]
  have hp := pow_sub_one_mul hn r
  have hr' : r ^ finrank ℝ E ≠ 0 := pow_ne_zero _ hr₀.ne'
  calc
    _ = k * finrank ℝ E * μ.real (ball (0 : E) 1) *
        (r ^ finrank ℝ E * (r ^ finrank ℝ E)⁻¹) := by rw [mul_inv_cancel₀ hr', mul_one]
    _ = _ := by
      rw [← hp]
      ring

end TauCeti
