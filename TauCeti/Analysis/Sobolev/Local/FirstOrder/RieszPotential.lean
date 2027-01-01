/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import Mathlib.Analysis.LConvolution
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Mollification.Oscillation
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.Poincare.Potential
import TauCeti.MeasureTheory.Function.PreciseRepresentative.Continuity

/-!
# Continuity of weakly differentiable functions from Riesz potentials of the derivative

Let `u` have a weak derivative `Du` on an open set `Ω` of an `n`-dimensional space, with values in a
Banach space, and let `B ⊆ Ω` be a ball. Then, for almost all `x, y ∈ B`,

`‖u x - u y‖ ≤ C sup_{w ∈ B} ∫_B ‖w - y‖ ^ (1 - n) ‖Du y‖ dy`,

where `C` depends only on `E` and the Haar measure. So if the supremum for `B = B(x, r)` tends to
`0` with `r`, for every `x ∈ Ω`, then `u` has a continuous representative. This contains the case
`Du ∈ Lᵖ` with `p > n` of Morrey's theorem, and it also applies to derivatives in scaling-critical
spaces slightly smaller than `Lⁿ`, where no Hölder estimate holds.

The estimate holds for smooth functions, by averaging over segments. It passes to `u` by
mollification, since the potential of a mollification of `‖Du‖` is an average of translates of the
potential of `‖Du‖`.

## Main declarations

* `TauCeti.HasWeakFDerivOn.ae_ae_enorm_sub_le_iSup_rieszPotential`: the oscillation estimate.
* `TauCeti.HasWeakFDerivOn.continuousOn_preciseRepresentative_of_rieszPotential`: the precise
  representative is continuous if the potentials of `Du` over small balls are small.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 7.16 (the estimate for smooth functions on convex sets).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Module Set TopologicalSpace
open TauCeti.MeasureTheory
open scoped Convolution ENNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {u : E → F} {Du : E → E →L[ℝ] F}

/-- The oscillation of a `C¹` function on a ball is controlled by the potentials of its derivative
at the two points. -/
private theorem enorm_sub_le_of_contDiff [CompleteSpace F] {v : E → F} (hv : ContDiff ℝ 1 v)
    {z x y : E} {t : ℝ} (hx : x ∈ ball z t) (hy : y ∈ ball z t) {S : ℝ≥0∞}
    (hS : ∀ w ∈ ball z t,
      ∫⁻ y in ball z t, ‖fderiv ℝ v y‖ₑ * ‖w - y‖ₑ ^ (1 - (finrank ℝ E : ℝ)) ∂μ ≤ S) :
    ‖v x - v y‖ₑ ≤
      2 * (ENNReal.ofReal (2 ^ finrank ℝ E / finrank ℝ E) / μ (ball 0 1)) * S := by
  have ht : 0 < t := dist_nonneg.trans_lt hx
  have key : ∀ w ∈ ball z t, ‖v w - ⨍ y in ball z t, v y ∂μ‖ₑ ≤
      ENNReal.ofReal (2 ^ finrank ℝ E / finrank ℝ E) / μ (ball 0 1) * S := fun w hw ↦ by
    refine (enorm_sub_setAverage_le_of_convex (μ := μ) isOpen_ball (convex_ball z t)
      isBounded_ball hv.contDiffOn hw subset_rfl (measure_ball_pos μ z ht).ne').trans ?_
    gcongr ?_ * ?_
    · -- The factor `tⁿ` cancels.
      have hT0 : ENNReal.ofReal (t ^ finrank ℝ E) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (by positivity)).ne'
      rw [μ.addHaar_ball_of_pos z ht]
      calc ENNReal.ofReal (diam (ball z t) ^ finrank ℝ E / finrank ℝ E) /
            (ENNReal.ofReal (t ^ finrank ℝ E) * μ (ball 0 1))
          ≤ ENNReal.ofReal (t ^ finrank ℝ E * (2 ^ finrank ℝ E / finrank ℝ E)) /
            (ENNReal.ofReal (t ^ finrank ℝ E) * μ (ball 0 1)) := by
            gcongr
            rw [← mul_div_assoc, ← mul_pow, mul_comm t 2]
            gcongr
            exact diam_ball ht.le
        _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_div_mul_left _ _ hT0
              ENNReal.ofReal_ne_top]
    · exact hS w hw
  set m := ⨍ y in ball z t, v y ∂μ
  calc ‖v x - v y‖ₑ = ‖(v x - m) - (v y - m)‖ₑ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖v x - m‖ₑ + ‖v y - m‖ₑ := eNorm_sub_le
    _ ≤ _ := add_le_add (key x hx) (key y hy)
    _ = _ := by rw [mul_assoc, two_mul]

omit [NormedSpace ℝ F] in
/-- The potential of an average of translates of `g` is at most the supremum of the potentials of
`g`. -/
private theorem lintegral_lconvolution_mul_le {ρ g K : E → ℝ≥0∞} (hρ : AEMeasurable ρ μ)
    (hg : AEMeasurable g μ) (hK : AEMeasurable K μ) (hρ1 : ∫⁻ h, ρ h ∂μ ≤ 1) {x : E} {S : ℝ≥0∞}
    (hS : ∀ h, ρ h ≠ 0 → ∫⁻ y, g y * K (x - h - y) ∂μ ≤ S) :
    ∫⁻ y, (ρ ⋆ₗ[μ] g) y * K (x - y) ∂μ ≤ S := by
  have hassoc := congrFun (lconvolution_assoc₀ hρ hg hK) x
  simp only [lconvolution_def (f := ρ ⋆ₗ[μ] g), lconvolution_def (f := ρ) (g := g ⋆ₗ[μ] K),
    lconvolution_def (f := g) (g := K), neg_add_eq_sub] at hassoc
  rw [← hassoc]
  calc ∫⁻ h, ρ h * ∫⁻ y, g y * K (x - h - y) ∂μ ∂μ ≤ ∫⁻ h, ρ h * S ∂μ := by
        refine lintegral_mono fun h ↦ ?_
        rcases eq_or_ne (ρ h) 0 with h0 | h0
        · simp [h0]
        · gcongr
          exact hS h h0
    _ = (∫⁻ h, ρ h ∂μ) * S := lintegral_mul_const'' _ hρ
    _ ≤ S := mul_le_of_le_one_left' hρ1

/-- The mollification of `f` at `y` is at most the average of the translates of `‖f‖` by the bump,
which sees only the values of `f` near `y`. -/
private theorem enorm_normed_convolution_le_lconvolution {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (ψ : ContDiffBump (0 : E)) (f : E → G) {B : Set E} {y : E}
    (hB : closedBall y ψ.rOut ⊆ B) :
    ‖(ψ.normed μ ⋆[lsmul ℝ ℝ, μ] f) y‖ₑ ≤
      ((fun h ↦ ‖ψ.normed μ h‖ₑ) ⋆ₗ[μ] B.indicator fun w ↦ ‖f w‖ₑ) y := by
  rw [lconvolution_def, convolution_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w ↦ ?_)
  rcases eq_or_ne (ψ.normed μ w) 0 with h0 | h0
  · simp [h0]
  · have hw : w ∈ Function.support (ψ.normed μ) := h0
    rw [ψ.support_normed_eq, mem_ball_zero_iff] at hw
    have hmem : y - w ∈ B := hB (by simpa [mem_closedBall] using hw.le)
    simp only [lsmul_apply, eNorm_smul, neg_add_eq_sub, indicator_of_mem hmem]
    exact le_rfl

/-- The potential over `ball z t` of the derivative of a mollification of `u` is at most the
supremum over `ball z r` of the potentials of `Du`. -/
private theorem HasWeakFDerivOn.setLIntegral_enorm_fderiv_normed_convolution_le
    (h : HasWeakFDerivOn μ Ω u Du) {z x : E} {r t : ℝ} (hz : ball z r ⊆ Ω)
    (ψ : ContDiffBump (0 : E)) (hψ : ψ.rOut ≤ (r - t) / 2) (hx : x ∈ ball z t) :
    ∫⁻ y in ball z t, ‖fderiv ℝ (ψ.normed μ ⋆[lsmul ℝ ℝ, μ]
        (ball z ((r + t) / 2)).indicator u) y‖ₑ * ‖x - y‖ₑ ^ (1 - (finrank ℝ E : ℝ)) ∂μ ≤
      ⨆ w ∈ ball z r, rieszPotential (μ.restrict (ball z r)) 1 Du w := by
  have hψ0 := ψ.rOut_pos
  have h' : HasWeakFDerivOn μ ⟨ball z ((r + t) / 2), isOpen_ball⟩
      ((ball z ((r + t) / 2)).indicator u) Du :=
    (h.mono (Ω' := ⟨_, isOpen_ball⟩) ((ball_subset_ball (by linarith)).trans hz)).congr_ae
      (ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ (indicator_of_mem hw u).symm)
  set ρ : E → ℝ≥0∞ := fun h ↦ ‖ψ.normed μ h‖ₑ
  set g : E → ℝ≥0∞ := (ball z r).indicator fun y ↦ ‖Du y‖ₑ
  set K : E → ℝ≥0∞ := fun y ↦ ‖y‖ₑ ^ (1 - (finrank ℝ E : ℝ))
  have hρ : ∀ h, ρ h ≠ 0 → ‖h‖ < ψ.rOut := fun h h0 ↦ by
    have : h ∈ Function.support (ψ.normed μ) := fun h1 ↦ h0 (by simp [ρ, h1])
    rwa [ψ.support_normed_eq, mem_ball_zero_iff] at this
  -- The derivative of the mollification is the mollification of `Du`.
  have hfd : ∀ y ∈ ball z t, ‖fderiv ℝ (ψ.normed μ ⋆[lsmul ℝ ℝ, μ]
      (ball z ((r + t) / 2)).indicator u) y‖ₑ ≤ (ρ ⋆ₗ[μ] g) y := fun y hy ↦ by
    have hsub (c : ℝ) (hc : t + ψ.rOut ≤ c) : closedBall y ψ.rOut ⊆ ball z c := fun w hw ↦ by
      rw [mem_closedBall] at hw
      rw [mem_ball] at hy ⊢
      linarith [dist_triangle w y z]
    rw [h'.fderiv_normed_convolution ψ (hsub _ (by linarith))]
    exact enorm_normed_convolution_le_lconvolution ψ Du (hsub r (by linarith))
  have hgm : AEMeasurable g μ := (aemeasurable_indicator_iff measurableSet_ball).2
    (h.locallyIntegrableOn_deriv.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono hz le_rfl)).eNorm
  have hρ1 : ∫⁻ h, ρ h ∂μ ≤ 1 := by
    rw [lintegral_congr fun h ↦ Real.eNorm_of_nonneg (ψ.nonneg_normed h),
      ← ofReal_integral_eq_lintegral_ofReal ψ.integrable_normed
        (.of_forall ψ.nonneg_normed), ψ.integral_normed, ENNReal.ofReal_one]
  calc _ ≤ ∫⁻ y in ball z t, (ρ ⋆ₗ[μ] g) y * K (x - y) ∂μ :=
        setLIntegral_mono' measurableSet_ball fun y hy ↦ by gcongr; exact hfd y hy
    _ ≤ ∫⁻ y, (ρ ⋆ₗ[μ] g) y * K (x - y) ∂μ := setLIntegral_le_lintegral _ _
    _ ≤ _ := by
      refine lintegral_lconvolution_mul_le ψ.continuous_normed.measurable.eNorm.aemeasurable hgm
        (by fun_prop) hρ1 fun w hw ↦ ?_
      have hmem : x - w ∈ ball z r := by
        have h1 : dist (x - w) x = ‖w‖ := by simp
        have h2 := hρ w hw
        rw [mem_ball] at hx
        exact mem_ball.2 (by linarith [dist_triangle (x - w) x z])
      refine le_trans (le_of_eq ?_) (le_iSup₂ (x - w) hmem)
      rw [rieszPotential_def, ← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ ball z r
      · simp [g, K, hy, mul_comm]
      · simp [g, hy]

/-- **Oscillation and the Riesz potential of the derivative.** Let `u` have weak derivative `Du` on
`Ω`, and let `ball z r ⊆ Ω`. For almost all `x, y ∈ ball z r`, the distance `‖u x - u y‖` is at most
`2 · 2ⁿ / (n μ(ball 0 1))` times the supremum over `w ∈ ball z r` of the integral of
`‖w - y‖ ^ (1 - n) ‖Du y‖` over `ball z r`, where `n` is the dimension of `E`. -/
theorem HasWeakFDerivOn.ae_ae_enorm_sub_le_iSup_rieszPotential (h : HasWeakFDerivOn μ Ω u Du)
    {z : E} {r : ℝ} (hz : ball z r ⊆ Ω) :
    ∀ᵐ x ∂μ.restrict (ball z r), ∀ᵐ y ∂μ.restrict (ball z r), ‖u x - u y‖ₑ ≤
      2 * (ENNReal.ofReal (2 ^ finrank ℝ E / finrank ℝ E) / μ (ball 0 1)) *
        ⨆ w ∈ ball z r, rieszPotential (μ.restrict (ball z r)) 1 Du w := by
  have := h.completeSpace
  refine ae_ae_enorm_sub_le_of_forall_normed_convolution h.locallyIntegrableOn hz
    fun ψ t hψ x hx y hy ↦ ?_
  have hψ0 := ψ.rOut_pos
  have hloc : LocallyIntegrable ((ball z ((r + t) / 2)).indicator u) μ :=
    ((integrable_indicator_iff measurableSet_ball).2
      ((h.locallyIntegrableOn.integrableOn_compact_subset
        ((closedBall_subset_ball (by linarith)).trans hz)
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)).locallyIntegrable
  exact enorm_sub_le_of_contDiff (ψ.contDiff_normed_convolution (n := 1) hloc) hx hy
    fun w hw ↦ h.setLIntegral_enorm_fderiv_normed_convolution_le hz ψ hψ hw

/-- **Continuity from small potentials of the derivative.** Let `u` have weak derivative `Du` on the
open set `Ω`. Suppose that for every `x ∈ Ω` the supremum over `w ∈ ball x r` of the integral of
`‖w - y‖ ^ (1 - n) ‖Du y‖` over `ball x r` tends to `0` as `r → 0⁺`. Then the precise representative
of `u` is continuous on `Ω`. -/
theorem HasWeakFDerivOn.continuousOn_preciseRepresentative_of_rieszPotential
    (h : HasWeakFDerivOn μ Ω u Du)
    (hR : ∀ x ∈ Ω, Tendsto (fun r : ℝ ↦
      ⨆ w ∈ ball x r, rieszPotential (μ.restrict (ball x r)) 1 Du w) (𝓝[>] 0) (𝓝 0)) :
    ContinuousOn (preciseRepresentative μ u) Ω := by
  have := h.completeSpace
  refine continuousOn_preciseRepresentative Ω.isOpen h.locallyIntegrableOn fun x hx ε hε ↦ ?_
  set C : ℝ≥0∞ := 2 * (ENNReal.ofReal (2 ^ finrank ℝ E / finrank ℝ E) / μ (ball 0 1))
  have hC : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.div_ne_top ENNReal.ofReal_ne_top (measure_ball_pos μ 0 one_pos).ne')
  have hlim := ENNReal.Tendsto.const_mul (a := C) (hR x hx) (.inr hC)
  rw [mul_zero] at hlim
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  obtain ⟨r, hrε, hr⟩ := ((hlim.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).and
    (Ioo_mem_nhdsGT hδ)).exists
  have : (ae (μ.restrict (ball x r))).NeBot :=
    ae_restrict_neBot.2 (measure_ball_pos μ x hr.1).ne'
  obtain ⟨a, ha⟩ := (h.ae_ae_enorm_sub_le_iSup_rieszPotential
    ((ball_subset_ball hr.2.le).trans hsub)).exists
  refine ⟨r, hr.1, u a, ha.mono fun y hy ↦ ?_⟩
  rw [mem_closedBall', dist_eq_norm, ← ENNReal.ofReal_le_ofReal_iff hε.le, ofReal_norm]
  exact hy.trans hrε

end TauCeti
