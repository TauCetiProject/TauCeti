/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.Integrability
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.MeanValueInequality
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The mean-value inequality for the logarithm of a function with zeros

Let `f` be a continuous function on a closed ball of a finite-dimensional real inner product
space, of class `C²` where it is positive, with

`Δ log f ≥ -K`  where `f > 0`.

Nothing is assumed where `f ≤ 0`. If `f` is positive at the centre `x₀`, then `f > 0` almost
everywhere on the ball `B` of radius `R`, `log f` is integrable on `B`, and in dimension `n`

`vol(B) log f(x₀) ≤ ∫_B log f + K R² / (2 (n + 2)) vol(B)`.

For `f > 0` this is the mean-value inequality
`TauCeti.mul_le_setIntegral_ball_add_of_neg_le_laplacian` for `log f`. The point here is that the
zeros of `f`, where `log f` tends to `-∞`, only help. The typical `f` is `|α|²` for a section `α` of
a Hermitian line that is holomorphic for a connection of bounded curvature: the inequality then
bounds the integral of `-log |α|²` near the zeros of `α` by its value at one point, without any
information on the number, the multiplicities or the mutual distances of the zeros.

For `K = 0` the function `log f`, with the value `-∞` where `f ≤ 0`, is subharmonic in the sense of
functions with values in `[-∞, ∞)` (`TauCeti.eSubharmonicOn_log_ofReal`): the sub-mean-value
inequality holds on small spheres about the points where `f > 0`, and it is trivial at the points
where the value is `-∞`. The three conclusions are the almost everywhere finiteness, the local
integrability and the mean-value inequality of such functions. For general `K` this is applied to
`f exp (K ‖x - x₀‖² / (2n))`.

## Main results

* `TauCeti.eSubharmonicOn_log_ofReal`: `log f` is subharmonic, with the value `-∞` where `f ≤ 0`, if
  `Δ log f ≥ 0` where `f > 0`.
* `TauCeti.ae_pos_ball_of_neg_le_laplacian_log`: `f` is positive almost everywhere on the ball.
* `TauCeti.integrableOn_log_ball_of_neg_le_laplacian_log`: `log f` is integrable on the ball.
* `TauCeti.mul_log_le_setIntegral_ball_add_of_neg_le_laplacian_log`: the mean-value inequality.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {U : Set E} {x₀ : E} {R K : ℝ}

/-- **The logarithm of a function with zeros is subharmonic.** Let `f` be continuous on the open set
`U`, and at the points of `U` where `f > 0` let `f` be `C²` with `Δ log f ≥ 0`. Then `log f`, with
the value `-∞` where `f ≤ 0`, is subharmonic on `U` in the sense of functions with values in
`[-∞, ∞)`. -/
theorem eSubharmonicOn_log_ofReal (hU : IsOpen U) (hf : ContinuousOn f U)
    (hf₂ : ∀ x ∈ U, 0 < f x → ContDiffAt ℝ 2 f x)
    (hΔ : ∀ x ∈ U, 0 < f x → 0 ≤ Δ (fun y ↦ log (f y)) x) :
    ESubharmonicOn (fun x ↦ ENNReal.log (ENNReal.ofReal (f x))) U := by
  -- Where `f > 0`, the function is the continuous subharmonic function `log f`.
  have hV : IsOpen (U ∩ f ⁻¹' Ioi 0) := hf.isOpen_inter_preimage hU isOpen_Ioi
  have hlog : SubharmonicOn (fun y ↦ log (f y)) (U ∩ f ⁻¹' Ioi 0) :=
    ContDiffOn.subharmonicOn_of_laplacian_nonneg
      (fun y hy ↦ ((hf₂ y hy.1 hy.2).log (ne_of_gt hy.2)).contDiffWithinAt) hV
      fun y hy ↦ hΔ y hy.1 hy.2
  have hpos : ESubharmonicOn (fun x ↦ ENNReal.log (ENNReal.ofReal (f x))) (U ∩ f ⁻¹' Ioi 0) :=
    hlog.eSubharmonicOn.congr fun y hy ↦ (ENNReal.log_ofReal_of_pos hy.2).symm
  have hcont : ContinuousOn (fun x ↦ ENNReal.log (ENNReal.ofReal (f x))) U :=
    ENNReal.continuous_log.comp_continuousOn (ENNReal.continuous_ofReal.comp_continuousOn hf)
  refine hcont.upperSemicontinuousOn.eSubharmonicOn_of_frequently_mul_le_erealIntegral_toSphere
    (fun x _ ↦ ENNReal.log_eq_top_iff.not.2 ENNReal.ofReal_ne_top) fun x hx ↦ ?_
  rcases lt_or_ge 0 (f x) with hfx | hfx
  · exact (hpos.eventually_mul_le_erealIntegral_toSphere
      (hV.mem_nhds ⟨interior_subset hx, hfx⟩)).frequently
  · -- Where `f ≤ 0` the value is `-∞`, below every sphere integral.
    refine Frequently.of_forall fun r ↦ ?_
    rcases subsingleton_or_nontrivial E with hE | hE
    · simp [Measure.eq_zero_of_isEmpty]
    · rw [ENNReal.ofReal_of_nonpos hfx, ENNReal.log_zero,
        EReal.coe_mul_bot_of_pos (volume : Measure E).toSphere_real_univ_pos]
      exact bot_le

/-- **The case `K = 0`.** If `Δ log f ≥ 0` where `f > 0` on an open set containing the closed ball,
and `f x₀ > 0`, then `f` is positive almost everywhere on the ball, `log f` is integrable there, and
its integral is at least `vol(B) log f(x₀)`. -/
private theorem mul_log_le_setIntegral_ball_aux (hU : IsOpen U) (hR : 0 < R)
    (hRU : closedBall x₀ R ⊆ U) (hf : ContinuousOn f U)
    (hf₂ : ∀ x ∈ U, 0 < f x → ContDiffAt ℝ 2 f x)
    (hΔ : ∀ x ∈ U, 0 < f x → 0 ≤ Δ (fun y ↦ log (f y)) x) (hx₀ : 0 < f x₀) :
    (∀ᵐ x ∂volume.restrict (ball x₀ R), 0 < f x) ∧
      IntegrableOn (fun x ↦ log (f x)) (ball x₀ R) ∧
      volume.real (ball x₀ R) * log (f x₀) ≤ ∫ x in ball x₀ R, log (f x) := by
  have hu := eSubharmonicOn_log_ofReal hU hf hf₂ hΔ
  -- `log f` is finite at `x₀`, so it is finite almost everywhere on the ball.
  have hpos : ∀ᵐ x ∂volume.restrict (ball x₀ R), 0 < f x := by
    filter_upwards [(hu.mono (ball_subset_closedBall.trans hRU)).ae_ne_bot isOpen_ball fun x hx ↦
      ⟨x₀, by simpa [(convex_ball x₀ R).isPreconnected.connectedComponentIn hx] using hR,
        by simpa using hx₀⟩] with x hx
    simpa using hx
  have hlog : (fun x ↦ (ENNReal.log (ENNReal.ofReal (f x))).toReal)
      =ᵐ[volume.restrict (ball x₀ R)] fun x ↦ log (f x) :=
    hpos.mono fun x hx ↦ by simp only [ENNReal.log_ofReal_of_pos hx, EReal.toReal_coe]
  have hint := ((hu.locallyIntegrableOn hU).integrableOn_compact_subset hRU
    (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall
  refine ⟨hpos, hint.congr hlog, ?_⟩
  have hmean := hu.le_setAverage_toReal hR hRU
  rwa [ENNReal.log_ofReal_of_pos hx₀, EReal.coe_le_coe_iff, setAverage_eq, integral_congr_ae hlog,
    smul_eq_mul, le_inv_mul_iff₀ (Metric.measureReal_ball_pos volume x₀ hR)] at hmean

/-- **The case of a general lower bound**, in a space of positive dimension `n`. It is the case
`K = 0` for the function `f exp (K ‖x - x₀‖² / (2n))`. -/
private theorem mul_log_le_setIntegral_ball_add_aux [Nontrivial E] (hU : IsOpen U) (hR : 0 < R)
    (hRU : closedBall x₀ R ⊆ U) (hf : ContinuousOn f U)
    (hf₂ : ∀ x ∈ U, 0 < f x → ContDiffAt ℝ 2 f x)
    (hΔ : ∀ x ∈ U, 0 < f x → -K ≤ Δ (fun y ↦ log (f y)) x) (hx₀ : 0 < f x₀) :
    (∀ᵐ x ∂volume.restrict (ball x₀ R), 0 < f x) ∧
      IntegrableOn (fun x ↦ log (f x)) (ball x₀ R) ∧
      volume.real (ball x₀ R) * log (f x₀) ≤ (∫ x in ball x₀ R, log (f x)) +
        K * R ^ 2 / (2 * (Module.finrank ℝ E + 2)) * volume.real (ball x₀ R) := by
  have hn : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  set c : ℝ := K / (2 * Module.finrank ℝ E) with hc
  set q : E → ℝ := fun x ↦ c * ‖x - x₀‖ ^ 2
  have hsq : ContDiff ℝ 2 fun x : E ↦ ‖x - x₀‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hq : ContDiff ℝ 2 q := contDiff_const.mul hsq
  have hqΔ (x : E) : Δ q x = K := by
    have hqs : q = c • fun x : E ↦ ‖x - x₀‖ ^ 2 := by
      ext y
      simp [q]
    rw [hqs, laplacian_smul c hsq.contDiffAt, smul_eq_mul, laplacian_norm_sub_sq, hc,
      div_mul_cancel₀ _ (by positivity)]
  have hlog {x : E} (hx : 0 < f x) : log (f x * exp (q x)) = log (f x) + q x := by
    rw [log_mul hx.ne' (exp_ne_zero _), log_exp]
  obtain ⟨hpos, hint, hle⟩ := mul_log_le_setIntegral_ball_aux (f := fun x ↦ f x * exp (q x)) hU hR
    hRU (hf.mul hq.continuous.rexp.continuousOn)
    (fun x hx hfx ↦ (hf₂ x hx (pos_of_mul_pos_left hfx (exp_pos _).le)).mul hq.exp.contDiffAt)
    (fun x hx hfx ↦ by
      have hfx' : 0 < f x := pos_of_mul_pos_left hfx (exp_pos _).le
      -- Near `x`, `log (f exp q) = log f + q`.
      have heq : (fun y ↦ log (f y * exp (q y))) =ᶠ[𝓝 x] (fun y ↦ log (f y)) + q := by
        filter_upwards [(hf₂ x hx hfx').continuousAt.eventually (lt_mem_nhds hfx')] with y hy
          using hlog hy
      rw [laplacian_congr_nhds heq |>.self_of_nhds,
        ((hf₂ x hx hfx').log hfx'.ne').laplacian_add hq.contDiffAt, hqΔ]
      linarith [hΔ x hx hfx']) (mul_pos hx₀ (exp_pos _))
  have hpos' : ∀ᵐ x ∂volume.restrict (ball x₀ R), 0 < f x :=
    hpos.mono fun x hx ↦ pos_of_mul_pos_left hx (exp_pos _).le
  have hqint : IntegrableOn q (ball x₀ R) :=
    (hq.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hint' : IntegrableOn (fun x ↦ log (f x) + q x) (ball x₀ R) :=
    hint.congr (hpos'.mono fun x hx ↦ hlog hx)
  have hlogint : IntegrableOn (fun x ↦ log (f x)) (ball x₀ R) := by
    simpa [Pi.sub_def] using hint'.sub hqint
  refine ⟨hpos', hlogint, ?_⟩
  rw [integral_congr_ae (hpos'.mono fun x hx ↦ hlog hx), integral_add hlogint hqint, hlog hx₀,
    integral_const_mul, integral_norm_sub_sq_ball] at hle
  have hq₀ : q x₀ = 0 := by simp [q]
  rw [hq₀, add_zero] at hle
  refine hle.trans_eq ?_
  rw [hc]
  field_simp

/-- **A function with `Δ log f ≥ -K` is positive almost everywhere near a point where it is
positive.** Let `f` be continuous on an open set `U` containing the closed ball of radius `R` about
`x₀`, and at the points of `U` where `f > 0` let `f` be `C²` with `Δ log f ≥ -K`. If `f x₀ > 0`,
then `f > 0` almost everywhere on the ball. -/
theorem ae_pos_ball_of_neg_le_laplacian_log (hU : IsOpen U) (hRU : closedBall x₀ R ⊆ U)
    (hf : ContinuousOn f U) (hf₂ : ∀ x ∈ U, 0 < f x → ContDiffAt ℝ 2 f x)
    (hΔ : ∀ x ∈ U, 0 < f x → -K ≤ Δ (fun y ↦ log (f y)) x) (hx₀ : 0 < f x₀) :
    ∀ᵐ x ∂volume.restrict (ball x₀ R), 0 < f x := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ae_of_all _ fun x ↦ Subsingleton.elim x₀ x ▸ hx₀
  · exact (mul_log_le_setIntegral_ball_add_aux hU hR hRU hf hf₂ hΔ hx₀).1

/-- **Integrability of `log f` when `Δ log f ≥ -K`.** Under the hypotheses of
`TauCeti.ae_pos_ball_of_neg_le_laplacian_log`, `log f` is integrable on the ball, although it tends
to `-∞` at the zeros of `f`. -/
theorem integrableOn_log_ball_of_neg_le_laplacian_log (hU : IsOpen U) (hRU : closedBall x₀ R ⊆ U)
    (hf : ContinuousOn f U) (hf₂ : ∀ x ∈ U, 0 < f x → ContDiffAt ℝ 2 f x)
    (hΔ : ∀ x ∈ U, 0 < f x → -K ≤ Δ (fun y ↦ log (f y)) x) (hx₀ : 0 < f x₀) :
    IntegrableOn (fun x ↦ log (f x)) (ball x₀ R) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact (integrableOn_const (C := log (f x₀)) measure_ball_lt_top.ne).congr_fun
      (fun x _ ↦ by rw [Subsingleton.elim x x₀]) measurableSet_ball
  · exact (mul_log_le_setIntegral_ball_add_aux hU hR hRU hf hf₂ hΔ hx₀).2.1

/-- **The mean-value inequality for the logarithm of a function with zeros.** Let `f` be continuous
on an open set `U` containing the closed ball of radius `R` about `x₀`, and at the points of `U`
where `f > 0` let `f` be `C²` with `Δ log f ≥ -K`. If `f x₀ > 0`, then, in dimension `n` and with
`B = ball x₀ R`,

`vol(B) log (f x₀) ≤ ∫_B log f + K R² / (2 (n + 2)) vol(B)`.

Nothing is assumed at the zeros of `f`. -/
theorem mul_log_le_setIntegral_ball_add_of_neg_le_laplacian_log (hU : IsOpen U)
    (hRU : closedBall x₀ R ⊆ U) (hf : ContinuousOn f U)
    (hf₂ : ∀ x ∈ U, 0 < f x → ContDiffAt ℝ 2 f x)
    (hΔ : ∀ x ∈ U, 0 < f x → -K ≤ Δ (fun y ↦ log (f y)) x) (hx₀ : 0 < f x₀) :
    volume.real (ball x₀ R) * log (f x₀) ≤ (∫ x in ball x₀ R, log (f x)) +
      K * R ^ 2 / (2 * (Module.finrank ℝ E + 2)) * volume.real (ball x₀ R) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space `f` is a positive constant, and the inequality without zeros applies.
    have hpos (x : E) : 0 < f x := Subsingleton.elim x₀ x ▸ hx₀
    have hsub : ball x₀ R ⊆ U := ball_subset_closedBall.trans hRU
    exact mul_le_setIntegral_ball_add_of_neg_le_laplacian (μ := volume)
      (fun x hx ↦ ((hf₂ x (hsub hx) (hpos x)).log (hpos x).ne').contDiffWithinAt)
      ((hf.mono hRU).log fun x _ ↦ (hpos x).ne') fun x hx ↦ hΔ x (hsub hx) (hpos x)
  · exact (mul_log_le_setIntegral_ball_add_aux hU hR hRU hf hf₂ hΔ hx₀).2.2

end TauCeti
