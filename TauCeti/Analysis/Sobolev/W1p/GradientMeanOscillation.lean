/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.MeasureTheory.Function.Campanato
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.InnerProduct
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Mean oscillation of the weak gradient on balls

Let `u ∈ H¹(Ω)` on an open set `Ω ⊆ ℝ^{n+1}`, and write `B_t = ball z t` for balls inside `Ω`.
This file collects the elementary facts about the square mean oscillation
`ψ(t) = ∫_{B_t} ‖∇u - (∇u)_{B_t}‖²` of the weak gradient that Campanato's method uses, together
with their conversion into bounds on the mean oscillation and the averages of `∇u` over closed
balls, the form taken by Campanato's theorem
(`TauCeti.MeasureTheory.holderOnWith_preciseRepresentative_of_setAverage_norm_sub_le`). None of
them uses an equation for `u`.

## Main declarations

All in the `TauCeti.W1p` namespace.

* `setIntegral_norm_gradient_sub_setAverage_sq_le`: `ψ(t) ≤ ∫_{B_t} ‖∇u‖²`.
* `monotoneOn_setIntegral_norm_gradient_sub_setAverage_sq`: `ψ` is nondecreasing.
* `setIntegral_norm_gradient_restrictL_sub_setAverage_sq`: restricting `u` to a smaller open set `U`
  does not change the square mean oscillation of `∇u` over a subset of `U`.
* `integrableOn_closedBall_gradient`: `∇u` is integrable on closed balls inside `Ω`.
* `setAverage_closedBall_norm_gradient_sub_le` and
  `setAverage_closedBall_norm_gradient_sub_le_mul_rpow`: power decay of `ψ` bounds the mean
  oscillation of `∇u` on closed balls.
* `sq_norm_setAverage_closedBall_gradient_mul_le` and
  `norm_setAverage_closedBall_gradient_le_div`: the `L²` mass of `∇u` on a ball bounds its
  average over the closed ball.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace

namespace TauCeti

/-- Restricting `u` to an open set `U ⊆ Ω` does not change the square mean oscillation of its
gradient over a subset of `U`. -/
theorem W1p.setIntegral_norm_gradient_restrictL_sub_setAverage_sq {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega U : Opens E} {p : ENNReal} [Fact (1 ≤ p)]
    {S : Set E} (hU : U ≤ Omega) (hS : S ⊆ (U : Set E)) (u : W1p mu Omega p) :
    ∫ x in S, ‖W1p.gradient (W1p.restrictL hU u) x -
        ⨍ y in S, W1p.gradient (W1p.restrictL hU u) y ∂mu‖ ^ 2 ∂mu =
      ∫ x in S, ‖W1p.gradient u x - ⨍ y in S, W1p.gradient u y ∂mu‖ ^ 2 ∂mu := by
  have h := ae_restrict_of_ae_restrict_of_subset hS (W1p.gradient_restrictL_ae hU u)
  rw [average_congr h]
  exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

variable {n : ℕ}

/-- The square mean oscillation of the gradient on `B_t` is at most its `L²` mass on `B_t`. -/
theorem W1p.setIntegral_norm_gradient_sub_setAverage_sq_le
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (u : W1p volume Omega 2)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ} (hball : ball z t ⊆ Omega) :
    ∫ x in ball z t, ‖W1p.gradient u x - ⨍ y in ball z t, W1p.gradient u y‖ ^ 2 ≤
      ∫ x in ball z t, ‖W1p.gradient u x‖ ^ 2 := by
  have h := setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq measure_ball_lt_top.ne
    ((Lp.memLp (W1p.gradient u)).integrableOn_of_subset one_le_two hball measure_ball_lt_top.ne)
    ((Lp.memLp (W1p.gradient u)).integrableOn_norm_sub_sq_of_subset hball
      measure_ball_lt_top.ne 0)
  simpa only [sub_zero] using h

/-- The square mean oscillation `∫_{B_t} ‖∇u - (∇u)_{B_t}‖²` is nondecreasing in the radius,
since the average is the best constant in square mean. -/
theorem W1p.monotoneOn_setIntegral_norm_gradient_sub_setAverage_sq
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (u : W1p volume Omega 2)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hball : ball z R ⊆ Omega) :
    MonotoneOn
      (fun t => ∫ x in ball z t, ‖W1p.gradient u x - ⨍ y in ball z t, W1p.gradient u y‖ ^ 2)
      (Ioc 0 R) := fun r hr t ht hst => by
  have hr' := (ball_subset_ball hr.2).trans hball
  have ht' := (ball_subset_ball ht.2).trans hball
  exact (setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq measure_ball_lt_top.ne
    ((Lp.memLp (W1p.gradient u)).integrableOn_of_subset one_le_two hr' measure_ball_lt_top.ne)
    ((Lp.memLp (W1p.gradient u)).integrableOn_norm_sub_sq_of_subset hr'
      measure_ball_lt_top.ne _)).trans
    (setIntegral_mono_set ((Lp.memLp (W1p.gradient u)).integrableOn_norm_sub_sq_of_subset ht'
      measure_ball_lt_top.ne _) (ae_of_all _ fun _ => by positivity)
      (ball_subset_ball hst).eventuallySubset)

/-- The gradient is integrable on `closedBall z t` whenever `ball z R ⊆ Ω` and `t ≤ R`; for
`t = R` because `closedBall z R` and `ball z R` differ by a null set. -/
theorem W1p.integrableOn_closedBall_gradient {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (u : W1p volume Omega 2) {z : EuclideanSpace ℝ (Fin (n + 1))} {R t : ℝ}
    (hball : ball z R ⊆ Omega) (ht : t ≤ R) :
    IntegrableOn (W1p.gradient u) (closedBall z t) := by
  rcases ht.lt_or_eq with ht | rfl
  · exact (Lp.memLp (W1p.gradient u)).integrableOn_of_subset one_le_two
      ((closedBall_subset_ball ht).trans hball) measure_closedBall_lt_top.ne
  · exact ((Lp.memLp (W1p.gradient u)).integrableOn_of_subset one_le_two hball
      measure_ball_lt_top.ne).congr_set_ae (volume.addHaar_closedBall_ae_eq_ball z t)

/-- The squared norm of the average of `∇u` over `closedBall z t`, times the volume of the ball,
is at most `∫_{B_t} ‖∇u‖²`. -/
theorem W1p.sq_norm_setAverage_closedBall_gradient_mul_le
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (u : W1p volume Omega 2)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ} (hball : ball z t ⊆ Omega) :
    ‖⨍ y in closedBall z t, W1p.gradient u y‖ ^ 2 * volume.real (ball z t) ≤
      ∫ x in ball z t, ‖W1p.gradient u x‖ ^ 2 := by
  rw [volume.restrict_closedBall_eq_restrict_ball z t, mul_comm]
  exact measureReal_mul_sq_norm_setAverage_le measure_ball_lt_top.ne
    ((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball le_rfl))

/-- **Mean oscillation from square mean oscillation.** If
`∫_{B_r} ‖∇u - (∇u)_{B_r}‖² ≤ C V (r / R)^{n+1} (r / R)^{2κ}`, then the mean oscillation of `∇u`
on `closedBall z r` is at most `√(C V / (ω R^{n+1})) R^{-κ} r^κ`, where `ω` is the volume of the
unit ball. -/
theorem W1p.setAverage_closedBall_norm_gradient_sub_le
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (u : W1p volume Omega 2)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {r R C V κ : ℝ} (hball : ball z r ⊆ Omega) (hr : 0 < r)
    (hR : 0 < R)
    (hψ : ∫ x in ball z r, ‖W1p.gradient u x - ⨍ y in ball z r, W1p.gradient u y‖ ^ 2 ≤
      C * V * ((r / R) ^ (n + 1) * (r / R) ^ (2 * κ))) :
    ⨍ y in closedBall z r, ‖W1p.gradient u y - ⨍ w in closedBall z r, W1p.gradient u w‖ ≤
      √(C * (V / (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * R ^ (n + 1)))) *
        R ^ (-κ) * r ^ κ := by
  have h := MeasureTheory.setAverage_closedBall_restrict_norm_sub_le (μ := volume) (Ω := univ)
    (c := 1) one_pos hR hr (by simp)
    ((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono (by simpa using hball) le_rfl))
    (by simpa only [inter_univ, finrank_euclideanSpace_fin] using hψ)
  rwa [Measure.restrict_univ, Measure.addHaar_real_ball_of_pos _ z hR, finrank_euclideanSpace_fin,
    NNReal.coe_one, div_one, mul_comm (R ^ (n + 1))] at h

/-- If `∫_{B_t} ‖∇u - (∇u)_{B_t}‖² ≤ C (R^{(n+1)/2+a} Q)² (t / R)^{n+1+2a}`, then the mean
oscillation of `∇u` on `closedBall z t` is at most `√(C / ω) Q t^a`, where `ω` is the volume of
the unit ball. -/
theorem W1p.setAverage_closedBall_norm_gradient_sub_le_mul_rpow
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (u : W1p volume Omega 2)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {t R Q C a : ℝ} (hball : ball z t ⊆ Omega) (ht : 0 < t)
    (hR : 0 < R) (hQ : 0 ≤ Q)
    (hψ : ∫ x in ball z t, ‖W1p.gradient u x - ⨍ y in ball z t, W1p.gradient u y‖ ^ 2 ≤
      C * (R ^ (((n : ℝ) + 1) / 2 + a) * Q) ^ 2 * (t / R) ^ (2 * a + ((n : ℝ) + 1))) :
    ⨍ y in closedBall z t, ‖W1p.gradient u y - ⨍ w in closedBall z t, W1p.gradient u w‖ ≤
      √(C / volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * Q * t ^ a := by
  set ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hω : 0 < ω := measureReal_ball_pos volume _ one_pos
  have hV : (R ^ (((n : ℝ) + 1) / 2 + a) * Q) ^ 2 = R ^ (n + 1) * (R ^ a * Q) ^ 2 := by
    rw [Real.rpow_div_two_add_mul_sq Q hR]
    norm_cast
  refine (W1p.setAverage_closedBall_norm_gradient_sub_le u hball ht hR (C := C) (κ := a)
    (V := (R ^ (((n : ℝ) + 1) / 2 + a) * Q) ^ 2) (hψ.trans_eq ?_)).trans_eq ?_
  · rw [← Real.rpow_natCast (t / R) (n + 1), ← Real.rpow_add (div_pos ht hR)]
    congr 2
    push_cast
    ring
  · have hRa : R ^ a ≠ 0 := (Real.rpow_pos_of_pos hR a).ne'
    have hC : C * (R ^ (n + 1) * (R ^ a * Q) ^ 2 / (ω * R ^ (n + 1))) =
        C / ω * (R ^ a * Q) ^ 2 := by
      field_simp
    rw [hV, hC, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity), Real.rpow_neg hR.le]
    field_simp

/-- If `∫_{B_{θR}} ‖∇u‖² ≤ R^{n+1} (R^a Q)²`, then the average of `∇u` over `closedBall z (θ R)`
is at most `R^a Q / √(ω θ^{n+1})`, where `ω` is the volume of the unit ball. -/
theorem W1p.norm_setAverage_closedBall_gradient_le_div
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (u : W1p volume Omega 2)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {θ R Q a : ℝ} (hball : ball z (θ * R) ⊆ Omega)
    (hθ : 0 < θ) (hR : 0 < R) (hQ : 0 ≤ Q)
    (hΦ : ∫ x in ball z (θ * R), ‖W1p.gradient u x‖ ^ 2 ≤ R ^ (n + 1) * (R ^ a * Q) ^ 2) :
    ‖⨍ y in closedBall z (θ * R), W1p.gradient u y‖ ≤
      R ^ a * Q / √(volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * θ ^ (n + 1)) := by
  have hω := measureReal_ball_pos volume (0 : EuclideanSpace ℝ (Fin (n + 1))) one_pos
  have h := (W1p.sq_norm_setAverage_closedBall_gradient_mul_le u hball).trans hΦ
  rw [Measure.addHaar_real_ball_of_pos _ z (by positivity), finrank_euclideanSpace_fin,
    mul_comm _ (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)), mul_pow] at h
  have h' : ‖⨍ y in closedBall z (θ * R), W1p.gradient u y‖ ^ 2 ≤
      (R ^ a * Q) ^ 2 / (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
        θ ^ (n + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have hRn : 0 < R ^ (n + 1) := by positivity
    nlinarith
  rw [le_div_iff₀ (by positivity), ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul
    (sq_nonneg _), ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ R ^ a * Q)]
  refine Real.sqrt_le_sqrt ?_
  rwa [← le_div_iff₀ (by positivity)]

end TauCeti
