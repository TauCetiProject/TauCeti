/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import TauCeti.MeasureTheory.Function.Campanato
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Measure.Haar.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Campanato space at the endpoint `λ = n` is BMO

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension
`n`. The Campanato space `𝓛^{1,λ}(Ω)` (`TauCeti.MeasureTheory.campanatoSeminormPow`) collects the
functions whose mean oscillation `r^(-λ) ∫_{B(x, r) ∩ Ω} ‖f - f_{x,r}‖` is bounded over the balls
centred in `Ω`. For `λ = n + α` with `α > 0`, on a set with the measure density property (for
instance the whole space), its locally integrable members are, up to null sets, the `α`-Hölder
functions (`TauCeti.MeasureTheory.exists_holderOnWith_ae_eq_iff_campanatoSeminormPow_ne_top`). At
the endpoint `λ = n` the factor `r^(-n)` is, up to the constant `μ(B(0, 1))`, the reciprocal of the
measure of the ball, so the quantity is a mean oscillation and `𝓛^{1,n}` is the space of functions
of bounded mean oscillation (`TauCeti.bmoSeminorm`):

* on the whole space the two seminorms agree up to that constant,
  `[f]_{1,n} = μ(B(0, 1)) ‖f‖_{BMO}`
  (`TauCeti.MeasureTheory.campanatoSeminormPow_univ_one_finrank_eq_mul_bmoSeminorm`), so a
  locally integrable function lies in `𝓛^{1,n}(E)` exactly when it has bounded mean oscillation
  (`TauCeti.MeasureTheory.memBMO_iff_campanatoSeminormPow_univ_one_finrank_ne_top`). On a single
  closed ball `closedBall x r` with `r > 0`, the normalization `r^(-n)` turns
  `∫_{closedBall x r} ‖f - f_{x,r}‖` into `μ(B(0, 1))` times the mean oscillation of `f` on the
  ball
  (`TauCeti.MeasureTheory.ofReal_rpow_neg_mul_setLIntegral_closedBall_eq_mul_setLAverage_ball`);
* on every set `Ω`, `[f]_{1,n} ≤ 2 μ(B(0, 1)) ‖f‖_{BMO}`
  (`TauCeti.MeasureTheory.campanatoSeminormPow_one_finrank_le_mul_bmoSeminorm`), so a function
  of bounded mean oscillation on `E` lies in `𝓛^{1,n}(Ω)`
  (`TauCeti.MemBMO.campanatoSeminormPow_ne_top`). No regularity of `Ω` is needed: averaging over
  `B(x, r) ∩ Ω` instead of `B(x, r)` costs at most the factor `2`, since the mean oscillation about
  the average is at most twice the mean oscillation about any constant.

Functions of bounded mean oscillation need not be bounded, for instance `log ‖x‖`
(`TauCeti.memBMO_log_norm`, `TauCeti.not_memLp_top_log_norm`), so Campanato's identification of
`𝓛^{1,n+α}` with the Hölder space `C^{0,α}` fails at `α = 0`; the examples are in
`TauCeti.Analysis.Holder.Examples`.

## References

* S. Campanato, *Proprietà di hölderianità di alcune classi di funzioni*, Ann. Scuola Norm. Sup.
  Pisa (3) 17 (1963), 175–188.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Section 5.1.
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal

namespace TauCeti

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- On a closed ball of radius `r > 0`, the quantity `r^(-n) ∫_{closedBall x r} ‖f - f_{x,r}‖` of
the Campanato seminorm with exponents `p = 1` and `λ = n` is `μ(B(0, 1))` times the mean
oscillation of `f` on the open ball `B(x, r)`. -/
theorem ofReal_rpow_neg_mul_setLIntegral_closedBall_eq_mul_setLAverage_ball (f : E → F) (x : E)
    {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
        ∫⁻ y in closedBall x r, ‖f y - ⨍ z in closedBall x r, f z ∂μ‖ₑ ∂μ =
      μ (ball 0 1) * ⨍⁻ y in ball x r, ‖f y - ⨍ z in ball x r, f z ∂μ‖ₑ ∂μ := by
  have hae := μ.addHaar_closedBall_ae_eq_ball_of_ne_zero x r hr.ne'
  rw [setAverage_congr hae, setLIntegral_congr hae,
    ← measure_mul_setLAverage _ measure_ball_lt_top.ne, ← measure_congr hae, ← mul_assoc,
    ofReal_rpow_neg_finrank_mul_addHaar_closedBall x hr,
    measure_congr (μ.addHaar_closedBall_ae_eq_ball_of_ne_zero 0 1 one_ne_zero)]

/-- **The Campanato space `𝓛^{1,n}` on the whole space is BMO.** For an additive Haar measure on a
space of dimension `n`, the Campanato seminorm `[f]_{1,n}` on the whole space is
`μ(B(0, 1)) ‖f‖_{BMO}`: the factor `r^(-n)` in its definition is `μ(B(0, 1))` divided by the
measure of the ball of radius `r`, and closed and open balls differ by a null set. -/
theorem campanatoSeminormPow_univ_one_finrank_eq_mul_bmoSeminorm (f : E → F) :
    campanatoSeminormPow μ univ 1 (finrank ℝ E) f = μ (ball 0 1) * bmoSeminorm f μ := by
  have h0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have htop : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  refine le_antisymm (campanatoSeminormPow_le_iff.2 fun x _ r hr ↦ ?_) ?_
  · simp only [Measure.restrict_univ, ENNReal.rpow_one]
    rw [ofReal_rpow_neg_mul_setLIntegral_closedBall_eq_mul_setLAverage_ball f x hr]
    gcongr
    exact setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ x r
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl htop)]
  refine bmoSeminorm_le fun x r ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have h := le_campanatoSeminormPow (μ := μ) (f := f) (p := 1) (lam := finrank ℝ E) (mem_univ x) hr
  simp only [Measure.restrict_univ, ENNReal.rpow_one] at h
  rw [ofReal_rpow_neg_mul_setLIntegral_closedBall_eq_mul_setLAverage_ball f x hr] at h
  rwa [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl htop), mul_comm]

/-- On the whole space, the Campanato seminorm `[f]_{1,n}` is finite exactly when the BMO seminorm
is, where `n` is the dimension. -/
theorem campanatoSeminormPow_univ_one_finrank_ne_top_iff :
    campanatoSeminormPow μ univ 1 (finrank ℝ E) f ≠ ⊤ ↔ bmoSeminorm f μ ≠ ⊤ := by
  simp [campanatoSeminormPow_univ_one_finrank_eq_mul_bmoSeminorm, ENNReal.mul_eq_top,
    (measure_ball_pos μ (0 : E) one_pos).ne', measure_ball_lt_top.ne]

/-- **A locally integrable function has bounded mean oscillation exactly when it lies in the
Campanato space `𝓛^{1,n}` of the whole space**, where `n` is the dimension. -/
theorem memBMO_iff_campanatoSeminormPow_univ_one_finrank_ne_top (hf : LocallyIntegrable f μ) :
    MemBMO f μ ↔ campanatoSeminormPow μ univ 1 (finrank ℝ E) f ≠ ⊤ := by
  rw [campanatoSeminormPow_univ_one_finrank_ne_top_iff, memBMO_iff, lt_top_iff_ne_top,
    and_iff_right hf]

/-- **Functions of bounded mean oscillation lie in the Campanato space `𝓛^{1,n}` of every set.**
For an additive Haar measure on a space of dimension `n` and any set `Ω`, the Campanato seminorm
`[f]_{1,n}` on `Ω` is at most `2 μ(B(0, 1)) ‖f‖_{BMO}`. -/
theorem campanatoSeminormPow_one_finrank_le_mul_bmoSeminorm (Ω : Set E) (f : E → F) :
    campanatoSeminormPow μ Ω 1 (finrank ℝ E) f ≤ 2 * μ (ball 0 1) * bmoSeminorm f μ := by
  refine campanatoSeminormPow_le_iff.2 fun x _ r hr ↦ ?_
  simp only [ENNReal.rpow_one]
  calc ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) * ∫⁻ y in closedBall x r,
        ‖f y - ⨍ z in closedBall x r, f z ∂μ.restrict Ω‖ₑ ∂μ.restrict Ω
      ≤ ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
          (2 * ∫⁻ y in closedBall x r, ‖f y - ⨍ z in closedBall x r, f z ∂μ‖ₑ ∂μ) := by
        gcongr
        exact setLIntegral_restrict_enorm_sub_setAverage_le_two_mul Ω
    _ = 2 * (μ (ball 0 1) * ⨍⁻ y in ball x r, ‖f y - ⨍ z in ball x r, f z ∂μ‖ₑ ∂μ) := by
        rw [← ofReal_rpow_neg_mul_setLIntegral_closedBall_eq_mul_setLAverage_ball f x hr,
          mul_left_comm]
    _ ≤ 2 * μ (ball 0 1) * bmoSeminorm f μ := by
        rw [mul_assoc]
        gcongr
        exact setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ x r

end MeasureTheory

open MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- A function of bounded mean oscillation on a space of dimension `n` lies in the Campanato space
`𝓛^{1,n}(Ω)` of every set `Ω`. -/
theorem MemBMO.campanatoSeminormPow_ne_top (hf : MemBMO f μ) (Ω : Set E) :
    campanatoSeminormPow μ Ω 1 (finrank ℝ E) f ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    measure_ball_lt_top.ne) hf.bmoSeminorm_ne_top)
    (campanatoSeminormPow_one_finrank_le_mul_bmoSeminorm Ω f)

end TauCeti
