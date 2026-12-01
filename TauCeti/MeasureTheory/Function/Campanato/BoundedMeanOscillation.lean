/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import TauCeti.MeasureTheory.Function.Campanato
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Campanato space `𝓛^{1,n}` is the space of functions of bounded mean oscillation

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension
`n`. Campanato's characterization `𝓛^{p,n + p α} = C^{0,α}` for `α > 0`
(`TauCeti.MeasureTheory.exists_holderOnWith_ae_eq_iff_campanatoSeminormPow_ne_top`) stops at the
endpoint `λ = n`. There the Campanato seminorm on the whole space is a constant multiple of the
BMO seminorm:

`[f]_{1,n}^1 = μ(closedBall 0 1) ‖f‖_{BMO}`

(in the `TauCeti.MeasureTheory` namespace,
`campanatoSeminormPow_univ_one_finrank_eq_mul_bmoSeminorm`). Indeed, on a closed ball of
radius `r > 0` the normalization `r^(-n)` turns the integral `∫_{closedBall x r} ‖f - f_{x,r}‖`
into `μ(closedBall 0 1)` times the mean oscillation of `f` on the ball, by the scaling
`μ(closedBall x r) = rⁿ μ(closedBall 0 1)`, and closed and open balls differ by a null set. So a
locally integrable function lies in `𝓛^{1,n}(E)` exactly when it has bounded mean oscillation
(`TauCeti.MeasureTheory.memBMO_iff_campanatoSeminormPow_ne_top`). The identity on a single ball is
`TauCeti.MeasureTheory.ofReal_rpow_neg_mul_setLIntegral_closedBall_eq_mul_setLAverage_ball`.

Since BMO contains unbounded functions such as `log ‖x‖`, the endpoint `λ = n` is excluded from
Campanato's characterization; the example is in `TauCeti.Analysis.Holder.Examples`.

## References

* S. Campanato, *Proprietà di hölderianità di alcune classi di funzioni*, Ann. Scuola Norm. Sup.
  Pisa (3) 17 (1963), 175–188.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Section 5.1.
-/

public section

open Metric Set Module MeasureTheory
open scoped ENNReal

namespace TauCeti

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a closed ball of radius `r > 0`, the quantity `r^(-n) ∫_{closedBall x r} ‖f - f_{x,r}‖` of
the Campanato seminorm with exponents `p = 1` and `λ = n` is `μ(closedBall 0 1)` times the mean
oscillation of `f` on the open ball `B(x, r)`. -/
theorem ofReal_rpow_neg_mul_setLIntegral_closedBall_eq_mul_setLAverage_ball (f : E → F) (x : E)
    {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
        ∫⁻ y in closedBall x r, ‖f y - ⨍ z in closedBall x r, f z ∂μ‖ₑ ∂μ =
      μ (closedBall 0 1) * ⨍⁻ y in ball x r, ‖f y - ⨍ z in ball x r, f z ∂μ‖ₑ ∂μ := by
  have hae := μ.addHaar_closedBall_ae_eq_ball_of_ne_zero x r hr.ne'
  rw [setAverage_congr hae, setLIntegral_congr hae,
    ← measure_mul_setLAverage _ measure_ball_lt_top.ne, ← measure_congr hae,
    Measure.addHaar_closedBall' μ x hr.le, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hr,
    neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- **The Campanato space `𝓛^{1,n}` is BMO.** On a finite-dimensional real normed space of
dimension `n` with an additive Haar measure `μ`, the Campanato seminorm `[f]_{1,n}^1` of `f` on the
whole space is `μ(closedBall 0 1)` times its BMO seminorm. -/
theorem campanatoSeminormPow_univ_one_finrank_eq_mul_bmoSeminorm (f : E → F) :
    campanatoSeminormPow μ univ 1 (finrank ℝ E) f = μ (closedBall 0 1) * bmoSeminorm f μ := by
  have hω0 : μ (closedBall (0 : E) 1) ≠ 0 := (measure_closedBall_pos μ 0 one_pos).ne'
  have hωt : μ (closedBall (0 : E) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hterm : ∀ x : E, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) * ∫⁻ y in closedBall x r,
          ‖f y - ⨍ z in closedBall x r, f z ∂μ.restrict univ‖ₑ ^ (1 : ℝ) ∂μ.restrict univ =
        μ (closedBall 0 1) * ⨍⁻ y in ball x r, ‖f y - ⨍ z in ball x r, f z ∂μ‖ₑ ∂μ := by
    intro x r hr
    simp only [Measure.restrict_univ, ENNReal.rpow_one]
    exact ofReal_rpow_neg_mul_setLIntegral_closedBall_eq_mul_setLAverage_ball f x hr
  refine le_antisymm (campanatoSeminormPow_le_iff.2 fun x _ r hr ↦ ?_) ?_
  · rw [hterm x r hr]
    gcongr
    exact setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ x r
  · rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl hω0) (.inl hωt)]
    refine bmoSeminorm_le fun x r ↦ ?_
    rcases le_or_gt r 0 with hr | hr
    · simp [ball_eq_empty.2 hr]
    · rw [ENNReal.le_div_iff_mul_le (.inl hω0) (.inl hωt), mul_comm, ← hterm x r hr]
      exact le_campanatoSeminormPow (mem_univ x) hr

/-- **Functions of bounded mean oscillation are the Campanato space `𝓛^{1,n}`.** A function has
bounded mean oscillation exactly when it is locally integrable and its Campanato seminorm with
exponents `p = 1` and `λ = n` on the whole space is finite. -/
theorem memBMO_iff_campanatoSeminormPow_ne_top {f : E → F} :
    MemBMO f μ ↔
      LocallyIntegrable f μ ∧ campanatoSeminormPow μ univ 1 (finrank ℝ E) f ≠ ⊤ := by
  have hω0 : μ (closedBall (0 : E) 1) ≠ 0 := (measure_closedBall_pos μ 0 one_pos).ne'
  rw [memBMO_iff, campanatoSeminormPow_univ_one_finrank_eq_mul_bmoSeminorm, lt_top_iff_ne_top]
  exact and_congr_right fun _ ↦ ⟨ENNReal.mul_ne_top measure_closedBall_lt_top.ne,
    fun h hb ↦ h (by rw [hb, ENNReal.mul_top hω0])⟩

end MeasureTheory

end TauCeti
