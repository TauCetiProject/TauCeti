/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Integrating prefix integrals over heights against `dt / t`

For a function `ψ ≥ 0` on the positive reals with prefix integrals `a(r) = ∫₀ʳ ψ(v) dv / v` and a
measurable `b ≥ 0` that is finite on `(0, ∞)`, the sets `{r > 0 | a(r) < t b(r)}` grow with the
height `t`. Integrating `t ^ (-θ P)` times the integral of `a ^ (P - 1) ψ` over these sets against
`dt / t` and exchanging the integrals in `t` and `r` gives, for `θ > 0`, `P > 1` and
`Q = (1 - θ) P ≥ 1`, the bound
`(θ P)⁻¹ ∫ (r ^ (-θ) a(r)) ^ (Q - 1) r ^ (-θ) ψ(r) (r ^ (1 - θ) b(r)) ^ (θ P) dr / r`
(`TauCeti.lintegral_rpow_mul_setLIntegral_le`). Together with
`TauCeti.rpow_le_setLIntegral_of_le_two_mul` this is the integration step of the comparison of
the `K`-method with the second mean for unequal exponents.

## Main results

* `TauCeti.lintegral_rpow_mul_setLIntegral_le`: the exchange of the integrals in `t` and `r`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The pointwise identity behind the exchange of integrals: for `θ > 0`, `r > 0`, `c ≥ 0`,
`P > 1` and `Q = (1 - θ) P ≥ 1`,
`c ^ (θ P) / (θ P) y ^ (-θ P) y ^ (P - 1) z ≤ (θ P)⁻¹ (r ^ (-θ) y) ^ (Q - 1) r ^ (-θ) z
(r ^ (1 - θ) c) ^ (θ P)`, with equality unless `y = 0` or `y = ∞`. -/
private theorem ofReal_mul_rpow_neg_mul_le {θ r P Q c : ℝ} (hθ : 0 < θ) (hr : 0 < r)
    (hP : 1 < P) (hQ : 1 ≤ Q) (hQP : Q = (1 - θ) * P) (hc : 0 ≤ c) (y z : ℝ≥0∞) :
    ENNReal.ofReal (c ^ (θ * P) / (θ * P)) * y ^ (-(θ * P)) * (y ^ (P - 1) * z) ≤
      ENNReal.ofReal (θ * P)⁻¹ * ((ENNReal.ofReal (r ^ (-θ)) * y) ^ (Q - 1) *
        (ENNReal.ofReal (r ^ (-θ)) * z) *
          (ENNReal.ofReal (r ^ (1 - θ)) * ENNReal.ofReal c) ^ (θ * P)) := by
  have hγ : 0 < θ * P := mul_pos hθ (by linarith)
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [ENNReal.zero_rpow_of_pos (by linarith : 0 < P - 1)]
  rcases eq_or_ne y ⊤ with rfl | hy
  · simp [ENNReal.top_rpow_of_neg (neg_neg_of_pos hγ)]
  have hR0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  -- The powers of `y` and of `r` combine: `y ^ (-θ P) y ^ (P - 1) = y ^ (Q - 1)`, and the powers
  -- of `r` cancel.
  have hy' : y ^ (-(θ * P)) * y ^ (P - 1) = y ^ (Q - 1) := by
    rw [← ENNReal.rpow_add _ _ hy0 hy, hQP]
    congr 1
    ring
  have hr' : ENNReal.ofReal r ^ (-θ * (Q - 1)) * ENNReal.ofReal r ^ (-θ) *
      ENNReal.ofReal r ^ ((1 - θ) * (θ * P)) = 1 := by
    rw [← ENNReal.rpow_add _ _ hR0 ENNReal.ofReal_ne_top,
      ← ENNReal.rpow_add _ _ hR0 ENNReal.ofReal_ne_top, hQP]
    convert ENNReal.rpow_zero using 2
    ring
  refine le_of_eq ?_
  simp only [← ENNReal.ofReal_rpow_of_pos hr]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ Q - 1),
    ENNReal.mul_rpow_of_nonneg _ _ hγ.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, div_eq_mul_inv,
    ENNReal.ofReal_mul (Real.rpow_nonneg hc _), ← ENNReal.ofReal_rpow_of_nonneg hc hγ.le]
  calc _ = ENNReal.ofReal (θ * P)⁻¹ * ENNReal.ofReal c ^ (θ * P) *
        (y ^ (-(θ * P)) * y ^ (P - 1)) * z := by ring
    _ = ENNReal.ofReal (θ * P)⁻¹ * ENNReal.ofReal c ^ (θ * P) * y ^ (Q - 1) * z *
        (ENNReal.ofReal r ^ (-θ * (Q - 1)) * ENNReal.ofReal r ^ (-θ) *
          ENNReal.ofReal r ^ ((1 - θ) * (θ * P))) := by rw [hy', hr', mul_one]
    _ = _ := by ring

/-- **Exchanging the integrals.** For `θ > 0`, `P > 1`, `Q = (1 - θ) P ≥ 1` and a measurable
`b` that is finite on `(0, ∞)`, with `a(r) = ∫₀ʳ ψ(v) dv / v`, the integral against
`t ^ (-θ P) dt / t` of the integrals of `a ^ (P - 1) ψ` over the sets `{r > 0 | a(r) < t b(r)}`
of `TauCeti.rpow_le_setLIntegral_of_le_two_mul` is at most `(θ P)⁻¹` times
`∫ (r ^ (-θ) a(r)) ^ (Q - 1) r ^ (-θ) ψ(r) (r ^ (1 - θ) b(r)) ^ (θ P) dr / r`. -/
theorem lintegral_rpow_mul_setLIntegral_le {θ : ℝ} {ψ : ℝ → ℝ≥0∞}
    (hψ : AEMeasurable ψ multHaar) (hθ : 0 < θ) {b : ℝ → ℝ≥0∞} (hb : Measurable b)
    (hbfin : ∀ r, 0 < r → b r ≠ ⊤) {P Q : ℝ} (hP : 1 < P) (hQ : 1 ≤ Q)
    (hQP : Q = (1 - θ) * P) :
    ∫⁻ t, ENNReal.ofReal (t ^ (-(θ * P))) * ∫⁻ r in {r | 0 < r ∧
        ∫⁻ v in Ioc 0 r, ψ v ∂multHaar < ENNReal.ofReal t * b r},
        (∫⁻ v in Ioc 0 r, ψ v ∂multHaar) ^ (P - 1) * ψ r ∂multHaar ∂multHaar ≤
      ENNReal.ofReal (θ * P)⁻¹ * ∫⁻ r, (ENNReal.ofReal (r ^ (-θ)) *
        ∫⁻ v in Ioc 0 r, ψ v ∂multHaar) ^ (Q - 1) * (ENNReal.ofReal (r ^ (-θ)) * ψ r) *
          (ENNReal.ofReal (r ^ (1 - θ)) * b r) ^ (θ * P) ∂multHaar := by
  set a : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ r in Ioc 0 s, ψ r ∂multHaar
  have ha_mono : Monotone a := monotone_setLIntegral_Ioc ψ 0
  have hR : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ a q.2 < ENNReal.ofReal q.1 * b q.2} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt
      (ha_mono.measurable.comp measurable_snd)
      (measurable_fst.ennreal_ofReal.mul (hb.comp measurable_snd)))
  have hθP : 0 < θ * P := mul_pos hθ (by linarith)
  refine (lintegral_mul_setLIntegral_eq (R := fun t r ↦ 0 < r ∧ a r < ENNReal.ofReal t * b r) hR
    ((ha_mono.measurable.pow_const _).aemeasurable.mul hψ)
    (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(θ * P)))).aemeasurable).trans_le ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_pos_multHaar] with r hr
  simp only [hr, true_and]
  -- For fixed `r > 0` and `c = b(r)`, the heights `t` with `a(r) < c t` carry at most
  -- `c ^ (θ P) / (θ P) a(r) ^ (-θ P)`.
  obtain ⟨c, hc, hbc⟩ : ∃ c : ℝ, 0 ≤ c ∧ b r = ENNReal.ofReal c :=
    ⟨(b r).toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (hbfin r hr)).symm⟩
  have hint : ∫⁻ t, {t : ℝ | a r < ENNReal.ofReal t * b r}.indicator
      (fun t ↦ ENNReal.ofReal (t ^ (-(θ * P)))) t ∂multHaar ≤
        ENNReal.ofReal (c ^ (θ * P) / (θ * P)) * a r ^ (-(θ * P)) := by
    rcases hc.eq_or_lt with rfl | hc0
    · simp [hbc]
    have hset : {t : ℝ | a r < ENNReal.ofReal t * b r} ⊆ {t | a r ≤ ENNReal.ofReal (c * t)} :=
      fun t ht ↦ by
        rw [mem_ofPred_eq, hbc, ← ENNReal.ofReal_mul' hc, mul_comm] at ht
        exact ht.le
    exact (lintegral_mono (indicator_le_indicator_of_subset hset fun _ ↦ zero_le)).trans_eq
      (lintegral_indicator_le_ofReal_mul_rpow_neg_multHaar hc0 hθP (a r))
  rw [hbc] at hint ⊢
  exact (mul_le_mul_left hint _).trans (ofReal_mul_rpow_neg_mul_le hθ hr hP hQ hQP hc _ _)

end TauCeti
