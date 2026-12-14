/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Integrating prefix integrals over heights against `dt / t`

For a function `ψ ≥ 0` on the positive reals with prefix integrals `a(r) = ∫₀ʳ ψ(v) dv / v` and a
measurable `b ≥ 0`, the sets `{r > 0 | a(r) < t b(r)}` grow with the
height `t`. Integrating `t ^ (-θ P)` times the integral of `a ^ (P - 1) ψ` over these sets against
`dt / t` and exchanging the integrals in `t` and `r` gives, for `θ > 0`, `P > 1` and
`Q = (1 - θ) P`, the bound
`(θ P)⁻¹ ∫ (r ^ (-θ) a(r)) ^ (Q - 1) r ^ (-θ) ψ(r) (r ^ (1 - θ) b(r)) ^ (θ P) dr / r`
(`TauCeti.lintegral_rpow_mul_setLIntegral_le`). Together with
`TauCeti.rpow_le_mul_setLIntegral_of_le_two_mul` this is the integration step of the comparison of
the `K`-method with the second mean for unequal exponents.

## Main results

* `TauCeti.lintegral_rpow_mul_setLIntegral_le`: the exchange of the integrals in `t` and `r`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- A scalar weighted-power comparison. If `Q = P - γ` and the powers of `r` cancel,
`α Q + β γ = 0`, moving the weights onto `y`, `z` and `c` bounds
`c ^ γ / γ * y ^ (-γ) * y ^ (P - 1) * z`. The inequality includes `y = 0` and `y = ∞`. -/
private theorem ofReal_mul_rpow_neg_mul_le {r α β γ P Q c : ℝ} (hr : 0 < r) (hγ : 0 < γ)
    (hQP : Q = P - γ) (hcancel : α * Q + β * γ = 0) (hc : 0 ≤ c) (y z : ℝ≥0∞) :
    ENNReal.ofReal (c ^ γ / γ) * y ^ (-γ) * (y ^ (P - 1) * z) ≤
      ENNReal.ofReal γ⁻¹ * ((ENNReal.ofReal (r ^ α) * y) ^ (Q - 1) * (ENNReal.ofReal (r ^ α) * z) *
        (ENNReal.ofReal (r ^ β) * ENNReal.ofReal c) ^ γ) := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  have hra0 : ENNReal.ofReal (r ^ α) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr _)).ne'
  have hexp : -γ + (P - 1) = Q - 1 := by rw [hQP]; ring
  have hrpow : ENNReal.ofReal r ^ (α * (Q - 1)) * ENNReal.ofReal r ^ α *
      ENNReal.ofReal r ^ (β * γ) = 1 := by
    rw [← ENNReal.rpow_add _ _ hr0 ENNReal.ofReal_ne_top,
      ← ENNReal.rpow_add _ _ hr0 ENNReal.ofReal_ne_top]
    have he : α * (Q - 1) + α + β * γ = 0 := by linear_combination hcancel
    simp only [he, ENNReal.rpow_zero]
  have hy : y ^ (-γ) * y ^ (P - 1) ≤ y ^ (Q - 1) :=
    hexp ▸ ENNReal.le_rpow_add y (-γ) (P - 1)
  have hsplit : (ENNReal.ofReal (r ^ α) * y) ^ (Q - 1) =
      ENNReal.ofReal (r ^ α) ^ (Q - 1) * y ^ (Q - 1) := by
    simpa only [mul_comm] using
      ENNReal.mul_rpow_of_ne_zero_of_ne_top y hra0 ENNReal.ofReal_ne_top (Q - 1)
  rw [hsplit]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hγ.le, ← ENNReal.ofReal_rpow_of_pos hr,
    ← ENNReal.rpow_mul, div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg hc _),
    ← ENNReal.ofReal_rpow_of_nonneg hc hγ.le]
  calc _ = ENNReal.ofReal γ⁻¹ * ENNReal.ofReal c ^ γ * (y ^ (-γ) * y ^ (P - 1)) * z := by ring
    _ ≤ ENNReal.ofReal γ⁻¹ * ENNReal.ofReal c ^ γ * y ^ (Q - 1) * z :=
      mul_le_mul' (mul_le_mul_right hy _) le_rfl
    _ = ENNReal.ofReal γ⁻¹ * ENNReal.ofReal c ^ γ * y ^ (Q - 1) * z *
        (ENNReal.ofReal r ^ (α * (Q - 1)) * ENNReal.ofReal r ^ α * ENNReal.ofReal r ^ (β * γ)) := by
      rw [hrpow, mul_one]
    _ = _ := by ring

/-- **Exchanging the integrals.** For `θ > 0`, `P > 1`, `Q = (1 - θ) P` and a measurable
`b`, with `a(r) = ∫₀ʳ ψ(v) dv / v`, the integral against
`t ^ (-θ P) dt / t` of the integrals of `a ^ (P - 1) ψ` over the sets `{r > 0 | a(r) < t b(r)}`
of `TauCeti.rpow_le_mul_setLIntegral_of_le_two_mul` is at most `(θ P)⁻¹` times
`∫ (r ^ (-θ) a(r)) ^ (Q - 1) r ^ (-θ) ψ(r) (r ^ (1 - θ) b(r)) ^ (θ P) dr / r`. -/
theorem lintegral_rpow_mul_setLIntegral_le {θ : ℝ} {ψ : ℝ → ℝ≥0∞}
    (hψ : AEMeasurable ψ multHaar) (hθ : 0 < θ) {b : ℝ → ℝ≥0∞} (hb : Measurable b)
    {P Q : ℝ} (hP : 1 < P)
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
  simp only [hr, true_and, Pi.mul_apply]
  rcases eq_or_ne (a r) ⊤ with har | har
  · simp only [har, not_top_lt, Set.ofPred_false, Set.indicator_empty, lintegral_zero,
      zero_mul, zero_le]
  rcases eq_or_ne (b r) ⊤ with hbr | hbr
  · -- At an infinite tail, zero common factors vanish; otherwise the upper bound is infinite.
    rcases eq_or_ne (a r) 0 with ha0 | ha0
    · simp [ha0, ENNReal.zero_rpow_of_pos (by linarith : 0 < P - 1)]
    rcases eq_or_ne (ψ r) 0 with hψ0 | hψ0
    · simp only [hψ0, mul_zero, zero_le]
    have hrθ0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr (-θ))).ne'
    have hweight0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr (1 - θ))).ne'
    have haθ0 : (ENNReal.ofReal (r ^ (-θ)) * ∫⁻ v in Ioc 0 r, ψ v ∂multHaar) ^
        (Q - 1) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 (mul_ne_zero hrθ0 ha0))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top har) (p := Q - 1)).ne'
    simp only [hbr, ENNReal.mul_top hweight0, ENNReal.top_rpow_of_pos hθP,
      ENNReal.mul_top (mul_ne_zero haθ0 (mul_ne_zero hrθ0 hψ0)),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 hθP)).ne', le_top]
  -- For finite `b(r) = c`, integrate the scalar height bound and cancel the powers of `r`.
  -- For fixed `r > 0` and `c = b(r)`, the heights `t` with `a(r) < c t` carry at most
  -- `c ^ (θ P) / (θ P) a(r) ^ (-θ P)`.
  obtain ⟨c, hc, hbc⟩ : ∃ c : ℝ, 0 ≤ c ∧ b r = ENNReal.ofReal c :=
    ⟨(b r).toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hbr).symm⟩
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
  exact (mul_le_mul_left hint _).trans (ofReal_mul_rpow_neg_mul_le hr hθP
    (by rw [hQP]; ring) (by rw [hQP]; ring) hc _ _)

end TauCeti
