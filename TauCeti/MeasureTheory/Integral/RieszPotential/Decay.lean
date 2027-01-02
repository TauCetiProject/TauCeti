/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Tempered
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Riesz potentials of decaying densities, paired with tempered measures

Let `E` be a real normed space of finite dimension `n` with an additive Haar measure `ν`, and let
`0 < α ≤ n`. If a function `f` is bounded by a multiple of `(1 + ‖y‖) ^ (-b)` for some `b > n`, then
its Riesz potential decays like the kernel: it is at most a multiple of `(1 + ‖x‖) ^ (α - n)`.

This weight is integrable against a locally finite measure `μ` exactly when `μ` is `α`-tempered. So
the potential `U^μ_α` of a locally finite `α`-tempered measure can be integrated against every
density `ψ` with this decay, and Tonelli's theorem gives the reciprocity law

`∫ U^ψ_α dμ = ∫ U^μ_α(y) ψ(y) dν(y)`.

The density `ψ` may change sign. Its potential `U^ψ_α` is then the difference of the potentials of
the measures with densities `ψ⁺` and `ψ⁻`.

## Main declarations

* `TauCeti.exists_rieszPotential_le_mul_one_add_norm_rpow`: the decay of the potential.
* `TauCeti.IsRieszTempered.lintegral_rieszPotential_mul_lt_top`: the potential of a tempered measure
  has finite integral against a decaying density.
* `TauCeti.IsRieszTempered.integrable_toReal_rieszPotential_mul`,
  `TauCeti.IsRieszTempered.integral_toReal_rieszPotential_sub`: the reciprocity law for a real
  density.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter I, §3.
-/

public section

namespace TauCeti

open MeasureTheory Metric Module
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {α b : ℝ} {μ ν : Measure E} [ν.IsAddHaarMeasure]

/-- The Riesz potential at `x` of the weight `(1 + ‖y‖) ^ (-b)`, split at distance
`r = (1 + ‖x‖) / 2` from the pole. Near the pole the weight is at most `r ^ (-b)`, and far from it
the kernel is at most `r ^ (α - n)`. -/
private theorem rieszPotential_one_add_norm_rpow_neg_le_add [FiniteDimensional ℝ E] (hα : 0 < α)
    (hαn : α ≤ finrank ℝ E) (hb : 0 ≤ b) {x : E} {r : ℝ} (hr : 2 * r = 1 + ‖x‖) :
    rieszPotential ν α (fun y ↦ ENNReal.ofReal ((1 + ‖y‖) ^ (-b))) x ≤
      ENNReal.ofReal (r ^ (-b)) *
        ENNReal.ofReal (finrank ℝ E * ν.real (ball 0 1) * (r ^ α / α)) +
      ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-b)) ∂ν := by
  have hr₀ : 0 < r := by linarith [norm_nonneg x]
  have hball := setLIntegral_closedBall_enorm_sub_rpow (mu := ν) (s := α - finrank ℝ E)
    (by linarith) hr₀.le x
  rw [add_sub_cancel] at hball
  simp only [rieszPotential_def, eNorm_eq_self]
  rw [← lintegral_add_compl _ (measurableSet_closedBall (x := x) (ε := r)), ← hball,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine add_le_add (setLIntegral_mono' measurableSet_closedBall fun y hy ↦ ?_)
    ((setLIntegral_mono' measurableSet_closedBall.compl fun y hy ↦ ?_).trans
      (setLIntegral_le_lintegral _ _))
  · rw [mul_comm]
    gcongr ENNReal.ofReal ?_ * _
    refine Real.rpow_le_rpow_of_nonpos hr₀ ?_ (neg_nonpos.2 hb)
    have h₁ : ‖y - x‖ ≤ r := by simpa [dist_eq_norm] using hy
    have h₂ := norm_sub_norm_le x y
    rw [norm_sub_rev] at h₂
    linarith
  · gcongr
    have h₁ : r < ‖x - y‖ := by simpa [dist_eq_norm, norm_sub_rev] using hy
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (hr₀.trans h₁)]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hr₀ h₁.le (sub_nonpos.2 hαn))

/-- For `b > n` and `0 < α ≤ n`, the Riesz potential of the weight `(1 + ‖y‖) ^ (-b)` is at most a
multiple of `(1 + ‖x‖) ^ (α - n)`. -/
private theorem exists_rieszPotential_one_add_norm_rpow_neg_le (ν : Measure E) [ν.IsAddHaarMeasure]
    (hα : 0 < α) (hαn : α ≤ finrank ℝ E) (hb : finrank ℝ E < b) :
    ∃ C : ℝ≥0, ∀ x, rieszPotential ν α (fun y ↦ ENNReal.ofReal ((1 + ‖y‖) ^ (-b))) x ≤
      C * ENNReal.ofReal ((1 + ‖x‖) ^ (α - finrank ℝ E)) := by
  have hn : (0 : ℝ) < finrank ℝ E := hα.trans_le hαn
  have : FiniteDimensional ℝ E := .of_finrank_pos (by exact_mod_cast hn)
  obtain ⟨I, hI⟩ : ∃ I : ℝ≥0, (I : ℝ≥0∞) = ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-b)) ∂ν :=
    ⟨_, ENNReal.coe_toNNReal (finite_integral_one_add_norm hb).ne⟩
  set c : ℝ := finrank ℝ E * ν.real (ball 0 1) / α
  have _ : 0 ≤ c := by positivity
  refine ⟨(2 ^ (finrank ℝ E - α) * (c * 2 ^ (b - finrank ℝ E) + I)).toNNReal, fun x ↦ ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, 2 * r = 1 + ‖x‖ := ⟨(1 + ‖x‖) / 2, by ring⟩
  have hr₀ : 0 < r := by linarith [norm_nonneg x]
  refine (rieszPotential_one_add_norm_rpow_neg_le_add hα hαn (hn.trans hb).le hr).trans ?_
  rw [← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity), ← hI, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- Since `r ≥ 1/2`, the near part `r ^ (-b) r ^ α` is at most `2 ^ (b - n) r ^ (α - n)`.
  have h2 : r ^ (-(b - finrank ℝ E)) ≤ 2 ^ (b - finrank ℝ E) := by
    rw [Real.rpow_neg_eq_inv_rpow]
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    rw [inv_le_comm₀ hr₀ two_pos]
    linarith [norm_nonneg x]
  have hnear : r ^ (-b) * r ^ α = r ^ (-(b - finrank ℝ E)) * r ^ (α - finrank ℝ E) := by
    rw [← Real.rpow_add hr₀, ← Real.rpow_add hr₀]
    ring_nf
  have hx : (2 : ℝ) ^ (finrank ℝ E - α) * (1 + ‖x‖) ^ (α - finrank ℝ E) =
      r ^ (α - finrank ℝ E) := by
    rw [← hr, Real.mul_rpow zero_le_two hr₀.le, ← mul_assoc, ← Real.rpow_add two_pos,
      sub_add_sub_cancel, sub_self, Real.rpow_zero, one_mul]
  calc r ^ (-b) * (finrank ℝ E * ν.real (ball 0 1) * (r ^ α / α)) +
        r ^ (α - finrank ℝ E) * I
      = (c * r ^ (-(b - finrank ℝ E)) + I) * r ^ (α - finrank ℝ E) := by
        linear_combination c * hnear
    _ ≤ (c * 2 ^ (b - finrank ℝ E) + I) * r ^ (α - finrank ℝ E) := by gcongr
    _ = _ := by rw [← hx]; ring

/-- **The Riesz potential of a decaying function decays like the kernel.** Let `0 < α ≤ n` and
`b > n`, where `n = finrank ℝ E`. There is a constant `C`, depending only on `ν`, `α` and `b`, such
that `I_α f x ≤ C A (1 + ‖x‖) ^ (α - n)` for every function `f` with `‖f y‖ ≤ A (1 + ‖y‖) ^ (-b)`
almost everywhere. -/
theorem exists_rieszPotential_le_mul_one_add_norm_rpow (ν : Measure E) [ν.IsAddHaarMeasure]
    {F : Type*} [ENorm F] (hα : 0 < α) (hαn : α ≤ finrank ℝ E) (hb : finrank ℝ E < b) :
    ∃ C : ℝ≥0, ∀ (f : E → F) (A : ℝ≥0∞),
      (∀ᵐ y ∂ν, ‖f y‖ₑ ≤ A * ENNReal.ofReal ((1 + ‖y‖) ^ (-b))) → ∀ x,
        rieszPotential ν α f x ≤ C * A * ENNReal.ofReal ((1 + ‖x‖) ^ (α - finrank ℝ E)) := by
  obtain ⟨C, hC⟩ := exists_rieszPotential_one_add_norm_rpow_neg_le ν hα hαn hb
  refine ⟨C, fun f A hf x ↦ ?_⟩
  calc rieszPotential ν α f x
      ≤ ∫⁻ y, A * (‖x - y‖ₑ ^ (α - finrank ℝ E) * ENNReal.ofReal ((1 + ‖y‖) ^ (-b))) ∂ν := by
        rw [rieszPotential_def]
        refine lintegral_mono_ae (hf.mono fun y hy ↦ ?_)
        rw [mul_left_comm]
        gcongr
    _ = A * rieszPotential ν α (fun y ↦ ENNReal.ofReal ((1 + ‖y‖) ^ (-b))) x := by
        rw [lintegral_const_mul _ (by fun_prop), rieszPotential_def]
        simp only [eNorm_eq_self]
    _ ≤ A * (C * ENNReal.ofReal ((1 + ‖x‖) ^ (α - finrank ℝ E))) := by gcongr; exact hC x
    _ = _ := by rw [← mul_assoc, mul_comm A]

namespace IsRieszTempered

variable [IsLocallyFiniteMeasure μ]

/-- The Riesz potential of a locally finite `α`-tempered measure, `0 < α ≤ n`, has finite integral
against every density bounded by a multiple of `(1 + ‖y‖) ^ (-b)` with `b > n`. -/
theorem lintegral_rieszPotential_mul_lt_top (h : IsRieszTempered α μ) (hα : 0 < α)
    (hαn : α ≤ finrank ℝ E) (hb : finrank ℝ E < b) {g : E → ℝ≥0∞} {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hg : ∀ᵐ y ∂ν, g y ≤ A * ENNReal.ofReal ((1 + ‖y‖) ^ (-b))) :
    ∫⁻ y, rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) y * g y ∂ν < ∞ := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by exact_mod_cast hα.trans_le hαn)
  set w : E → ℝ≥0∞ := fun y ↦ A * ENNReal.ofReal ((1 + ‖y‖) ^ (-b))
  have hw : Measurable w := by fun_prop
  have hU : Measurable (rieszPotential μ α fun _ : E ↦ (1 : ℝ)) :=
    measurable_rieszPotential aemeasurable_const
  obtain ⟨C, hC⟩ := exists_rieszPotential_le_mul_one_add_norm_rpow (F := ℝ≥0∞) ν hα hαn hb
  calc ∫⁻ y, rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) y * g y ∂ν
      ≤ ∫⁻ y, rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) y * w y ∂ν :=
        lintegral_mono_ae (hg.mono fun y hy ↦ by gcongr)
    _ = ∫⁻ y, rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) y ∂(ν.withDensity w) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hw hU]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ x, rieszPotential ν α w x ∂μ := by
        rw [lintegral_rieszPotential_comm,
          ν.rieszPotential_eq_rieszPotential_withDensity α (f := w) (by fun_prop)]
        simp only [eNorm_eq_self]
    _ ≤ ∫⁻ x, C * A * ENNReal.ofReal ((1 + ‖x‖) ^ (α - finrank ℝ E)) ∂μ :=
        lintegral_mono (hC w A (.of_forall fun y ↦ by simp [w]))
    _ < ∞ := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
        exact ENNReal.mul_lt_top (by finiteness)
          ((isRieszTempered_iff_lintegral_one_add_norm_rpow_lt_top hαn).1 h)

/-- The positive part of a real density with the decay of
`TauCeti.IsRieszTempered.lintegral_rieszPotential_mul_lt_top` has finite integral against the
potential. -/
private theorem lintegral_rieszPotential_mul_ofReal_lt_top (h : IsRieszTempered α μ) (hα : 0 < α)
    (hαn : α ≤ finrank ℝ E) (hb : finrank ℝ E < b) {ψ : E → ℝ} {A : ℝ}
    (hψ : ∀ᵐ y ∂ν, |ψ y| ≤ A * (1 + ‖y‖) ^ (-b)) :
    ∫⁻ y, rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) y * ENNReal.ofReal (ψ y) ∂ν < ∞ := by
  refine h.lintegral_rieszPotential_mul_lt_top hα hαn hb (A := ENNReal.ofReal A)
    ENNReal.ofReal_ne_top (hψ.mono fun y hy ↦ ?_)
  rw [← ENNReal.ofReal_mul' (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hy)

/-- The Riesz potential of a locally finite `α`-tempered measure, `0 < α ≤ n`, is integrable against
every real density bounded by a multiple of `(1 + ‖y‖) ^ (-b)` with `b > n`. -/
theorem integrable_toReal_rieszPotential_mul (h : IsRieszTempered α μ) (hα : 0 < α)
    (hαn : α ≤ finrank ℝ E) (hb : finrank ℝ E < b) {ψ : E → ℝ} (hψm : AEMeasurable ψ ν) {A : ℝ}
    (hψ : ∀ᵐ y ∂ν, |ψ y| ≤ A * (1 + ‖y‖) ^ (-b)) :
    Integrable (fun y ↦ (rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) y).toReal * ψ y) ν := by
  have hU : Measurable (rieszPotential μ α fun _ : E ↦ (1 : ℝ)) :=
    measurable_rieszPotential aemeasurable_const
  refine ⟨(hU.ennreal_toReal.aemeasurable.mul hψm).aestronglyMeasurable, ?_⟩
  have hfin := h.lintegral_rieszPotential_mul_ofReal_lt_top hα hαn hb (ν := ν) (ψ := fun y ↦ |ψ y|)
    (A := A) (by simpa only [abs_abs] using hψ)
  refine (lintegral_mono fun y ↦ ?_).trans_lt hfin
  rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (ψ y)]
  gcongr
  rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

/-- **Reciprocity for a signed density.** Let `μ` be a locally finite `α`-tempered measure,
`0 < α ≤ n`, and `ψ` a real density bounded by a multiple of `(1 + ‖y‖) ^ (-b)` with `b > n`. The
integral against `μ` of the potential of `ψ`, which is the difference of the potentials of the
measures with densities `ψ⁺` and `ψ⁻`, is the integral of the potential of `μ` against `ψ`. -/
theorem integral_toReal_rieszPotential_sub (h : IsRieszTempered α μ) (hα : 0 < α)
    (hαn : α ≤ finrank ℝ E) (hb : finrank ℝ E < b) {ψ : E → ℝ} (hψm : AEMeasurable ψ ν) {A : ℝ}
    (hψ : ∀ᵐ y ∂ν, |ψ y| ≤ A * (1 + ‖y‖) ^ (-b)) :
    ∫ x, ((rieszPotential (ν.withDensity fun y ↦ ENNReal.ofReal (ψ y)) α
          (fun _ : E ↦ (1 : ℝ)) x).toReal -
        (rieszPotential (ν.withDensity fun y ↦ ENNReal.ofReal (-ψ y)) α
          (fun _ : E ↦ (1 : ℝ)) x).toReal) ∂μ =
      ∫ y, (rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) y).toReal * ψ y ∂ν := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by exact_mod_cast hα.trans_le hαn)
  have hU {ρ : Measure E} : Measurable (rieszPotential ρ α fun _ : E ↦ (1 : ℝ)) :=
    measurable_rieszPotential aemeasurable_const
  -- Tonelli's theorem for a nonnegative density.
  have hswap {φ : E → ℝ} (hφ : AEMeasurable φ ν) :
      ∫⁻ x, rieszPotential (ν.withDensity fun y ↦ ENNReal.ofReal (φ y)) α
          (fun _ : E ↦ (1 : ℝ)) x ∂μ =
        ∫⁻ y, rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) y * ENNReal.ofReal (φ y) ∂ν := by
    rw [lintegral_rieszPotential_comm,
      lintegral_withDensity_eq_lintegral_mul₀ hφ.ennreal_ofReal hU.aemeasurable]
    simp only [Pi.mul_apply, mul_comm]
  have hpos := h.lintegral_rieszPotential_mul_ofReal_lt_top hα hαn hb hψ
  have hneg := h.lintegral_rieszPotential_mul_ofReal_lt_top hα hαn hb (ν := ν)
    (ψ := fun y ↦ -ψ y) (A := A) (by simpa only [abs_neg] using hψ)
  have hμpos := (hswap hψm).trans_lt hpos
  have hμneg := (hswap (φ := fun y ↦ -ψ y) hψm.neg).trans_lt hneg
  rw [integral_sub (integrable_toReal_of_lintegral_ne_top hU.aemeasurable hμpos.ne)
      (integrable_toReal_of_lintegral_ne_top hU.aemeasurable hμneg.ne),
    integral_toReal hU.aemeasurable (ae_lt_top hU hμpos.ne),
    integral_toReal hU.aemeasurable (ae_lt_top hU hμneg.ne), hswap hψm,
    hswap (φ := fun y ↦ -ψ y) hψm.neg,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (h.integrable_toReal_rieszPotential_mul hα hαn hb hψm hψ)]
  have hae := h.ae_rieszPotential_lt_top (ν := ν) hα hαn
  congr 2 <;> refine lintegral_congr_ae (hae.mono fun y hy ↦ ?_) <;> dsimp only
  · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy.ne]
  · rw [← mul_neg, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy.ne]

end IsRieszTempered

end TauCeti
