/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# Integrability with a power of the Japanese bracket

For any measure, integrability with weight `(1 + ‖x‖²)⁻ᵏ` implies local integrability and
persists when `k` increases. For additive Haar measure in finite dimension it persists when the
function is precomposed with a nonzero dilation `x ↦ a • x`, and a locally integrable function
that is `O(‖x‖ᵖ)` at infinity for real `p` is integrable with weight `(1 + ‖x‖²)^(-r/2)` when
`r > dim E + p`. For `log ‖x‖` it suffices that `r` exceed the dimension.
On the line this gives the weight `(1 + x²)⁻¹` for the primitive of the principal value of `1/x`.
-/

public section

open Asymptotics Filter MeasureTheory Module

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {k l : ℕ}

namespace MeasureTheory.Integrable

/-- Integrability after division by a power of `1 + ‖x‖²` persists for larger powers. -/
theorem inv_one_add_norm_sq_pow_smul_of_le [OpensMeasurableSpace E]
    (hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) μ) (hkl : k ≤ l) :
    Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ l)⁻¹ • g x) μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl
  have h := hg.bdd_smul (φ := fun x ↦ ((1 + ‖x‖ ^ 2) ^ m)⁻¹) 1 (by fun_prop)
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by simp)))
  refine h.congr (.of_forall fun x ↦ ?_)
  simp only [Pi.smul_apply', smul_smul, pow_add, mul_inv_rev]

/-- A function integrable after division by a power of `1 + ‖x‖²` is locally integrable. -/
theorem locallyIntegrable_of_inv_one_add_norm_sq_pow_smul [OpensMeasurableSpace E]
    (hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) μ) :
    LocallyIntegrable g μ := by
  have h := hg.integrableOn.locallyIntegrableOn.continuousOn_smul_of_isOpen
    (g := fun x ↦ (1 + ‖x‖ ^ 2) ^ k) isOpen_univ (by fun_prop)
  exact (locallyIntegrableOn_univ.mp h).congr
    (.of_forall fun x ↦ smul_inv_smul₀ (by positivity : (1 + ‖x‖ ^ 2) ^ k ≠ 0) _)

end MeasureTheory.Integrable

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] {r : ℝ}

/-- For additive Haar measure, integrability after division by a power of `1 + ‖x‖²` is preserved
by a nonzero dilation of the function. -/
theorem MeasureTheory.Integrable.inv_one_add_norm_sq_pow_smul_comp_smul
    (hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) μ) {a : ℝ} (ha : a ≠ 0) :
    Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g (a • x)) μ := by
  -- The weight `(1 + ‖a • x‖²)ᵏ` is at most `(1 + a²)ᵏ (1 + ‖x‖²)ᵏ`.
  have h := (hg.comp_smul ha).bdd_smul
    (φ := fun x ↦ (1 + ‖a • x‖ ^ 2) ^ k / (1 + ‖x‖ ^ 2) ^ k) ((1 + a ^ 2) ^ k)
    ((Continuous.div (by fun_prop) (by fun_prop) fun x ↦ by positivity).aestronglyMeasurable)
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity), ← mul_pow]
      gcongr
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg a, sq_nonneg ‖x‖, mul_nonneg (sq_nonneg a) (sq_nonneg ‖x‖)])
  refine h.congr (.of_forall fun x ↦ ?_)
  simp only [Pi.smul_apply', smul_smul]
  congr 1
  field_simp

/-- For additive Haar measure, `x ↦ g (a • x)` with `a ≠ 0` is integrable after division by a power
of `1 + ‖x‖²` if and only if `g` is, with the same power. -/
theorem MeasureTheory.integrable_inv_one_add_norm_sq_pow_smul_comp_smul_iff {a : ℝ} (ha : a ≠ 0) :
    Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g (a • x)) μ ↔
      Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.inv_one_add_norm_sq_pow_smul_comp_smul ha⟩
  simpa only [smul_inv_smul₀ ha] using
    h.inv_one_add_norm_sq_pow_smul_comp_smul (inv_ne_zero ha)

/-- For additive Haar measure, a locally integrable function of growth `O(‖x‖ᵖ)` at infinity
is integrable against `(1 + ‖x‖²)^(-r/2)` whenever `r > dim E + p`. -/
theorem MeasureTheory.LocallyIntegrable.integrable_rpow_neg_one_add_norm_sq_smul_of_isBigO
    {p : ℝ} (hg : LocallyIntegrable g μ) (hO : g =O[cocompact E] fun x ↦ ‖x‖ ^ p)
    (hr : (finrank ℝ E : ℝ) + p < r) :
    Integrable (fun x ↦ (1 + ‖x‖ ^ 2) ^ (-r / 2) • g x) μ := by
  have hw : Continuous (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-r / 2)) :=
    (by fun_prop : Continuous (fun x : E ↦ 1 + ‖x‖ ^ 2)).rpow_const fun _ ↦ .inl (by positivity)
  have hpow : (fun t : ℝ ↦ t ^ p) =O[atTop] fun t ↦ (1 + t ^ 2) ^ (p / 2) := by
    simpa only [Real.rpow_two, show 2 * (p / 2) = p by ring] using
      (TauCeti.isTheta_one_add_rpow_rpow_atTop zero_lt_two (p / 2)).2
  have hbracket := hO.trans (hpow.comp_tendsto tendsto_norm_cocompact_atTop)
  have hint := integrable_rpow_neg_one_add_norm_sq (μ := μ) (lt_sub_iff_add_lt.mpr hr)
  refine (hg.continuous_smul hw).integrable_of_isBigO_cocompact
    (((isBigO_refl _ _).smul hbracket).congr_right fun x ↦ ?_) (hint.integrableAtFilter _)
  simp only [Function.comp_apply, smul_eq_mul, ← Real.rpow_add (by positivity : 0 < 1 + ‖x‖ ^ 2),
    show -r / 2 + p / 2 = -(r - p) / 2 by ring]

/-- For additive Haar measure on a finite-dimensional space, the logarithm of the norm is
integrable against `(1 + ‖x‖²)^(-r/2)` for `r > dim E`. -/
theorem TauCeti.integrable_log_norm_mul_rpow_neg_one_add_norm_sq
    (hr : (finrank ℝ E : ℝ) < r) :
    Integrable (fun x ↦ Real.log ‖x‖ * (1 + ‖x‖ ^ 2) ^ (-r / 2)) μ := by
  obtain ⟨p, hp, hpr⟩ := exists_between (sub_pos.mpr hr)
  have hloc := TauCeti.locallyIntegrable_log_norm (μ := μ)
  simpa only [smul_eq_mul, mul_comm] using
    hloc.integrable_rpow_neg_one_add_norm_sq_smul_of_isBigO
      ((isLittleO_log_rpow_atTop hp).isBigO.comp_tendsto tendsto_norm_cocompact_atTop)
      (show (finrank ℝ E : ℝ) + p < r by linarith)
