/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import TauCeti.Analysis.CStarAlgebra.Trace.Invariance
public import TauCeti.Analysis.CStarAlgebra.Trace.LowerSemicontinuous

/-!
# Trace gauges on C⋆-algebras

The extended gauge of exponent `p > 0` measures an element `b` by the `p`-th root of the
trace of `|b|^p`. Its finite locus is the trace ideal `J_p`. We work with sets so that
adjoint invariance and inclusions between exponents are available before establishing
the triangle inequality. These results need neither semifiniteness nor lower semicontinuity.

For a lower semicontinuous trace the gauge is lower semicontinuous in the ambient norm,
which allows gauge bounds on differences to pass to norm limits.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : B → ℝ≥0∞} {p q : ℝ≥0}

namespace IsTrace

/-- The extended trace gauge of exponent `p`, intended for `0 < p`. -/
noncomputable def traceGauge (τ : B → ℝ≥0∞) (p : ℝ≥0) (b : B) : ℝ≥0∞ :=
  τ (CFC.abs b ^ p) ^ (p : ℝ)⁻¹

/-- The trace ideal `J_p` as a set, intended for `0 < p`. -/
def traceIdeal (τ : B → ℝ≥0∞) (p : ℝ≥0) : Set B :=
  {b | τ (CFC.abs b ^ p) < ∞}

/-- The gauge is the reciprocal power of the absolute moment. -/
theorem traceGauge_def (b : B) : traceGauge τ p b = τ (CFC.abs b ^ p) ^ (p : ℝ)⁻¹ :=
  (rfl)

/-- Membership means that the absolute moment is finite. -/
@[simp]
theorem mem_traceIdeal {b : B} : b ∈ traceIdeal τ p ↔ τ (CFC.abs b ^ p) < ∞ :=
  Iff.rfl

/-- Finiteness of the gauge characterizes membership for positive exponents. -/
theorem traceGauge_lt_top_iff (hp : 0 < p) {b : B} :
    traceGauge τ p b < ∞ ↔ b ∈ traceIdeal τ p := by
  rw [traceGauge_def, mem_traceIdeal, ENNReal.rpow_lt_top_iff_of_pos (by positivity)]

/-- The first gauge is the trace of the absolute value. -/
@[simp]
theorem traceGauge_one (b : B) : traceGauge τ 1 b = τ (CFC.abs b) := by
  simp [traceGauge_def, CFC.nnrpow_one]

/-- The second gauge is the square root of the trace of the adjoint square. -/
@[simp]
theorem traceGauge_two (b : B) : traceGauge τ 2 b = τ (star b * b) ^ (2 : ℝ)⁻¹ := by
  simp [traceGauge_def, CFC.abs_nnrpow_two]

/-- Negation preserves the gauge. -/
@[simp]
theorem traceGauge_neg (b : B) : traceGauge τ p (-b) = traceGauge τ p b := by
  simp [traceGauge_def]

/-- At exponent two the trace ideal is the square-integrable domain. -/
@[simp]
theorem traceIdeal_two : traceIdeal τ 2 = sqIntegrable τ := by
  ext b
  simp [CFC.abs_nnrpow_two]

/-- The trace of a power of the absolute value is unchanged by taking adjoints. -/
theorem apply_abs_pow_star (hτ : IsTrace τ) (p : ℝ≥0) (b : B) :
    τ (CFC.abs (star b) ^ p) = τ (CFC.abs b ^ p) := by
  rw [CFC.abs_nnrpow, CFC.abs_nnrpow, star_star,
    CFC.nnrpow_eq_cfcₙ_real _ _ (mul_star_self_nonneg b),
    CFC.nnrpow_eq_cfcₙ_real _ _ (star_mul_self_nonneg b)]
  symm
  apply hτ.map_cfcₙ_star_mul_self
  intro t ht
  exact Real.rpow_nonneg (quasispectrum_nonneg_of_nonneg _ (star_mul_self_nonneg b) t ht) _

/-- Adjoint invariance of the trace gauge. -/
theorem traceGauge_star (hτ : IsTrace τ) (p : ℝ≥0) (b : B) :
    traceGauge τ p (star b) = traceGauge τ p b := by
  rw [traceGauge_def, traceGauge_def, hτ.apply_abs_pow_star]

/-- Each trace ideal is self-adjoint. -/
theorem star_mem_traceIdeal_iff (hτ : IsTrace τ) {b : B} :
    star b ∈ traceIdeal τ p ↔ b ∈ traceIdeal τ p := by
  rw [mem_traceIdeal, mem_traceIdeal, hτ.apply_abs_pow_star]

/-- A trace gives zero gauge to zero at every positive exponent. -/
theorem traceGauge_zero (hτ : IsTrace τ) (hp : 0 < p) : traceGauge τ p 0 = 0 := by
  rw [traceGauge_def, CFC.abs_zero, CFC.zero_nnrpow, hτ.map_zero,
    ENNReal.zero_rpow_of_pos (by positivity)]

/-- The gauge separates points from zero for a faithful trace. -/
theorem traceGauge_eq_zero_iff (hτ : IsTrace τ) (hf : IsFaithful τ) (hp : 0 < p) {b : B} :
    traceGauge τ p b = 0 ↔ b = 0 := by
  constructor
  · intro h
    rw [traceGauge_def, ENNReal.rpow_eq_zero_iff_of_pos (by positivity)] at h
    have hz := hf.eq_zero CFC.nnrpow_nonneg h
    rw [← CFC.abs_eq_zero_iff, ← CFC.nnrpow_nnrpow_inv (CFC.abs b) hp.ne', hz,
      CFC.zero_nnrpow]
  · rintro rfl
    exact hτ.traceGauge_zero hp

/-- Increasing the exponent costs at most the corresponding power of the ambient norm. -/
theorem apply_abs_pow_le (hτ : IsTrace τ) (hp : 0 < p) (hpq : p ≤ q) (b : B) :
    τ (CFC.abs b ^ q) ≤ (‖b‖₊ : ℝ≥0∞) ^ ((q : ℝ) - p) * τ (CFC.abs b ^ p) := by
  have hqp : 0 ≤ (q : ℝ) - p := sub_nonneg.mpr hpq
  have hq := hp.trans_le hpq
  rw [← ENNReal.coe_rpow_of_nonneg _ hqp,
    ← hτ.map_nnreal_smul_of_nonneg _ CFC.nnrpow_nonneg]
  apply hτ.mono CFC.nnrpow_nonneg
  have hp0 : NNReal.nnrpow 0 p = 0 := NNReal.zero_rpow (by positivity : (p : ℝ) ≠ 0)
  have hq0 : NNReal.nnrpow 0 q = 0 := NNReal.zero_rpow (by positivity : (q : ℝ) ≠ 0)
  rw [CFC.nnrpow_def, CFC.nnrpow_def, ← NNReal.smul_def,
    ← cfcₙ_const_mul _ _ _ (NNReal.continuous_nnrpow_const p).continuousOn hp0]
  refine cfcₙ_mono ?_ (NNReal.continuous_nnrpow_const q).continuousOn
    (continuous_const.mul (NNReal.continuous_nnrpow_const p)).continuousOn hq0
    (by rw [hp0, mul_zero])
  intro t ht
  have ht' : t ≤ ‖b‖₊ := by
    simpa [← NNReal.coe_le_coe, CFC.norm_abs] using
      CStarAlgebra.le_nnNorm_of_mem_quasispectrum ht
  simp only [NNReal.nnrpow_def]
  calc
    t ^ (q : ℝ) = t ^ ((q : ℝ) - p) * t ^ (p : ℝ) := by
      simpa only [sub_add_cancel] using NNReal.rpow_add_of_nonneg t hqp (NNReal.coe_nonneg p)
    _ ≤ _ := mul_le_mul_left (NNReal.rpow_le_rpow ht' hqp) _

/-- Trace ideals increase with the positive exponent. -/
theorem traceIdeal_mono (hτ : IsTrace τ) (hp : 0 < p) (hpq : p ≤ q) :
    traceIdeal τ p ⊆ traceIdeal τ q := by
  intro b hb
  rw [mem_traceIdeal]
  exact (hτ.apply_abs_pow_le hp hpq b).trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hpq) ENNReal.coe_ne_top)
    (mem_traceIdeal.mp hb))

/-- Interpolation between a trace gauge and the ambient norm. -/
theorem traceGauge_le_of_le (hτ : IsTrace τ) (hp : 0 < p) (hpq : p ≤ q) (b : B) :
    traceGauge τ q b ≤ (‖b‖₊ : ℝ≥0∞) ^ (1 - (p : ℝ) / q) *
      traceGauge τ p b ^ ((p : ℝ) / q) := by
  have hp' : 0 < (p : ℝ) := hp
  have hq' : 0 < (q : ℝ) := hp.trans_le hpq
  have h := ENNReal.rpow_le_rpow (hτ.apply_abs_pow_le hp hpq b) (inv_nonneg.mpr hq'.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul] at h
  rw [traceGauge_def, traceGauge_def, ← ENNReal.rpow_mul (τ _)]
  simpa only [sub_mul, mul_inv_cancel₀ hq'.ne', div_eq_mul_inv,
    ← mul_assoc, inv_mul_cancel₀ hp'.ne', one_mul] using h

/-- The sum of ambient norm and gauge grows by a factor of at most two under the inclusion
from exponent `p` to exponent `q`. This estimate also holds for extended values. -/
theorem eNorm_add_traceGauge_le (hτ : IsTrace τ) (hp : 0 < p) (hpq : p ≤ q) (b : B) :
    ‖b‖ₑ + traceGauge τ q b ≤ 2 * (‖b‖ₑ + traceGauge τ p b) := by
  have hq : 0 < (q : ℝ) := hp.trans_le hpq
  have h₁ : 0 ≤ 1 - (p : ℝ) / q := sub_nonneg.mpr ((div_le_one hq).mpr hpq)
  have h₂ : 0 ≤ (p : ℝ) / q := by positivity
  rw [two_mul, eNorm_eq_nnNorm]
  refine add_le_add le_self_add ((hτ.traceGauge_le_of_le hp hpq b).trans ?_)
  generalize (‖b‖₊ : ℝ≥0∞) = x
  generalize traceGauge τ p b = y
  calc
    _ ≤ (x + y) ^ (1 - (p : ℝ) / q) * (x + y) ^ ((p : ℝ) / q) :=
      mul_le_mul (ENNReal.rpow_le_rpow le_self_add h₁) (ENNReal.rpow_le_rpow le_add_self h₂)
        bot_le bot_le
    _ = x + y := by rw [← ENNReal.rpow_add_of_nonneg _ _ h₁ h₂, sub_add_cancel, ENNReal.rpow_one]

end IsTrace

/-- Lower semicontinuity on the cone gives lower semicontinuity of every absolute moment. -/
theorem lowerSemicontinuous_abs_pow (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) (p : ℝ≥0) :
    LowerSemicontinuous fun b : B ↦ τ (CFC.abs b ^ p) := by
  rw [← lowerSemicontinuousOn_univ_iff]
  exact hlsc.comp ((CFC.continuousOn_nnrpow p).comp CFC.continuous_abs.continuousOn
    fun b _ ↦ CFC.abs_nonneg b) fun _ _ ↦ CFC.nnrpow_nonneg

/-- The trace gauge is lower semicontinuous for the ambient norm. -/
theorem lowerSemicontinuous_traceGauge (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) (p : ℝ≥0) :
    LowerSemicontinuous (IsTrace.traceGauge τ p) := by
  rw [funext (IsTrace.traceGauge_def (τ := τ) (p := p))]
  exact ENNReal.continuous_rpow_const.comp_lowerSemicontinuous (lowerSemicontinuous_abs_pow hlsc p)
    fun _ _ h ↦ ENNReal.rpow_le_rpow h (by positivity)

end TauCeti
