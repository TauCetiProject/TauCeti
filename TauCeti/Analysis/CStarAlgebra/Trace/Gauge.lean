/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MeanInequalities
public import TauCeti.Analysis.CStarAlgebra.Trace.Invariance
public import TauCeti.Analysis.CStarAlgebra.Trace.LowerSemicontinuous
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Trace gauges on C⋆-algebras

The extended gauge of exponent `p > 0` measures an element `b` by the `p`-th root of the
trace of `|b|^p`. Its finite locus is the set `J_p`. We work with sets so that
adjoint invariance and inclusions between exponents are available before establishing
the triangle inequality. Adjoint invariance, scaling and exponent comparisons require
neither semifiniteness nor lower semicontinuity.

For a lower semicontinuous trace the gauge is lower semicontinuous in the ambient norm,
which allows gauge bounds on differences to pass to norm limits.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : B → ℝ≥0∞} {p q : ℝ≥0}

/-- The extended trace gauge of exponent `p`, intended for `0 < p`. -/
noncomputable def traceGauge (τ : B → ℝ≥0∞) (p : ℝ≥0) (b : B) : ℝ≥0∞ :=
  τ (CFC.abs b ^ p) ^ (p : ℝ)⁻¹

/-- The set `J_p` of elements with finite `p`-th absolute moment, intended for `0 < p`. -/
def powIntegrable (τ : B → ℝ≥0∞) (p : ℝ≥0) : Set B :=
  {b | τ (CFC.abs b ^ p) < ∞}

/-- The gauge is the absolute moment raised to the exponent `(p : ℝ)⁻¹`. -/
theorem traceGauge_def (b : B) : traceGauge τ p b = τ (CFC.abs b ^ p) ^ (p : ℝ)⁻¹ :=
  (rfl)

/-- Membership means that the absolute moment is finite. -/
@[simp]
theorem mem_powIntegrable {b : B} : b ∈ powIntegrable τ p ↔ τ (CFC.abs b ^ p) < ∞ :=
  Iff.rfl

/-- Finiteness of the gauge characterizes membership for positive exponents. -/
theorem traceGauge_lt_top_iff (hp : 0 < p) {b : B} :
    traceGauge τ p b < ∞ ↔ b ∈ powIntegrable τ p := by
  rw [traceGauge_def, mem_powIntegrable, ENNReal.rpow_lt_top_iff_of_pos (by positivity)]

/-- The first gauge is the trace of the absolute value. -/
@[simp]
theorem traceGauge_one (b : B) : traceGauge τ 1 b = τ (CFC.abs b) := by
  simp [traceGauge_def, CFC.nnrpow_one]

/-- The second gauge is the square root of the trace of the adjoint square. -/
@[simp]
theorem traceGauge_two (b : B) : traceGauge τ 2 b = τ (star b * b) ^ (2 : ℝ)⁻¹ := by
  simp [traceGauge_def, CFC.abs_nnrpow_two]

/-- At exponent two the finite locus is the square-integrable domain. -/
@[simp]
theorem powIntegrable_two : powIntegrable τ 2 = sqIntegrable τ := by
  ext b
  simp [CFC.abs_nnrpow_two]

/-- Adjoint invariance of the trace gauge. -/
@[simp high]
theorem traceGauge_star_of_map_star_mul_self (hτ : ∀ x : B, τ (star x * x) = τ (x * star x))
    (p : ℝ≥0) (b : B) :
    traceGauge τ p (star b) = traceGauge τ p b := by
  rw [traceGauge_def, traceGauge_def, map_abs_star_nnrpow_of_map_star_mul_self hτ]

/-- The adjoint-square identity makes each finite locus self-adjoint. -/
@[simp high]
theorem star_mem_powIntegrable_iff_of_map_star_mul_self
    (hτ : ∀ x : B, τ (star x * x) = τ (x * star x))
    {b : B} :
    star b ∈ powIntegrable τ p ↔ b ∈ powIntegrable τ p := by
  rw [mem_powIntegrable, mem_powIntegrable, map_abs_star_nnrpow_of_map_star_mul_self hτ]

/-- A trace gives zero gauge to zero at every positive exponent. -/
@[simp high]
theorem traceGauge_zero (h₀ : τ 0 = 0) (hp : 0 < p) : traceGauge τ p 0 = 0 := by
  rw [traceGauge_def, CFC.abs_zero, CFC.zero_nnrpow, h₀,
    ENNReal.zero_rpow_of_pos (by positivity)]

/-- The gauge separates points from zero for a faithful trace. -/
@[simp]
theorem traceGauge_eq_zero_iff (h₀ : τ 0 = 0) (hf : IsFaithful τ) (hp : 0 < p) {b : B} :
    traceGauge τ p b = 0 ↔ b = 0 := by
  constructor
  · intro h
    rw [traceGauge_def, ENNReal.rpow_eq_zero_iff_of_pos (by positivity)] at h
    have hz := hf.eq_zero CFC.nnrpow_nonneg h
    rw [← CFC.abs_eq_zero_iff, ← CFC.nnrpow_nnrpow_inv (CFC.abs b) hp.ne', hz,
      CFC.zero_nnrpow]
  · rintro rfl
    exact traceGauge_zero h₀ hp

/-- Zero belongs to every finite locus when `τ` vanishes at zero. -/
@[simp high]
theorem zero_mem_powIntegrable (h₀ : τ 0 = 0) : (0 : B) ∈ powIntegrable τ p := by
  simp [mem_powIntegrable, CFC.zero_nnrpow, h₀]

/-- Negation preserves the gauge at every exponent. -/
@[simp high]
theorem traceGauge_neg (b : B) : traceGauge τ p (-b) = traceGauge τ p b := by
  simp [traceGauge_def]

section

variable (hsmul : ∀ c : ℝ≥0, ∀ ⦃x : B⦄, 0 ≤ x → τ ((c : ℝ) • x) = c * τ x)

include hsmul

/-- For a functional homogeneous on the positive cone, scaling by `c` multiplies the
`p`-th absolute moment by `‖c‖^p`. -/
theorem map_abs_smul_nnrpow (p : ℝ≥0) (c : ℂ) (b : B) :
    τ (CFC.abs (c • b) ^ p) = (‖c‖₊ : ℝ≥0∞) ^ (p : ℝ) * τ (CFC.abs b ^ p) := by
  have habs : CFC.abs (c • b) = ‖c‖₊ • CFC.abs b := by
    rw [NNReal.smul_def, coe_nnNorm, CFC.abs_smul]
  rw [habs, CFC.smul_nnrpow _ (CFC.abs_nonneg b), NNReal.smul_def,
    hsmul _ CFC.nnrpow_nonneg, ENNReal.coe_rpow_of_nonneg _ (by positivity)]

/-- Homogeneity on the positive cone gives complex homogeneity of the gauge. -/
theorem traceGauge_smul (hp : 0 < p) (c : ℂ) (b : B) :
    traceGauge τ p (c • b) = ‖c‖ₑ * traceGauge τ p b := by
  rw [traceGauge_def, traceGauge_def, map_abs_smul_nnrpow hsmul,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.rpow_rpow_inv (by positivity),
    eNorm_eq_nnNorm]

/-- The finite locus is closed under complex scalar multiplication. -/
theorem smul_mem_powIntegrable (c : ℂ) {b : B} (hb : b ∈ powIntegrable τ p) :
    c • b ∈ powIntegrable τ p := by
  rw [mem_powIntegrable, map_abs_smul_nnrpow hsmul]
  exact ENNReal.mul_lt_top (by finiteness) (mem_powIntegrable.mp hb)

variable (hmono : ∀ {x y : B}, 0 ≤ y → y ≤ x → τ y ≤ τ x)

include hmono

/-- Increasing the exponent costs at most the corresponding power of the ambient norm. -/
theorem map_abs_nnrpow_le (hp : 0 < p) (hpq : p ≤ q) (b : B) :
    τ (CFC.abs b ^ q) ≤ (‖b‖₊ : ℝ≥0∞) ^ ((q : ℝ) - p) * τ (CFC.abs b ^ p) := by
  have hn : ‖CFC.abs b‖₊ = ‖b‖₊ := NNReal.eq (by rw [coe_nnNorm, coe_nnNorm, CFC.norm_abs])
  rw [← ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hpq)),
    ← hsmul _ CFC.nnrpow_nonneg, ← NNReal.smul_def, ← hn]
  exact hmono CFC.nnrpow_nonneg (CFC.nnrpow_le_nnNorm_rpow_smul (CFC.abs_nonneg b) hp hpq)

/-- The finite loci increase with the positive exponent. -/
theorem powIntegrable_mono (hp : 0 < p) (hpq : p ≤ q) :
    powIntegrable τ p ⊆ powIntegrable τ q := by
  intro b hb
  rw [mem_powIntegrable]
  exact (map_abs_nnrpow_le hsmul hmono hp hpq b).trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hpq)) ENNReal.coe_ne_top)
    (mem_powIntegrable.mp hb))

/-- Interpolation between a trace gauge and the ambient norm. -/
theorem traceGauge_le_nnNorm_rpow_mul_traceGauge_rpow (hp : 0 < p) (hpq : p ≤ q) (b : B) :
    traceGauge τ q b ≤ (‖b‖₊ : ℝ≥0∞) ^ (1 - (p : ℝ) / q) *
      traceGauge τ p b ^ ((p : ℝ) / q) := by
  have hq' : 0 < (q : ℝ) := NNReal.coe_pos.mpr (hp.trans_le hpq)
  have h := ENNReal.rpow_le_rpow (map_abs_nnrpow_le hsmul hmono hp hpq b) (inv_nonneg.mpr hq'.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul] at h
  rw [traceGauge_def, traceGauge_def, ← ENNReal.rpow_mul (τ _)]
  have h₁ : ((q : ℝ) - p) * (q : ℝ)⁻¹ = 1 - (p : ℝ) / q := by field_simp
  have h₂ : (p : ℝ)⁻¹ * ((p : ℝ) / q) = (q : ℝ)⁻¹ := by field_simp
  rwa [h₂, ← h₁]

/-- The sum of ambient norm and gauge grows by a factor of at most two under the inclusion
from exponent `p` to exponent `q`. This estimate also holds for extended values. -/
theorem eNorm_add_traceGauge_le (hp : 0 < p) (hpq : p ≤ q) (b : B) :
    ‖b‖ₑ + traceGauge τ q b ≤ 2 * (‖b‖ₑ + traceGauge τ p b) := by
  have hw : p / q ≤ 1 := (div_le_one (hp.trans_le hpq)).mpr hpq
  rw [two_mul, eNorm_eq_nnNorm]
  refine add_le_add le_self_add
    ((traceGauge_le_nnNorm_rpow_mul_traceGauge_rpow hsmul hmono hp hpq b).trans ?_)
  have h := ENNReal.geom_mean_le_arith_mean2_weighted (1 - p / q) (p / q)
    ‖b‖₊ (traceGauge τ p b) (tsub_add_cancel_of_le hw)
  rw [NNReal.coe_sub hw, NNReal.coe_one, NNReal.coe_div] at h
  exact h.trans (add_le_add (mul_le_of_le_one_left bot_le (by exact_mod_cast tsub_le_self))
    (mul_le_of_le_one_left bot_le (by exact_mod_cast hw)))

end

/-- Lower semicontinuity of `τ` on the positive cone implies lower semicontinuity of the gauge
in the ambient norm. -/
theorem _root_.LowerSemicontinuousOn.traceGauge
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) (p : ℝ≥0) :
    LowerSemicontinuous (TauCeti.traceGauge τ p) := by
  rw [funext (TauCeti.traceGauge_def (τ := τ) (p := p))]
  exact ENNReal.continuous_rpow_const.comp_lowerSemicontinuous (hlsc.comp_abs_nnrpow p)
    fun _ _ h ↦ ENNReal.rpow_le_rpow h (by positivity)

end TauCeti
