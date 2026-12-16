/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Length
public import TauCeti.Analysis.SpecialFunctions.Ramp
public import TauCeti.MeasureTheory.Group.DecayMajorant

/-!
# Piecewise-linear Bessel cutoff and `L²` tail bound

For a continuous function `F` on the normalized graded unitary group
`unitaryGroupOf (gradedGram X s 1)` and a scale `b`, the Bessel cut `TauCeti.besselCut b F`
multiplies `F y` by `1 - ramp (R / 2) (R / 2) (besselLength y)` with `R = b ^ (6 n + 2)` and
`n = (s + 1) / 2`, where `TauCeti.ramp` is the piecewise-linear ramp on `[0, 1]`. This factor
equals `max 0 (min 1 (2 - 2 * besselLength y / R))`.

For `b ≠ 0`, `besselCut b F y ≠ 0` implies `besselLength y < b ^ (6 n + 2)`. For any `b`,
`besselCut b F y ≠ F y` implies `b ^ (6 n + 2) / 2 < besselLength y`, so for `2 ≤ b` the scaled
Bessel length is at least `b`. Combining this with a decay majorant (`TauCeti.IsDecayMajorant`)
yields an explicit `L²` bound for `besselCut b F - F`.

## Main definitions

* `TauCeti.besselCut b F`: the continuous cut
  `y ↦ (1 - ramp (b ^ (6 n + 2) / 2) (b ^ (6 n + 2) / 2) (besselLength y)) • F y`.

## Main results

* `TauCeti.eNorm_besselCut_le`, `TauCeti.eNorm_besselCut_sub_le`: pointwise `enorm` bounds.
* `TauCeti.besselLength_lt_of_besselCut_ne_zero`, `TauCeti.lt_besselLength_of_besselCut_ne`,
  `TauCeti.le_scaledBesselLength_of_besselCut_ne`: support and tail-region length bounds.
* `TauCeti.IsDecayMajorant.lintegral_sq_besselCut_sub_le_div`,
  `TauCeti.IsDecayMajorant.lintegral_sq_besselCut_sub_le`: general and explicit `L²` tail bounds.

## Provenance

Adapted from `New.besselCut`, `New.enorm_besselCut_le`, `New.enorm_besselCut_sub_le`,
`New.inCut_of_besselCut_ne_zero`, `New.lt_besselLength_of_besselCut_ne`, and
`New.IsDecayMajorant.lintegral_sq_besselCut_sub_le` in
`grh/src/New/Spanning/Bessel/CutTailBound.lean` of [lsernau/grh-lean][short-proof] (commit
`72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/CutTailBound.lean
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace TauCeti

section Cut

variable {𝕜 X E : Type*} [RCLike 𝕜] [Fintype X] [DecidableEq X] {s : ℕ}

/-- The cut `F♭` of a continuous function `F` on `unitaryGroupOf (gradedGram X s 1)`: `F y`
multiplied by `1 - ramp (R / 2) (R / 2) (besselLength y)` with `R = b ^ (6 * ((s + 1) / 2) + 2)`.
For `0 < R` this factor is `1` for `besselLength y ≤ R / 2`, `0` for `R ≤ besselLength y`, and
linear in between. -/
noncomputable def besselCut [TopologicalSpace E] [SMul ℝ E] [ContinuousSMul ℝ E]
    (b : ℝ) (F : C(unitaryGroupOf (gradedGram X s (1 : 𝕜)), E)) :
    C(unitaryGroupOf (gradedGram X s (1 : 𝕜)), E) where
  toFun y :=
    (1 - ramp (b ^ (6 * ((s + 1) / 2) + 2) / 2) (b ^ (6 * ((s + 1) / 2) + 2) / 2)
      (besselLength y)) • F y
  continuous_toFun :=
    (continuous_const.sub ((continuous_ramp _ _).comp continuous_besselLength)).smul F.continuous

/-- Pointwise evaluation of `TauCeti.besselCut`. -/
@[simp]
theorem besselCut_apply [TopologicalSpace E] [SMul ℝ E] [ContinuousSMul ℝ E]
    (b : ℝ) (F : C(unitaryGroupOf (gradedGram X s (1 : 𝕜)), E))
    (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) :
    besselCut b F y =
      (1 - ramp (b ^ (6 * ((s + 1) / 2) + 2) / 2) (b ^ (6 * ((s + 1) / 2) + 2) / 2)
        (besselLength y)) • F y :=
  (rfl)

/-- `besselCut b F y` has `enorm` at most `‖F y‖ₑ`. -/
theorem eNorm_besselCut_le [TopologicalSpace E] [ENorm E] [SMul ℝ E] [ContinuousSMul ℝ E]
    [ENormSMulClass ℝ E] (b : ℝ) (F : C(unitaryGroupOf (gradedGram X s (1 : 𝕜)), E))
    (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) :
    ‖besselCut b F y‖ₑ ≤ ‖F y‖ₑ := by
  have hle1 : ‖1 - ramp (b ^ (6 * ((s + 1) / 2) + 2) / 2) (b ^ (6 * ((s + 1) / 2) + 2) / 2)
      (besselLength y)‖ₑ ≤ 1 := by
    have h0 : 0 ≤ 1 - ramp (b ^ (6 * ((s + 1) / 2) + 2) / 2) (b ^ (6 * ((s + 1) / 2) + 2) / 2)
        (besselLength y) := sub_nonneg.mpr (ramp_le_one _ _ _)
    have h1 : 1 - ramp (b ^ (6 * ((s + 1) / 2) + 2) / 2) (b ^ (6 * ((s + 1) / 2) + 2) / 2)
        (besselLength y) ≤ 1 := sub_le_self _ (ramp_nonneg _ _ _)
    rw [← eNorm_one (G := ℝ), eNorm_le_iff_norm_le, Real.norm_of_nonneg h0, norm_one]
    exact h1
  rw [besselCut_apply, eNorm_smul]
  simpa only [one_mul] using mul_le_mul_left hle1 ‖F y‖ₑ

/-- `besselCut b F y - F y` has `enorm` at most `‖F y‖ₑ`. -/
theorem eNorm_besselCut_sub_le [SeminormedAddCommGroup E] [MulAction ℝ E] [IsBoundedSMul ℝ E]
    (b : ℝ) (F : C(unitaryGroupOf (gradedGram X s (1 : 𝕜)), E))
    (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) :
    ‖besselCut b F y - F y‖ₑ ≤ ‖F y‖ₑ := by
  set r := ramp (b ^ (6 * ((s + 1) / 2) + 2) / 2) (b ^ (6 * ((s + 1) / 2) + 2) / 2)
    (besselLength y)
  rw [eNorm_le_iff_norm_le, besselCut_apply, ← dist_eq_norm]
  calc dist ((1 - r) • F y) (F y)
      = dist ((1 - r) • F y) ((1 : ℝ) • F y) := by rw [one_smul]
    _ ≤ dist (1 - r) 1 * dist (F y) 0 := dist_pair_smul (1 - r) 1 (F y)
    _ = dist (1 - r) 1 * ‖F y‖ := by rw [dist_zero_right]
    _ ≤ 1 * ‖F y‖ := by
        gcongr
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg (ramp_nonneg _ _ _)]
        exact ramp_le_one _ _ _
    _ = ‖F y‖ := one_mul _

/-- For `b ≠ 0`, where `besselCut b F y ≠ 0` the Bessel length is strictly less than
`b ^ (6 * ((s + 1) / 2) + 2)`. -/
theorem besselLength_lt_of_besselCut_ne_zero [Zero E] [SMulWithZero ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E]
    {b : ℝ} (hb : b ≠ 0) {F : C(unitaryGroupOf (gradedGram X s (1 : 𝕜)), E)}
    {y : unitaryGroupOf (gradedGram X s (1 : 𝕜))} (hy : besselCut b F y ≠ 0) :
    besselLength y < b ^ (6 * ((s + 1) / 2) + 2) := by
  have heven : Even (6 * ((s + 1) / 2) + 2) := ⟨3 * ((s + 1) / 2) + 1, by omega⟩
  have hpos : 0 < b ^ (6 * ((s + 1) / 2) + 2) / 2 := half_pos (heven.pow_pos hb)
  have hne : ramp (b ^ (6 * ((s + 1) / 2) + 2) / 2) (b ^ (6 * ((s + 1) / 2) + 2) / 2)
      (besselLength y) ≠ 1 := fun h1 ↦ hy (by rw [besselCut_apply, h1, sub_self, zero_smul])
  have hlt := not_le.mp ((ramp_eq_one_iff hpos).not.mp hne)
  linarith

/-- Where `besselCut b F y ≠ F y`, the Bessel length exceeds `b ^ (6 * ((s + 1) / 2) + 2) / 2`. -/
theorem lt_besselLength_of_besselCut_ne [MulAction ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E]
    {b : ℝ} {F : C(unitaryGroupOf (gradedGram X s (1 : 𝕜)), E)}
    {y : unitaryGroupOf (gradedGram X s (1 : 𝕜))} (hy : besselCut b F y ≠ F y) :
    b ^ (6 * ((s + 1) / 2) + 2) / 2 < besselLength y := by
  by_contra hle
  rw [not_lt] at hle
  have heven : Even (6 * ((s + 1) / 2) + 2) := ⟨3 * ((s + 1) / 2) + 1, by omega⟩
  exact hy (by
    rw [besselCut_apply, ramp_eq_zero (div_nonneg (heven.pow_nonneg b) zero_le_two) hle,
      sub_zero, one_smul])

/-- For `2 ≤ b`, wherever `besselCut b F y ≠ F y`, the scaled Bessel length is at least `b`. -/
theorem le_scaledBesselLength_of_besselCut_ne [MulAction ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E]
    {b : ℝ} (hb : 2 ≤ b) {F : C(unitaryGroupOf (gradedGram X s (1 : 𝕜)), E)}
    {y : unitaryGroupOf (gradedGram X s (1 : 𝕜))} (hy : besselCut b F y ≠ F y) :
    b ≤ scaledBesselLength y b :=
  le_scaledBesselLength_of_le_besselLength hb (lt_besselLength_of_besselCut_ne hy).le

/-! ### `L²` tail bounds from decay majorants -/

section TailBound

variable {S ι E' : Type*} [MulOneClass S] [ENorm E'] [SeminormedAddCommGroup E] [MulAction ℝ E]
  [IsBoundedSMul ℝ E] [MeasurableSpace (unitaryGroupOf (gradedGram X s (1 : 𝕜)))]
  {j : S →* unitaryGroupOf (gradedGram X s (1 : 𝕜))}
  {μq : Measure (unitaryGroupOf (gradedGram X s (1 : 𝕜)))}

/-- General `L²` tail bound for `besselCut b F - F`: from a decay majorant with weight
`scaledBesselLength · b ^ e` and bound `C`, when `2 ≤ b` and `‖F y‖ₑ ≤ ‖W t y‖ₑ`, the integral of
the squared norm of `besselCut b F - F` is at most `C / (b ^ e) ^ 2`. -/
theorem IsDecayMajorant.lintegral_sq_besselCut_sub_le_div {b : ℝ} {e : ℕ} {C a : ℝ≥0∞}
    {W : ι → unitaryGroupOf (gradedGram X s (1 : 𝕜)) → E'}
    {A : unitaryGroupOf (gradedGram X s (1 : 𝕜)) → ℝ≥0∞}
    (h : IsDecayMajorant j μq (fun y ↦ ENNReal.ofReal (scaledBesselLength y b ^ e)) C W A a)
    {t : ι} {F : C(unitaryGroupOf (gradedGram X s (1 : 𝕜)), E)} (hF : ∀ y, ‖F y‖ₑ ≤ ‖W t y‖ₑ)
    (hb : 2 ≤ b) :
    ∫⁻ y, ‖besselCut b F y - F y‖ₑ ^ 2 ∂μq ≤ C / ENNReal.ofReal (b ^ e) ^ 2 := by
  have hb0 : 0 < b := by linarith
  have hM0 : ENNReal.ofReal (b ^ e) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hb0 e)).ne'
  refine h.lintegral_sq_le_div_of_enorm_le t hM0
    (fun y ↦ (eNorm_besselCut_sub_le b F y).trans (hF y)) (fun y hy ↦ ?_)
  have hne : besselCut b F y ≠ F y := fun heq ↦ hy (by rw [heq, sub_self, eNorm_zero])
  exact ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ hb0.le (le_scaledBesselLength_of_besselCut_ne hb hne) e)

/-- Explicit `L²` tail bound for `besselCut b F - F`: from a decay majorant with weight
`scaledBesselLength · b ^ (3 * r ^ 3 * f)` and bound `b ^ (400 * r ^ 2) * D`, when
`‖F y‖ₑ ≤ ‖W t y‖ₑ`, `2 ≤ b`, `100 ≤ r`, and `1 ≤ f`, the integral of the squared norm of
`besselCut b F - F` is at most `b ^ (-2 * r ^ 3 * f) * D`. -/
theorem IsDecayMajorant.lintegral_sq_besselCut_sub_le {b : ℝ} {r f : ℕ} {D a : ℝ≥0∞}
    {W : ι → unitaryGroupOf (gradedGram X s (1 : 𝕜)) → E'}
    {A : unitaryGroupOf (gradedGram X s (1 : 𝕜)) → ℝ≥0∞}
    (h : IsDecayMajorant j μq
      (fun y ↦ ENNReal.ofReal (scaledBesselLength y b ^ (3 * r ^ 3 * f)))
      (ENNReal.ofReal (b ^ (400 * r ^ 2)) * D) W A a)
    {t : ι} {F : C(unitaryGroupOf (gradedGram X s (1 : 𝕜)), E)} (hF : ∀ y, ‖F y‖ₑ ≤ ‖W t y‖ₑ)
    (hb : 2 ≤ b) (hr : 100 ≤ r) (hf : 1 ≤ f) :
    ∫⁻ y, ‖besselCut b F y - F y‖ₑ ^ 2 ∂μq ≤
      ENNReal.ofReal (b⁻¹ ^ (r ^ 3 * f)) ^ 2 * D := by
  have hb0 : 0 < b := by linarith
  have hexp : 400 * r ^ 2 + 2 * (r ^ 3 * f) ≤ 2 * (3 * r ^ 3 * f) := by
    have hr3 : 100 * r ^ 2 ≤ r ^ 3 := by nlinarith
    have h100 : 100 * r ^ 2 ≤ r ^ 3 * f := hr3.trans (Nat.le_mul_of_pos_right _ (by omega))
    have h3 : 3 * r ^ 3 * f = 3 * (r ^ 3 * f) := mul_assoc 3 (r ^ 3) f
    omega
  have hreal : b ^ (400 * r ^ 2) ≤ (b ^ (3 * r ^ 3 * f)) ^ 2 * (b⁻¹ ^ (r ^ 3 * f)) ^ 2 := by
    have hpow : b ^ (400 * r ^ 2) * (b ^ (r ^ 3 * f)) ^ 2 ≤ (b ^ (3 * r ^ 3 * f)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm (r ^ 3 * f) 2, mul_comm (3 * r ^ 3 * f) 2]
      exact pow_le_pow_right₀ (by linarith) hexp
    rw [inv_pow, inv_pow]
    exact (le_mul_inv_iff₀ (by positivity)).2 hpow
  refine (h.lintegral_sq_besselCut_sub_le_div hF hb).trans (ENNReal.div_le_of_le_mul ?_)
  calc ENNReal.ofReal (b ^ (400 * r ^ 2)) * D
      ≤ ENNReal.ofReal ((b ^ (3 * r ^ 3 * f)) ^ 2 * (b⁻¹ ^ (r ^ 3 * f)) ^ 2) * D := by
        gcongr
    _ = ENNReal.ofReal (b⁻¹ ^ (r ^ 3 * f)) ^ 2 * D * ENNReal.ofReal (b ^ (3 * r ^ 3 * f)) ^ 2 := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (pow_nonneg hb0.le _),
          ENNReal.ofReal_pow (pow_nonneg (inv_nonneg.mpr hb0.le) _),
          mul_comm (ENNReal.ofReal (b ^ (3 * r ^ 3 * f)) ^ 2), mul_right_comm]

end TailBound

end Cut

end TauCeti
