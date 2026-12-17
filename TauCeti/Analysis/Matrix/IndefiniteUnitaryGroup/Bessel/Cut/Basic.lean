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
# Piecewise-linear cutoff in the coset length and `L²` tail bound

Let `H` be a subgroup of a unitary group `unitaryGroupOf J`. For a continuous function `F` on the
group and a radius `R`, the cut `H.rightCosetCut R F` multiplies `F y` by
`1 - ramp (R / 2) (R / 2) (ℓ y)`, where `ℓ = H.rightCosetLength` and `TauCeti.ramp` is the
piecewise-linear ramp on `[0, 1]`. For `0 < R` this factor equals `max 0 (min 1 (2 - 2 * ℓ y / R))`.

For `0 < R`, the cut vanishes where `R ≤ ℓ y`; for `0 ≤ R`, it agrees with `F` where
`ℓ y ≤ R / 2`. At the radius `R = s * b ^ 2` with `0 < s` and `2 ≤ b`, the length at scale `s` is
therefore at least `b` wherever the cut differs from `F`. Combining this with a decay majorant
(`TauCeti.IsDecayMajorant`) yields an explicit `L²` bound for the difference.

The Bessel cut `W♭` of the source is the case of the Bessel subgroup, with `s = b ^ (6 n)`.

## Main definitions

* `Subgroup.rightCosetCut H R F`: the continuous cut
  `y ↦ (1 - ramp (R / 2) (R / 2) (H.rightCosetLength y)) • F y`.

## Main results

* `Subgroup.eNorm_rightCosetCut_le`, `Subgroup.eNorm_rightCosetCut_sub_le`: pointwise `enorm`
  bounds.
* `Subgroup.rightCosetCut_eq_zero`, `Subgroup.rightCosetCut_eq_self`: where the cut vanishes, and
  where it agrees with `F`.
* `TauCeti.IsDecayMajorant.lintegral_sq_rightCosetCut_sub_le_div`,
  `TauCeti.IsDecayMajorant.lintegral_sq_rightCosetCut_sub_le`: general and explicit `L²` tail
  bounds.

## Provenance

Adapted from `New.besselCut`, `New.enorm_besselCut_le`, `New.enorm_besselCut_sub_le`,
`New.inCut_of_besselCut_ne_zero`, `New.lt_besselLength_of_besselCut_ne`, and
`New.IsDecayMajorant.lintegral_sq_besselCut_sub_le` in
`grh/src/New/Spanning/Bessel/CutTailBound.lean` of [lsernau/grh-lean][short-proof] (commit
`72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/CutTailBound.lean
-/

public section

open Matrix MeasureTheory TauCeti
open scoped ENNReal

variable {𝕜 n E : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {J : Matrix n n 𝕜}

namespace Subgroup

variable (H : Subgroup (unitaryGroupOf J))

/-- The cut of a continuous function `F` on `unitaryGroupOf J` at radius `R` in the right coset
length of `H`: `F y` multiplied by `1 - ramp (R / 2) (R / 2) (H.rightCosetLength y)`. For `0 < R`
this factor is `1` for `H.rightCosetLength y ≤ R / 2`, `0` for `R ≤ H.rightCosetLength y`, and
linear in between. -/
noncomputable def rightCosetCut [TopologicalSpace E] [SMul ℝ E] [ContinuousSMul ℝ E]
    (R : ℝ) (F : C(unitaryGroupOf J, E)) : C(unitaryGroupOf J, E) where
  toFun y := (1 - ramp (R / 2) (R / 2) (H.rightCosetLength y)) • F y
  continuous_toFun :=
    (continuous_const.sub ((continuous_ramp _ _).comp H.continuous_rightCosetLength)).smul
      F.continuous

/-- Pointwise evaluation of `Subgroup.rightCosetCut`. -/
@[simp]
theorem rightCosetCut_apply [TopologicalSpace E] [SMul ℝ E] [ContinuousSMul ℝ E]
    (R : ℝ) (F : C(unitaryGroupOf J, E)) (y : unitaryGroupOf J) :
    H.rightCosetCut R F y = (1 - ramp (R / 2) (R / 2) (H.rightCosetLength y)) • F y :=
  (rfl)

/-- The cut has `enorm` at most `‖F y‖ₑ`. -/
theorem eNorm_rightCosetCut_le [TopologicalSpace E] [ENorm E] [SMul ℝ E] [ContinuousSMul ℝ E]
    [ENormSMulClass ℝ E] (R : ℝ) (F : C(unitaryGroupOf J, E)) (y : unitaryGroupOf J) :
    ‖H.rightCosetCut R F y‖ₑ ≤ ‖F y‖ₑ := by
  have hle1 : ‖1 - ramp (R / 2) (R / 2) (H.rightCosetLength y)‖ₑ ≤ 1 := by
    rw [← eNorm_one (G := ℝ), eNorm_le_iff_norm_le,
      Real.norm_of_nonneg (sub_nonneg.mpr (ramp_le_one _ _ _)), norm_one]
    exact sub_le_self _ (ramp_nonneg _ _ _)
  rw [rightCosetCut_apply, eNorm_smul]
  simpa only [one_mul] using mul_le_mul_left hle1 ‖F y‖ₑ

/-- The difference of the cut and `F` has `enorm` at most `‖F y‖ₑ`. -/
theorem eNorm_rightCosetCut_sub_le [SeminormedAddCommGroup E] [MulAction ℝ E] [IsBoundedSMul ℝ E]
    (R : ℝ) (F : C(unitaryGroupOf J, E)) (y : unitaryGroupOf J) :
    ‖H.rightCosetCut R F y - F y‖ₑ ≤ ‖F y‖ₑ := by
  set r := ramp (R / 2) (R / 2) (H.rightCosetLength y)
  rw [eNorm_le_iff_norm_le, rightCosetCut_apply, ← dist_eq_norm]
  calc dist ((1 - r) • F y) (F y)
      = dist ((1 - r) • F y) ((1 : ℝ) • F y) := by rw [one_smul]
    _ ≤ dist (1 - r) 1 * dist (F y) 0 := dist_pair_smul (1 - r) 1 (F y)
    _ = dist (1 - r) 1 * ‖F y‖ := by rw [dist_zero_right]
    _ ≤ 1 * ‖F y‖ := by
        gcongr
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg (ramp_nonneg _ _ _)]
        exact ramp_le_one _ _ _
    _ = ‖F y‖ := one_mul _

/-- For `0 < R`, the cut vanishes where the length is at least `R`. -/
theorem rightCosetCut_eq_zero [Zero E] [SMulWithZero ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] {R : ℝ} (hR : 0 < R) (F : C(unitaryGroupOf J, E)) {y : unitaryGroupOf J}
    (hy : R ≤ H.rightCosetLength y) : H.rightCosetCut R F y = 0 := by
  rw [rightCosetCut_apply, ramp_eq_one (half_pos hR) (by linarith), sub_self, zero_smul]

/-- For `0 ≤ R`, the cut agrees with `F` where the length is at most `R / 2`. -/
theorem rightCosetCut_eq_self [MulAction ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (F : C(unitaryGroupOf J, E)) {y : unitaryGroupOf J}
    (hy : H.rightCosetLength y ≤ R / 2) : H.rightCosetCut R F y = F y := by
  rw [rightCosetCut_apply, ramp_eq_zero (by positivity) hy, sub_zero, one_smul]

end Subgroup

/-! ### `L²` tail bounds from decay majorants -/

namespace TauCeti.IsDecayMajorant

variable {H : Subgroup (unitaryGroupOf J)} {S ι E' : Type*} [MulOneClass S] [ENorm E']
  [SeminormedAddCommGroup E] [MulAction ℝ E] [IsBoundedSMul ℝ E]
  [MeasurableSpace (unitaryGroupOf J)] {j : S →* unitaryGroupOf J} {μq : Measure (unitaryGroupOf J)}

/-- General `L²` tail bound for the cut at radius `s * b ^ 2`: from a decay majorant for the `e`-th
power of the length at scale `s`, with bound `C`, when `0 < s`, `2 ≤ b` and
`‖F y‖ₑ ≤ ‖W t y‖ₑ`, the integral of the squared norm of the difference is at most
`C / (b ^ e) ^ 2`. -/
theorem lintegral_sq_rightCosetCut_sub_le_div {b s : ℝ} {e : ℕ} {C a : ℝ≥0∞}
    {W : ι → unitaryGroupOf J → E'} {A : unitaryGroupOf J → ℝ≥0∞}
    (h : IsDecayMajorant j μq (fun y ↦ ENNReal.ofReal (H.scaledRightCosetLength s y ^ e)) C W A a)
    {t : ι} {F : C(unitaryGroupOf J, E)} (hF : ∀ y, ‖F y‖ₑ ≤ ‖W t y‖ₑ) (hb : 2 ≤ b) (hs : 0 < s) :
    ∫⁻ y, ‖H.rightCosetCut (s * b ^ 2) F y - F y‖ₑ ^ 2 ∂μq ≤ C / ENNReal.ofReal (b ^ e) ^ 2 := by
  have hb0 : 0 < b := by linarith
  refine h.lintegral_sq_le_div_of_enorm_le t (ENNReal.ofReal_pos.mpr (pow_pos hb0 e)).ne'
    (fun y ↦ (H.eNorm_rightCosetCut_sub_le _ F y).trans (hF y)) (fun y hy ↦ ?_)
  refine ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ hb0.le (H.le_scaledRightCosetLength hb hs (le_of_not_ge fun hle ↦ hy ?_)) e)
  rw [H.rightCosetCut_eq_self (by positivity) F hle, sub_self, eNorm_zero]

/-- Explicit `L²` tail bound for the cut at radius `s * b ^ 2`: from a decay majorant for the power
`3 * r ^ 3 * f` of the length at scale `s`, with bound `b ^ (400 * r ^ 2) * D`, when
`‖F y‖ₑ ≤ ‖W t y‖ₑ`, `0 < s`, `2 ≤ b`, `100 ≤ r`, and `1 ≤ f`, the integral of the squared norm of
the difference is at most `b ^ (-2 * r ^ 3 * f) * D`. -/
theorem lintegral_sq_rightCosetCut_sub_le {b s : ℝ} {r f : ℕ} {D a : ℝ≥0∞}
    {W : ι → unitaryGroupOf J → E'} {A : unitaryGroupOf J → ℝ≥0∞}
    (h : IsDecayMajorant j μq
      (fun y ↦ ENNReal.ofReal (H.scaledRightCosetLength s y ^ (3 * r ^ 3 * f)))
      (ENNReal.ofReal (b ^ (400 * r ^ 2)) * D) W A a)
    {t : ι} {F : C(unitaryGroupOf J, E)} (hF : ∀ y, ‖F y‖ₑ ≤ ‖W t y‖ₑ)
    (hb : 2 ≤ b) (hs : 0 < s) (hr : 100 ≤ r) (hf : 1 ≤ f) :
    ∫⁻ y, ‖H.rightCosetCut (s * b ^ 2) F y - F y‖ₑ ^ 2 ∂μq ≤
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
  refine (h.lintegral_sq_rightCosetCut_sub_le_div hF hb hs).trans (ENNReal.div_le_of_le_mul ?_)
  calc ENNReal.ofReal (b ^ (400 * r ^ 2)) * D
      ≤ ENNReal.ofReal ((b ^ (3 * r ^ 3 * f)) ^ 2 * (b⁻¹ ^ (r ^ 3 * f)) ^ 2) * D := by
        gcongr
    _ = ENNReal.ofReal (b⁻¹ ^ (r ^ 3 * f)) ^ 2 * D * ENNReal.ofReal (b ^ (3 * r ^ 3 * f)) ^ 2 := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (pow_nonneg hb0.le _),
          ENNReal.ofReal_pow (pow_nonneg (inv_nonneg.mpr hb0.le) _),
          mul_comm (ENNReal.ofReal (b ^ (3 * r ^ 3 * f)) ^ 2), mul_right_comm]

end TauCeti.IsDecayMajorant
