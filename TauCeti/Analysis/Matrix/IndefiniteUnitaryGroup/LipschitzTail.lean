/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Ball-measure and inverse-norm tail bounds from Lipschitz matrix coefficients

Let `J : Matrix n n 𝕜` be a unitary matrix (`J ∈ unitary (Matrix n n 𝕜)`), `ν` a left- or
right-invariant measure on a measurable group `S`, and `j : S →* unitaryGroupOf J` a homomorphism.
Suppose `f : unitaryGroupOf J → E` is a function into a seminormed group satisfying `1 ≤ ‖f 1‖`
and a Lipschitz estimate `‖f g - f 1‖ ≤ M * ‖g - 1‖` at the identity (`0 ≤ M`), with
`s ↦ ‖f (j s)‖ ^ 2` integrable against `ν`. On the ball `{s | ‖j s - 1‖ ≤ (2 * M)⁻¹}` we have
`2⁻¹ ≤ ‖f (j s)‖`, so `1 ≤ 4 * ‖f (j s)‖ ^ 2` and the measure of this small ball is bounded by
`∫ s, 4 * ‖f (j s)‖ ^ 2 ∂ν`.

Combining this with the polynomial covering bound
`Matrix.unitaryGroupOf.measure_setOf_norm_mul_le_le` (and its right-invariant counterpart) yields:

* `Matrix.unitaryGroupOf.measureSetOfNormSubOneLeIntegralSq`: for any measure `ν` and map
  `j : S → unitaryGroupOf J`, `ν {s | ‖j s - 1‖ ≤ (2 * M)⁻¹} ≤ ∫ s, 4 * ‖f (j s)‖ ^ 2 ∂ν`.
* `Matrix.unitaryGroupOf.measureSetOfNormLeMulIntegralSq` and
  `Matrix.unitaryGroupOf.measureSetOfNormLeMulIntegralSqOfIsMulRightInvariant`: for every
  `R : ℝ`, `ν {s | ‖j s‖ ≤ R} ≤ (1 + 4 * M * R ^ 2) ^ d * ∫ s, 4 * ‖f (j s)‖ ^ 2 ∂ν`, where
  `d = Module.finrank ℝ (Matrix n n 𝕜)`.
* `Matrix.unitaryGroupOf.integralInvIntegralSqMulDivNormPowLe` and
  `Matrix.unitaryGroupOf.integralInvIntegralSqMulDivNormPowLeOfIsMulRightInvariant`: for
  every integer `c > 2 * d`, multiplying `(2 / ‖j s‖) ^ c` by the formal degree
  `(∫ t, ‖f (j t)‖ ^ 2 ∂ν)⁻¹` cancels the `L²` norm of `f ∘ j`, yielding the uniform tail bound
  `∫ s, (∫ t, ‖f (j t)‖ ^ 2 ∂ν)⁻¹ * (2 / ‖j s‖) ^ c ∂ν ≤`
  `4 * 2 ^ c * (3 * (1 + 16 * M)) ^ d * (c / (c - 2 * d))`.

## Provenance

Adapted from `New.half_le_norm_dsCoeff`, `New.measure_ball_le_integral_dsCoeff`, and
`New.integral_formalDegree_mul_two_div_norm_pow_le` in
`grh/src/Lib/DiscreteSeries/FlenstedJensen/SquareIntegrability.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from holomorphic discrete series matrix
coefficients `l.dsCoeff` on `USign ε` over `ℂ` with `c > 8 n²` to arbitrary Lipschitz functions
`f : unitaryGroupOf J → E` on `unitaryGroupOf J` over `𝕜 ∈ {ℝ, ℂ}`, left- or right-invariant
measures, and every integer `c > 2 * finrank ℝ (Matrix n n 𝕜)`.
-/

public section

open MeasureTheory Module

open scoped ENNReal Matrix.Norms.L2Operator

namespace Matrix.unitaryGroupOf

section SmallBall

variable {𝕜 n S E : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  [MeasurableSpace S] [SeminormedAddCommGroup E] {J : Matrix n n 𝕜}

/-- **Small-ball measure bound from a Lipschitz estimate at `1`.** If `f : unitaryGroupOf J → E`
satisfies `1 ≤ ‖f 1‖` and `‖f g - f 1‖ ≤ M * ‖g - 1‖`, then `2⁻¹ ≤ ‖f g‖` on the ball
`‖g - 1‖ ≤ (2 * M)⁻¹`, so `ν {s | ‖j s - 1‖ ≤ (2 * M)⁻¹} ≤ ∫ s, 4 * ‖f (j s)‖ ^ 2 ∂ν` whenever
`s ↦ ‖f (j s)‖ ^ 2` is `ν`-integrable. -/
theorem measureSetOfNormSubOneLeIntegralSq (ν : Measure S) (j : S → unitaryGroupOf J)
    {f : unitaryGroupOf J → E} {M : ℝ} (hf1 : 1 ≤ ‖f 1‖)
    (hlip : ∀ g : unitaryGroupOf J, ‖f g - f 1‖ ≤ M * ‖((g : GL n 𝕜) : Matrix n n 𝕜) - 1‖)
    (hint : Integrable (fun s : S ↦ ‖f (j s)‖ ^ 2) ν) :
    ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ (2 * M)⁻¹} ≤
      ENNReal.ofReal (∫ s : S, 4 * ‖f (j s)‖ ^ 2 ∂ν) := by
  refine (hint.const_mul 4).measure_le_integral (.of_forall fun s ↦ by positivity) fun s hs ↦ ?_
  have hsub : ‖f (j s) - f 1‖ ≤ 2⁻¹ := by
    rcases lt_trichotomy M 0 with hneg | rfl | hpos
    · exfalso
      simp only [Set.mem_ofPred_eq] at hs
      have h1 : (2 * M)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
      have h2 : 0 ≤ ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ := norm_nonneg _
      linarith
    · simpa only [zero_mul] using (hlip (j s)).trans (by norm_num)
    · exact (hlip (j s)).trans <| (mul_le_mul_of_nonneg_left hs hpos.le).trans_eq (by field_simp)
  have hhalf : (2 : ℝ)⁻¹ ≤ ‖f (j s)‖ := by
    have htri : ‖f 1‖ - ‖f (j s)‖ ≤ ‖f (j s) - f 1‖ := by
      simpa only [norm_sub_rev (f 1) (f (j s))] using norm_sub_norm_le (f 1) (f (j s))
    linarith
  nlinarith

/-- Deduce the formal-degree-weighted inverse-norm tail bound from a radius-`2` ball bound and an
unweighted inverse-norm integral bound. -/
theorem integralInvIntegralSqMulDivNormPowLeOfBounds
    (ν : Measure S) (j : S → unitaryGroupOf J) {f : unitaryGroupOf J → E} {M : ℝ} (hM : 0 ≤ M)
    {c : ℕ} (hc : 2 * finrank ℝ (Matrix n n 𝕜) < c)
    (hball : ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ 2} ≤
      ENNReal.ofReal ((1 + 4 * M * (2 : ℝ) ^ 2) ^ finrank ℝ (Matrix n n 𝕜)) *
        ENNReal.ofReal (∫ s : S, 4 * ‖f (j s)‖ ^ 2 ∂ν))
    (hdiv : ∫ s : S, (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c ∂ν ≤
      2 ^ c * (3 ^ finrank ℝ (Matrix n n 𝕜) * c / (c - 2 * finrank ℝ (Matrix n n 𝕜))) *
        ν.real {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1}) :
    ∫ s : S, (∫ t : S, ‖f (j t)‖ ^ 2 ∂ν)⁻¹ *
        (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c ∂ν ≤
      4 * 2 ^ c * (3 * (1 + 16 * M)) ^ finrank ℝ (Matrix n n 𝕜) *
        ((c : ℝ) / (c - 2 * finrank ℝ (Matrix n n 𝕜))) := by
  let d := finrank ℝ (Matrix n n 𝕜)
  have hc' : (0 : ℝ) < (c : ℝ) - 2 * d := by
    have : 2 * (d : ℝ) < c := by exact_mod_cast hc
    linarith
  rw [integral_const_mul]
  rcases eq_or_lt_of_le (integral_nonneg fun s : S ↦ sq_nonneg ‖f (j s)‖) with hzero | hpos
  · rw [← hzero, _root_.inv_zero, zero_mul]
    positivity
  -- The unit ball around 1 sits inside the radius-2 ball.
  have hsub : {s : S | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ⊆
      {s : S | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ 2} := by
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs ⊢
    have htri : ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤
        ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ + ‖(1 : Matrix n n 𝕜)‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le ((((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1) 1
    have h1 : ‖(1 : Matrix n n 𝕜)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    linarith
  -- Convert the assumed radius-2 ball bound into a real-valued bound on the unit ball.
  have hreal : ν.real {s : S | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≤
      (1 + 16 * M) ^ d * (4 * ∫ s : S, ‖f (j s)‖ ^ 2 ∂ν) := by
    rw [measureReal_def]
    have hfin : ENNReal.ofReal ((1 + 4 * M * (2 : ℝ) ^ 2) ^ d) *
        ENNReal.ofReal (∫ s : S, 4 * ‖f (j s)‖ ^ 2 ∂ν) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hto := ENNReal.toReal_mono hfin ((measure_mono hsub).trans hball)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by rw [integral_const_mul]; positivity), integral_const_mul] at hto
    simpa only [show 1 + 4 * M * (2 : ℝ) ^ 2 = 1 + 16 * M by ring] using hto
  -- Cancel the squared-norm integral against its reciprocal via hdiv and hreal.
  calc (∫ t : S, ‖f (j t)‖ ^ 2 ∂ν)⁻¹ *
        ∫ s : S, (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c ∂ν
    _ ≤ (∫ t : S, ‖f (j t)‖ ^ 2 ∂ν)⁻¹ *
        (2 ^ c * (3 ^ d * c / (c - 2 * d)) *
          ((1 + 16 * M) ^ d * (4 * ∫ s : S, ‖f (j s)‖ ^ 2 ∂ν))) := by
        gcongr
        exact hdiv.trans (mul_le_mul_of_nonneg_left hreal (by positivity))
    _ = 4 * 2 ^ c * (3 * (1 + 16 * M)) ^ d * ((c : ℝ) / (c - 2 * d)) := by
        rw [mul_pow]
        field_simp [hpos.ne', hc'.ne']

/-- **Ball-measure bound from a Lipschitz matrix coefficient and a covering bound.** If
`f : unitaryGroupOf J → E` satisfies `1 ≤ ‖f 1‖` and `‖f g - f 1‖ ≤ M * ‖g - 1‖` (`0 ≤ M`) and
`s ↦ ‖f (j s)‖ ^ 2` is `ν`-integrable, then any covering bound of the radius-`R` ball by the
`(2 * M)⁻¹`-ball around `1` (with factor `(1 + 2 * R ^ 2 / (2 * M)⁻¹) ^ d`) upgrades, via the
small-ball bound `measureSetOfNormSubOneLeIntegralSq`, to the integral bound with factor
`(1 + 4 * M * R ^ 2) ^ d`. The covering bound is only required when `0 < (2 * M)⁻¹`. -/
theorem measureSetOfNormLeMulIntegralSqOfCoverBound (ν : Measure S) (j : S → unitaryGroupOf J)
    {f : unitaryGroupOf J → E} {M : ℝ} (hM : 0 ≤ M) (hf1 : 1 ≤ ‖f 1‖)
    (hlip : ∀ g : unitaryGroupOf J, ‖f g - f 1‖ ≤ M * ‖((g : GL n 𝕜) : Matrix n n 𝕜) - 1‖)
    (hint : Integrable (fun s : S ↦ ‖f (j s)‖ ^ 2) ν)
    (hcov : ∀ R : ℝ, 0 < (2 * M)⁻¹ →
      ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ R} ≤
        ENNReal.ofReal ((1 + 2 * R ^ 2 / (2 * M)⁻¹) ^ finrank ℝ (Matrix n n 𝕜)) *
          ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ (2 * M)⁻¹})
    (R : ℝ) :
    ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ R} ≤
      ENNReal.ofReal ((1 + 4 * M * R ^ 2) ^ finrank ℝ (Matrix n n 𝕜)) *
        ENNReal.ofReal (∫ s : S, 4 * ‖f (j s)‖ ^ 2 ∂ν) := by
  rcases hM.eq_or_lt with rfl | hMpos
  · simp only [mul_zero, zero_mul, add_zero, one_pow, ENNReal.ofReal_one, one_mul]
    refine (hint.const_mul 4).measure_le_integral (.of_forall fun s ↦ by positivity) fun s _ ↦ ?_
    have hsub : ‖f (j s) - f 1‖ ≤ 0 := by simpa only [zero_mul] using hlip (j s)
    have h1 : 1 ≤ ‖f (j s)‖ := by
      have htri : ‖f 1‖ - ‖f (j s)‖ ≤ ‖f (j s) - f 1‖ := by
        simpa only [norm_sub_rev (f 1) (f (j s))] using norm_sub_norm_le (f 1) (f (j s))
      linarith
    nlinarith
  · have h := hcov R (inv_pos.2 (by positivity : 0 < 2 * M))
    rw [show 1 + 2 * R ^ 2 / (2 * M)⁻¹ = 1 + 4 * M * R ^ 2 by rw [div_inv_eq_mul]; ring] at h
    exact h.trans (mul_le_mul_right
      (measureSetOfNormSubOneLeIntegralSq ν j hf1 hlip hint) _)


end SmallBall

section InvariantBounds

variable {𝕜 n S E : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  [Group S] [MeasurableSpace S] [MeasurableMul S] [SeminormedAddCommGroup E]
  {J : Matrix n n 𝕜}

/-- **Ball-measure bound from a Lipschitz matrix coefficient (left-invariant).** Let `J` be a
unitary matrix, `ν` a left-invariant measure on `S`, and `j : S →* unitaryGroupOf J`. If
`f : unitaryGroupOf J → E` satisfies `1 ≤ ‖f 1‖` and `‖f g - f 1‖ ≤ M * ‖g - 1‖` (`0 ≤ M`) and
`s ↦ ‖f (j s)‖ ^ 2` is `ν`-integrable, then for every `R : ℝ`,
`ν {s | ‖j s‖ ≤ R} ≤ (1 + 4 * M * R ^ 2) ^ d * ∫ s, 4 * ‖f (j s)‖ ^ 2 ∂ν`, where
`d = finrank ℝ (Matrix n n 𝕜)`. -/
theorem measureSetOfNormLeMulIntegralSq (ν : Measure S) [ν.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J)
    {f : unitaryGroupOf J → E} {M : ℝ} (hM : 0 ≤ M) (hf1 : 1 ≤ ‖f 1‖)
    (hlip : ∀ g : unitaryGroupOf J, ‖f g - f 1‖ ≤ M * ‖((g : GL n 𝕜) : Matrix n n 𝕜) - 1‖)
    (hint : Integrable (fun s : S ↦ ‖f (j s)‖ ^ 2) ν) (R : ℝ) :
    ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ R} ≤
      ENNReal.ofReal ((1 + 4 * M * R ^ 2) ^ finrank ℝ (Matrix n n 𝕜)) *
        ENNReal.ofReal (∫ s : S, 4 * ‖f (j s)‖ ^ 2 ∂ν) := by
  refine measureSetOfNormLeMulIntegralSqOfCoverBound ν j hM hf1 hlip hint (fun R hε ↦ ?_) R
  have hcov := measure_setOf_norm_mul_le_le ν hJ j 1 (R := R) hε
  simpa only [one_mul] using hcov

/-- **Ball-measure bound from a Lipschitz matrix coefficient (right-invariant).** Right-invariant
counterpart of `Matrix.unitaryGroupOf.measureSetOfNormLeMulIntegralSq`. -/
theorem measureSetOfNormLeMulIntegralSqOfIsMulRightInvariant
    (ν : Measure S) [ν.IsMulRightInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J)
    {f : unitaryGroupOf J → E} {M : ℝ} (hM : 0 ≤ M) (hf1 : 1 ≤ ‖f 1‖)
    (hlip : ∀ g : unitaryGroupOf J, ‖f g - f 1‖ ≤ M * ‖((g : GL n 𝕜) : Matrix n n 𝕜) - 1‖)
    (hint : Integrable (fun s : S ↦ ‖f (j s)‖ ^ 2) ν) (R : ℝ) :
    ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ R} ≤
      ENNReal.ofReal ((1 + 4 * M * R ^ 2) ^ finrank ℝ (Matrix n n 𝕜)) *
        ENNReal.ofReal (∫ s : S, 4 * ‖f (j s)‖ ^ 2 ∂ν) := by
  refine measureSetOfNormLeMulIntegralSqOfCoverBound ν j hM hf1 hlip hint (fun R hε ↦ ?_) R
  have hcov := measure_setOf_norm_mul_le_le_of_isMulRightInvariant ν hJ j 1 (R := R) hε
  simpa only [mul_one] using hcov

/-- **Formal-degree-weighted inverse-norm tail bound (left-invariant).** Let `J` be a unitary
matrix, `ν` a left-invariant measure on `S`, `j : S →* unitaryGroupOf J`, and
`f : unitaryGroupOf J → E` satisfy `1 ≤ ‖f 1‖` and `‖f g - f 1‖ ≤ M * ‖g - 1‖` (`0 ≤ M`) with
`s ↦ ‖f (j s)‖ ^ 2` integrable. Then for every integer `c > 2 * finrank ℝ (Matrix n n 𝕜)`,
`∫ s, (∫ t, ‖f (j t)‖ ^ 2 ∂ν)⁻¹ * (2 / ‖j s‖) ^ c ∂ν ≤`
`4 * 2 ^ c * (3 * (1 + 16 * M)) ^ d * (c / (c - 2 * d))`. -/
theorem integralInvIntegralSqMulDivNormPowLe (ν : Measure S) [ν.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J)
    {f : unitaryGroupOf J → E} {M : ℝ} (hM : 0 ≤ M) (hf1 : 1 ≤ ‖f 1‖)
    (hlip : ∀ g : unitaryGroupOf J, ‖f g - f 1‖ ≤ M * ‖((g : GL n 𝕜) : Matrix n n 𝕜) - 1‖)
    (hint : Integrable (fun s : S ↦ ‖f (j s)‖ ^ 2) ν)
    {c : ℕ} (hc : 2 * finrank ℝ (Matrix n n 𝕜) < c) :
    ∫ s : S, (∫ t : S, ‖f (j t)‖ ^ 2 ∂ν)⁻¹ *
        (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c ∂ν ≤
      4 * 2 ^ c * (3 * (1 + 16 * M)) ^ finrank ℝ (Matrix n n 𝕜) *
        ((c : ℝ) / (c - 2 * finrank ℝ (Matrix n n 𝕜))) :=
  integralInvIntegralSqMulDivNormPowLeOfBounds ν j hM hc
    (measureSetOfNormLeMulIntegralSq ν hJ j hM hf1 hlip hint 2)
    (integral_div_norm_pow_le ν hJ j hc)

/-- **Formal-degree-weighted inverse-norm tail bound (right-invariant).** Right-invariant
counterpart of `Matrix.unitaryGroupOf.integralInvIntegralSqMulDivNormPowLe`. -/
theorem integralInvIntegralSqMulDivNormPowLeOfIsMulRightInvariant
    (ν : Measure S) [ν.IsMulRightInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J)
    {f : unitaryGroupOf J → E} {M : ℝ} (hM : 0 ≤ M) (hf1 : 1 ≤ ‖f 1‖)
    (hlip : ∀ g : unitaryGroupOf J, ‖f g - f 1‖ ≤ M * ‖((g : GL n 𝕜) : Matrix n n 𝕜) - 1‖)
    (hint : Integrable (fun s : S ↦ ‖f (j s)‖ ^ 2) ν)
    {c : ℕ} (hc : 2 * finrank ℝ (Matrix n n 𝕜) < c) :
    ∫ s : S, (∫ t : S, ‖f (j t)‖ ^ 2 ∂ν)⁻¹ *
        (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c ∂ν ≤
      4 * 2 ^ c * (3 * (1 + 16 * M)) ^ finrank ℝ (Matrix n n 𝕜) *
        ((c : ℝ) / (c - 2 * finrank ℝ (Matrix n n 𝕜))) :=
  integralInvIntegralSqMulDivNormPowLeOfBounds ν j hM hc
    (measureSetOfNormLeMulIntegralSqOfIsMulRightInvariant ν hJ j hM hf1 hlip hint 2)
    (integral_div_norm_pow_le_of_isMulRightInvariant ν hJ j hc)

end InvariantBounds

end Matrix.unitaryGroupOf
