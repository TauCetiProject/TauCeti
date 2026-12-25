/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Integral.Bochner.Markov

/-!
# Ball-measure and inverse-norm tail bounds from functions Lipschitz at the identity

Let `J : Matrix n n 𝕜` be a unitary matrix (`J ∈ unitary (Matrix n n 𝕜)`), `ν` a left- or
right-invariant measure on a measurable group `S`, and `j : S →* unitaryGroupOf J` a homomorphism.
Suppose `f : unitaryGroupOf J → E` is a function into a seminormed group satisfying `1 ≤ ‖f 1‖`
and a Lipschitz estimate `‖f g - f 1‖ ≤ M * ‖g - 1‖` at the identity; the motivating case is a
matrix coefficient of a representation. On the ball `{s | ‖j s - 1‖ ≤ (2 * M)⁻¹}` we have
`2⁻¹ ≤ ‖f (j s)‖`, so `1 ≤ 4 * ‖f (j s)‖ ^ 2` and the measure of this small ball is bounded by
`∫ s, 4 * ‖f (j s)‖ ^ 2 ∂ν` when `s ↦ ‖f (j s)‖ ^ 2` is integrable.

Combining this with the polynomial covering bound
`Matrix.unitaryGroupOf.measure_setOf_norm_mul_le_le` (and its right-invariant counterpart) yields:

* `Matrix.unitaryGroupOf.measure_setOf_norm_sub_one_le_le_integral_norm_sq`: for any measure
  `ν` and map `j : S → unitaryGroupOf J`,
  `ν {s | ‖j s - 1‖ ≤ (2 * M)⁻¹} ≤ ∫ s, 4 * ‖f (j s)‖ ^ 2 ∂ν`.
* `Matrix.unitaryGroupOf.measure_setOf_norm_le_le_mul_integral_norm_sq` and
  `Matrix.unitaryGroupOf.measure_setOf_norm_le_le_mul_integral_norm_sq_of_isMulRightInvariant`:
  for every `R : ℝ`, `ν {s | ‖j s‖ ≤ R} ≤ (1 + 4 * M * R ^ 2) ^ d * ∫ s, 4 * ‖f (j s)‖ ^ 2 ∂ν`,
  where `d = Module.finrank ℝ (Matrix n n 𝕜)`.
* `Matrix.unitaryGroupOf.integral_inv_integral_norm_sq_mul_div_norm_pow_le` and
  `Matrix.unitaryGroupOf.integral_inv_integral_norm_sq_mul_div_norm_pow_le_of_isMulRightInvariant`:
  for every integer `c > 2 * d`, multiplying `(2 / ‖j s‖) ^ c` by the reciprocal
  `(∫ t, ‖f (j t)‖ ^ 2 ∂ν)⁻¹` of the squared `L²` norm of `f ∘ j` gives the uniform tail bound
  `∫ s, (∫ t, ‖f (j t)‖ ^ 2 ∂ν)⁻¹ * (2 / ‖j s‖) ^ c ∂ν ≤`
  `4 * 2 ^ c * (3 * (1 + 16 * M)) ^ d * (c / (c - 2 * d))`.
  When `f` is a matrix coefficient of a square-integrable representation at a unit vector, this
  reciprocal is the formal degree. No integrability is assumed here: without it the Bochner
  integral of `‖f (j t)‖ ^ 2`, hence the left-hand side, is `0`.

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

/-- A Lipschitz constant at `1` is nonnegative when `n` is nonempty: test the estimate at `-1`. -/
private theorem nonneg_of_norm_sub_le [Nonempty n] {f : unitaryGroupOf J → E} {M : ℝ}
    (hlip : ∀ g : unitaryGroupOf J, ‖f g - f 1‖ ≤ M * ‖((g : GL n 𝕜) : Matrix n n 𝕜) - 1‖) :
    0 ≤ M := by
  let g : unitaryGroupOf J := ⟨-1, by simp [mem_unitaryGroupOf_iff]⟩
  have hg : ((g : GL n 𝕜) : Matrix n n 𝕜) - 1 ≠ 0 := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty n›
    have hi := congrFun (congrFun h i) i
    norm_num [g] at hi
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hlip g)) (norm_pos_iff.2 hg)

/-- **Small-ball measure bound from a Lipschitz estimate at `1`.** If `f : unitaryGroupOf J → E`
satisfies `1 ≤ ‖f 1‖` and `‖f g - f 1‖ ≤ M * ‖g - 1‖`, then `2⁻¹ ≤ ‖f g‖` on the ball
`‖g - 1‖ ≤ (2 * M)⁻¹`, so `ν {s | ‖j s - 1‖ ≤ (2 * M)⁻¹} ≤ ∫ s, 4 * ‖f (j s)‖ ^ 2 ∂ν` whenever
`s ↦ ‖f (j s)‖ ^ 2` is `ν`-integrable. -/
theorem measure_setOf_norm_sub_one_le_le_integral_norm_sq (ν : Measure S) (j : S → unitaryGroupOf J)
    {f : unitaryGroupOf J → E} {M : ℝ} (hf1 : 1 ≤ ‖f 1‖)
    (hlip : ∀ g : unitaryGroupOf J, ‖f g - f 1‖ ≤ M * ‖((g : GL n 𝕜) : Matrix n n 𝕜) - 1‖)
    (hint : Integrable (fun s : S ↦ ‖f (j s)‖ ^ 2) ν) :
    ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ (2 * M)⁻¹} ≤
      ENNReal.ofReal (∫ s : S, 4 * ‖f (j s)‖ ^ 2 ∂ν) := by
  have hsub : {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ (2 * M)⁻¹} ⊆
      {s | (2 : ℝ)⁻¹ ≤ ‖f (j s)‖} := by
    intro s hs
    have hdist : ‖f (j s) - f 1‖ ≤ 2⁻¹ := by
      rcases le_or_gt M 0 with hM | hM
      · exact (hlip (j s)).trans <|
          (mul_nonpos_of_nonpos_of_nonneg hM (norm_nonneg _)).trans (by norm_num)
      · exact (hlip (j s)).trans <| (mul_le_mul_of_nonneg_left hs hM.le).trans_eq (by field_simp)
    rw [Set.mem_ofPred_eq]
    linarith [norm_le_norm_add_norm_sub (f (j s)) (f 1)]
  refine (measure_mono hsub).trans <| (TauCeti.meas_ge_le_integral_pow_div_pow
    (Y := fun s ↦ ‖f (j s)‖) 2 hint (.of_forall fun _ ↦ sq_nonneg _) (by norm_num)).trans_eq ?_
  rw [integral_const_mul]
  congr 1
  ring

/-- Deduce the inverse-norm tail bound weighted by `(∫ t, ‖f (j t)‖ ^ 2 ∂ν)⁻¹` from a radius-`2`
ball bound and an unweighted inverse-norm integral bound. The ball bound is only required when
`s ↦ ‖f (j s)‖ ^ 2` is integrable, since otherwise the weight is `0`. -/
private theorem integral_inv_integral_norm_sq_mul_div_norm_pow_le_of_measure_le_of_integral_le
    (ν : Measure S) (j : S → unitaryGroupOf J) {f : unitaryGroupOf J → E} {M : ℝ}
    (hlip : ∀ g : unitaryGroupOf J, ‖f g - f 1‖ ≤ M * ‖((g : GL n 𝕜) : Matrix n n 𝕜) - 1‖)
    {c : ℕ} (hc : 2 * finrank ℝ (Matrix n n 𝕜) < c)
    (hball : Integrable (fun s : S ↦ ‖f (j s)‖ ^ 2) ν →
      ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ 2} ≤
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
  have hpow : 0 ≤ (1 + 16 * M) ^ d := by
    cases isEmpty_or_nonempty n
    · simp [d, finrank_zero_of_subsingleton]
    · have := nonneg_of_norm_sub_le hlip
      positivity
  rw [integral_const_mul, mul_pow 3]
  rcases eq_or_lt_of_le (integral_nonneg fun s : S ↦ sq_nonneg ‖f (j s)‖) with hzero | hpos
  · rw [← hzero, _root_.inv_zero, zero_mul]
    positivity
  have hint : Integrable (fun s : S ↦ ‖f (j s)‖ ^ 2) ν := by
    by_contra h
    exact hpos.ne' (integral_undef h)
  -- The unit ball around 1 sits inside the radius-2 ball.
  have hsub : {s : S | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ⊆
      {s : S | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ 2} := by
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs ⊢
    have h1 : ‖(1 : Matrix n n 𝕜)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    linarith [norm_le_norm_sub_add (((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) 1]
  -- Convert the assumed radius-2 ball bound into a real-valued bound on the unit ball.
  have hreal : ν.real {s : S | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≤
      (1 + 16 * M) ^ d * (4 * ∫ s : S, ‖f (j s)‖ ^ 2 ∂ν) := by
    rw [measureReal_def]
    have hfin : ENNReal.ofReal ((1 + 4 * M * (2 : ℝ) ^ 2) ^ d) *
        ENNReal.ofReal (∫ s : S, 4 * ‖f (j s)‖ ^ 2 ∂ν) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hto := ENNReal.toReal_mono hfin ((measure_mono hsub).trans (hball hint))
    rw [show 1 + 4 * M * (2 : ℝ) ^ 2 = 1 + 16 * M by ring, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hpow,
      ENNReal.toReal_ofReal (by rw [integral_const_mul]; positivity), integral_const_mul] at hto
    exact hto
  -- Cancel the squared-norm integral against its reciprocal via hdiv and hreal.
  calc (∫ t : S, ‖f (j t)‖ ^ 2 ∂ν)⁻¹ *
        ∫ s : S, (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c ∂ν
    _ ≤ (∫ t : S, ‖f (j t)‖ ^ 2 ∂ν)⁻¹ *
        (2 ^ c * (3 ^ d * c / (c - 2 * d)) *
          ((1 + 16 * M) ^ d * (4 * ∫ s : S, ‖f (j s)‖ ^ 2 ∂ν))) := by
        gcongr
        exact hdiv.trans (mul_le_mul_of_nonneg_left hreal (by positivity))
    _ = 4 * 2 ^ c * (3 ^ d * (1 + 16 * M) ^ d) * ((c : ℝ) / (c - 2 * d)) := by
        field_simp [hpos.ne', hc'.ne']

/-- **Ball-measure bound from a Lipschitz estimate at `1` and a covering bound.** A covering bound
of the radius-`R` ball by the `(2 * M)⁻¹`-ball around `1`, with factor
`(1 + 2 * R ^ 2 / (2 * M)⁻¹) ^ d`, upgrades via the small-ball bound
`measure_setOf_norm_sub_one_le_le_integral_norm_sq` to the integral bound with factor
`(1 + 4 * M * R ^ 2) ^ d`, where `d = finrank ℝ (Matrix n n 𝕜)`. The covering bound is only
required when `0 < (2 * M)⁻¹`. -/
private theorem measure_setOf_norm_le_le_mul_integral_norm_sq_of_measure_le
    (ν : Measure S) (j : S → unitaryGroupOf J)
    {f : unitaryGroupOf J → E} {M : ℝ} (hf1 : 1 ≤ ‖f 1‖)
    (hlip : ∀ g : unitaryGroupOf J, ‖f g - f 1‖ ≤ M * ‖((g : GL n 𝕜) : Matrix n n 𝕜) - 1‖)
    (hint : Integrable (fun s : S ↦ ‖f (j s)‖ ^ 2) ν) (R : ℝ)
    (hcov : 0 < (2 * M)⁻¹ →
      ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ R} ≤
        ENNReal.ofReal ((1 + 2 * R ^ 2 / (2 * M)⁻¹) ^ finrank ℝ (Matrix n n 𝕜)) *
          ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ (2 * M)⁻¹}) :
    ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ R} ≤
      ENNReal.ofReal ((1 + 4 * M * R ^ 2) ^ finrank ℝ (Matrix n n 𝕜)) *
        ENNReal.ofReal (∫ s : S, 4 * ‖f (j s)‖ ^ 2 ∂ν) := by
  rcases le_or_gt M 0 with hM | hM
  · -- Either `n` is empty or `M = 0`; in both cases the factor is `1`.
    have hfactor : (1 + 4 * M * R ^ 2) ^ finrank ℝ (Matrix n n 𝕜) = 1 := by
      cases isEmpty_or_nonempty n
      · simp [finrank_zero_of_subsingleton]
      · simp [hM.antisymm (nonneg_of_norm_sub_le hlip)]
    rw [hfactor, ENNReal.ofReal_one, one_mul]
    -- As `M ≤ 0`, the Lipschitz estimate also holds with the constant `(2 * (|R| + 1))⁻¹`, whose
    -- small ball has radius `|R| + 1` and so contains the radius-`R` ball.
    refine (measure_mono fun s hs ↦ ?_).trans
      (measure_setOf_norm_sub_one_le_le_integral_norm_sq ν j (M := (2 * (|R| + 1))⁻¹) hf1
        (fun g ↦ (hlip g).trans <|
          mul_le_mul_of_nonneg_right (hM.trans (by positivity)) (norm_nonneg _)) hint)
    rw [Set.mem_ofPred_eq] at hs ⊢
    rw [show (2 * (2 * (|R| + 1))⁻¹)⁻¹ = |R| + 1 by field_simp]
    exact (norm_sub_le _ _).trans
      (add_le_add (hs.trans (le_abs_self R)) Matrix.l2_opNorm_one_le)
  · have h := hcov (inv_pos.2 (by positivity : 0 < 2 * M))
    rw [show 1 + 2 * R ^ 2 / (2 * M)⁻¹ = 1 + 4 * M * R ^ 2 by rw [div_inv_eq_mul]; ring] at h
    exact h.trans (mul_le_mul_right
      (measure_setOf_norm_sub_one_le_le_integral_norm_sq ν j hf1 hlip hint) _)

end SmallBall

section InvariantBounds

variable {𝕜 n S E : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  [Group S] [MeasurableSpace S] [MeasurableMul S] [SeminormedAddCommGroup E]
  {J : Matrix n n 𝕜}

/-- **Ball-measure bound from a Lipschitz estimate at `1` (left-invariant).** Let `J` be a
unitary matrix, `ν` a left-invariant measure on `S`, and `j : S →* unitaryGroupOf J`. If
`f : unitaryGroupOf J → E` satisfies `1 ≤ ‖f 1‖` and `‖f g - f 1‖ ≤ M * ‖g - 1‖` and
`s ↦ ‖f (j s)‖ ^ 2` is `ν`-integrable, then for every `R : ℝ`,
`ν {s | ‖j s‖ ≤ R} ≤ (1 + 4 * M * R ^ 2) ^ d * ∫ s, 4 * ‖f (j s)‖ ^ 2 ∂ν`, where
`d = finrank ℝ (Matrix n n 𝕜)`. -/
theorem measure_setOf_norm_le_le_mul_integral_norm_sq (ν : Measure S) [ν.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J)
    {f : unitaryGroupOf J → E} {M : ℝ} (hf1 : 1 ≤ ‖f 1‖)
    (hlip : ∀ g : unitaryGroupOf J, ‖f g - f 1‖ ≤ M * ‖((g : GL n 𝕜) : Matrix n n 𝕜) - 1‖)
    (hint : Integrable (fun s : S ↦ ‖f (j s)‖ ^ 2) ν) (R : ℝ) :
    ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ R} ≤
      ENNReal.ofReal ((1 + 4 * M * R ^ 2) ^ finrank ℝ (Matrix n n 𝕜)) *
        ENNReal.ofReal (∫ s : S, 4 * ‖f (j s)‖ ^ 2 ∂ν) := by
  refine measure_setOf_norm_le_le_mul_integral_norm_sq_of_measure_le ν j hf1 hlip hint R fun hε ↦ ?_
  have hcov := measure_setOf_norm_mul_le_le ν hJ j 1 (R := R) hε
  simpa only [one_mul] using hcov

/-- **Ball-measure bound from a Lipschitz estimate at `1` (right-invariant).** Right-invariant
counterpart of `Matrix.unitaryGroupOf.measure_setOf_norm_le_le_mul_integral_norm_sq`. -/
theorem measure_setOf_norm_le_le_mul_integral_norm_sq_of_isMulRightInvariant
    (ν : Measure S) [ν.IsMulRightInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J)
    {f : unitaryGroupOf J → E} {M : ℝ} (hf1 : 1 ≤ ‖f 1‖)
    (hlip : ∀ g : unitaryGroupOf J, ‖f g - f 1‖ ≤ M * ‖((g : GL n 𝕜) : Matrix n n 𝕜) - 1‖)
    (hint : Integrable (fun s : S ↦ ‖f (j s)‖ ^ 2) ν) (R : ℝ) :
    ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ R} ≤
      ENNReal.ofReal ((1 + 4 * M * R ^ 2) ^ finrank ℝ (Matrix n n 𝕜)) *
        ENNReal.ofReal (∫ s : S, 4 * ‖f (j s)‖ ^ 2 ∂ν) := by
  refine measure_setOf_norm_le_le_mul_integral_norm_sq_of_measure_le ν j hf1 hlip hint R fun hε ↦ ?_
  have hcov := measure_setOf_norm_mul_le_le_of_isMulRightInvariant ν hJ j 1 (R := R) hε
  simpa only [mul_one] using hcov

/-- **Inverse-norm tail bound weighted by the reciprocal `L²` mass (left-invariant).**
Let `J` be a unitary matrix, `ν` a left-invariant measure on `S`, `j : S →* unitaryGroupOf J`, and
`f : unitaryGroupOf J → E` satisfy `1 ≤ ‖f 1‖` and `‖f g - f 1‖ ≤ M * ‖g - 1‖`. Then for every
integer `c > 2 * finrank ℝ (Matrix n n 𝕜)`,
`∫ s, (∫ t, ‖f (j t)‖ ^ 2 ∂ν)⁻¹ * (2 / ‖j s‖) ^ c ∂ν ≤`
`4 * 2 ^ c * (3 * (1 + 16 * M)) ^ d * (c / (c - 2 * d))`, where
`d = finrank ℝ (Matrix n n 𝕜)`. If `s ↦ ‖f (j s)‖ ^ 2` is not integrable, the left-hand side is
`0`. -/
theorem integral_inv_integral_norm_sq_mul_div_norm_pow_le (ν : Measure S) [ν.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J)
    {f : unitaryGroupOf J → E} {M : ℝ} (hf1 : 1 ≤ ‖f 1‖)
    (hlip : ∀ g : unitaryGroupOf J, ‖f g - f 1‖ ≤ M * ‖((g : GL n 𝕜) : Matrix n n 𝕜) - 1‖)
    {c : ℕ} (hc : 2 * finrank ℝ (Matrix n n 𝕜) < c) :
    ∫ s : S, (∫ t : S, ‖f (j t)‖ ^ 2 ∂ν)⁻¹ *
        (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c ∂ν ≤
      4 * 2 ^ c * (3 * (1 + 16 * M)) ^ finrank ℝ (Matrix n n 𝕜) *
        ((c : ℝ) / (c - 2 * finrank ℝ (Matrix n n 𝕜))) :=
  integral_inv_integral_norm_sq_mul_div_norm_pow_le_of_measure_le_of_integral_le ν j hlip hc
    (fun hint ↦ measure_setOf_norm_le_le_mul_integral_norm_sq ν hJ j hf1 hlip hint 2)
    (integral_div_norm_pow_le ν hJ j hc)

/-- **Inverse-norm tail bound weighted by the reciprocal `L²` mass (right-invariant).**
Right-invariant counterpart of
`Matrix.unitaryGroupOf.integral_inv_integral_norm_sq_mul_div_norm_pow_le`. -/
theorem integral_inv_integral_norm_sq_mul_div_norm_pow_le_of_isMulRightInvariant
    (ν : Measure S) [ν.IsMulRightInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J)
    {f : unitaryGroupOf J → E} {M : ℝ} (hf1 : 1 ≤ ‖f 1‖)
    (hlip : ∀ g : unitaryGroupOf J, ‖f g - f 1‖ ≤ M * ‖((g : GL n 𝕜) : Matrix n n 𝕜) - 1‖)
    {c : ℕ} (hc : 2 * finrank ℝ (Matrix n n 𝕜) < c) :
    ∫ s : S, (∫ t : S, ‖f (j t)‖ ^ 2 ∂ν)⁻¹ *
        (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c ∂ν ≤
      4 * 2 ^ c * (3 * (1 + 16 * M)) ^ finrank ℝ (Matrix n n 𝕜) *
        ((c : ℝ) / (c - 2 * finrank ℝ (Matrix n n 𝕜))) :=
  integral_inv_integral_norm_sq_mul_div_norm_pow_le_of_measure_le_of_integral_le ν j hlip hc
    (fun hint ↦ measure_setOf_norm_le_le_mul_integral_norm_sq_of_isMulRightInvariant ν hJ j hf1
      hlip hint 2)
    (integral_div_norm_pow_le_of_isMulRightInvariant ν hJ j hc)

end InvariantBounds

end Matrix.unitaryGroupOf
