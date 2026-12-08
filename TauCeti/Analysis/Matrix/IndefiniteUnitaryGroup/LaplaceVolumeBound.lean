/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Volumes of norm balls bounded by an integral

Let `ν` be a right-invariant measure on a group `S` and `j : S →* unitaryGroupOf Q` a continuous
homomorphism into the unitary group of a unitary matrix `Q` of size `n ≥ 1`, with the operator
norm. Write `N = n²`. Let `f : S → ℂ` be bounded by `(2 / ‖j s‖) ^ (9 N)`, with values in the cone
`‖f s‖ ≤ 2 Re (f s) + 6 β ^ (-50 N) (2 / ‖j s‖) ^ (9 N)`, and of modulus at least `1 / 4` on the
ball `‖j s - 1‖ ≤ (200 β⁵)⁻¹`, where `β ≥ 10¹²`. Then `f` is integrable and the volume of the
ball `{s | ‖j s‖ ≤ β + 1}` is at most `β ^ (20 N) ‖∫ f‖`.

The real part of `∫ f` bounds the volume of the small ball from below, up to an error controlled
by the integral of `(2 / ‖j s‖) ^ (9 N)`. The covering bound
`Matrix.unitaryGroupOf.measure_setOf_norm_mul_le_le_of_isMulRightInvariant` compares the large
ball with the small one, and the error is at most half the volume of the large ball.

## Main results

* `MeasureTheory.mul_measureReal_le_two_mul_norm_integral_add`: if `‖f‖ ≤ 2 Re f + c G` and
  `a ≤ ‖f‖` on `A`, then `a ν(A) ≤ 2 ‖∫ f‖ + c ∫ G`.
* `Matrix.unitaryGroupOf.integrable_div_norm_pow_of_isMulRightInvariant` and
  `Matrix.unitaryGroupOf.integral_div_norm_pow_le_of_isMulRightInvariant`: for an integer
  `c > 2 d`, where `d` is the real matrix dimension, `s ↦ (2 / ‖j s‖) ^ c` is integrable with
  integral at most `2 ^ c 3 ^ d c / (c - 2 d)` times the volume of `{s | ‖j s - 1‖ ≤ 1}`.
* `Matrix.unitaryGroupOf.integrable_and_measure_setOf_norm_le_le_pow_mul_norm_integral`: the
  bound on the volume of the large ball described above.

## Provenance

Adapted from `New.DiscreteSeries.measureReal_div_four_le`,
`New.DiscreteSeries.measure_large_ball_le_pow_mul_small_ball`,
`New.DiscreteSeries.integrable_and_measure_ball_le` and `New.DiscreteSeries.le_pow_mul_of_le`
in `src/New/Appendix/DiscreteSeries/Periods.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean). The source works with the groups `U(ζ)` of
sign matrices, takes a proper homomorphism and uses its own covering and decay bounds with the
constant `16 ^ c`. Here `Q` is any unitary matrix, the ball `{s | ‖j s - 1‖ ≤ 1}` is assumed to
have finite measure, and the covering and decay bounds are those of
`TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall`.
-/

public section

open MeasureTheory Module
open scoped Matrix.Norms.L2Operator

namespace MeasureTheory

/-- Let `f : α → ℂ` and `G : α → ℝ` be integrable with `‖f s‖ ≤ 2 Re (f s) + c G s` everywhere,
and let `a ≤ ‖f s‖` for `s ∈ A`. Then `a ν(A) ≤ 2 ‖∫ f‖ + c ∫ G`. -/
theorem mul_measureReal_le_two_mul_norm_integral_add {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℂ} {G : α → ℝ} {a c : ℝ} {A : Set α} (hf : Integrable f ν)
    (hG : Integrable G ν) (h_le : ∀ s, ‖f s‖ ≤ 2 * (f s).re + c * G s)
    (hA : ∀ s ∈ A, a ≤ ‖f s‖) :
    a * ν.real A ≤ 2 * ‖∫ s, f s ∂ν‖ + c * ∫ s, G s ∂ν := by
  have h_re : Integrable (fun s ↦ (f s).re) ν := hf.re
  have h_norm : ∫ s, ‖f s‖ ∂ν ≤ 2 * ‖∫ s, f s ∂ν‖ + c * ∫ s, G s ∂ν :=
    calc ∫ s, ‖f s‖ ∂ν ≤ ∫ s, 2 * (f s).re + c * G s ∂ν :=
          integral_mono hf.norm ((h_re.const_mul 2).add (hG.const_mul c)) h_le
      _ = 2 * (∫ s, f s ∂ν).re + c * ∫ s, G s ∂ν := by
          rw [integral_add (h_re.const_mul 2) (hG.const_mul c), integral_const_mul,
            integral_const_mul, show ∫ s, (f s).re ∂ν = (∫ s, f s ∂ν).re from integral_re hf]
      _ ≤ 2 * ‖∫ s, f s ∂ν‖ + c * ∫ s, G s ∂ν := by
          linarith [Complex.re_le_norm (∫ s, f s ∂ν)]
  refine le_trans ?_ h_norm
  rcases le_or_gt a 0 with ha | ha
  · exact (mul_nonpos_of_nonpos_of_nonneg ha measureReal_nonneg).trans
      (integral_nonneg fun s ↦ norm_nonneg _)
  calc a * ν.real A ≤ a * ν.real {s | a ≤ ‖f s‖} := by
        gcongr
        exacts [(hf.measure_norm_ge_lt_top ha).ne, hA]
    _ ≤ ∫ s, ‖f s‖ ∂ν :=
        mul_meas_ge_le_integral_of_nonneg (.of_forall fun s ↦ norm_nonneg _) hf.norm a

end MeasureTheory

namespace Matrix.unitaryGroupOf

variable {S : Type*} [Group S] [MeasurableSpace S] [MeasurableMul S] (ν : Measure S)
  [ν.IsMulRightInvariant]

section Decay

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n 𝕜}

/-- Let `J` be a unitary matrix, `ν` a right-invariant measure on a group `S` and
`j : S →* unitaryGroupOf J` a homomorphism. For every integer `c > 2 d`, where `d` is the real
dimension of the matrices,

`∫ (2 / ‖j s‖) ^ c ∂ν ≤ 2 ^ c 3 ^ d c / (c - 2 d) ν {s | ‖j s - 1‖ ≤ 1}`

in the operator norm. -/
theorem integral_div_norm_pow_le_of_isMulRightInvariant (hJ : J ∈ unitary (Matrix n n 𝕜))
    (j : S →* unitaryGroupOf J) {c : ℕ} (hc : 2 * finrank ℝ (Matrix n n 𝕜) < c) :
    ∫ s, (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c ∂ν ≤
      2 ^ c * (3 ^ finrank ℝ (Matrix n n 𝕜) * c / (c - 2 * finrank ℝ (Matrix n n 𝕜))) *
        ν.real {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  set d := finrank ℝ (Matrix n n 𝕜)
  have hc' : 2 * (d : ℝ) < c := by exact_mod_cast hc
  have hK : 0 ≤ 3 ^ d * (c : ℝ) / (c - 2 * d) := div_nonneg (by positivity) (by linarith)
  -- Without integrability both sides are trivial; with it, the ball where the integrand is at
  -- least `1` has finite measure, and it contains the ball `{s | ‖j s - 1‖ ≤ 1}`.
  by_cases h_int :
    Integrable (fun s ↦ (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c) ν
  swap
  · rw [integral_undef h_int]
    positivity
  rcases isEmpty_or_nonempty n with hn | hn
  · -- For `n` empty the integrand vanishes.
    simp only [Subsingleton.elim (_ : Matrix n n 𝕜) 0, norm_zero, div_zero,
      zero_pow (by omega : c ≠ 0), integral_zero]
    positivity
  have hν : ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (h_int.measure_norm_ge_lt_top one_pos).ne (measure_mono ?_)
    intro s (hs : _ ≤ _)
    have h1 := one_le_norm_val_of_mem_unitaryGroupOf hJ (j s).property
    have h2 : ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ 2 :=
      (norm_le_norm_add_norm_sub' _ 1).trans (by rw [norm_one]; linarith)
    rw [Set.mem_ofPred_eq, norm_pow, Real.norm_of_nonneg (div_nonneg zero_le_two (norm_nonneg _))]
    exact one_le_pow₀ ((one_le_div (by linarith)).2 h2)
  -- `(2 / x) ^ c = 2 ^ c * x ^ (-c)`; the integral of the inverse power is bounded by `NormBall`.
  have h_eq : (fun s ↦ (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c) =
      fun s ↦ 2 ^ c * ‖(((j s * 1 : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-(c : ℝ)) := by
    ext s
    rw [mul_one, div_pow, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, div_eq_mul_inv]
  rw [h_eq] at h_int ⊢
  rw [integral_const_mul, mul_assoc]
  gcongr
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun s ↦ by positivity)
    ((integrable_const_mul_iff (isUnit_iff_ne_zero.2 (by positivity)) _).1
      h_int).aestronglyMeasurable, measureReal_def, ← ENNReal.toReal_ofReal hK,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν)
    (lintegral_norm_mul_rpow_neg_le_of_isMulRightInvariant ν hJ j 1 (by exact_mod_cast hc))

variable [TopologicalSpace S] [OpensMeasurableSpace S]

/-- Let `J` be a unitary matrix, `ν` a right-invariant measure on a group `S` and
`j : S →* unitaryGroupOf J` continuous, such that the ball `{s | ‖j s - 1‖ ≤ 1}` has finite
measure. For every integer `c > 2 d`, where `d` is the real dimension of the matrices,
`s ↦ (2 / ‖j s‖) ^ c` is integrable, in the operator norm. -/
theorem integrable_div_norm_pow_of_isMulRightInvariant (hJ : J ∈ unitary (Matrix n n 𝕜))
    {j : S →* unitaryGroupOf J} (hj : Continuous j)
    (hν : ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤) {c : ℕ}
    (hc : 2 * finrank ℝ (Matrix n n 𝕜) < c) :
    Integrable (fun s ↦ (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c) ν := by
  -- `(2 / x) ^ c = 2 ^ c * x ^ (-c)`, and the inverse power is integrable by `NormBall`.
  refine ((integrable_norm_mul_rpow_neg_of_isMulRightInvariant ν hJ hj hν 1
    (A := c) (by exact_mod_cast hc)).const_mul (2 ^ c)).congr (.of_forall fun s ↦ ?_)
  simp only [mul_one]
  rw [div_pow, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, div_eq_mul_inv]

end Decay

variable [TopologicalSpace S] [OpensMeasurableSpace S] {n : Type*} [Fintype n] [DecidableEq n]
  [Nonempty n] {Q : Matrix n n ℂ}

/-- The covering factor for the radii `β + 1` and `(200 β⁵)⁻¹`: for `β ≥ 10¹²`,
`(1 + 2 (β + 1)² / (200 β⁵)⁻¹) ^ (2 d) ≤ β ^ (16 d)`. -/
private theorem covering_factor_le {β : ℝ} (hβ : 10 ^ 12 ≤ β) (d : ℕ) :
    (1 + 2 * (β + 1) ^ 2 / (200 * β ^ 5)⁻¹) ^ (2 * d) ≤ β ^ (16 * d) := by
  have hβ1 : 1 ≤ β := le_trans (by norm_num) hβ
  have h_sq : (β + 1) ^ 2 ≤ 4 * β ^ 2 := by nlinarith
  have h_base : 1 + 2 * (β + 1) ^ 2 / (200 * β ^ 5)⁻¹ ≤ β ^ 8 :=
    calc 1 + 2 * (β + 1) ^ 2 / (200 * β ^ 5)⁻¹ ≤ β ^ 7 + 2 * (4 * β ^ 2) * (200 * β ^ 5) := by
          rw [div_inv_eq_mul]
          gcongr
          exact one_le_pow₀ hβ1
      _ = 1601 * β ^ 7 := by ring
      _ ≤ β * β ^ 7 := by gcongr; linarith
      _ = β ^ 8 := by ring
  rw [show 16 * d = 8 * (2 * d) by ring, pow_mul β]
  gcongr

/-- The constant of the decay integral for `c = 9 N` and real dimension `2 N`:
`2 ^ (9 N) 3 ^ (2 N) (9 N) / (9 N - 4 N) ≤ 16 ^ (9 N)` for `N ≥ 1`. -/
private theorem decay_constant_le {N : ℕ} (hN : 1 ≤ N) :
    (2 : ℝ) ^ (9 * N) * (3 ^ (2 * N) * ((9 * N : ℕ) : ℝ) /
      ((9 * N : ℕ) - 2 * ((2 * N : ℕ) : ℝ))) ≤ 16 ^ (9 * N) := by
  have h_frac : ((9 * N : ℕ) : ℝ) / ((9 * N : ℕ) - 2 * ((2 * N : ℕ) : ℝ)) = 9 / 5 := by
    rw [div_eq_iff (by push_cast; linarith [(by exact_mod_cast hN : (1 : ℝ) ≤ N)])]
    push_cast
    ring
  rw [mul_div_assoc, h_frac, show (16 : ℝ) ^ (9 * N) = 2 ^ (9 * N) * 8 ^ (9 * N) by
    rw [← mul_pow]; norm_num]
  gcongr
  calc (3 : ℝ) ^ (2 * N) * (9 / 5) ≤ 3 ^ (2 * N) * 2 ^ N := by
        gcongr
        linarith [le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : N ≠ 0)]
    _ = 18 ^ N := by rw [pow_mul, ← mul_pow]; norm_num
    _ ≤ (8 ^ 9) ^ N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
    _ = 8 ^ (9 * N) := by rw [← pow_mul, mul_comm]

/-- Let `β ≥ 16`, `N ≥ 1` and `V, I ≥ 0`. If `V ≤ β ^ (16 N) W` and
`W / 4 ≤ 2 I + 6 β ^ (-50 N) 16 ^ (9 N) V`, then `V ≤ β ^ (20 N) I`. -/
private theorem le_pow_mul_of_le {β V W I : ℝ} {N : ℕ} (hβ : 16 ≤ β) (hN : 1 ≤ N) (hV : 0 ≤ V)
    (hI : 0 ≤ I) (h_cover : V ≤ β ^ (16 * N) * W)
    (h_int : 1 / 4 * W ≤ 2 * I + 6 * β⁻¹ ^ (50 * N) * (16 ^ (9 * N) * V)) :
    V ≤ β ^ (20 * N) * I := by
  have hβ1 : 1 ≤ β := by linarith
  have h_main : 16 * β ^ (16 * N) ≤ β ^ (20 * N) :=
    calc 16 * β ^ (16 * N) ≤ β * β ^ (16 * N) := by gcongr
      _ ≤ β ^ (20 * N) := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ hβ1 (by omega)
  have h_error : 48 * β ^ (16 * N) * 16 ^ (9 * N) ≤ β ^ (50 * N) :=
    calc 48 * β ^ (16 * N) * 16 ^ (9 * N) ≤ β ^ 2 * β ^ (16 * N) * β ^ (9 * N) := by
          gcongr
          nlinarith
      _ ≤ β ^ (50 * N) := by
          rw [← pow_add, ← pow_add]
          exact pow_le_pow_right₀ hβ1 (by omega)
  -- The error term is at most half of `V`.
  have h_half : β ^ (16 * N) * (24 * β⁻¹ ^ (50 * N) * 16 ^ (9 * N)) ≤ 1 / 2 := by
    rw [inv_pow]
    field_simp
    linarith
  have h_combined : V ≤ 8 * β ^ (16 * N) * I + 1 / 2 * V :=
    calc V ≤ β ^ (16 * N) * (8 * I + 24 * β⁻¹ ^ (50 * N) * 16 ^ (9 * N) * V) := by
          refine h_cover.trans ?_
          gcongr
          linarith
      _ = 8 * β ^ (16 * N) * I + β ^ (16 * N) * (24 * β⁻¹ ^ (50 * N) * 16 ^ (9 * N)) * V := by
          ring
      _ ≤ 8 * β ^ (16 * N) * I + 1 / 2 * V := by gcongr
  linarith [mul_le_mul_of_nonneg_right h_main hI]

/-- **Volume of a norm ball bounded by an integral.** Let `Q` be a unitary matrix of size
`n ≥ 1`, `ν` a right-invariant measure on a group `S` and `j : S →* unitaryGroupOf Q`
continuous, such that the ball `{s | ‖j s - 1‖ ≤ 1}` has finite measure. Let `β ≥ 10¹²` and
`N = n²`, and let `f : S → ℂ` be a.e. strongly measurable with, in the operator norm,
* `‖f s‖ ≤ (2 / ‖j s‖) ^ (9 N)` for all `s`;
* `‖f s‖ ≤ 2 Re (f s) + 6 β ^ (-50 N) (2 / ‖j s‖) ^ (9 N)` for all `s`;
* `1 / 4 ≤ ‖f s‖` whenever `‖j s - 1‖ ≤ (200 β⁵)⁻¹`.

Then `f` is integrable and `ν {s | ‖j s‖ ≤ β + 1} ≤ β ^ (20 N) ‖∫ f ∂ν‖`. -/
theorem integrable_and_measure_setOf_norm_le_le_pow_mul_norm_integral
    (hQ : Q ∈ unitary (Matrix n n ℂ)) {j : S →* unitaryGroupOf Q} (hj : Continuous j)
    (hν : ν {s | ‖(((j s : unitaryGroupOf Q) : GL n ℂ) : Matrix n n ℂ) - 1‖ ≤ 1} ≠ ⊤)
    {f : S → ℂ} (hf : AEStronglyMeasurable f ν) {β : ℝ} (hβ : 10 ^ 12 ≤ β)
    (h_decay : ∀ s, ‖f s‖ ≤
      (2 / ‖(((j s : unitaryGroupOf Q) : GL n ℂ) : Matrix n n ℂ)‖) ^ (9 * Fintype.card n ^ 2))
    (h_cone : ∀ s, ‖f s‖ ≤ 2 * (f s).re + 6 * β⁻¹ ^ (50 * Fintype.card n ^ 2) *
      (2 / ‖(((j s : unitaryGroupOf Q) : GL n ℂ) : Matrix n n ℂ)‖) ^ (9 * Fintype.card n ^ 2))
    (h_near : ∀ s, ‖(((j s : unitaryGroupOf Q) : GL n ℂ) : Matrix n n ℂ) - 1‖ ≤ (200 * β ^ 5)⁻¹ →
      1 / 4 ≤ ‖f s‖) :
    Integrable f ν ∧
      ν {s | ‖(((j s : unitaryGroupOf Q) : GL n ℂ) : Matrix n n ℂ)‖ ≤ β + 1} ≤
        ENNReal.ofReal (β ^ (20 * Fintype.card n ^ 2) * ‖∫ s, f s ∂ν‖) := by
  set N : ℕ := Fintype.card n ^ 2 with hN
  have hN_pos : 1 ≤ N := Nat.one_le_pow _ _ Fintype.card_pos
  have hd : finrank ℝ (Matrix n n ℂ) = 2 * N := by
    rw [Module.finrank_matrix, Complex.finrank_real_complex, hN]
    ring
  have hc : 2 * finrank ℝ (Matrix n n ℂ) < 9 * N := by omega
  -- The decay bound makes `f` integrable.
  have hG_int := integrable_div_norm_pow_of_isMulRightInvariant ν hQ hj hν hc
  have hf_int : Integrable f ν := hG_int.mono' hf (.of_forall h_decay)
  refine ⟨hf_int, ?_⟩
  have hβ1 : 1 ≤ β := le_trans (by norm_num) hβ
  set Large := {s | ‖(((j s : unitaryGroupOf Q) : GL n ℂ) : Matrix n n ℂ)‖ ≤ β + 1}
  set Small := {s | ‖(((j s : unitaryGroupOf Q) : GL n ℂ) : Matrix n n ℂ) - 1‖ ≤ (200 * β ^ 5)⁻¹}
  set Unit := {s | ‖(((j s : unitaryGroupOf Q) : GL n ℂ) : Matrix n n ℂ) - 1‖ ≤ 1}
  have h_radius : (200 * β ^ 5)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [one_le_pow₀ (n := 5) hβ1])
  have h_small_unit : Small ⊆ Unit := fun s (hs : _ ≤ _) ↦ hs.trans h_radius
  have h_unit_large : Unit ⊆ Large := fun s hs ↦
    (norm_le_norm_add_norm_sub' _ 1).trans (by rw [norm_one]; linarith [hs.out])
  -- The covering bound compares the large ball with the small one.
  have h_cover : ν Large ≤ ENNReal.ofReal (β ^ (16 * N)) * ν Small := by
    have h := measure_setOf_norm_mul_le_le_of_isMulRightInvariant ν hQ j 1 (R := β + 1)
      (by positivity : (0 : ℝ) < (200 * β ^ 5)⁻¹)
    simp only [mul_one] at h
    exact h.trans (by gcongr; rw [hd]; exact covering_factor_le hβ N)
  have h_small_fin : ν Small ≠ ⊤ := ((measure_mono h_small_unit).trans_lt hν.lt_top).ne
  have h_large_fin : ν Large ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_small_fin) h_cover
  have h_cover_real : ν.real Large ≤ β ^ (16 * N) * ν.real Small := by
    simpa [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ β ^ (16 * N))] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_small_fin) h_cover
  -- The integral of the decay bound is at most `16 ^ (9 N)` times the volume of the large ball.
  have h_const := decay_constant_le hN_pos
  rw [← hd] at h_const
  have hG_le : ∫ s, (2 / ‖(((j s : unitaryGroupOf Q) : GL n ℂ) : Matrix n n ℂ)‖) ^ (9 * N) ∂ν ≤
      16 ^ (9 * N) * ν.real Large :=
    (integral_div_norm_pow_le_of_isMulRightInvariant ν hQ j hc).trans
      (mul_le_mul h_const (measureReal_mono h_unit_large h_large_fin) measureReal_nonneg
        (by positivity))
  -- Integrating the cone bound bounds the small ball by `‖∫ f‖` and the error term.
  have h_int : 1 / 4 * ν.real Small ≤
      2 * ‖∫ s, f s ∂ν‖ + 6 * β⁻¹ ^ (50 * N) * (16 ^ (9 * N) * ν.real Large) :=
    (mul_measureReal_le_two_mul_norm_integral_add hf_int hG_int h_cone h_near).trans
      (by gcongr)
  exact (ENNReal.le_ofReal_iff_toReal_le h_large_fin (by positivity)).2
    (le_pow_mul_of_le (le_trans (by norm_num) hβ) hN_pos measureReal_nonneg (norm_nonneg _)
      h_cover_real h_int)

end Matrix.unitaryGroupOf
