/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.MeasureTheory.Integral.Bochner.ReCone

/-!
# Volumes of norm balls bounded by an integral

Let `ν` be a right-invariant measure on a group `S` and `j : S →* unitaryGroupOf Q` a continuous
homomorphism into the unitary group of a unitary matrix `Q` of size `n ≥ 1`, with the operator
norm, such that the ball `{s | ‖j s - 1‖ ≤ 1}` has finite measure. Write `N = n²`. Let
`f : S → ℂ` be a.e. strongly measurable and bounded by `(2 / ‖j s‖) ^ (9 N)`, with values in the
cone `‖f s‖ ≤ 2 Re (f s) + 6 β ^ (-50 N) (2 / ‖j s‖) ^ (9 N)`, and of modulus at least `1 / 4` on
the ball `‖j s - 1‖ ≤ (200 β⁵)⁻¹`, where `β ≥ 10¹²`. Then `f` is integrable and the volume of
the ball `{s | ‖j s‖ ≤ β + 1}` is at most `β ^ (20 N) ‖∫ f‖`.

The real part of `∫ f` bounds the volume of the small ball from below, up to an error controlled
by the integral of `(2 / ‖j s‖) ^ (9 N)`
(`MeasureTheory.mul_measureReal_le_mul_norm_integral_add` with `k = 2`). That integral is bounded
by `Matrix.unitaryGroupOf.integral_div_norm_pow_le_of_isMulRightInvariant`. The covering bound
`Matrix.unitaryGroupOf.measure_setOf_norm_mul_le_le_of_isMulRightInvariant` compares the large
ball with the small one, and the error is at most half the volume of the large ball.

## Main results

* `Matrix.unitaryGroupOf.integrable_and_measure_setOf_norm_le_le_pow_mul_norm_integral`: the
  bound on the volume of the large ball described above.

## Provenance

Adapted from `New.DiscreteSeries.measure_large_ball_le_pow_mul_small_ball`,
`New.DiscreteSeries.integrable_and_measure_ball_le` and `New.DiscreteSeries.le_pow_mul_of_le`
in `src/New/Appendix/DiscreteSeries/Periods.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean). The source works with the groups `U(ζ)` of
sign matrices, takes a proper homomorphism and uses its own covering and decay bounds with the
constant `16 ^ c`. Here `Q` is any unitary matrix, the ball `{s | ‖j s - 1‖ ≤ 1}` is assumed to
have finite measure, and the covering and decay bounds are those of
`TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall`. The integration step
`New.DiscreteSeries.measureReal_div_four_le` is generalized in
`TauCeti.MeasureTheory.Integral.Bochner.ReCone`.
-/

public section

open MeasureTheory Module
open scoped Matrix.Norms.L2Operator

namespace Matrix.unitaryGroupOf

variable {S : Type*} [Group S] [MeasurableSpace S] [MeasurableMul S] (ν : Measure S)
  [ν.IsMulRightInvariant] [TopologicalSpace S] [OpensMeasurableSpace S] {n : Type*} [Fintype n]
  [DecidableEq n] [Nonempty n] {Q : Matrix n n ℂ}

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
`2 ^ (9 N) 3 ^ (2 N) (9 N) / (9 N - 4 N) ≤ 16 ^ (9 N)`. For `N = 0` the left side is `0`. -/
private theorem decay_constant_le (N : ℕ) :
    (2 : ℝ) ^ (9 * N) * (3 ^ (2 * N) * ((9 * N : ℕ) : ℝ) /
      ((9 * N : ℕ) - 2 * ((2 * N : ℕ) : ℝ))) ≤ 16 ^ (9 * N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num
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

/-- Let `β ≥ 16`, `N ≥ 1` and `I ≥ 0`. If `V ≤ β ^ (16 N) W` and
`W / 4 ≤ 2 I + 6 β ^ (-50 N) 16 ^ (9 N) V`, then `V ≤ β ^ (20 N) I`. -/
private theorem le_pow_mul_of_le {β V W I : ℝ} {N : ℕ} (hβ : 16 ≤ β) (hN : 1 ≤ N)
    (hI : 0 ≤ I) (h_cover : V ≤ β ^ (16 * N) * W)
    (h_int : 1 / 4 * W ≤ 2 * I + 6 * β⁻¹ ^ (50 * N) * (16 ^ (9 * N) * V)) :
    V ≤ β ^ (20 * N) * I := by
  have hβ1 : 1 ≤ β := by linarith
  -- For `V < 0` the conclusion is immediate.
  rcases lt_or_ge V 0 with hV | hV
  · exact hV.le.trans (by positivity)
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
  have h_unit_large : Unit ⊆ Large := fun s (hs : _ ≤ _) ↦ by
    have h := norm_le_of_mem_closedBall (mem_closedBall_iff_norm.2 hs)
    rw [norm_one] at h
    exact h.trans (by linarith)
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
    rw [measureReal_def, measureReal_def,
      ← ENNReal.toReal_ofReal (by positivity : 0 ≤ β ^ (16 * N)), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_small_fin) h_cover
  -- The integral of the decay bound is at most `16 ^ (9 N)` times the volume of the large ball.
  have h_const := decay_constant_le N
  rw [← hd] at h_const
  have hG_le : ∫ s, (2 / ‖(((j s : unitaryGroupOf Q) : GL n ℂ) : Matrix n n ℂ)‖) ^ (9 * N) ∂ν ≤
      16 ^ (9 * N) * ν.real Large :=
    (integral_div_norm_pow_le_of_isMulRightInvariant ν hQ j hc).trans
      (mul_le_mul h_const (measureReal_mono h_unit_large h_large_fin) measureReal_nonneg
        (by positivity))
  -- Integrating the cone bound bounds the small ball by `‖∫ f‖` and the error term.
  have h_int : 1 / 4 * ν.real Small ≤
      2 * ‖∫ s, f s ∂ν‖ + 6 * β⁻¹ ^ (50 * N) * (16 ^ (9 * N) * ν.real Large) :=
    (mul_measureReal_le_mul_norm_integral_add hf_int hG_int zero_le_two
      (fun s ↦ by simpa only [RCLike.re_to_complex] using h_cone s) h_near).trans
      (by gcongr)
  exact (ENNReal.le_ofReal_iff_toReal_le h_large_fin (by positivity)).2
    (le_pow_mul_of_le (le_trans (by norm_num) hβ) hN_pos (norm_nonneg _) h_cover_real h_int)

end Matrix.unitaryGroupOf
