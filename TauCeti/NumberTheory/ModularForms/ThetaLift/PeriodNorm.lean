/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.Analysis.Matrix.DualBounds

/-!
# Squared lengths from conjugated theta-lift periods

A period identity tests a lift against vectors of the dual weight. The rational pairing
matrix is fixed by every field automorphism of `ℂ`. The pointwise period bounds therefore
control the length of each conjugated lift, without assuming that the automorphism
preserves complex conjugation or norms. The numerator from denominator clearing, including
the hook factor, enters the length estimate through its squared absolute value.

This is the archimedean estimate of `New.Data.exists_lowerChain_integral_and_weylNormSq_le`
and `New.Data.exists_span_short_lifts_eq_top`, using the dual-pairing argument of
`New.Data.weylNormSq_le_of_dualPairing`, in
[`New/Determinant/AuxiliaryForms/SpanningForms.lean` of grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean
-/

public section

open Matrix Real

namespace TauCeti.ThetaLift

/-- A period identity and a homogeneous period bound give the logarithmic squared-length
budget for a conjugated lift value. Here `G` measures the value, `H` measures the dual tests,
and the rational bilinear pairing `P` is represented by `A` in the test metric. The coefficient
`c` can include the hook number and the common denominator used to scale the lift. Its cost and
the period cost add before squaring; the input squared-length cost is paid only once. -/
theorem re_dotProduct_mulVec_comp_le_exp_of_period {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m n ℚ} {G : Matrix n n ℂ} {H : Matrix m m ℂ} {A : Matrix m n ℂ}
    (hP : P.map (algebraMap ℚ ℂ) = H * A) (hG : G = Aᴴ * H * A)
    (σ : ℂ ≃+* ℂ) (z : n → ℂ) (period : (m → ℂ) → ℂ) {c : ℂ} {N C B : ℝ}
    (hc : ‖σ c‖ ≤ exp N)
    (hvalue : ∀ v, v ⬝ᵥ (P.map (algebraMap ℚ ℂ) *ᵥ z) = c * period v)
    (hperiod : ∀ v, ‖σ (period v)‖ ≤ exp C * sqrt (exp B) *
      sqrt (((σ ∘ v) ⬝ᵥ (H *ᵥ star (σ ∘ v))).re)) :
    (star (σ ∘ z) ⬝ᵥ (G *ᵥ (σ ∘ z))).re ≤ exp (2 * (N + C) + B) := by
  calc
    _ ≤ ((exp N * exp C) * sqrt (exp B)) ^ 2 := by
      refine P.re_dotProduct_comp_le_of_forall_norm_map_dotProduct_le hP hG σ z fun v ↦ ?_
      rw [hvalue v, map_mul, norm_mul]
      simpa only [mul_assoc] using mul_le_mul hc (hperiod v) (norm_nonneg _) (exp_pos N).le
    _ = _ := by
      rw [mul_pow, sq_sqrt (exp_pos B).le, ← exp_add, ← exp_natCast_mul, Nat.cast_two, ← exp_add]

/-- The last-path period estimate gives the bound `exp (x^202 * b^2)` for a normalized
lift of a short form. The rational factor `q` is the clearing numerator (the hook factor
included), and `ε` permits a vanishing period identity. The budget for `q` is joint with
the period cost, while the short input form contributes only `x^99 * b^2` to the exponent. -/
theorem re_dotProduct_mulVec_comp_le_exp_of_lastPathPeriod {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m n ℚ} {G : Matrix n n ℂ} {H : Matrix m m ℂ} {A : Matrix m n ℂ}
    (hP : P.map (algebraMap ℚ ℂ) = H * A) (hG : G = Aᴴ * H * A)
    (σ : ℂ ≃+* ℂ) (z : n → ℂ) (period : (m → ℂ) → ℂ) {q : ℚ} {ε : ℂ} {x b : ℝ}
    (hx : 3 ≤ x) (hε : ‖σ ε‖ ≤ 1)
    (hq : ‖(q : ℂ)‖ * exp (x ^ 200 * b ^ 2) ≤ exp (x ^ 201 * b ^ 2))
    (hvalue : ∀ v, v ⬝ᵥ (P.map (algebraMap ℚ ℂ) *ᵥ z) = ((q : ℂ) * ε) * period v)
    (hperiod : ∀ v, ‖σ (period v)‖ ≤ exp (x ^ 200 * b ^ 2) * sqrt (exp (x ^ 99 * b ^ 2)) *
      sqrt (((σ ∘ v) ⬝ᵥ (H *ᵥ star (σ ∘ v))).re)) :
    (star (σ ∘ z) ⬝ᵥ (G *ᵥ (σ ∘ z))).re ≤ exp (x ^ 202 * b ^ 2) := by
  have hc : ‖σ ((q : ℂ) * ε)‖ ≤ exp (x ^ 201 * b ^ 2 - x ^ 200 * b ^ 2) := by
    rw [map_mul, map_ratCast, norm_mul, exp_sub, le_div_iff₀ (exp_pos _)]
    calc
      _ ≤ (‖(q : ℂ)‖ * 1) * exp (x ^ 200 * b ^ 2) := by gcongr
      _ ≤ _ := by simpa only [mul_one] using hq
  refine (re_dotProduct_mulVec_comp_le_exp_of_period hP hG σ z period hc hvalue hperiod).trans ?_
  apply exp_le_exp.mpr
  have hpow : x ^ 99 ≤ x ^ 201 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h : 2 * x ^ 201 + x ^ 99 ≤ x ^ 202 := calc
    _ ≤ 3 * x ^ 201 := by linarith
    _ ≤ _ := by
      rw [pow_succ' x 201]
      exact mul_le_mul_of_nonneg_right hx (by positivity)
  calc
    _ = (2 * x ^ 201 + x ^ 99) * b ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)

end TauCeti.ThetaLift
