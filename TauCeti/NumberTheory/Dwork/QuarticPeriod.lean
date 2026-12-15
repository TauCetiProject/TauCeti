/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Clausen

/-!
# The holomorphic period of the Dwork quartic family

The Dwork pencil of quartic K3 surfaces `∑ Xᵢ⁴ - 4t X₀X₁X₂X₃ = 0` has, in the coordinate
`z = (4t)⁻⁴` near the point of maximal unipotent monodromy `z = 0`, a distinguished holomorphic
period `w₀(z) = ∑ Aₙ zⁿ` with `Aₙ = (4n)! / (n!)⁴`. Its coefficients satisfy the first-order
recurrence `(n + 1)³ Aₙ₊₁ = 4 (4n + 1) (4n + 2) (4n + 3) Aₙ`, which is the coefficient form of the
Picard–Fuchs equation `θ³ w = 4z (4θ + 1) (4θ + 2) (4θ + 3) w`, `θ = z d/dz`, and which shows
`Aₙ = 256ⁿ (1/4)ₙ (1/2)ₙ (3/4)ₙ / (n!)³`. So `w₀(z)` is the generalized hypergeometric function
`₃F₂(1/4, 1/2, 3/4; 1, 1; 256 z)`.

Since `1/4 = 2 · 1/8`, `3/4 = 2 · 3/8`, `1/2 = 1/8 + 3/8` and `1 = 1/8 + 3/8 + 1/2`, Clausen's
formula `TauCeti.hasSum_ordinaryHypergeometric_sq` identifies this `₃F₂` with a square:
`w₀(z) = ₂F₁(1/8, 3/8; 1; 256 z)²` for `|256 z| < 1`. The rank-three Picard–Fuchs operator of the
quartic family is thus the symmetric square of a rank-two hypergeometric operator, the starting
point of the modular description of the mirror map of the quartic.

This file works with the series and its sum only; the geometric family and the identification of
`w₀` with a period integral are not constructed here.

## Main definitions

* `TauCeti.quarticA`: the coefficients `Aₙ = (4n)! / (n!)⁴`.
* `TauCeti.quarticW0`: the holomorphic period `w₀(z) = ∑ Aₙ zⁿ`.

## Main results

* `TauCeti.quarticA_succ`: the recurrence `(n + 1)³ Aₙ₊₁ = 4 (4n + 1) (4n + 2) (4n + 3) Aₙ`.
* `TauCeti.quarticA_eq_ascPochhammer`: `Aₙ = 256ⁿ (1/4)ₙ (1/2)ₙ (3/4)ₙ / (n!)³`.
* `TauCeti.quarticW0_eq_ordinaryHypergeometric_sq`: `w₀(z) = ₂F₁(1/8, 3/8; 1; 256 z)²` for
  `‖256 z‖ < 1`.
* `TauCeti.analyticOnNhd_quarticW0`: `w₀` is analytic on the disc `‖z‖ < 1/256`.
* `TauCeti.quarticW0_eq_regularizedHGFun`: `w₀(z) = ₃F₂(1/4, 1/2, 3/4; 1, 1; 256 z)` for
  `‖256 z‖ < 1`.

## References

* B. H. Lian, S.-T. Yau, *Mirror maps, modular relations and hypergeometric series I*,
  arXiv:hep-th/9507151, Proposition 3.1.
* H. Hartmann, *Period- and mirror-maps for the quartic K3*, Manuscripta Math. 141 (2013),
  391–422, arXiv:1101.4601, §4.8.
* T. Clausen, *Ueber die Fälle, wenn die Reihe von der Form … ein Quadrat von der Form … hat*,
  J. Reine Angew. Math. 3 (1828), 89–91.
-/

public section

namespace TauCeti

open scoped Nat

/-- The coefficients `Aₙ = (4n)! / (n!)⁴` of the holomorphic period of the Dwork quartic family.
They are the multinomial coefficients `(4n choose n, n, n, n)`. -/
def quarticA (n : ℕ) : ℚ := (4 * n)! / (n ! : ℚ) ^ 4

/-- The closed form `Aₙ = (4n)! / (n!)⁴` of the coefficients of the holomorphic period. -/
theorem quarticA_def (n : ℕ) : quarticA n = (4 * n)! / (n ! : ℚ) ^ 4 := (rfl)

/-- `A₀ = 1`. -/
@[simp]
theorem quarticA_zero : quarticA 0 = 1 := by
  simp [quarticA]

/-- The recurrence `(n + 1)³ Aₙ₊₁ = 4 (4n + 1) (4n + 2) (4n + 3) Aₙ` of the coefficients of the
holomorphic period of the Dwork quartic family. -/
theorem quarticA_succ (n : ℕ) :
    ((n : ℚ) + 1) ^ 3 * quarticA (n + 1) =
      4 * (4 * n + 1) * (4 * n + 2) * (4 * n + 3) * quarticA n := by
  have h : (4 * (n + 1))! = (4 * n + 4) * (4 * n + 3) * (4 * n + 2) * (4 * n + 1) * (4 * n)! := by
    rw [show 4 * (n + 1) = 4 * n + 3 + 1 by ring]
    simp only [Nat.factorial_succ]
    ring
  simp only [quarticA, h, Nat.factorial_succ]
  push_cast
  field_simp

/-- `A₁ = 24`: the coefficient of `z` in `w₀(z)`. -/
theorem quarticA_one : quarticA 1 = 24 := by
  have h := quarticA_succ 0
  norm_num at h
  linarith

/-- The coefficients of the holomorphic period of the Dwork quartic family are those of the
generalized hypergeometric series `₃F₂(1/4, 1/2, 3/4; 1, 1; 256 z)`:
`Aₙ = 256ⁿ (1/4)ₙ (1/2)ₙ (3/4)ₙ / (n!)³`, in every field of characteristic zero. -/
theorem quarticA_eq_ascPochhammer {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (quarticA n : K) = 256 ^ n * (ascPochhammer K n).eval (1 / 4) *
      (ascPochhammer K n).eval (1 / 2) * (ascPochhammer K n).eval (3 / 4) / (n ! : K) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := congrArg (Rat.cast : ℚ → K) (quarticA_succ n)
    push_cast at h
    have hn : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have hf : (n ! : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    rw [ih] at h
    simp only [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    apply mul_left_cancel₀ (pow_ne_zero 3 hn)
    rw [h]
    push_cast
    field_simp
    ring

/-- The holomorphic period `w₀(z) = ∑ (4n)! / (n!)⁴ zⁿ` of the Dwork quartic family, in the
coordinate `z = (4t)⁻⁴`. The series converges absolutely for `‖256 z‖ ≤ 1`, since
`Aₙ / 256ⁿ` decays like `n^(-3/2)`; the results here are proved on the open disc `‖256 z‖ < 1`
(`TauCeti.hasSum_quarticW0`). For `‖256 z‖ > 1` the series diverges and `w₀` takes the junk value
of `tsum`. -/
noncomputable def quarticW0 (z : ℂ) : ℂ := ∑' n : ℕ, (quarticA n : ℂ) * z ^ n

/-- The defining series `w₀(z) = ∑' n, Aₙ zⁿ` of the holomorphic period, at every `z`. -/
theorem quarticW0_def (z : ℂ) : quarticW0 z = ∑' n : ℕ, (quarticA n : ℂ) * z ^ n := (rfl)

/-- `w₀(0) = A₀ = 1`. -/
@[simp]
theorem quarticW0_zero : quarticW0 0 = 1 := by
  rw [quarticW0, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
  simp

/-- The parameters `a = 1/8`, `b = 3/8` satisfy the hypothesis of Clausen's formula: `2a + 2b = 1`
is not a nonpositive integer. -/
private theorem natCast_ne_neg_two_mul_add_two_mul (k : ℕ) :
    (k : ℂ) ≠ -(2 * (1 / 8) + 2 * (3 / 8)) := fun hk ↦ by
  have h := congrArg Complex.re hk
  norm_num at h
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- The series of `w₀` sums to the square of `₂F₁(1/8, 3/8; 1; 256 z)`: Clausen's formula at
`a = 1/8`, `b = 3/8`. -/
private theorem hasSum_quarticA_mul_pow {z : ℂ} (hz : ‖256 * z‖ < 1) :
    HasSum (fun n ↦ (quarticA n : ℂ) * z ^ n) (₂F₁ (1 / 8 : ℂ) (3 / 8) 1 (256 * z) ^ 2) := by
  have h := hasSum_ordinaryHypergeometric_sq (𝔸 := ℂ) (1 / 8 : ℂ) (3 / 8)
    natCast_ne_neg_two_mul_add_two_mul hz
  rw [show (1 / 8 + 3 / 8 + 1 / 2 : ℂ) = 1 by norm_num] at h
  convert h using 2 with n
  rw [quarticA_eq_ascPochhammer, smul_eq_mul, mul_pow]
  norm_num [ascPochhammer_eval_one]
  field_simp

/-- On the disc `‖256 z‖ < 1`, the series `∑ (4n)! / (n!)⁴ zⁿ` converges to `w₀(z)`. -/
theorem hasSum_quarticW0 {z : ℂ} (hz : ‖256 * z‖ < 1) :
    HasSum (fun n ↦ (quarticA n : ℂ) * z ^ n) (quarticW0 z) :=
  (hasSum_quarticA_mul_pow hz).summable.hasSum

/-- **The hypergeometric symmetric square.** On the disc `‖256 z‖ < 1`, the holomorphic period of
the Dwork quartic family is the square of a Gauss hypergeometric function:
`w₀(z) = ₂F₁(1/8, 3/8; 1; 256 z)²`. -/
theorem quarticW0_eq_ordinaryHypergeometric_sq {z : ℂ} (hz : ‖256 * z‖ < 1) :
    quarticW0 z = ₂F₁ (1 / 8 : ℂ) (3 / 8) 1 (256 * z) ^ 2 :=
  (hasSum_quarticA_mul_pow hz).tsum_eq

/-- The holomorphic period `w₀` of the Dwork quartic family is analytic on the disc
`‖z‖ < 1/256`, where it agrees with `₂F₁(1/8, 3/8; 1; 256 z)²`. -/
theorem analyticOnNhd_quarticW0 : AnalyticOnNhd ℂ quarticW0 (Metric.ball 0 (1 / 256)) := by
  have hball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 256)) : ‖256 * z‖ < 1 := by
    rw [mem_ball_zero_iff] at hz
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  intro z hz
  have hF : AnalyticAt ℂ (fun w : ℂ ↦ ₂F₁ (1 / 8 : ℂ) (3 / 8) 1 (256 * w) ^ 2) z :=
    ((analyticOnNhd_ordinaryHypergeometric ℂ (1 / 8 : ℂ) (3 / 8) 1 (256 * z)
      (mem_ball_zero_iff.2 (hball hz))).comp (analyticAt_const.mul analyticAt_id)).pow 2
  refine hF.congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  exact (quarticW0_eq_ordinaryHypergeometric_sq (hball hw)).symm

/-- On the disc `‖256 z‖ < 1`, the holomorphic period of the Dwork quartic family is the
generalized hypergeometric function `w₀(z) = ₃F₂(1/4, 1/2, 3/4; 1, 1; 256 z)`. Both lower
parameters are `1`, so the regularized function `Complex.regularizedHGFun` is the `₃F₂` itself. -/
theorem quarticW0_eq_regularizedHGFun {z : ℂ} (hz : ‖256 * z‖ < 1) :
    quarticW0 z = Complex.regularizedHGFun {1 / 4, 1 / 2, 3 / 4} {1, 1} (256 * z) := by
  have h := ordinaryHypergeometric_sq_eq_regularizedHGFun (1 / 8 : ℂ) (3 / 8)
    natCast_ne_neg_two_mul_add_two_mul hz
  rw [show (2 * (1 / 8) + 2 * (3 / 8) : ℂ) = 1 by norm_num,
    show (1 / 8 + 3 / 8 + 1 / 2 : ℂ) = 1 by norm_num, show (2 * (1 / 8) : ℂ) = 1 / 4 by norm_num,
    show (2 * (3 / 8) : ℂ) = 3 / 4 by norm_num, show (1 / 8 + 3 / 8 : ℂ) = 1 / 2 by norm_num,
    Complex.Gamma_one, one_mul, one_mul, Multiset.pair_comm (3 / 4 : ℂ) (1 / 2)] at h
  rw [quarticW0_eq_ordinaryHypergeometric_sq hz, h]

end TauCeti
