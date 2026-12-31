/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.BackwardError

/-!
# Accumulated rounding factors

The standard model of floating-point arithmetic describes a rounded result `y` of an exact
result `x` by `HasRelativeError u x y`: `y = x (1 + δ)` with `|δ| ≤ u`. A computation with `n`
roundings accumulates `n` such factors, and the classical bookkeeping device is the constant
`γ_n = roundingGamma u n = n u / (1 - n u)`, meaningful for `n u < 1` (at `n u = 1` it takes the
junk value `0`).

## Main definitions

* `TauCeti.HasRelativeError u x y`: `y = x (1 + δ)` for some `|δ| ≤ u`.
* `TauCeti.roundingGamma u n`: `γ_n = n u / (1 - n u)`.

## Main results

* `TauCeti.hasRelativeError_prod_zpow`: `∏ (1 + δᵢ) ^ ρᵢ = 1 + θ` with `|θ| ≤ γ_n` for
  `|δᵢ| ≤ u`, `ρᵢ = ±1` and `n u < 1`.
* `TauCeti.one_add_pow_sub_one_le_roundingGamma`: `(1 + u) ^ n - 1 ≤ γ_n` for `0 ≤ u` and
  `n u < 1`.
* `TauCeti.hasRelativeError_mul_of_roundingGamma`: for `|θ₁| ≤ γ_k`, `|θ₂| ≤ γ_j` and
  `(k + j) u < 1`, `(1 + θ₁)(1 + θ₂) = 1 + θ` with `|θ| ≤ γ_{k+j}`.
* `TauCeti.hasRelativeError_div_of_roundingGamma`: `(1 + θ_k) / (1 + θ_j)` is `1 + θ_{k+j}` for
  `j ≤ k` and `1 + θ_{k+2j}` for `j > k`.
* `TauCeti.roundingGamma_rules`: monotonicity, `γ_k γ_j ≤ γ_{min(k,j)}`, `i γ_k ≤ γ_{ik}`,
  `γ_k + u ≤ γ_{k+1}` and `γ_j + γ_k + γ_j γ_k ≤ γ_{j+k}`, for `0 ≤ u` and indices below
  the pole; the product bound requires `max(k, j) u ≤ 1/2`.
* `TauCeti.hasRelativeError_prod_of_mul_le`: `∏ (1 + δᵢ) = 1 + η` with `|η| ≤ 1.01 n u` when
  `n u ≤ 0.01`.
* `TauCeti.abs_sum_sub_sum_one_add_mul_le`: a computed sum `∑ (1 + θᵢ) fᵢ` with `|θᵢ| ≤ g` has
  forward error at most `g ∑ |fᵢ|`; `TauCeti.exists_eq_sum_one_add_mul_of_abs_sub_sum_le` is the
  converse.
* `TauCeti.abs_sub_add_le_of_abs_sub_le_min`: if `a`, `b` are within `(M u + ε) S` and
  `(N u + ε) T` of `A`, `B` with `|A| ≤ S`, `|B| ≤ T`, and `y` is within
  `min(u / (1 + u) |a + b|, |a|, |b|)` of `a + b`, then `y` is within `((M + N + 1) u + ε) (S + T)`
  of `A + B`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Lemma 3.1, p. 69, and Lemmas 3.3 and 3.4, p. 74.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  Definition 5.1 and (5.3), p. 166.
* C.-P. Jeannerod and S. M. Rump, *Improved error bounds for inner products in floating-point
  arithmetic*, SIAM J. Matrix Anal. Appl. 34 (2013), 338–344, for
  `abs_sub_add_le_of_abs_sub_le_min`.

The definitions, `HasRelativeError.abs_sub_le`, monotonicity, the composition rule
`roundingGamma_add_add_mul_le`, `abs_mul_sub_one_le`, `abs_mul_one_add_sub_le_of_abs_sub_le`,
`abs_zpow_one_add_sub_one_le` and
`hasRelativeError_prod_zpow` are adapted from `lean-NASC`
(https://github.com/bjbraams/lean-NASC), `NASC/FloatingPoint/RoundingError.lean` and
`NASC/Support/Algebra.lean`.
-/

public section

noncomputable section

namespace TauCeti

/-! ### The standard model -/

/-- The standard relative-error model: `y = x (1 + δ)` for some `|δ| ≤ u`. -/
@[expose] def HasRelativeError (u x y : ℝ) : Prop :=
  ∃ δ : ℝ, |δ| ≤ u ∧ y = x * (1 + δ)

/-- Unfolding `HasRelativeError`. -/
theorem hasRelativeError_iff {u x y : ℝ} :
    HasRelativeError u x y ↔ ∃ δ : ℝ, |δ| ≤ u ∧ y = x * (1 + δ) := Iff.rfl

/-- A relative error bound gives the absolute error bound `|y - x| ≤ u |x|`. -/
theorem HasRelativeError.abs_sub_le {u x y : ℝ} (h : HasRelativeError u x y) :
    |y - x| ≤ u * |x| := by
  obtain ⟨δ, hδ, rfl⟩ := h
  rw [show x * (1 + δ) - x = x * δ by ring, abs_mul, mul_comm u]
  exact mul_le_mul_of_nonneg_left hδ (abs_nonneg x)

/-- The relative-error model maps an exact `0` to `0`. -/
theorem HasRelativeError.eq_zero {u y : ℝ} (h : HasRelativeError u 0 y) : y = 0 := by
  obtain ⟨δ, -, rfl⟩ := h
  exact zero_mul _

/-- For a nonzero exact value, the relative-error model is equivalent to an absolute-error bound. -/
theorem hasRelativeError_iff_abs_sub_le {u x y : ℝ} (hx : x ≠ 0) :
    HasRelativeError u x y ↔ |y - x| ≤ u * |x| := by
  refine ⟨HasRelativeError.abs_sub_le, fun h ↦ ?_⟩
  refine ⟨(y - x) / x, ?_, ?_⟩
  · rwa [abs_div, div_le_iff₀ (abs_pos.2 hx)]
  · field_simp
    ring

/-- A relative error bound `u` about the exact value `1` means `|y - 1| ≤ u`. -/
theorem hasRelativeError_one_left_iff {u y : ℝ} : HasRelativeError u 1 y ↔ |y - 1| ≤ u := by
  simpa using (hasRelativeError_iff_abs_sub_le (u := u) (y := y) one_ne_zero)

/-- An exact result satisfies every nonnegative relative-error bound. -/
@[simp]
theorem hasRelativeError_self {u x : ℝ} (hu : 0 ≤ u) : HasRelativeError u x x :=
  ⟨0, by simpa using hu, by simp⟩

/-- A relative-error bound is nonnegative. -/
theorem HasRelativeError.nonneg {u x y : ℝ} (h : HasRelativeError u x y) : 0 ≤ u := by
  obtain ⟨δ, hδ, _⟩ := h
  exact (abs_nonneg δ).trans hδ

/-- A relative error bound can be enlarged. -/
theorem HasRelativeError.mono {u v x y : ℝ} (h : HasRelativeError u x y) (huv : u ≤ v) :
    HasRelativeError v x y :=
  let ⟨δ, hδ, hy⟩ := h
  ⟨δ, hδ.trans huv, hy⟩

/-! ### The constants `γ_n` -/

/-- The accumulated rounding constant `γ_n = n u / (1 - n u)`, used only under `n u < 1`. -/
@[expose] def roundingGamma (u : ℝ) (n : ℕ) : ℝ := n * u / (1 - n * u)

/-- Unfolding `roundingGamma`. -/
theorem roundingGamma_def (u : ℝ) (n : ℕ) : roundingGamma u n = n * u / (1 - n * u) := rfl

/-- `γ_0 = 0`. -/
@[simp]
theorem roundingGamma_zero (u : ℝ) : roundingGamma u 0 = 0 := by
  simp [roundingGamma_def]

/-- With zero unit roundoff, the accumulated rounding constant is zero. -/
@[simp]
theorem roundingGamma_zero_left (n : ℕ) : roundingGamma 0 n = 0 := by
  simp [roundingGamma_def]

/-- `γ_n ≥ 0` for `0 ≤ u` and `n u < 1`. -/
theorem roundingGamma_nonneg {u : ℝ} {n : ℕ} (hu : 0 ≤ u) (hn : (n : ℝ) * u < 1) :
    0 ≤ roundingGamma u n :=
  div_nonneg (by positivity) (sub_nonneg.2 hn.le)

/-- `γ_n < 0` for `u < 0` and `n > 0`. -/
theorem roundingGamma_neg {u : ℝ} {n : ℕ} (hu : u < 0) (hn : 0 < n) : roundingGamma u n < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by exact_mod_cast hn) hu)
    (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- The condition `k u < 1` passes to smaller indices, for every sign of `u`. -/
theorem natCast_mul_lt_one_of_le {u : ℝ} {j k : ℕ} (hjk : j ≤ k) (hk : (k : ℝ) * u < 1) :
    (j : ℝ) * u < 1 := by
  rcases le_total 0 u with hu | hu
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hjk) hu).trans_lt hk
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) hu).trans_lt one_pos

/-- `u < 1` follows from `k u < 1` for `1 ≤ k`, for every sign of `u`. -/
theorem lt_one_of_natCast_mul_lt_one {u : ℝ} {k : ℕ} (hk : 1 ≤ k) (h : (k : ℝ) * u < 1) :
    u < 1 := by
  simpa using natCast_mul_lt_one_of_le hk h

/-- **Monotonicity**: `γ_j ≤ γ_k` for `0 ≤ u`, `j ≤ k` and `k u < 1`. -/
theorem roundingGamma_mono {u : ℝ} {j k : ℕ} (hu : 0 ≤ u) (hjk : j ≤ k)
    (hk : (k : ℝ) * u < 1) : roundingGamma u j ≤ roundingGamma u k := by
  have hle : (j : ℝ) * u ≤ k * u := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hjk) hu
  rw [roundingGamma_def, roundingGamma_def,
    div_le_div_iff₀ (sub_pos.2 (hle.trans_lt hk)) (sub_pos.2 hk)]
  nlinarith

/-- **Composition**: `γ_j + γ_k + γ_j γ_k ≤ γ_{j+k}` for `(j + k) u < 1`. -/
theorem roundingGamma_add_add_mul_le {u : ℝ} {j k : ℕ} (h : ((j + k : ℕ) : ℝ) * u < 1) :
    roundingGamma u j + roundingGamma u k + roundingGamma u j * roundingGamma u k ≤
      roundingGamma u (j + k) := by
  have ha' : 0 < 1 - j * u := sub_pos.2 (natCast_mul_lt_one_of_le (Nat.le_add_right j k) h)
  have hb' : 0 < 1 - k * u := sub_pos.2 (natCast_mul_lt_one_of_le (Nat.le_add_left k j) h)
  push_cast at h
  have hab : 0 < 1 - (j * u + k * u) := by linarith
  simp only [roundingGamma_def, Nat.cast_add, add_mul]
  rw [div_add_div _ _ ha'.ne' hb'.ne', div_mul_div_comm, ← add_div,
    div_le_div_iff₀ (mul_pos ha' hb') hab]
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    (Nat.cast_nonneg k : (0 : ℝ) ≤ k)) (sq_nonneg u)]

/-- `u ≤ γ_1` for `u < 1`. -/
theorem le_roundingGamma_one {u : ℝ} (h : u < 1) : u ≤ roundingGamma u 1 := by
  rw [roundingGamma_def, Nat.cast_one, one_mul, le_div_iff₀ (sub_pos.2 h)]
  nlinarith [sq_nonneg u]

/-- `γ_k + u ≤ γ_{k+1}` for `(k + 1) u < 1`. -/
theorem roundingGamma_add_le {u : ℝ} {k : ℕ} (h : ((k + 1 : ℕ) : ℝ) * u < 1) :
    roundingGamma u k + u ≤ roundingGamma u (k + 1) := by
  have h1 : 0 < 1 - ((1 : ℕ) : ℝ) * u := sub_pos.2 (natCast_mul_lt_one_of_le (by omega) h)
  have hk : 0 < 1 - (k : ℝ) * u := sub_pos.2 (natCast_mul_lt_one_of_le (by omega) h)
  rw [Nat.cast_one, one_mul] at h1
  have hγ := roundingGamma_add_add_mul_le (j := k) (k := 1) h
  have : 0 ≤ roundingGamma u k * roundingGamma u 1 := by
    have hku : 0 ≤ (k : ℝ) * u * (1 * u) := by
      have := mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (mul_self_nonneg u)
      linarith [show (k : ℝ) * u * (1 * u) = k * (u * u) by ring]
    rw [roundingGamma_def, roundingGamma_def, div_mul_div_comm, Nat.cast_one]
    exact div_nonneg hku (mul_pos hk (by linarith)).le
  linarith [le_roundingGamma_one (u := u) (by linarith)]

/-- `γ_k ≤ 1` when `2 k u ≤ 1`. -/
theorem roundingGamma_le_one {u : ℝ} {k : ℕ} (hk : (k : ℝ) * u ≤ 1 / 2) :
    roundingGamma u k ≤ 1 := by
  rw [roundingGamma_def, div_le_one (by linarith)]
  linarith

/-- `γ_k < 1` when `2 k u < 1`. -/
theorem roundingGamma_lt_one {u : ℝ} {k : ℕ} (hk : (k : ℝ) * u < 1 / 2) :
    roundingGamma u k < 1 := by
  rw [roundingGamma_def, div_lt_one (by linarith)]
  linarith

/-- `γ_k γ_j ≤ γ_{min(k,j)}` when `0 ≤ u` and `max(k, j) u ≤ 1/2`. -/
theorem roundingGamma_mul_roundingGamma_le {u : ℝ} {j k : ℕ} (hu : 0 ≤ u)
    (h : ((max j k : ℕ) : ℝ) * u ≤ 1 / 2) :
    roundingGamma u k * roundingGamma u j ≤ roundingGamma u (min k j) := by
  have hj : (j : ℝ) * u ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_max_left j k)) hu).trans h
  have hk : (k : ℝ) * u ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_max_right j k)) hu).trans h
  have hj0 := roundingGamma_nonneg hu (hj.trans_lt (by norm_num))
  have hk0 := roundingGamma_nonneg hu (hk.trans_lt (by norm_num))
  rcases le_total k j with hkj | hjk
  · rw [min_eq_left hkj]
    exact (mul_le_mul_of_nonneg_left (roundingGamma_le_one hj) hk0).trans_eq (mul_one _)
  · rw [min_eq_right hjk]
    exact (mul_le_mul_of_nonneg_right (roundingGamma_le_one hk) hj0).trans_eq (one_mul _)

/-- `i γ_k ≤ γ_{ik}` for `i k u < 1`. -/
theorem natCast_mul_roundingGamma_le {u : ℝ} {i k : ℕ} (h : ((i * k : ℕ) : ℝ) * u < 1) :
    i * roundingGamma u k ≤ roundingGamma u (i * k) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  have hk : 0 < 1 - (k : ℝ) * u :=
    sub_pos.2 (natCast_mul_lt_one_of_le (Nat.le_mul_of_pos_left k hi) h)
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  rw [roundingGamma_def, roundingGamma_def, ← mul_div_assoc, Nat.cast_mul,
    div_le_div_iff₀ hk (by push_cast at h; linarith)]
  -- The difference of the two sides is `i (i - 1) k² u²`.
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ i) (by linarith : (0 : ℝ) ≤ i - 1))
    (sq_nonneg ((k : ℝ) * u))]

/-- **Inequalities between the `γ_k`**: monotonicity, `γ_k γ_j ≤ γ_{min(k,j)}`, `i γ_k ≤ γ_{ik}`,
`γ_k + u ≤ γ_{k+1}` and `γ_j + γ_k + γ_j γ_k ≤ γ_{j+k}`. -/
theorem roundingGamma_rules {u : ℝ} (hu : 0 ≤ u) :
    (∀ j k : ℕ, j ≤ k → (k : ℝ) * u < 1 → roundingGamma u j ≤ roundingGamma u k) ∧
      (∀ j k : ℕ, ((max j k : ℕ) : ℝ) * u ≤ 1 / 2 →
        roundingGamma u k * roundingGamma u j ≤ roundingGamma u (min k j)) ∧
      (∀ i k : ℕ, ((i * k : ℕ) : ℝ) * u < 1 → i * roundingGamma u k ≤ roundingGamma u (i * k)) ∧
      (∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * u < 1 → roundingGamma u k + u ≤ roundingGamma u (k + 1)) ∧
      (∀ j k : ℕ, ((j + k : ℕ) : ℝ) * u < 1 →
        roundingGamma u j + roundingGamma u k + roundingGamma u j * roundingGamma u k ≤
          roundingGamma u (j + k)) :=
  ⟨fun _ _ hjk hk ↦ roundingGamma_mono hu hjk hk,
    fun _ _ h ↦ roundingGamma_mul_roundingGamma_le hu h,
    fun _ _ h ↦ natCast_mul_roundingGamma_le h,
    fun _ h ↦ roundingGamma_add_le h,
    fun _ _ h ↦ roundingGamma_add_add_mul_le h⟩

/-! ### Products and quotients of rounding factors -/

/-- `|a b - 1| ≤ p + q + p q` when `|a - 1| ≤ p` and `|b - 1| ≤ q`. -/
theorem abs_mul_sub_one_le {a b p q : ℝ} (ha : |a - 1| ≤ p) (hb : |b - 1| ≤ q) :
    |a * b - 1| ≤ p + q + p * q := by
  rw [show a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact add_le_add ((abs_add_le _ _).trans (add_le_add ha hb))
    (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))

/-- An absolute error `|a - b| ≤ p w` with `|b| ≤ w`, followed by a relative perturbation
`a (1 + δ)` with `|δ| ≤ q`, has absolute error at most `(p + q + p q) w`. -/
theorem abs_mul_one_add_sub_le_of_abs_sub_le {a b δ p q w : ℝ} (hab : |a - b| ≤ p * w)
    (hb : |b| ≤ w) (hδ : |δ| ≤ q) : |a * (1 + δ) - b| ≤ (p + q + p * q) * w := by
  have ha : |a| ≤ p * w + w := by
    simpa using (abs_add_le (a - b) b).trans (add_le_add hab hb)
  rw [show a * (1 + δ) - b = (a - b) + a * δ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  nlinarith [mul_le_mul ha hδ (abs_nonneg _) ((abs_nonneg _).trans ha)]

/-- The growth of the first accumulator `s` and of the sum `A` of the magnitudes of the rounding
errors in one step, relative to the sum `T` of the magnitudes of the terms. -/
theorem abs_le_mul_one_add_and_add_abs_le {u a s s' x e A T : ℝ} (hu : 0 ≤ u) (ha : 1 ≤ a)
    (hs : |s| ≤ a * T) (hA : A ≤ (a - 1) * T) (hs' : |s'| ≤ (1 + u) * |s + x|)
    (he : |e| ≤ u * |s + x|) :
    |s'| ≤ a * (1 + u) * (T + |x|) ∧ A + |e| ≤ (a * (1 + u) - 1) * (T + |x|) := by
  have hsx : |s + x| ≤ a * T + a * |x| :=
    (abs_add_le s x).trans (add_le_add hs (le_mul_of_one_le_left (abs_nonneg x) ha))
  have hx := mul_nonneg (sub_nonneg.2 ha) (abs_nonneg x)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hsx (add_nonneg zero_le_one hu)]
  · nlinarith [mul_le_mul_of_nonneg_left hsx hu]

/-- Adding `d` with relative error at most `u` updates the absolute error coefficient
from `b - 1` to `b * (1 + u) - 1` and the magnitude bound from `A` to `A + |d|`. -/
theorem HasRelativeError.abs_sub_add_le {u b e e' E d A : ℝ}
    (he' : HasRelativeError u (e + d) e') (hb : 1 ≤ b)
    (hE : |E| ≤ A) (he : |e - E| ≤ (b - 1) * A) :
    |e' - (E + d)| ≤ (b * (1 + u) - 1) * (A + |d|) := by
  obtain ⟨δ, hδ, rfl⟩ := he'
  have hprev : |e + d - (E + d)| ≤ (b - 1) * (A + |d|) := by
    rw [add_sub_add_right_eq_sub]
    exact he.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg d))
      (sub_nonneg.mpr hb))
  refine (abs_mul_one_add_sub_le_of_abs_sub_le hprev
    ((abs_add_le E d).trans (add_le_add hE le_rfl)) hδ).trans_eq ?_
  ring

/-- Combining two approximate sums with a rounded addition, the step of the Jeannerod–Rump bound
`FreeAddMagma.abs_roundedEval_sub_sum_map_leaves_le_of_hasRelativeError`. Let `a`, `b`
approximate `A`, `B`, with `|A| ≤ S`, `|B| ≤ T` and errors at most `(M u + ε) S` and
`(N u + ε) T`, where `M, N ≥ 0` and `ε ≤ u`. If `y` approximates `a + b` with error at most
`u / (1 + u) |a + b|`, `|a|` and `|b|`, then its error from `A + B` is at most
`((M + N + 1) u + ε) (S + T)`. -/
theorem abs_sub_add_le_of_abs_sub_le_min {A B a b y S T M N u ε : ℝ} (hM : 0 ≤ M)
    (hN : 0 ≤ N) (hε : ε ≤ u) (hA : |A| ≤ S) (hB : |B| ≤ T) (ha : |a - A| ≤ (M * u + ε) * S)
    (hb : |b - B| ≤ (N * u + ε) * T) (hy : |y - (a + b)| ≤ u / (1 + u) * |a + b|)
    (hymin : |y - (a + b)| ≤ min |a| |b|) :
    |y - (A + B)| ≤ ((M + N + 1) * u + ε) * (S + T) := by
  have hS : 0 ≤ S := (abs_nonneg A).trans hA
  have hT : 0 ≤ T := (abs_nonneg B).trans hB
  have ha' : |a| ≤ S + (M + 1) * u * S := by
    linarith [abs_sub_abs_le_abs_sub a A, mul_le_mul_of_nonneg_right hε hS]
  have hb' : |b| ≤ T + (N + 1) * u * T := by
    linarith [abs_sub_abs_le_abs_sub b B, mul_le_mul_of_nonneg_right hε hT]
  have hra := (le_min_iff.1 hymin).1
  have hrb := (le_min_iff.1 hymin).2
  -- The rounding error at this addition is within the budget `(N + 1) u S + (M + 1) u T` left by
  -- the errors of `a` and `b`.
  have hδ : |y - (a + b)| ≤ (N + 1) * u * S + (M + 1) * u * T := by
    rcases lt_or_ge u 0 with hu | hu₀
    · -- For `u < 0` both error budgets are negative, so `S = T = 0` and `a = 0`.
      have hS0 : S = 0 := by
        by_contra hS0
        have := mul_neg_of_neg_of_pos (by nlinarith : M * u + ε < 0) (hS.lt_of_ne' hS0)
        linarith [abs_nonneg (a - A)]
      have hT0 : T = 0 := by
        by_contra hT0
        have := mul_neg_of_neg_of_pos (by nlinarith : N * u + ε < 0) (hT.lt_of_ne' hT0)
        linarith [abs_nonneg (b - B)]
      subst hS0 hT0
      linarith [abs_nonneg a]
    have hMu := mul_nonneg hM hu₀
    have hNu := mul_nonneg hN hu₀
    have hu1 : 0 < 1 + u := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hu1] at hy
    have hab := mul_le_mul_of_nonneg_left ((abs_add_le a b).trans (add_le_add ha' hb')) hu₀
    -- Bound the error by the summand of the smaller absolute sum if that sum is at most `u` times
    -- the other one, and by `u / (1 + u) |a + b|` otherwise.
    rcases le_total S T with hST | hTS
    · rcases le_or_gt S (u * T) with hSu | hSu
      · nlinarith [mul_nonneg hNu hS, mul_nonneg hMu (sub_nonneg.2 hST)]
      · nlinarith [abs_nonneg (y - (a + b)), mul_nonneg hN (sub_nonneg.2 hSu.le),
          mul_nonneg hNu hS, mul_nonneg hM hT, mul_nonneg hMu (sub_nonneg.2 hST)]
    · rcases le_or_gt T (u * S) with hTu | hTu
      · nlinarith [mul_nonneg hMu hT, mul_nonneg hNu (sub_nonneg.2 hTS)]
      · nlinarith [abs_nonneg (y - (a + b)), mul_nonneg hM (sub_nonneg.2 hTu.le),
          mul_nonneg hMu hT, mul_nonneg hN hS, mul_nonneg hNu (sub_nonneg.2 hTS)]
  have hsplit : y - (A + B) = (y - (a + b)) + (a - A) + (b - B) := by ring
  rw [hsplit]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  linarith

/-- `|(1 + θ₁)(1 + θ₂) - 1| ≤ γ_{k+j}` for `|θ₁| ≤ γ_k`, `|θ₂| ≤ γ_j` and `(k + j) u < 1`. -/
theorem abs_one_add_mul_one_add_sub_one_le {u θ₁ θ₂ : ℝ} {k j : ℕ}
    (h : ((k + j : ℕ) : ℝ) * u < 1) (h₁ : |θ₁| ≤ roundingGamma u k)
    (h₂ : |θ₂| ≤ roundingGamma u j) :
    |(1 + θ₁) * (1 + θ₂) - 1| ≤ roundingGamma u (k + j) :=
  (abs_mul_sub_one_le (by simpa using h₁) (by simpa using h₂)).trans
    (roundingGamma_add_add_mul_le h)

/-- **Product rule**: for `|θ₁| ≤ γ_k`, `|θ₂| ≤ γ_j` and `(k + j) u < 1`,
`(1 + θ₁)(1 + θ₂) = 1 + θ` with `|θ| ≤ γ_{k+j}`. -/
theorem hasRelativeError_mul_of_roundingGamma {u θ₁ θ₂ : ℝ} {k j : ℕ}
    (h : ((k + j : ℕ) : ℝ) * u < 1) (h₁ : |θ₁| ≤ roundingGamma u k)
    (h₂ : |θ₂| ≤ roundingGamma u j) :
    HasRelativeError (roundingGamma u (k + j)) 1 ((1 + θ₁) * (1 + θ₂)) :=
  hasRelativeError_one_left_iff.2 (abs_one_add_mul_one_add_sub_one_le h h₁ h₂)

/-- A rounded sum `r` of the rounded products `a' w` and `b' z`, with `a'`, `b'` within `η |a|`,
`η |b|` of `a`, `b`, is within `((1 + η)(1 + γ₂) - 1) (|a| |w| + |b| |z|)` of `a w + b z`. -/
theorem abs_sub_mul_add_mul_le_of_hasRelativeError {u η a a' b b' w z α β r : ℝ} (h2 : 2 * u < 1)
    (ha : |a' - a| ≤ η * |a|) (hb : |b' - b| ≤ η * |b|) (hα : HasRelativeError u (a' * w) α)
    (hβ : HasRelativeError u (b' * z) β) (hr : HasRelativeError u (α + β) r) :
    |r - (a * w + b * z)| ≤ ((1 + η) * (1 + roundingGamma u 2) - 1) * (|a| * |w| + |b| * |z|) := by
  obtain ⟨δ₁, hδ₁, rfl⟩ := hα
  obtain ⟨δ₂, hδ₂, rfl⟩ := hβ
  obtain ⟨δ₃, hδ₃, rfl⟩ := hr
  have hu1 : u ≤ roundingGamma u 1 := le_roundingGamma_one (by linarith [abs_nonneg δ₁])
  have hγ {δ : ℝ} (hδ : |δ| ≤ u) : |(1 + δ) * (1 + δ₃) - 1| ≤ roundingGamma u 2 :=
    abs_one_add_mul_one_add_sub_one_le (k := 1) (j := 1) (by norm_num; linarith)
      (hδ.trans hu1) (hδ₃.trans hu1)
  have h₁ := abs_mul_one_add_sub_le_of_abs_sub_le ha le_rfl (hγ hδ₁)
  have h₂ := abs_mul_one_add_sub_le_of_abs_sub_le hb le_rfl (hγ hδ₂)
  rw [show (a' * w * (1 + δ₁) + b' * z * (1 + δ₂)) * (1 + δ₃) - (a * w + b * z) =
      (a' * (1 + ((1 + δ₁) * (1 + δ₃) - 1)) - a) * w +
        (b' * (1 + ((1 + δ₂) * (1 + δ₃) - 1)) - b) * z by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg w))
    (mul_le_mul_of_nonneg_right h₂ (abs_nonneg z))).trans_eq (by ring)

/-- A single factor `(1 + δ) ^ (±1)` with `|δ| ≤ u < 1` is within `γ_1` of `1`. -/
theorem abs_zpow_one_add_sub_one_le {u δ : ℝ} (h : u < 1) (hδ : |δ| ≤ u) {ρ : ℤ}
    (hρ : ρ = 1 ∨ ρ = -1) : |(1 + δ) ^ ρ - 1| ≤ roundingGamma u 1 := by
  have hu : 0 ≤ u := (abs_nonneg δ).trans hδ
  rcases hρ with rfl | rfl
  · simpa using hδ.trans (le_roundingGamma_one h)
  · have hd : 0 < 1 + δ := by linarith [(abs_le.1 hδ).1]
    simp only [zpow_neg_one, roundingGamma_def, Nat.cast_one, one_mul]
    have heq : |(1 + δ)⁻¹ - 1| = |δ| / (1 + δ) := by
      have hid : (1 + δ)⁻¹ - 1 = -δ / (1 + δ) := by
        field_simp
        ring
      simp [hid, abs_div, abs_of_pos hd]
    rw [heq]
    exact (div_le_div_of_nonneg_right hδ hd.le).trans
      (div_le_div_of_nonneg_left hu (sub_pos.2 h) (by linarith [(abs_le.1 hδ).1]))

/-- Dividing a factor `1 + θ` with `|θ| ≤ γ_k` by one rounding factor `1 + δ` with `|δ| ≤ u`
gives `|(1 + θ)(1 + δ)⁻¹ - 1| ≤ γ_{k+1}`, for `(k + 1) u < 1`. -/
theorem abs_one_add_mul_inv_one_add_sub_one_le {u θ δ : ℝ} {k : ℕ}
    (h : ((k + 1 : ℕ) : ℝ) * u < 1) (hθ : |θ| ≤ roundingGamma u k) (hδ : |δ| ≤ u) :
    |(1 + θ) * (1 + δ)⁻¹ - 1| ≤ roundingGamma u (k + 1) := by
  have hinv : |(1 + δ)⁻¹ - 1| ≤ roundingGamma u 1 := by
    simpa using abs_zpow_one_add_sub_one_le (lt_one_of_natCast_mul_lt_one (by omega) h) hδ
      (ρ := -1) (Or.inr rfl)
  simpa using abs_one_add_mul_one_add_sub_one_le h hθ hinv

/-- **Products of rounding factors**: `∏ (1 + δᵢ) ^ ρᵢ = 1 + θ` with `|θ| ≤ γ_n`, for `|δᵢ| ≤ u`,
`ρᵢ = ±1` and `n u < 1`. -/
theorem hasRelativeError_prod_zpow {u : ℝ} {n : ℕ} (hn : (n : ℝ) * u < 1)
    {δ : Fin n → ℝ} (hδ : ∀ j, |δ j| ≤ u) {ρ : Fin n → ℤ} (hρ : ∀ j, ρ j = 1 ∨ ρ j = -1) :
    HasRelativeError (roundingGamma u n) 1 (∏ j, (1 + δ j) ^ ρ j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hu : 0 ≤ u := (abs_nonneg _).trans (hδ 0)
    have hn' : ((n + 1 : ℕ) : ℝ) * u < 1 := by exact_mod_cast hn
    have hu1 : u < 1 := lt_one_of_natCast_mul_lt_one (by omega) hn'
    have htail : (n : ℝ) * u < 1 := by push_cast at hn'; nlinarith
    have ih' := hasRelativeError_one_left_iff.1 (ih htail (fun i ↦ hδ i.succ) fun i ↦ hρ i.succ)
    rw [hasRelativeError_one_left_iff, Fin.prod_univ_succ]
    refine (abs_mul_sub_one_le (abs_zpow_one_add_sub_one_le hu1 (hδ 0) (hρ 0)) ih').trans ?_
    have := roundingGamma_add_add_mul_le (j := 1) (k := n) (by rwa [add_comm])
    rwa [add_comm 1 n] at this

/-- `(1 + u) ^ n - 1 ≤ γ_n` for `0 ≤ u` and `n u < 1`: the growth of `n` rounding factors
`1 + u` is bounded by `γ_n`. -/
theorem one_add_pow_sub_one_le_roundingGamma {u : ℝ} {n : ℕ} (hu : 0 ≤ u)
    (hn : (n : ℝ) * u < 1) : (1 + u) ^ n - 1 ≤ roundingGamma u n := by
  have h := hasRelativeError_one_left_iff.1 (hasRelativeError_prod_zpow hn (δ := fun _ ↦ u)
    (fun _ ↦ (abs_of_nonneg hu).le) (ρ := fun _ ↦ 1) fun _ ↦ Or.inl rfl)
  simp only [zpow_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact (le_abs_self _).trans h

/-- `|(1 + θ₁) / (1 + θ₂) - 1| ≤ (g₁ + g₂) / (1 - g₂)` when `|θ₁| ≤ g₁` and `|θ₂| ≤ g₂ < 1`. -/
theorem abs_one_add_div_one_add_sub_one_le {θ₁ θ₂ g₁ g₂ : ℝ} (h₁ : |θ₁| ≤ g₁) (h₂ : |θ₂| ≤ g₂)
    (hg : g₂ < 1) : |(1 + θ₁) / (1 + θ₂) - 1| ≤ (g₁ + g₂) / (1 - g₂) := by
  have hd : 0 < 1 + θ₂ := by linarith [(abs_le.1 h₂).1]
  rw [div_sub_one hd.ne', show 1 + θ₁ - (1 + θ₂) = θ₁ - θ₂ by ring, abs_div, abs_of_pos hd]
  exact div_le_div₀ (by linarith [abs_nonneg θ₁, abs_nonneg θ₂])
    ((abs_sub _ _).trans (add_le_add h₁ h₂)) (by linarith) (by linarith [(abs_le.1 h₂).1])

/-- **Quotient rule**: `(1 + θ_k) / (1 + θ_j)` is `1 + θ_{k+j}` if `j ≤ k` and `(k + j) u < 1`,
and `1 + θ_{k+2j}` if `j > k` and `(k + 2j) u < 1`. -/
theorem hasRelativeError_div_of_roundingGamma {u θ₁ θ₂ : ℝ} {k j : ℕ}
    (h₁ : |θ₁| ≤ roundingGamma u k) (h₂ : |θ₂| ≤ roundingGamma u j) :
    (j ≤ k → ((k + j : ℕ) : ℝ) * u < 1 →
        HasRelativeError (roundingGamma u (k + j)) 1 ((1 + θ₁) / (1 + θ₂))) ∧
      (k < j → ((k + 2 * j : ℕ) : ℝ) * u < 1 →
        HasRelativeError (roundingGamma u (k + 2 * j)) 1 ((1 + θ₁) / (1 + θ₂))) := by
  rcases le_or_gt 0 u with hu | hu
  swap
  · -- For `u < 0`, only `γ_0 = 0` can bound an absolute value, so `θ₁ = θ₂ = 0`.
    have hθ {n : ℕ} {θ : ℝ} (hθ : |θ| ≤ roundingGamma u n) : n = 0 := by
      by_contra hn
      exact (abs_nonneg θ).not_gt (hθ.trans_lt (roundingGamma_neg hu (Nat.pos_of_ne_zero hn)))
    obtain rfl := hθ h₁
    obtain rfl := hθ h₂
    simp only [roundingGamma_zero, abs_nonpos_iff] at h₁ h₂
    simp [h₁, h₂]
  -- With `a = k u` and `b = j u`, `(γ_k + γ_j) / (1 - γ_j) = (a + b - 2ab) / ((1 - a)(1 - 2b))`.
  -- The left branch of `hb` uses `b² ≤ ab` (from `j ≤ k`) to bound by `γ_{k+j}`.
  -- The right branch sets `m = k + 2j`, whose larger index absorbs the remaining `b²` term.
  have key (m : ℕ) (hm : ((k + j : ℕ) : ℝ) * u ≤ (m : ℝ) * u) (hjm : ((2 * j : ℕ) : ℝ) * u ≤ m * u)
      (hmu : (m : ℝ) * u < 1) (hb : (j : ℝ) * u * ((j : ℝ) * u) ≤ k * u * (j * u) ∨
        (k + 2 * j : ℕ) = m) :
      HasRelativeError (roundingGamma u m) 1 ((1 + θ₁) / (1 + θ₂)) := by
    push_cast at hm hjm
    have ha : 0 ≤ (k : ℝ) * u := by positivity
    have hb0 : 0 ≤ (j : ℝ) * u := by positivity
    have ha1 : 0 < 1 - k * u := by linarith
    have hb1 : 0 < 1 - 2 * (j * u) := by linarith
    have hb1' : 0 < 1 - j * u := by linarith
    have hm1 : 0 < 1 - m * u := by linarith
    have hγj : roundingGamma u j < 1 := by
      rw [roundingGamma_def, div_lt_one hb1']; linarith
    rw [hasRelativeError_one_left_iff]
    refine (abs_one_add_div_one_add_sub_one_le h₁ h₂ hγj).trans ?_
    have heq : (roundingGamma u k + roundingGamma u j) / (1 - roundingGamma u j) =
        (k * u + j * u - 2 * (k * u) * (j * u)) / ((1 - k * u) * (1 - 2 * (j * u))) := by
      simp only [roundingGamma_def]
      field_simp (disch := nlinarith)
      ring
    rw [heq, roundingGamma_def, div_le_div_iff₀ (mul_pos ha1 hb1) hm1]
    rcases hb with hb | hb
    · nlinarith [mul_nonneg ha hb0, mul_nonneg (mul_nonneg ha hb0) hb0]
    · rw [← hb] at hm1 ⊢
      push_cast at hm1 ⊢
      nlinarith [mul_nonneg ha hb0, mul_nonneg (mul_nonneg ha hb0) hb0]
  have hcast {a b : ℕ} (hab : a ≤ b) : (a : ℝ) * u ≤ b * u :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) hu
  refine ⟨fun hjk h ↦ key (k + j) le_rfl (hcast (by omega)) h (Or.inl ?_),
    fun hkj h ↦ key (k + 2 * j) (hcast (by omega)) (hcast (by omega)) h (Or.inr rfl)⟩
  exact mul_le_mul_of_nonneg_right (hcast hjk) (by positivity)

/-! ### The `1.01 n u` bound -/

/-- **The `1.01 n u` bound**: for `|δᵢ| ≤ u` and `n u ≤ 0.01`, `∏ (1 + δᵢ) = 1 + η` with
`|η| ≤ 1.01 n u`. -/
theorem hasRelativeError_prod_of_mul_le {u : ℝ} {n : ℕ} (hn : (n : ℝ) * u ≤ 0.01)
    {δ : Fin n → ℝ} (hδ : ∀ j, |δ j| ≤ u) :
    HasRelativeError (1.01 * n * u) 1 (∏ j, (1 + δ j)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  have hu : 0 ≤ u := (abs_nonneg _).trans (hδ ⟨0, hn0⟩)
  have hnu : 0 ≤ (n : ℝ) * u := by positivity
  rw [hasRelativeError_one_left_iff]
  calc |∏ j, (1 + δ j) - 1| ≤ Real.exp (∑ j, |δ j|) - 1 := by
        simpa using Finset.univ.norm_prod_one_add_sub_one_le δ
    _ ≤ Real.exp (n * u) - 1 := by
      gcongr
      simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hδ j
    _ ≤ n * u + (n * u) ^ 2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := n * u) (by rw [abs_of_nonneg hnu]; linarith)
      linarith [le_abs_self (Real.exp (n * u) - 1 - n * u)]
    _ ≤ 1.01 * n * u := by nlinarith

/-! ### Forward error from relative perturbations -/

/-- **Forward error from a backward error**: a computed sum `∑ (1 + θᵢ) fᵢ` with `|θᵢ| ≤ g`
differs from `∑ fᵢ` by at most `g ∑ |fᵢ|`. -/
theorem abs_sum_sub_sum_one_add_mul_le {ι : Type*} (s : Finset ι) {f θ : ι → ℝ} {g : ℝ}
    (hθ : ∀ i ∈ s, |θ i| ≤ g) :
    |∑ i ∈ s, f i - ∑ i ∈ s, (1 + θ i) * f i| ≤ g * ∑ i ∈ s, |f i| := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  simp only [add_mul, one_mul, sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_right (hθ i hi) (abs_nonneg _)

/-- **Backward error from a forward error**, the converse of `abs_sum_sub_sum_one_add_mul_le`: a
number `a` that differs from `∑ fᵢ` by at most `g ∑ |fᵢ|`, with `0 ≤ g`, is a sum `∑ (1 + θᵢ) fᵢ`
with `|θᵢ| ≤ g`. -/
theorem exists_eq_sum_one_add_mul_of_abs_sub_sum_le {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    {a g : ℝ} (hg : 0 ≤ g) (h : |a - ∑ i ∈ s, f i| ≤ g * ∑ i ∈ s, |f i|) :
    ∃ θ : ι → ℝ, a = ∑ i ∈ s, (1 + θ i) * f i ∧ ∀ i, |θ i| ≤ g := by
  classical
  -- the system with the single equation `∑ xᵢ = a`, whose right-hand side is not perturbed
  let A : Matrix Unit s ℝ := .of fun _ _ ↦ 1
  have hr (i : Unit) : ((fun _ ↦ a) - A.mulVec (fun j ↦ f j) : Unit → ℝ) i = a - ∑ i ∈ s, f i := by
    simp [A, Matrix.mulVec, dotProduct, Finset.sum_attach s f]
  have hD (i : Unit) : ∑ j, A i j * ‖f j‖ + (0 : Unit → ℝ) i = ∑ i ∈ s, |f i| := by
    simp [A, Finset.sum_attach s fun i ↦ |f i|]
  obtain ⟨Δ, Δb, hΔ, hΔb, hsum⟩ := Matrix.exists_norm_le_div_mul_and_add_mulVec_eq_add
    A (fun j ↦ f j) (fun _ ↦ a) A 0 (fun _ _ ↦ zero_le_one) (fun _ ↦ le_rfl) fun i h0 ↦ by
      rw [hD] at h0
      simpa [hr, h0] using h
  simp only [hr, hD] at hΔ hΔb
  refine ⟨fun i ↦ if hi : i ∈ s then Δ () ⟨i, hi⟩ else 0, ?_, fun i ↦ ?_⟩
  · have hb : Δb () = 0 := by simpa using hΔb ()
    have := congrFun hsum ()
    rw [Pi.add_apply, hb, add_zero] at this
    rw [← this, ← Finset.sum_coe_sort s]
    simp [A, Matrix.mulVec, dotProduct]
  · dsimp only
    split_ifs with hi
    · refine le_trans (by simpa [A] using hΔ () ⟨i, hi⟩)
        (div_le_of_le_mul₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hg h)
    · simpa using hg

end TauCeti
