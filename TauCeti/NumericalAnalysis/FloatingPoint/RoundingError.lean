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
* `TauCeti.hasRelativeError_mul_of_roundingGamma`: for `|θ₁| ≤ γ_k`, `|θ₂| ≤ γ_j` and
  `(k + j) u < 1`, `(1 + θ₁)(1 + θ₂) = 1 + θ` with `|θ| ≤ γ_{k+j}`.
* `TauCeti.hasRelativeError_div_of_roundingGamma`: `(1 + θ_k) / (1 + θ_j)` is `1 + θ_{k+j}` for
  `j ≤ k` and `1 + θ_{k+2j}` for `j > k`.
* `TauCeti.roundingGamma_rules`: monotonicity, `γ_k γ_j ≤ γ_{min(k,j)}`, `i γ_k ≤ γ_{ik}`,
  `γ_k + u ≤ γ_{k+1}` and `γ_j + γ_k + γ_j γ_k ≤ γ_{j+k}`, for `0 ≤ u` and indices below
  the pole; the product bound requires `max(k, j) u ≤ 1/2`.
* `TauCeti.hasRelativeError_prod_of_mul_le`: `∏ (1 + δᵢ) = 1 + η` with `|η| ≤ 1.01 n u` when
  `n u ≤ 0.01`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Lemma 3.1, p. 69, and Lemmas 3.3 and 3.4, p. 74.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  Definition 5.1 and (5.3), p. 166.

The definitions, `HasRelativeError.abs_sub_le`, monotonicity, the composition rule
`roundingGamma_add_add_mul_le`, `abs_mul_sub_one_le`, `abs_zpow_one_add_sub_one_le` and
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

/-- `γ_n ≥ 0` for `0 ≤ u` and `n u < 1`. -/
theorem roundingGamma_nonneg {u : ℝ} {n : ℕ} (hu : 0 ≤ u) (hn : (n : ℝ) * u < 1) :
    0 ≤ roundingGamma u n :=
  div_nonneg (by positivity) (sub_nonneg.2 hn.le)

/-- `γ_n < 0` for `u < 0` and `n > 0`. -/
theorem roundingGamma_neg {u : ℝ} {n : ℕ} (hu : u < 0) (hn : 0 < n) : roundingGamma u n < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by exact_mod_cast hn) hu)
    (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- Below the pole for `k`, every smaller index is below the pole, whatever the sign of `u`. -/
private theorem one_sub_natCast_mul_pos {u : ℝ} {j k : ℕ} (hjk : j ≤ k) (hk : (k : ℝ) * u < 1) :
    0 < 1 - j * u := by
  rcases le_or_gt 0 u with hu | hu
  · nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.2 hjk : (j : ℝ) ≤ k) hu]
  · nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- Below the pole for `k`, every smaller index is below the pole: `j u < 1` for `j ≤ k` and
`k u < 1`, whatever the sign of `u`. -/
theorem natCast_mul_lt_one_of_le {u : ℝ} {j k : ℕ} (hjk : j ≤ k) (hk : (k : ℝ) * u < 1) :
    (j : ℝ) * u < 1 :=
  sub_pos.1 (one_sub_natCast_mul_pos hjk hk)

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
  have ha' : 0 < 1 - j * u := one_sub_natCast_mul_pos (Nat.le_add_right j k) h
  have hb' : 0 < 1 - k * u := one_sub_natCast_mul_pos (Nat.le_add_left k j) h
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
  have h1 : 0 < 1 - ((1 : ℕ) : ℝ) * u := one_sub_natCast_mul_pos (by omega) h
  have hk : 0 < 1 - (k : ℝ) * u := one_sub_natCast_mul_pos (by omega) h
  rw [Nat.cast_one, one_mul] at h1
  have hγ := roundingGamma_add_add_mul_le (j := k) (k := 1) h
  have : 0 ≤ roundingGamma u k * roundingGamma u 1 := by
    have hku : 0 ≤ (k : ℝ) * u * (1 * u) := by
      have := mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (mul_self_nonneg u)
      linarith [show (k : ℝ) * u * (1 * u) = k * (u * u) by ring]
    rw [roundingGamma_def, roundingGamma_def, div_mul_div_comm, Nat.cast_one]
    exact div_nonneg hku (mul_pos hk (by linarith)).le
  linarith [le_roundingGamma_one (u := u) (by linarith)]

/-- **One more rounding**: `γ_m + u + γ_m u ≤ γ_{m+1}` for `0 ≤ u` and `(m + 1) u < 1`. -/
theorem roundingGamma_add_add_mul_le_succ {u : ℝ} {m : ℕ} (hu : 0 ≤ u)
    (hm : ((m + 1 : ℕ) : ℝ) * u < 1) :
    roundingGamma u m + u + roundingGamma u m * u ≤ roundingGamma u (m + 1) := by
  have hu1 : u < 1 := by simpa using natCast_mul_lt_one_of_le (j := 1) (by omega) hm
  have hγ := roundingGamma_nonneg hu (natCast_mul_lt_one_of_le m.le_succ hm)
  have hu₁ := le_roundingGamma_one hu1
  -- Enlarge `u` to `γ_1` and apply the composition rule with `k = 1`.
  nlinarith [roundingGamma_add_add_mul_le (u := u) (j := m) (k := 1) hm,
    mul_le_mul_of_nonneg_left hu₁ hγ]

/-- `γ_k ≤ 1` when `2 k u ≤ 1`. -/
theorem roundingGamma_le_one {u : ℝ} {k : ℕ} (hk : (k : ℝ) * u ≤ 1 / 2) :
    roundingGamma u k ≤ 1 := by
  rw [roundingGamma_def, div_le_one (by linarith)]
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
  have hk : 0 < 1 - (k : ℝ) * u := one_sub_natCast_mul_pos (Nat.le_mul_of_pos_left k hi) h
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

/-- **Product rule**: for `|θ₁| ≤ γ_k`, `|θ₂| ≤ γ_j` and `(k + j) u < 1`,
`(1 + θ₁)(1 + θ₂) = 1 + θ` with `|θ| ≤ γ_{k+j}`. -/
theorem hasRelativeError_mul_of_roundingGamma {u θ₁ θ₂ : ℝ} {k j : ℕ}
    (h : ((k + j : ℕ) : ℝ) * u < 1) (h₁ : |θ₁| ≤ roundingGamma u k)
    (h₂ : |θ₂| ≤ roundingGamma u j) :
    HasRelativeError (roundingGamma u (k + j)) 1 ((1 + θ₁) * (1 + θ₂)) := by
  rw [hasRelativeError_one_left_iff]
  refine (abs_mul_sub_one_le (by simpa using h₁) (by simpa using h₂)).trans ?_
  exact roundingGamma_add_add_mul_le h

/-- **One more rounding**: `(1 + θ)(1 + δ) = 1 + θ'` with `|θ'| ≤ γ_{m+1}`, for `|θ| ≤ γ_k`,
`k ≤ m`, `|δ| ≤ u` and `(m + 1) u < 1`. -/
theorem abs_one_add_mul_one_add_sub_one_le {u θ δ : ℝ} {k m : ℕ} (hkm : k ≤ m)
    (hm : ((m + 1 : ℕ) : ℝ) * u < 1) (hθ : |θ| ≤ roundingGamma u k) (hδ : |δ| ≤ u) :
    |(1 + θ) * (1 + δ) - 1| ≤ roundingGamma u (m + 1) := by
  have hu : 0 ≤ u := (abs_nonneg δ).trans hδ
  have hθ' := hθ.trans (roundingGamma_mono hu hkm (natCast_mul_lt_one_of_le m.le_succ hm))
  exact (abs_mul_sub_one_le (by simpa using hθ') (by simpa using hδ)).trans
    (roundingGamma_add_add_mul_le_succ hu hm)

/-- One rounded addition of two approximate sums: if `|e - s| ≤ g A`, `|e' - s'| ≤ g B`,
`|s| ≤ A`, `|s'| ≤ B` and `|δ| ≤ u`, then `(e + e')(1 + δ)` is within `(g + u + g u)(A + B)` of
`s + s'`. -/
theorem abs_add_mul_one_add_sub_add_le {s s' e e' A B g u δ : ℝ} (hg : 0 ≤ g)
    (he : |e - s| ≤ g * A) (he' : |e' - s'| ≤ g * B) (hs : |s| ≤ A) (hs' : |s'| ≤ B)
    (hδ : |δ| ≤ u) : |(e + e') * (1 + δ) - (s + s')| ≤ (g + u + g * u) * (A + B) := by
  have h₁ : |e| ≤ (1 + g) * A := by linarith [abs_sub_abs_le_abs_sub e s]
  have h₂ : |e'| ≤ (1 + g) * B := by linarith [abs_sub_abs_le_abs_sub e' s']
  have h₃ : |(e + e') * δ| ≤ (1 + g) * (A + B) * u := by
    rw [abs_mul]
    exact mul_le_mul (by linarith [abs_add_le e e']) hδ (abs_nonneg δ)
      (by nlinarith [abs_nonneg s, abs_nonneg s'])
  calc |(e + e') * (1 + δ) - (s + s')| = |(e - s) + (e' - s') + (e + e') * δ| := by
        congr 1; ring
    _ ≤ |e - s| + |e' - s'| + |(e + e') * δ| := abs_add_three _ _ _
    _ ≤ (g + u + g * u) * (A + B) := by linarith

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
    have hu1 : u < 1 := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by simp) hu
      linarith
    have htail : (n : ℝ) * u < 1 := by push_cast at hn'; nlinarith
    have ih' := hasRelativeError_one_left_iff.1 (ih htail (fun i ↦ hδ i.succ) fun i ↦ hρ i.succ)
    rw [hasRelativeError_one_left_iff, Fin.prod_univ_succ]
    refine (abs_mul_sub_one_le (abs_zpow_one_add_sub_one_le hu1 (hδ 0) (hρ 0)) ih').trans ?_
    have := roundingGamma_add_add_mul_le (j := 1) (k := n) (by rwa [add_comm])
    rwa [add_comm 1 n] at this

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

end TauCeti
