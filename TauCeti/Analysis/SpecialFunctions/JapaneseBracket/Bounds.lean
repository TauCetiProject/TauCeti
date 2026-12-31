/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Elementary bounds on the Japanese bracket

The Japanese bracket of a real number `t` is `⟨t⟩ = (1 + t ^ 2) ^ (1 / 2)`. The bounds here
compare its real powers with powers of `t`, for scalar `t`; applied to `t = ‖ξ‖`, these compare
homogeneous growth `‖ξ‖ ^ r` with symbol growth `⟨ξ⟩ ^ r`.

For `|t| ≥ 1` and an exponent `r` of either sign, `|t| ^ r` and `(1 + t ^ 2) ^ (r / 2)` are
comparable: each is at most `2 ^ (|r| / 2)` times the other. For `|t| ≤ R`, the Japanese bracket
power `(1 + t ^ 2) ^ (r / 2)` times `(1 + R ^ 2) ^ (|r| / 2)` is at least `1`. So for fixed `M`,
`R` and `r`, a single constant `C ≥ 0` gives `M ≤ C (1 + t ^ 2) ^ (r / 2)` for every `t` with
`|t| ≤ R`. These turn homogeneous estimates at large frequencies, and bounds on compact sets,
into symbol estimates. For `|t| ≤ |u|`, the power `(1 + t ^ 2) ^ (r / 2)` is at most
`(1 + u ^ 2) ^ (max r 0 / 2)`, which bounds a weight in one component of a frequency by a weight in
the whole frequency.

One power of `|t|` costs one order of the bracket, `⟨t⟩ ^ m |t| ≤ ⟨t⟩ ^ (m + 1)`, and a linear
weight `(1 + c |t|) ^ p` with `c ≥ 0` and `p ≥ 0` is at most `(1 + c) ^ p ⟨t⟩ ^ p`. Conversely, for
`s ≥ 0` and `c ≥ 1`, `⟨t⟩ ^ s` is at most `2 ^ (s / 2) (1 + (c |t|) ^ s)`. For `F ≥ 0`,
bounds on `F` and on `t ^ (2N) F` combine to a bound on `F` with the weight `(1 + t ^ 2) ^ (-N)`.

## Main results

* `Real.abs_rpow_le_one_add_sq_rpow`: `|t| ^ r ≤ (1 + t ^ 2) ^ (r / 2)` for `r ≥ 0`.
* `Real.abs_rpow_le_two_rpow_mul_one_add_sq_rpow` and
  `Real.one_add_sq_rpow_le_two_rpow_mul_abs_rpow`:
  `|t| ^ r ≤ 2 ^ (|r| / 2) (1 + t ^ 2) ^ (r / 2)` and
  `(1 + t ^ 2) ^ (r / 2) ≤ 2 ^ (|r| / 2) |t| ^ r` for `1 ≤ |t|`.
* `Real.one_le_one_add_sq_rpow_abs_mul_one_add_sq_rpow`:
  `1 ≤ (1 + R ^ 2) ^ (|r| / 2) * (1 + t ^ 2) ^ (r / 2)` for `|t| ≤ R`.
* `Real.exists_le_mul_one_add_sq_rpow_of_abs_le`: for fixed `M`, `R` and `r`, a single `C ≥ 0`
  gives `M ≤ C (1 + t ^ 2) ^ (r / 2)` for every `t` with `|t| ≤ R`.
* `Real.one_add_sq_rpow_le_one_add_sq_rpow_max_of_abs_le`:
  `(1 + t ^ 2) ^ (r / 2) ≤ (1 + u ^ 2) ^ (max r 0 / 2)` for `|t| ≤ |u|`.
* `Real.one_add_sq_rpow_mul_abs_le`: `⟨t⟩ ^ m |t| ≤ ⟨t⟩ ^ (m + 1)`.
* `Real.one_add_mul_abs_rpow_le`: `(1 + c |t|) ^ p ≤ (1 + c) ^ p ⟨t⟩ ^ p` for `c ≥ 0` and
  `p ≥ 0`.
* `Real.one_add_sq_rpow_le_two_rpow_mul_one_add_mul_abs_rpow`:
  `(1 + t ^ 2) ^ (s / 2) ≤ 2 ^ (s / 2) (1 + (c |t|) ^ s)` for `c ≥ 1` and `s ≥ 0`.
* `Real.le_mul_one_add_sq_pow_inv`: for `F ≥ 0`, bounds on `F` and on `t ^ (2N) F` combine to a
  bound on `F` with the weight `((1 + t ^ 2) ^ N)⁻¹`, and
  `Real.le_mul_one_add_sq_pow_inv_of_lt`: beyond a radius, a bound on `t ^ (4N) F` with a larger
  weight and a bound on `F` with a smaller one suffice, by their geometric mean.
* `Real.nonpos_of_eventually_rpow_mul_le`: if `t ^ μ y ≤ C (1 + (t s) ^ 2) ^ (m / 2)` for large `t`,
  with `m < μ` and `s ≠ 0`, then `y ≤ 0`.
* `Real.tendsto_one_add_sq_rpow_neg_atTop`: `(1 + t ^ 2) ^ (-a) → 0` as `t → ∞`, for `a > 0`.
-/

public section

namespace Real

/-- For a nonnegative exponent `r`, `|t| ^ r ≤ (1 + t²) ^ (r / 2)`. -/
theorem abs_rpow_le_one_add_sq_rpow (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    |t| ^ r ≤ (1 + t ^ 2) ^ (r / 2) := by
  rw [← sq_abs t, ← sq_rpow_div_two (abs_nonneg t), sq_abs]
  gcongr
  linarith

/-- For `|t| ≥ 1` and an exponent `r` of either sign,
`|t| ^ r ≤ 2 ^ (|r| / 2) (1 + t²) ^ (r / 2)`. -/
theorem abs_rpow_le_two_rpow_mul_one_add_sq_rpow {t : ℝ} (ht : 1 ≤ |t|) (r : ℝ) :
    |t| ^ r ≤ 2 ^ (|r| / 2) * (1 + t ^ 2) ^ (r / 2) := by
  have ht2 : 1 ≤ t ^ 2 := one_le_sq_iff_one_le_abs t |>.2 ht
  have hs : 0 < 1 + t ^ 2 := by positivity
  -- The ratio `t ^ 2 / (1 + t ^ 2)` and its reciprocal are both at most `2`.
  have h := rpow_le_rpow_abs (x := t ^ 2 / (1 + t ^ 2)) (R := 2) (by positivity)
    (((div_le_one hs).2 (by linarith)).trans one_le_two)
    (by rw [inv_div, div_le_iff₀ (by positivity)]; linarith) (r / 2)
  calc |t| ^ r = (t ^ 2) ^ (r / 2) := by rw [← sq_abs t, sq_rpow_div_two (abs_nonneg t)]
    _ = (t ^ 2 / (1 + t ^ 2)) ^ (r / 2) * (1 + t ^ 2) ^ (r / 2) := by
        rw [div_rpow (sq_nonneg t) hs.le]
        exact (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ 2 ^ |r / 2| * (1 + t ^ 2) ^ (r / 2) := by gcongr
    _ = 2 ^ (|r| / 2) * (1 + t ^ 2) ^ (r / 2) := by simp [abs_div]

/-- For `|t| ≥ 1` and an exponent `r` of either sign,
`(1 + t²) ^ (r / 2) ≤ 2 ^ (|r| / 2) |t| ^ r`. -/
theorem one_add_sq_rpow_le_two_rpow_mul_abs_rpow {t : ℝ} (ht : 1 ≤ |t|) (r : ℝ) :
    (1 + t ^ 2) ^ (r / 2) ≤ 2 ^ (|r| / 2) * |t| ^ r := by
  have ht0 : 0 < |t| := by linarith
  have hs : 0 < (1 + t ^ 2) ^ (r / 2) := by positivity
  -- Multiply the bound at `-r` by `(1 + t ^ 2) ^ (r / 2) |t| ^ r`.
  have h := abs_rpow_le_two_rpow_mul_one_add_sq_rpow ht (-r)
  rw [abs_neg, neg_div, rpow_neg ht0.le, rpow_neg (by positivity)] at h
  calc (1 + t ^ 2) ^ (r / 2) = (1 + t ^ 2) ^ (r / 2) * (|t| ^ r)⁻¹ * |t| ^ r :=
        (inv_mul_cancel_right₀ (rpow_pos_of_pos ht0 r).ne' _).symm
    _ ≤ (1 + t ^ 2) ^ (r / 2) * (2 ^ (|r| / 2) * ((1 + t ^ 2) ^ (r / 2))⁻¹) * |t| ^ r := by
        gcongr
    _ = 2 ^ (|r| / 2) * |t| ^ r := by field_simp [hs.ne']

/-- For `|t| ≤ R` and an exponent `r` of either sign, the Japanese bracket power
`(1 + t ^ 2) ^ (r / 2)` is at least `(1 + R ^ 2) ^ (-|r| / 2)`, in the multiplicative form
`1 ≤ (1 + R ^ 2) ^ (|r| / 2) * (1 + t ^ 2) ^ (r / 2)`. -/
theorem one_le_one_add_sq_rpow_abs_mul_one_add_sq_rpow (t : ℝ) {R : ℝ} (ht : |t| ≤ R) (r : ℝ) :
    1 ≤ (1 + R ^ 2) ^ (|r| / 2) * (1 + t ^ 2) ^ (r / 2) := by
  have hR : 1 + t ^ 2 ≤ 1 + R ^ 2 := by
    have := sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2
    linarith
  have ht1 : 1 ≤ 1 + t ^ 2 := le_add_of_nonneg_right (sq_nonneg t)
  -- Both `1 + t ^ 2` and its reciprocal are at most `1 + R ^ 2`.
  have h := rpow_le_rpow_abs (by positivity) hR ((inv_le_one_of_one_le₀ ht1).trans (ht1.trans hR))
    (-(r / 2))
  -- `h` reads `((1 + t ^ 2) ^ (r / 2))⁻¹ ≤ (1 + R ^ 2) ^ |-(r / 2)|`.
  rw [rpow_neg (by positivity)] at h
  simp only [abs_neg, abs_div, abs_two] at h
  exact (inv_le_iff_one_le_mul₀ (by positivity)).1 h

/-- For fixed `M`, `R` and `r`, a single constant `C ≥ 0` bounds `M` by a multiple of the
Japanese bracket power uniformly on `|t| ≤ R`: `M ≤ C (1 + t ^ 2) ^ (r / 2)` for every such `t`.
-/
theorem exists_le_mul_one_add_sq_rpow_of_abs_le (M R r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ R → M ≤ C * (1 + t ^ 2) ^ (r / 2) := by
  refine ⟨max M 0 * (1 + R ^ 2) ^ (|r| / 2), by positivity, fun t ht ↦ ?_⟩
  calc M ≤ max M 0 * 1 := by rw [mul_one]; exact le_max_left _ _
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (one_le_one_add_sq_rpow_abs_mul_one_add_sq_rpow t ht r)
        (le_max_right _ _)

/-- The Japanese bracket power with the exponent raised to `max r 0` is monotone in `|t|`: for
`|t| ≤ |u|`, `(1 + t ^ 2) ^ (r / 2) ≤ (1 + u ^ 2) ^ (max r 0 / 2)` for every real `r`. Applied to
`t = ‖ξ‖` and `u = ‖ζ‖`, this bounds a growth weight in a component `ξ` of a frequency `ζ` by a
weight in `ζ`. -/
theorem one_add_sq_rpow_le_one_add_sq_rpow_max_of_abs_le {t u : ℝ} (h : |t| ≤ |u|) (r : ℝ) :
    (1 + t ^ 2) ^ (r / 2) ≤ (1 + u ^ 2) ^ (max r 0 / 2) := by
  calc (1 + t ^ 2) ^ (r / 2) ≤ (1 + t ^ 2) ^ (max r 0 / 2) :=
        rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg t))
          (by have := le_max_left r 0; linarith)
    _ ≤ (1 + u ^ 2) ^ (max r 0 / 2) :=
        rpow_le_rpow (by positivity) (by linarith [sq_le_sq.mpr h])
          (div_nonneg (le_max_right r 0) zero_le_two)

/-- One power of `|t|` costs one order of the Japanese bracket `⟨t⟩ = (1 + t ^ 2) ^ (1 / 2)`:
`⟨t⟩ ^ m |t| ≤ ⟨t⟩ ^ (m + 1)` for every real `m`. -/
theorem one_add_sq_rpow_mul_abs_le (t m : ℝ) :
    (1 + t ^ 2) ^ (m / 2) * |t| ≤ (1 + t ^ 2) ^ ((m + 1) / 2) := by
  rw [add_div, rpow_add (by positivity), ← sqrt_eq_rpow]
  gcongr
  exact abs_le_sqrt (by linarith)

/-- A linear weight is dominated by the Japanese bracket `⟨t⟩ = (1 + t ^ 2) ^ (1 / 2)`:
`(1 + c |t|) ^ p ≤ (1 + c) ^ p ⟨t⟩ ^ p` for `c ≥ 0` and `p ≥ 0`. -/
theorem one_add_mul_abs_rpow_le (t : ℝ) {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) :
    (1 + c * |t|) ^ p ≤ (1 + c) ^ p * (1 + t ^ 2) ^ (p / 2) := by
  have hle : 1 + c * |t| ≤ (1 + c) * √(1 + t ^ 2) := by
    have h1 := one_le_sqrt_one_add_sq t
    have h2 : |t| ≤ √(1 + t ^ 2) := abs_le_sqrt (by linarith)
    nlinarith
  rw [rpow_div_two_eq_sqrt p (by positivity), ← mul_rpow (by positivity) (sqrt_nonneg _)]
  exact rpow_le_rpow (by positivity) hle hp

/-- An inhomogeneous weight is dominated by `1` plus a homogeneous one: for `s ≥ 0` and `c ≥ 1`,
`(1 + t ^ 2) ^ (s / 2) ≤ 2 ^ (s / 2) (1 + (c |t|) ^ s)`. -/
theorem one_add_sq_rpow_le_two_rpow_mul_one_add_mul_abs_rpow (t : ℝ) {c s : ℝ} (hc : 1 ≤ c)
    (hs : 0 ≤ s) :
    (1 + t ^ 2) ^ (s / 2) ≤ 2 ^ (s / 2) * (1 + (c * |t|) ^ s) := by
  have hct : 0 ≤ (c * |t|) ^ s := rpow_nonneg (mul_nonneg (by linarith) (abs_nonneg t)) s
  rcases le_total 1 |t| with h1 | h1
  · refine (one_add_sq_rpow_le_two_rpow_mul_abs_rpow h1 s).trans ?_
    rw [abs_of_nonneg hs]
    gcongr
    refine (rpow_le_rpow (abs_nonneg t) ?_ hs).trans (le_add_of_nonneg_left zero_le_one)
    exact le_mul_of_one_le_left (abs_nonneg t) hc
  · refine (rpow_le_rpow (by positivity) ?_ (by positivity : 0 ≤ s / 2)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hct))
    nlinarith [sq_abs t, abs_nonneg t]

/-- For `0 ≤ F`, bounds `F ≤ C₀ w` and `t ^ (2N) F ≤ C₁ w` combine to the weighted bound
`F ≤ 2 ^ (N - 1) (C₀ + C₁) w ((1 + t²) ^ N)⁻¹`. -/
theorem le_mul_one_add_sq_pow_inv (t : ℝ) {N : ℕ} {F C₀ C₁ w : ℝ} (hF : 0 ≤ F)
    (h₀ : F ≤ C₀ * w) (h₁ : t ^ (2 * N) * F ≤ C₁ * w) :
    F ≤ 2 ^ (N - 1) * (C₀ + C₁) * w * ((1 + t ^ 2) ^ N)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm F]
  calc (1 + t ^ 2) ^ N * F ≤ 2 ^ (N - 1) * (1 ^ N + (t ^ 2) ^ N) * F :=
        mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (sq_nonneg t) N) hF
    _ = 2 ^ (N - 1) * (F + t ^ (2 * N) * F) := by rw [one_pow, ← pow_mul]; ring
    _ ≤ 2 ^ (N - 1) * (C₀ * w + C₁ * w) :=
        mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (by positivity)
    _ = 2 ^ (N - 1) * (C₀ + C₁) * w := by ring

/-- A bound `F ≤ B w` for every `t`, together with bounds `t ^ (4N) F ≤ A u` and `F ≤ B' v` for `t`
beyond a radius `r`, where `u v = w²`, combine to a bound on `F` with the weight
`((1 + t²) ^ N)⁻¹`: beyond `r`, the geometric mean of the last two bounds is
`t ^ (2N) F ≤ √(A B') w`. -/
theorem le_mul_one_add_sq_pow_inv_of_lt {t r : ℝ} (ht : 0 ≤ t) {N : ℕ} {F A B B' u v w : ℝ}
    (hF : 0 ≤ F) (hB : 0 ≤ B) (hw : 0 ≤ w) (huv : u * v = w ^ 2) (h : F ≤ B * w)
    (hu : r < t → t ^ (2 * (2 * N)) * F ≤ A * u) (hv : r < t → F ≤ B' * v) :
    F ≤ 2 ^ (N - 1) * (B + (|r| ^ (2 * N) * B + √(A * B'))) * w * ((1 + t ^ 2) ^ N)⁻¹ := by
  refine le_mul_one_add_sq_pow_inv t hF h ?_
  rw [add_mul]
  rcases le_or_gt t r with hr | hr
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [mul_assoc]
    gcongr
    exact hr.trans (le_abs_self r)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    calc t ^ (2 * N) * F = √((t ^ (2 * (2 * N)) * F) * F) := by
          rw [← sqrt_sq (by positivity : 0 ≤ t ^ (2 * N) * F)]
          ring_nf
      _ ≤ √((A * u) * (B' * v)) :=
          sqrt_le_sqrt (mul_le_mul (hu hr) (hv hr) hF
            ((mul_nonneg (by positivity) hF).trans (hu hr)))
      _ = √(A * B') * w := by
          rw [show A * u * (B' * v) = A * B' * w ^ 2 by rw [← huv]; ring,
            sqrt_mul' _ (sq_nonneg w), sqrt_sq hw]

open Filter Topology in
/-- For a positive exponent `a`, `(1 + t²) ^ (-a) → 0` as `t → ∞`. -/
theorem tendsto_one_add_sq_rpow_neg_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ (1 + t ^ 2) ^ (-a)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp
    (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))

open Filter Topology in
/-- Growth of degree `μ` is incompatible with a bound of smaller order `m`: if
`t ^ μ y ≤ C (1 + (t s)²) ^ (m / 2)` for all large `t`, with `m < μ` and `s ≠ 0`, then `y ≤ 0`. -/
theorem nonpos_of_eventually_rpow_mul_le {m μ s y C : ℝ} (hm : m < μ) (hs : s ≠ 0)
    (h : ∀ᶠ t : ℝ in atTop, t ^ μ * y ≤ C * (1 + (t * s) ^ 2) ^ (m / 2)) : y ≤ 0 := by
  have hs' : 0 < |s| := abs_pos.2 hs
  set D := |C| * (2 ^ (|m| / 2) * |s| ^ m)
  -- For large `t` the bound gives `y ≤ D t ^ (-(μ - m))`.
  have key : ∀ᶠ t : ℝ in atTop, y ≤ D * t ^ (-(μ - m)) := by
    filter_upwards [h, eventually_gt_atTop 0, eventually_ge_atTop |s|⁻¹] with t ht ht0 hts
    have hst : |t * s| = t * |s| := by rw [abs_mul, abs_of_pos ht0]
    have hw := one_add_sq_rpow_le_two_rpow_mul_abs_rpow (t := t * s)
      (by rw [hst]; exact (inv_le_iff_one_le_mul₀ hs').1 hts) m
    rw [hst, mul_rpow ht0.le hs'.le] at hw
    rw [neg_sub, rpow_sub ht0, ← mul_div_assoc, le_div_iff₀ (rpow_pos_of_pos ht0 μ)]
    calc y * t ^ μ ≤ C * (1 + (t * s) ^ 2) ^ (m / 2) := by rwa [mul_comm]
      _ ≤ |C| * (2 ^ (|m| / 2) * (t ^ m * |s| ^ m)) := by
        gcongr
        exact le_abs_self C
      _ = D * t ^ m := by ring
  refine ge_of_tendsto ?_ key
  simpa using (tendsto_rpow_neg_atTop (sub_pos.2 hm)).const_mul D

end Real
