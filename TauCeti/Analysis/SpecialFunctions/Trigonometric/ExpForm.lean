/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exponential forms of `1 ± e^{iθ}`

This file records the half-angle form `1 − e^{iθ} = −2i e^{iθ/2} sin(θ/2)`, the companion forms
of `1 ± e^{2iθ}`, and the resulting expressions of `sin(a + z) sin(a − z) / sin² a` and
`cos(a + z) cos(a − z) / cos² a` through `e^{2ia}` and `e^{2iz}`. It also factors
`1 − 2x cos 2z + x²` as `(1 − x e^{2iz}) (1 − x e^{−2iz})`, bounds it from below and expands
`4x sin 2z / (1 − 2x cos 2z + x²)` in its Fourier series in `sin 2mz`.
It also gives the signed values `e^{±πi} = -1` and `e^{w ± πi} = -e^w`, a signed exponential form
of the sine addition formula, and writes
`cos(x + kπ/2)`, `sin(x + kπ/2)` through `iᵏ e^{ix}` and `(-i)ᵏ e^{-ix}`.

## Main results

* `Complex.exp_units_mul_pi_mul_I`, `Complex.exp_add_units_mul_pi_mul_I`:
  `e^{επi} = -1` and `e^{w + επi} = -e^w` for `ε = ±1`.
* `Complex.exp_mul_sin_add_exp_mul_sin`:
  `e^{-επia} sin(π(b − a)) + e^{επi(b−a)} sin(πa) = sin(πb)` for `ε = ±1`.
* `Complex.neg_two_mul_I_mul_sin`: `−2i sin x = e^{−ix} − e^{ix}`.
* `Complex.one_sub_exp_mul_I`: `1 − e^{iθ} = −2i e^{iθ/2} sin(θ/2)`.
* `Complex.one_sub_exp_two_mul_I_mul`, `Complex.one_add_exp_two_mul_I_mul`:
  `1 − e^{2iθ} = −2i e^{iθ} sin θ` and `1 + e^{2iθ} = 2 e^{iθ} cos θ`.
* `Complex.geom_sum_exp_two_mul_I_mul_mul_sin`:
  `(1 + e^{2iθ} + ⋯ + e^{2i(k-1)θ}) sin θ = e^{i(k-1)θ} sin kθ`.
* `Complex.sin_add_mul_sin_sub_div_sin_sq`, `Complex.cos_add_mul_cos_sub_div_cos_sq`:
  `sin(a + z) sin(a − z) / sin² a = (1 − u e^{2iz}) (1 − u e^{−2iz}) / (1 − u)²` with `u = e^{2ia}`,
  and its cosine counterpart.
* `Complex.one_sub_mul_exp_mul_one_sub_mul_exp_neg`:
  `(1 − x e^{2iz}) (1 − x e^{−2iz}) = 1 − 2x cos 2z + x²`.
* `Complex.norm_mul_exp_two_mul_I_mul_le`, `Complex.norm_mul_exp_neg_two_mul_I_mul_le`:
  `‖x e^{±2iz}‖ ≤ ‖x‖ e^{2|Im z|}`.
* `Complex.sq_one_sub_le_norm_one_sub_two_mul_cos_add_sq`: for `‖x‖ e^{2|Im z|} ≤ 1`,
  `(1 − ‖x‖ e^{2|Im z|})² ≤ ‖1 − 2x cos 2z + x²‖`.
* `Complex.hasSum_four_mul_pow_mul_sin`: for `‖x‖ e^{2|Im z|} < 1`, the Fourier series
  `4x sin 2z / (1 − 2x cos 2z + x²) = 4 ∑_{m ≥ 1} xᵐ sin 2mz`, from the geometric series in
  `x e^{±2iz}`.
* `Complex.I_pow_mul_exp_mul_I`, `Complex.neg_I_pow_mul_exp_neg_mul_I`:
  `iᵏ e^{ix} = e^{i(x + kπ/2)}` and `(-i)ᵏ e^{-ix} = e^{-i(x + kπ/2)}`.
* `Complex.I_pow_mul_exp_add_neg_I_pow_mul_exp`, `Complex.I_pow_mul_exp_sub_neg_I_pow_mul_exp`:
  `iᵏ e^{ix} + (-i)ᵏ e^{-ix} = 2 cos(x + kπ/2)` and `iᵏ e^{ix} - (-i)ᵏ e^{-ix} = 2i sin(x + kπ/2)`.

## References

The proof of `Complex.one_sub_exp_mul_I` is adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Gamma/Multiplication.lean`.
`Complex.sq_one_sub_le_norm_one_sub_two_mul_cos_add_sq` and `Complex.hasSum_four_mul_pow_mul_sin`
are adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Theta/Products/InfiniteProducts.lean` (`norm_div_one_sub_two_mul_cos_add_sq_le`,
`hasSum_four_mul_pow_mul_sin`).
`Complex.exp_mul_sin_add_exp_mul_sin` is adapted from `exp_sin_connection` in
B. Braams, `lean-DLMF`, file `DLMF/Confluent/BasicProperties/Wronskians.lean`.
-/

open scoped Real

namespace Complex

/-- `e^{επi} = -1` for `ε = ±1`: both signs of `Complex.exp_pi_mul_I`. -/
public theorem exp_units_mul_pi_mul_I (s : ℤˣ) : exp ((s : ℂ) * π * I) = -1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [exp_neg]

/-- `e^{w + επi} = -e^w` for `ε = ±1`: both signs of `Complex.exp_add_pi_mul_I`. -/
public theorem exp_add_units_mul_pi_mul_I (w : ℂ) (s : ℤˣ) :
    exp (w + (s : ℂ) * π * I) = -exp w := by
  rw [exp_add, exp_units_mul_pi_mul_I, mul_neg_one]

/-- The trigonometric identity behind the coefficient of `𝐌` in DLMF 13.2.41: for `ε = ±1`,
`e^{-επia} sin(π(b - a)) + e^{επi(b-a)} sin(πa) = sin(πb)`. -/
public theorem exp_mul_sin_add_exp_mul_sin (a b : ℂ) (s : ℤˣ) :
    exp (-((s : ℂ) * a * π * I)) * sin (π * (b - a)) +
      exp ((s : ℂ) * (b - a) * π * I) * sin (π * a) = sin (π * b) := by
  have hsin (x : ℂ) : sin (π * x) = (exp (-(x * π * I)) - exp (x * π * I)) * I / 2 := by
    have h := two_sin (π * x)
    ring_nf at h ⊢
    linear_combination h / 2
  have hba : exp ((b - a) * π * I) = exp (b * π * I) / exp (a * π * I) := by
    rw [← exp_sub]
    ring_nf
  have hab : exp (-((b - a) * π * I)) = exp (a * π * I) / exp (b * π * I) := by
    rw [← exp_sub]
    ring_nf
  have := exp_ne_zero (a * π * I)
  rw [hsin, hsin, hsin, hab, hba]
  rcases Int.units_eq_one_or s with h | h <;>
    simp only [h, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
      neg_neg, neg_mul, exp_neg, hba] <;>
    field_simp <;>
    ring

end Complex

@[expose] public section

open scoped Real

namespace Complex

/-- `−2i sin x = e^{−ix} − e^{ix}`. -/
theorem neg_two_mul_I_mul_sin (x : ℂ) : -2 * I * sin x = exp (-(x * I)) - exp (x * I) := by
  rw [← neg_mul]
  linear_combination -I * two_sin x - (exp (-x * I) - exp (x * I)) * I_sq

/-- `1 − e^{iθ} = −2i e^{iθ/2} sin(θ/2)`. -/
theorem one_sub_exp_mul_I (θ : ℂ) :
    1 - exp (I * θ) = -2 * I * exp (I * θ / 2) * sin (θ / 2) := by
  convert_to 1 - exp (2 * I * (θ / 2)) = -2 * I * exp (I * (θ / 2)) * sin (θ / 2)
  · congr 1; ring_nf
  · ring_nf
  generalize θ / 2 = ω
  have h0 : exp (I * ω) * exp (-I * ω) = 1 := by
    rw [← exp_add, ← exp_zero]
    congr 1
    ring
  have h1 : exp (I * ω) * exp (I * ω) = exp (2 * I * ω) := by
    rw [← exp_add]
    congr 1
    ring
  have hL : -2 * I * exp (I * ω) * sin ω = -I * exp (I * ω) * (2 * sin ω) := by ring
  rw [hL, two_sin]
  have hneg : -ω * I = -I * ω := by ring
  have hpos : ω * I = I * ω := mul_comm _ _
  simp_rw [hneg, hpos]
  have hR : -I * exp (I * ω) * ((exp (-I * ω) - exp (I * ω)) * I) =
      -(I * I) * (exp (I * ω) * exp (-I * ω) - exp (I * ω) * exp (I * ω)) := by
    ring
  rw [hR, I_mul_I, h0, h1]
  ring

/-- `1 − e^{2iθ} = −2i e^{iθ} sin θ`: `Complex.one_sub_exp_mul_I` at `2θ`. -/
theorem one_sub_exp_two_mul_I_mul (θ : ℂ) :
    1 - exp (2 * I * θ) = -2 * I * exp (I * θ) * sin θ := by
  rw [show 2 * I * θ = I * (2 * θ) by ring, one_sub_exp_mul_I,
    show I * (2 * θ) / 2 = I * θ by ring, show 2 * θ / 2 = θ by ring]

/-- `1 + e^{2iθ} = 2 e^{iθ} cos θ`, the cosine counterpart of
`Complex.one_sub_exp_two_mul_I_mul`. -/
theorem one_add_exp_two_mul_I_mul (θ : ℂ) :
    1 + exp (2 * I * θ) = 2 * exp (I * θ) * cos θ := by
  have h := one_sub_exp_two_mul_I_mul (θ + π / 2)
  rw [show 2 * I * (θ + π / 2) = 2 * I * θ + π * I by ring, exp_add _ (π * I), exp_pi_mul_I,
    show I * (θ + π / 2) = I * θ + π / 2 * I by ring, exp_add _ (π / 2 * I),
    exp_pi_div_two_mul_I, sin_add_pi_div_two] at h
  linear_combination h - 2 * exp (I * θ) * cos θ * I_sq

/-- The geometric sum of `e^{2iθ}` in terms of sines:
`(1 + e^{2iθ} + ⋯ + e^{2i(k-1)θ}) sin θ = e^{i(k-1)θ} sin kθ`. -/
theorem geom_sum_exp_two_mul_I_mul_mul_sin (θ : ℂ) (k : ℕ) :
    (∑ j ∈ Finset.range k, exp (2 * I * θ) ^ j) * sin θ =
      exp (I * ((k - 1) * θ)) * sin (k * θ) := by
  have hpow : exp (2 * I * θ) ^ k = exp (2 * I * (k * θ)) := by
    rw [← exp_natCast_mul]
    congr 1
    ring
  have hsum := geom_sum_mul_neg (exp (2 * I * θ)) k
  rw [hpow, one_sub_exp_two_mul_I_mul, one_sub_exp_two_mul_I_mul] at hsum
  have hexp : exp (I * θ) * exp (I * ((k - 1) * θ)) = exp (I * (k * θ)) := by
    rw [← exp_add]
    congr 1
    ring
  apply mul_left_cancel₀ (show -2 * I * exp (I * θ) ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (exp_ne_zero _))
  linear_combination hsum - (-2 * I * sin (k * θ)) * hexp

open Finset in
/-- The product of the conjugate geometric sum and an affine geometric sum, scaled by
`sin² φ`, in terms of the real sine factor. -/
theorem star_geom_sum_mul_one_add_mul_sin_mul_sin (φ x : ℝ) {s : ℂ}
    (hs : 1 + s = (1 + exp (2 * I * φ)) * x) (k : ℕ) :
    star (∑ j ∈ range (k + 1), exp (2 * I * φ) ^ j) *
        (1 + s * ∑ j ∈ range k, exp (2 * I * φ) ^ j) * (sin φ * sin φ) =
      ((Real.sin ((k + 1 : ℕ) * φ) * TauCeti.sinFactor φ x k : ℝ) : ℂ) := by
  have hE : exp (I * (k * φ)) * exp (-(I * (k * φ))) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have h₁ : star (∑ j ∈ range (k + 1), exp (2 * I * φ) ^ j) * sin φ =
      exp (-(I * (k * φ))) * sin ((k + 1 : ℕ) * φ) := by
    simpa [← exp_conj, ← sin_conj] using
      congrArg star (geom_sum_exp_two_mul_I_mul_mul_sin φ (k + 1))
  have h₂ : (1 + s * ∑ j ∈ range k, exp (2 * I * φ) ^ j) * sin φ =
      exp (I * (k * φ)) * ((TauCeti.sinFactor φ x k : ℝ) : ℂ) := by
    have hg := geom_sum_exp_two_mul_I_mul_mul_sin φ k
    have hs' : s = 2 * exp (I * φ) * cos φ * x - 1 := by
      rw [← one_add_exp_two_mul_I_mul, ← hs]
      ring
    have hexp : exp (I * φ) * exp (I * ((k - 1) * φ)) = exp (I * (k * φ)) := by
      rw [← exp_add]
      ring_nf
    have hexp' : exp (I * ((k - 1) * φ)) = exp (I * (k * φ)) * (cos φ - sin φ * I) := by
      rw [cos_sub_sin_I, ← exp_add]
      ring_nf
    have hk : exp (I * (k * φ)) * (cos (k * φ) - sin (k * φ) * I) = 1 := by
      rw [cos_sub_sin_I, neg_mul, mul_comm (k * (φ : ℂ)) I, hE]
    rw [TauCeti.sinFactor_def]
    push_cast
    linear_combination s * hg + exp (I * ((k - 1) * φ)) * sin (k * φ) * hs' +
      2 * cos φ * x * sin (k * φ) * hexp - sin (k * φ) * hexp' - sin φ * hk
  push_cast at h₁ h₂ ⊢
  linear_combination (1 + s * ∑ j ∈ range k, exp (2 * I * φ) ^ j) * sin φ * h₁ +
    sin ((k + 1) * φ) * exp (-(I * (k * φ))) * h₂ +
    sin ((k + 1) * φ) * (TauCeti.sinFactor φ x k : ℂ) * hE

/-- The sine factor `sin(a + z) sin(a − z) / sin² a` written through `u = e^{2ia}`:
it is `(1 − u e^{2iz}) (1 − u e^{−2iz}) / (1 − u)²`. Both sides vanish where `sin a = 0`. -/
theorem sin_add_mul_sin_sub_div_sin_sq (a z : ℂ) :
    sin (a + z) * sin (a - z) / sin a ^ 2 =
      (1 - exp (2 * I * a) * exp (2 * I * z)) * (1 - exp (2 * I * a) * exp (-(2 * I * z))) /
        (1 - exp (2 * I * a)) ^ 2 := by
  rw [← exp_add, ← exp_add, show 2 * I * a + 2 * I * z = 2 * I * (a + z) by ring,
    show 2 * I * a + -(2 * I * z) = 2 * I * (a - z) by ring, one_sub_exp_two_mul_I_mul,
    one_sub_exp_two_mul_I_mul, one_sub_exp_two_mul_I_mul]
  have hc : (-2 * I) ^ 2 * exp (2 * I * a) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (by norm_num) I_ne_zero)) (exp_ne_zero _)
  have hnum : -2 * I * exp (I * (a + z)) * sin (a + z) * (-2 * I * exp (I * (a - z)) *
      sin (a - z)) = (-2 * I) ^ 2 * exp (2 * I * a) * (sin (a + z) * sin (a - z)) := by
    rw [show 2 * I * a = I * (a + z) + I * (a - z) by ring, exp_add]
    ring
  have hden : (-2 * I * exp (I * a) * sin a) ^ 2 =
      (-2 * I) ^ 2 * exp (2 * I * a) * sin a ^ 2 := by
    rw [show 2 * I * a = I * a + I * a by ring, exp_add]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hc]

/-- The cosine factor `cos(a + z) cos(a − z) / cos² a` written through `u = e^{2ia}`:
it is `(1 + u e^{2iz}) (1 + u e^{−2iz}) / (1 + u)²`. Both sides vanish where `cos a = 0`. -/
theorem cos_add_mul_cos_sub_div_cos_sq (a z : ℂ) :
    cos (a + z) * cos (a - z) / cos a ^ 2 =
      (1 + exp (2 * I * a) * exp (2 * I * z)) * (1 + exp (2 * I * a) * exp (-(2 * I * z))) /
        (1 + exp (2 * I * a)) ^ 2 := by
  have h := sin_add_mul_sin_sub_div_sin_sq (a + π / 2) z
  rw [show a + π / 2 + z = a + z + π / 2 by ring, show a + π / 2 - z = a - z + π / 2 by ring,
    sin_add_pi_div_two, sin_add_pi_div_two, sin_add_pi_div_two,
    show 2 * I * (a + π / 2) = 2 * I * a + π * I by ring, exp_add _ (π * I), exp_pi_mul_I] at h
  rw [h]
  ring

/-- `(1 − x e^{2iz}) (1 − x e^{−2iz}) = 1 − 2x cos 2z + x²`, since
`e^{2iz} + e^{−2iz} = 2 cos 2z`. -/
theorem one_sub_mul_exp_mul_one_sub_mul_exp_neg (x z : ℂ) :
    (1 - x * exp (2 * I * z)) * (1 - x * exp (-(2 * I * z))) = 1 - 2 * x * cos (2 * z) + x ^ 2 := by
  have h : exp (2 * I * z) * exp (-(2 * I * z)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [cos, show 2 * z * I = 2 * I * z by ring, show -(2 * z) * I = -(2 * I * z) by ring]
  linear_combination x ^ 2 * h

/-- `‖x e^{2iz}‖ ≤ ‖x‖ e^{2|Im z|}`. -/
theorem norm_mul_exp_two_mul_I_mul_le (x z : ℂ) :
    ‖x * exp (2 * I * z)‖ ≤ ‖x‖ * Real.exp (2 * |z.im|) := by
  have h : (2 * I * z).re = -(2 * z.im) := by simp
  rw [norm_mul, norm_exp, h]
  gcongr
  linarith [neg_abs_le z.im]

/-- `‖x e^{-2iz}‖ ≤ ‖x‖ e^{2|Im z|}`. -/
theorem norm_mul_exp_neg_two_mul_I_mul_le (x z : ℂ) :
    ‖x * exp (-(2 * I * z))‖ ≤ ‖x‖ * Real.exp (2 * |z.im|) := by
  have h := norm_mul_exp_two_mul_I_mul_le x (-z)
  rwa [mul_neg, neg_im, abs_neg] at h

/-- For `‖x‖ e^{2|Im z|} ≤ 1`, `(1 − ‖x‖ e^{2|Im z|})² ≤ ‖1 − 2x cos 2z + x²‖`; in particular
`1 − 2x cos 2z + x²` does not vanish when `‖x‖ e^{2|Im z|} < 1`. -/
theorem sq_one_sub_le_norm_one_sub_two_mul_cos_add_sq {x z : ℂ}
    (h : ‖x‖ * Real.exp (2 * |z.im|) ≤ 1) :
    (1 - ‖x‖ * Real.exp (2 * |z.im|)) ^ 2 ≤ ‖1 - 2 * x * cos (2 * z) + x ^ 2‖ := by
  have h₁ := norm_mul_exp_two_mul_I_mul_le x z
  have h₂ := norm_mul_exp_neg_two_mul_I_mul_le x z
  have e₁ := norm_sub_norm_le (1 : ℂ) (x * exp (2 * I * z))
  have e₂ := norm_sub_norm_le (1 : ℂ) (x * exp (-(2 * I * z)))
  rw [norm_one] at e₁ e₂
  rw [← one_sub_mul_exp_mul_one_sub_mul_exp_neg, norm_mul, sq]
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (norm_nonneg _)

/-- **The Fourier series of `4x sin 2z / (1 − 2x cos 2z + x²)`**: for `‖x‖ e^{2|Im z|} < 1`,
`4x sin 2z / (1 − 2x cos 2z + x²) = 4 ∑_{m ≥ 1} xᵐ sin 2mz`. -/
theorem hasSum_four_mul_pow_mul_sin {x z : ℂ} (h : ‖x‖ * Real.exp (2 * |z.im|) < 1) :
    HasSum (fun m : ℕ ↦ 4 * x ^ (m + 1) * sin (2 * (m + 1) * z))
      (4 * x * sin (2 * z) / (1 - 2 * x * cos (2 * z) + x ^ 2)) := by
  have h₁ := (norm_mul_exp_two_mul_I_mul_le x z).trans_lt h
  have h₂ := (norm_mul_exp_neg_two_mul_I_mul_le x z).trans_lt h
  have n₁ : 1 - x * exp (2 * I * z) ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [← h] at h₁
  have n₂ : 1 - x * exp (-(2 * I * z)) ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [← h] at h₂
  have hg := (((hasSum_geometric_of_norm_lt_one h₁).mul_left (x * exp (2 * I * z))).sub
    ((hasSum_geometric_of_norm_lt_one h₂).mul_left (x * exp (-(2 * I * z))))).mul_left (-2 * I)
  have hsin : ∀ w : ℂ, sin w = -I / 2 * (exp (w * I) - exp (-w * I)) := fun w ↦ by
    rw [sin]
    ring
  convert hg using 1
  · funext m
    rw [hsin, ← pow_succ', ← pow_succ', mul_pow, mul_pow, ← exp_natCast_mul, ← exp_natCast_mul]
    push_cast
    ring_nf
  · rw [← one_sub_mul_exp_mul_one_sub_mul_exp_neg, hsin, show 2 * z * I = 2 * I * z by ring,
      show -(2 * z) * I = -(2 * I * z) by ring]
    generalize exp (2 * I * z) = u at n₁ ⊢
    generalize exp (-(2 * I * z)) = v at n₂ ⊢
    field_simp
    ring

/-- `iᵏ e^{ix} = e^{i(x + kπ/2)}`. -/
theorem I_pow_mul_exp_mul_I (x : ℂ) (k : ℕ) :
    I ^ k * exp (x * I) = exp ((x + k * π / 2) * I) := by
  rw [← congrArg (· ^ k) exp_pi_div_two_mul_I, ← exp_natCast_mul, ← exp_add]
  congr 1
  ring

/-- `(-i)ᵏ e^{-ix} = e^{-i(x + kπ/2)}`. -/
theorem neg_I_pow_mul_exp_neg_mul_I (x : ℂ) (k : ℕ) :
    (-I) ^ k * exp (-x * I) = exp (-(x + k * π / 2) * I) := by
  rw [← inv_I, inv_pow, ← congrArg (· ^ k) exp_pi_div_two_mul_I, ← exp_natCast_mul, ← exp_neg,
    ← exp_add]
  congr 1
  ring

/-- `iᵏ e^{ix} + (-i)ᵏ e^{-ix} = 2 cos(x + kπ/2)`: up to the factor `2`, the `k`-th derivative
of `cos` at `x`, written through its two exponentials. -/
theorem I_pow_mul_exp_add_neg_I_pow_mul_exp (x : ℂ) (k : ℕ) :
    I ^ k * exp (x * I) + (-I) ^ k * exp (-x * I) = 2 * cos (x + k * π / 2) := by
  rw [I_pow_mul_exp_mul_I, neg_I_pow_mul_exp_neg_mul_I, two_cos]

/-- `iᵏ e^{ix} - (-i)ᵏ e^{-ix} = 2i sin(x + kπ/2)`: up to the factor `2i`, the `k`-th
derivative of `sin` at `x`, written through its two exponentials. -/
theorem I_pow_mul_exp_sub_neg_I_pow_mul_exp (x : ℂ) (k : ℕ) :
    I ^ k * exp (x * I) - (-I) ^ k * exp (-x * I) = 2 * I * sin (x + k * π / 2) := by
  rw [I_pow_mul_exp_mul_I, neg_I_pow_mul_exp_neg_mul_I, mul_right_comm, two_sin]
  linear_combination (exp ((x + k * π / 2) * I) - exp (-(x + k * π / 2) * I)) * I_sq

end Complex
