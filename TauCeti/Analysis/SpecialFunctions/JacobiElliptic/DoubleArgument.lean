/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition.Tau
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Quadratic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Zeros

/-!
# Double and half arguments of the Jacobian elliptic functions

For the Jacobian elliptic functions `sn`, `cn`, `dn` of `TauCeti.jacobiSnTau`, with
`k = thetaModulus τ`, we prove the duplication formulas (DLMF 22.6.5–22.6.7)

  `sn 2u = 2 sn u cn u dn u/(1 - k² sn⁴u)`,
  `cn 2u = (cn²u - sn²u dn²u)/(1 - k² sn⁴u)`,
  `dn 2u = (dn²u - k² sn²u cn²u)/(1 - k² sn⁴u)`

and the bisection formulas (DLMF 22.6.19–22.6.21)

  `sn²(u/2) = (1 - cn u)/(1 + dn u)`,
  `cn²(u/2) = (dn u + cn u)/(1 + dn u)`,
  `dn²(u/2) = (dn u + cn u)/(1 + cn u)`,

and from the latter the values at `K/2`, with `k′ = thetaComplModulus τ`,

  `sn²(K/2) = 1/(1 + k′)`, `cn²(K/2) = k′/(1 + k′)`, `dn²(K/2) = k′`.

The first group consists of quotients of the duplication formulas of Neville's theta functions,
valid for all `u` and `τ`, such as `θ_s(2u) = 2 θ_s(u) θ_c(u) θ_d(u) θ_n(u)` and
`θ_n(2u) = θ_n(u)⁴ - k² θ_s(u)⁴`. By the last one the zeros of the denominator `1 - k² sn⁴u` are
poles of the left-hand sides, where both sides have the junk value `0`; so the denominator needs no
hypothesis, and for `sn 2u` no hypothesis is needed at all. For the second group the theta formulas
give `θ_n(2v) - θ_c(2v) = 2 θ_s(v)² θ_d(v)²`, `θ_n(2v) + θ_d(2v) = 2 θ_n(v)² θ_d(v)²`,
`θ_d(2v) + θ_c(2v) = 2 θ_c(v)² θ_d(v)²` and `θ_n(2v) + θ_c(2v) = 2 θ_n(v)² θ_c(v)²`, of which the
bisection formulas are quotients at `v = u/2`.

## Main results

* `TauCeti.nevilleTheta_s_two_mul`, `TauCeti.nevilleTheta_c_two_mul`,
  `TauCeti.nevilleTheta_d_two_mul`, `TauCeti.nevilleTheta_n_two_mul`: the duplication formulas of
  Neville's theta functions.
* `TauCeti.jacobiSnTau_two_mul`, `TauCeti.jacobiCnTau_two_mul`, `TauCeti.jacobiDnTau_two_mul`: the
  duplication formulas of `sn`, `cn`, `dn`.
* `TauCeti.jacobiSnTau_half_sq`, `TauCeti.jacobiCnTau_half_sq`, `TauCeti.jacobiDnTau_half_sq`: the
  bisection formulas.
* `TauCeti.jacobiSnTau_jacobiK_div_two_sq`, `TauCeti.jacobiCnTau_jacobiK_div_two_sq`,
  `TauCeti.jacobiDnTau_jacobiK_div_two_sq`: the values at `K/2`.
* `TauCeti.one_add_thetaComplModulus_ne_zero`: `1 + k′ ≠ 0`.

## References

* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (2.4.4)–(2.4.9), p. 34.
* NIST *Digital Library of Mathematical Functions*, 22.6.5–22.6.7, 22.6.19–22.6.21 and
  Table 22.5.2.

The statements are those of `jacobiSn_two_mul`, `jacobiSn_half_sq` and their companions for `cn`
and `dn` in `DLMF/JacobiElliptic/ElementaryIdentities.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), which are stated for a modulus `k` and derived from the
addition theorems of the quotients.
-/

public section

namespace TauCeti

/-! ### Duplication -/

/-- **The duplication formula of Neville's `θ_s`**: `θ_s(2u) = 2 θ_s(u) θ_c(u) θ_d(u) θ_n(u)`. For
`τ.im ≤ 0` both sides are `0`. -/
theorem nevilleTheta_s_two_mul (τ u : ℂ) :
    nevilleTheta .s τ (2 * u) =
      2 * nevilleTheta .s τ u * nevilleTheta .c τ u * nevilleTheta .d τ u *
        nevilleTheta .n τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h := nevilleTheta_s_add_mul_nevilleTheta_n_sub τ u u
  rw [sub_self, nevilleTheta_n_zero hτ, ← two_mul] at h
  linear_combination h

/-- **The duplication formula of Neville's `θ_c`**: `θ_c(2u) = θ_c(u)² θ_n(u)² - θ_s(u)² θ_d(u)²`.
For `τ.im ≤ 0` both sides are `0`. -/
theorem nevilleTheta_c_two_mul (τ u : ℂ) :
    nevilleTheta .c τ (2 * u) =
      nevilleTheta .c τ u ^ 2 * nevilleTheta .n τ u ^ 2 -
        nevilleTheta .s τ u ^ 2 * nevilleTheta .d τ u ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h := nevilleTheta_c_add_mul_nevilleTheta_n_sub τ u u
  rw [sub_self, nevilleTheta_n_zero hτ, ← two_mul] at h
  linear_combination h

/-- **The duplication formula of Neville's `θ_d`**: with `k = thetaModulus τ`,
`θ_d(2u) = θ_d(u)² θ_n(u)² - k² θ_s(u)² θ_c(u)²`. For `τ.im ≤ 0` both sides are `0`. -/
theorem nevilleTheta_d_two_mul (τ u : ℂ) :
    nevilleTheta .d τ (2 * u) =
      nevilleTheta .d τ u ^ 2 * nevilleTheta .n τ u ^ 2 -
        thetaModulus τ ^ 2 * nevilleTheta .s τ u ^ 2 * nevilleTheta .c τ u ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h := nevilleTheta_d_add_mul_nevilleTheta_n_sub τ u u
  rw [sub_self, nevilleTheta_n_zero hτ, ← two_mul] at h
  linear_combination h

/-- **The duplication formula of Neville's `θ_n`**: with `k = thetaModulus τ`,
`θ_n(2u) = θ_n(u)⁴ - k² θ_s(u)⁴`. For `τ.im ≤ 0` both sides are `0`. -/
theorem nevilleTheta_n_two_mul (τ u : ℂ) :
    nevilleTheta .n τ (2 * u) =
      nevilleTheta .n τ u ^ 4 - thetaModulus τ ^ 2 * nevilleTheta .s τ u ^ 4 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h := nevilleTheta_n_add_mul_nevilleTheta_n_sub τ u u
  rw [sub_self, nevilleTheta_n_zero hτ, ← two_mul] at h
  linear_combination h

/-- **The duplication formula for `sn`** (DLMF 22.6.5): with `k = thetaModulus τ`,
`sn 2u = 2 sn u cn u dn u/(1 - k² sn⁴u)`, for all `τ` and `u`. At the poles of `sn u` and where
the denominator vanishes both sides are `0`. -/
theorem jacobiSnTau_two_mul (τ u : ℂ) :
    jacobiSnTau τ (2 * u) = 2 * jacobiSnTau τ u * jacobiCnTau τ u * jacobiDnTau τ u /
      (1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 4) := by
  simp only [jacobiGlaisherTau_def, nevilleTheta_s_two_mul, nevilleTheta_n_two_mul]
  rcases eq_or_ne (nevilleTheta .n τ u) 0 with hu | hu
  · simp [hu]
  conv_rhs => rw [← mul_div_mul_right _ _ (pow_ne_zero 4 hu)]
  congr 1 <;> field_simp

/-- **The duplication formula for `cn`** (DLMF 22.6.6): with `k = thetaModulus τ`,
`cn 2u = (cn²u - sn²u dn²u)/(1 - k² sn⁴u)` wherever `θ_n(u|τ)` does not vanish. Where the
denominator vanishes both sides are `0`. -/
theorem jacobiCnTau_two_mul {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    jacobiCnTau τ (2 * u) = (jacobiCnTau τ u ^ 2 - jacobiSnTau τ u ^ 2 * jacobiDnTau τ u ^ 2) /
      (1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 4) := by
  simp only [jacobiGlaisherTau_def, nevilleTheta_c_two_mul, nevilleTheta_n_two_mul]
  conv_rhs => rw [← mul_div_mul_right _ _ (pow_ne_zero 4 hu)]
  congr 1 <;> field_simp

/-- **The duplication formula for `dn`** (DLMF 22.6.7): with `k = thetaModulus τ`,
`dn 2u = (dn²u - k² sn²u cn²u)/(1 - k² sn⁴u)` wherever `θ_n(u|τ)` does not vanish. Where the
denominator vanishes both sides are `0`. -/
theorem jacobiDnTau_two_mul {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    jacobiDnTau τ (2 * u) =
      (jacobiDnTau τ u ^ 2 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 * jacobiCnTau τ u ^ 2) /
        (1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 4) := by
  simp only [jacobiGlaisherTau_def, nevilleTheta_d_two_mul, nevilleTheta_n_two_mul]
  conv_rhs => rw [← mul_div_mul_right _ _ (pow_ne_zero 4 hu)]
  congr 1 <;> field_simp

/-! ### Bisection -/

/-- The sums and the difference of Neville's theta functions at `u` that occur in the bisection
formulas are twice the product of two squares at `u/2`. -/
private theorem nevilleTheta_add_nevilleTheta_eq (τ u : ℂ) :
    nevilleTheta .n τ u - nevilleTheta .c τ u =
        2 * nevilleTheta .s τ (u / 2) ^ 2 * nevilleTheta .d τ (u / 2) ^ 2 ∧
      nevilleTheta .n τ u + nevilleTheta .d τ u =
        2 * nevilleTheta .n τ (u / 2) ^ 2 * nevilleTheta .d τ (u / 2) ^ 2 ∧
      nevilleTheta .d τ u + nevilleTheta .c τ u =
        2 * nevilleTheta .c τ (u / 2) ^ 2 * nevilleTheta .d τ (u / 2) ^ 2 ∧
      nevilleTheta .n τ u + nevilleTheta .c τ u =
        2 * nevilleTheta .n τ (u / 2) ^ 2 * nevilleTheta .c τ (u / 2) ^ 2 := by
  obtain ⟨v, rfl⟩ : ∃ v, u = 2 * v := ⟨u / 2, (mul_div_cancel₀ u two_ne_zero).symm⟩
  obtain ⟨h1, h2, -⟩ := nevilleTheta_sq_add_sq τ v
  rw [mul_div_cancel_left₀ v two_ne_zero, nevilleTheta_n_two_mul, nevilleTheta_c_two_mul,
    nevilleTheta_d_two_mul]
  set S := nevilleTheta .s τ v
  set C := nevilleTheta .c τ v
  set D := nevilleTheta .d τ v
  set N := nevilleTheta .n τ v
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-N ^ 2) * h1 - S ^ 2 * h2
  · linear_combination (-thetaModulus τ ^ 2 * S ^ 2) * h1 - N ^ 2 * h2
  · linear_combination (-D ^ 2) * h1 - C ^ 2 * h2
  · linear_combination (-N ^ 2) * h1 - S ^ 2 * h2

/-- **The bisection formula for `sn`** (DLMF 22.6.19): `sn²(u/2) = (1 - cn u)/(1 + dn u)` wherever
`θ_n(u|τ)` and the denominator do not vanish. -/
theorem jacobiSnTau_half_sq {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0)
    (hd : 1 + jacobiDnTau τ u ≠ 0) :
    jacobiSnTau τ (u / 2) ^ 2 = (1 - jacobiCnTau τ u) / (1 + jacobiDnTau τ u) := by
  obtain ⟨h1, h2, -, -⟩ := nevilleTheta_add_nevilleTheta_eq τ u
  simp only [jacobiGlaisherTau_def] at hd ⊢
  rw [one_add_div hu, h2] at hd ⊢
  rw [one_sub_div hu, h1, div_div_div_cancel_right₀ hu]
  have hne : nevilleTheta .d τ (u / 2) ≠ 0 := fun h ↦ hd (by simp [h])
  field_simp

/-- **The bisection formula for `cn`** (DLMF 22.6.20): `cn²(u/2) = (dn u + cn u)/(1 + dn u)`
wherever `θ_n(u|τ)` and the denominator do not vanish. -/
theorem jacobiCnTau_half_sq {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0)
    (hd : 1 + jacobiDnTau τ u ≠ 0) :
    jacobiCnTau τ (u / 2) ^ 2 =
      (jacobiDnTau τ u + jacobiCnTau τ u) / (1 + jacobiDnTau τ u) := by
  obtain ⟨-, h2, h3, -⟩ := nevilleTheta_add_nevilleTheta_eq τ u
  simp only [jacobiGlaisherTau_def] at hd ⊢
  rw [one_add_div hu, h2] at hd ⊢
  rw [← add_div, h3, div_div_div_cancel_right₀ hu]
  have hne : nevilleTheta .d τ (u / 2) ≠ 0 := fun h ↦ hd (by simp [h])
  field_simp

/-- **The bisection formula for `dn`** (DLMF 22.6.21): `dn²(u/2) = (dn u + cn u)/(1 + cn u)`
wherever `θ_n(u|τ)` and the denominator do not vanish. -/
theorem jacobiDnTau_half_sq {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0)
    (hc : 1 + jacobiCnTau τ u ≠ 0) :
    jacobiDnTau τ (u / 2) ^ 2 =
      (jacobiDnTau τ u + jacobiCnTau τ u) / (1 + jacobiCnTau τ u) := by
  obtain ⟨-, -, h3, h4⟩ := nevilleTheta_add_nevilleTheta_eq τ u
  simp only [jacobiGlaisherTau_def] at hc ⊢
  rw [one_add_div hu, h4] at hc ⊢
  rw [← add_div, h3, div_div_div_cancel_right₀ hu]
  have hne : nevilleTheta .c τ (u / 2) ≠ 0 := fun h ↦ hc (by simp [h])
  field_simp

/-! ### The values at `K/2` -/

/-- `θ_n` does not vanish at the quarter period `K`, as `sn K = 1`. -/
private theorem nevilleTheta_n_jacobiK_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    nevilleTheta .n τ (jacobiK τ) ≠ 0 := fun h ↦ by
  have h1 := jacobiSnTau_jacobiK hτ
  simp [jacobiGlaisherTau_def, h] at h1

/-- `1 + k′ ≠ 0` for every `τ`: for `0 < τ.im`, `k′ = -1` would give `k² = 1 - k′² = 0`, and for
`τ.im ≤ 0` one has `k′ = 0`. -/
theorem one_add_thetaComplModulus_ne_zero (τ : ℂ) : 1 + thetaComplModulus τ ≠ 0 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [thetaComplModulus_undef hτ]
  refine fun h ↦ thetaModulus_ne_zero hτ ((pow_eq_zero_iff two_ne_zero).mp ?_)
  linear_combination thetaModulus_sq_add_thetaComplModulus_sq hτ + (1 - thetaComplModulus τ) * h

/-- `sn²(K/2) = 1/(1 + k′)` for `0 < τ.im`, where `k′ = thetaComplModulus τ`
(DLMF Table 22.5.2). -/
@[simp]
theorem jacobiSnTau_jacobiK_div_two_sq {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiSnTau τ (jacobiK τ / 2) ^ 2 = (1 + thetaComplModulus τ)⁻¹ := by
  have hd := one_add_thetaComplModulus_ne_zero τ
  rw [← jacobiDnTau_jacobiK] at hd
  rw [jacobiSnTau_half_sq (nevilleTheta_n_jacobiK_ne_zero hτ) hd, jacobiCnTau_jacobiK,
    jacobiDnTau_jacobiK, sub_zero, one_div]

/-- `cn²(K/2) = k′/(1 + k′)` for every `τ`, where `k′ = thetaComplModulus τ`
(DLMF Table 22.5.2). -/
@[simp]
theorem jacobiCnTau_jacobiK_div_two_sq (τ : ℂ) :
    jacobiCnTau τ (jacobiK τ / 2) ^ 2 = thetaComplModulus τ / (1 + thetaComplModulus τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, thetaComplModulus_undef hτ]
  have hd := one_add_thetaComplModulus_ne_zero τ
  rw [← jacobiDnTau_jacobiK] at hd
  rw [jacobiCnTau_half_sq (nevilleTheta_n_jacobiK_ne_zero hτ) hd, jacobiCnTau_jacobiK,
    jacobiDnTau_jacobiK, add_zero]

/-- `dn²(K/2) = k′` for every `τ`, where `k′ = thetaComplModulus τ` (DLMF Table 22.5.2). -/
@[simp]
theorem jacobiDnTau_jacobiK_div_two_sq (τ : ℂ) :
    jacobiDnTau τ (jacobiK τ / 2) ^ 2 = thetaComplModulus τ := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, thetaComplModulus_undef hτ]
  rw [jacobiDnTau_half_sq (nevilleTheta_n_jacobiK_ne_zero hτ) (by simp), jacobiCnTau_jacobiK,
    jacobiDnTau_jacobiK, add_zero, add_zero, div_one]

end TauCeti
