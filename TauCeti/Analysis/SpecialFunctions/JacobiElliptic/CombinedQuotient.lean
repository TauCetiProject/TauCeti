/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# Carlson's combined theta functions

Carlson's combined theta functions (DLMF 20.11.6–20.11.8) are the quotients

`φ_{m,n}(z|τ) = cₙ θₘ(z|τ) / (cₘ θₙ(z|τ))`, `m, n ∈ {1, 2, 3, 4}`,

with `c₁ = θ₁′(0|τ)` and `cⱼ = θⱼ(0|τ)` for `j = 2, 3, 4`. The index is here a
`TauCeti.JacobiLetter`: the letters `s, c, d, n` stand for `1, 2, 3, 4`. In this notation the
combined theta functions are the twelve Jacobian elliptic functions `pq(u|τ)` at `u = θ₃²(0|τ) z`,
up to a factor `θ₃²(0|τ)` or `θ₃⁻²(0|τ)` when one of the letters is `s`.

At a zero of `θₙ`, and for `τ.im ≤ 0`, the quotient takes Lean's junk value `0`.

## Main definitions

* `TauCeti.JacobiLetter.theta p z τ`: the theta function `θ₁, θ₂, θ₃, θ₄` for `p = s, c, d, n`.
* `TauCeti.JacobiLetter.thetaConst p τ`: the constant `θ₁′(0), θ₂(0), θ₃(0), θ₄(0)`.
* `TauCeti.combinedTheta p q z τ`: the combined theta function `φ_{p,q}(z|τ)`.

## Main results

* `TauCeti.combinedTheta_swap`, `TauCeti.combinedTheta_mul_combinedTheta`,
  `TauCeti.combinedTheta_div_combinedTheta_right`, `TauCeti.combinedTheta_div_combinedTheta_left`:
  the relations DLMF 20.11.9, with any letter in place of the index `1`.
* `TauCeti.jacobiGlaisherTau_jacobiThetaThree_zero_sq_mul`: the Jacobian elliptic functions as
  combined theta functions.
* `TauCeti.combinedTheta_zero`: `φ_{p,q}(0|τ) = 1` for `p, q ≠ s` and `0 < τ.im`.
* `TauCeti.combinedTheta_n_s_pi_div_two`, `TauCeti.combinedTheta_d_n_pi_div_two`: the values
  `φ_{4,1}(π/2|τ) = θ₃²(0|τ)` and `φ_{3,4}(π/2|τ) = k′(τ)`, the
  complementary modulus.

## References

* NIST *Digital Library of Mathematical Functions*, (20.11.6)–(20.11.9),
  <https://dlmf.nist.gov/20.11.v>.
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §21.61, p. 479.
* The single formula for the twelve functions follows B. Braams, `lean-DLMF`
  (<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Theta/Generalizations.lean`.
-/

public section

open Complex
open scoped Real

namespace TauCeti

namespace JacobiLetter

/-- The Jacobi theta function attached to a letter: `θ₁, θ₂, θ₃, θ₄` for `s, c, d, n`. -/
noncomputable def theta : JacobiLetter → ℂ → ℂ → ℂ
  | .s => jacobiThetaOne
  | .c => jacobiThetaTwo
  | .d => jacobiThetaThree
  | .n => jacobiThetaFour

/-- The normalizing constant attached to a letter: `θ₁′(0|τ), θ₂(0|τ), θ₃(0|τ), θ₄(0|τ)` for
`s, c, d, n`. -/
noncomputable def thetaConst : JacobiLetter → ℂ → ℂ
  | .s, τ => deriv (fun z ↦ jacobiThetaOne z τ) 0
  | .c, τ => jacobiThetaTwo 0 τ
  | .d, τ => jacobiThetaThree 0 τ
  | .n, τ => jacobiThetaFour 0 τ

/-- The letter `s` stands for `θ₁`. -/
@[simp]
theorem theta_s (z τ : ℂ) : theta .s z τ = jacobiThetaOne z τ := (rfl)

/-- The letter `c` stands for `θ₂`. -/
@[simp]
theorem theta_c (z τ : ℂ) : theta .c z τ = jacobiThetaTwo z τ := (rfl)

/-- The letter `d` stands for `θ₃`. -/
@[simp]
theorem theta_d (z τ : ℂ) : theta .d z τ = jacobiThetaThree z τ := (rfl)

/-- The letter `n` stands for `θ₄`. -/
@[simp]
theorem theta_n (z τ : ℂ) : theta .n z τ = jacobiThetaFour z τ := (rfl)

/-- The constant of `s` is `θ₁′(0|τ)`. -/
@[simp]
theorem thetaConst_s (τ : ℂ) : thetaConst .s τ = deriv (fun z ↦ jacobiThetaOne z τ) 0 := (rfl)

/-- The constant of a letter other than `s` is the value of its theta function at `0`. -/
theorem thetaConst_of_ne_s {p : JacobiLetter} (hp : p ≠ .s) (τ : ℂ) :
    p.thetaConst τ = p.theta 0 τ := by
  cases p
  · exact absurd rfl hp
  all_goals rfl

/-- The constant of `c` is `θ₂(0|τ)`. -/
@[simp]
theorem thetaConst_c (τ : ℂ) : thetaConst .c τ = jacobiThetaTwo 0 τ := (rfl)

/-- The constant of `d` is `θ₃(0|τ)`. -/
@[simp]
theorem thetaConst_d (τ : ℂ) : thetaConst .d τ = jacobiThetaThree 0 τ := (rfl)

/-- The constant of `n` is `θ₄(0|τ)`. -/
@[simp]
theorem thetaConst_n (τ : ℂ) : thetaConst .n τ = jacobiThetaFour 0 τ := (rfl)

/-- The normalizing constants do not vanish for `0 < τ.im`. -/
theorem thetaConst_ne_zero (p : JacobiLetter) {τ : ℂ} (hτ : 0 < τ.im) : p.thetaConst τ ≠ 0 := by
  cases p
  · exact deriv_jacobiThetaOne_zero_ne_zero hτ
  · exact jacobiThetaTwo_zero_ne_zero hτ
  · exact jacobiThetaThree_zero_ne_zero hτ
  · exact jacobiThetaFour_zero_ne_zero hτ

/-- The theta functions take the junk value `0` for `τ.im ≤ 0`. -/
theorem theta_undef (p : JacobiLetter) {τ : ℂ} (hτ : τ.im ≤ 0) (z : ℂ) : p.theta z τ = 0 := by
  cases p
  · exact jacobiThetaOne_undef z hτ
  · exact jacobiThetaTwo_undef z hτ
  · exact jacobiThetaThree_undef z hτ
  · exact jacobiThetaFour_undef z hτ

/-- The normalizing constants vanish for `τ.im ≤ 0`. -/
theorem thetaConst_undef (p : JacobiLetter) {τ : ℂ} (hτ : τ.im ≤ 0) : p.thetaConst τ = 0 := by
  by_cases hp : p = .s
  · subst p
    simp [jacobiThetaOne_undef _ hτ]
  · rw [thetaConst_of_ne_s hp, theta_undef p hτ]

end JacobiLetter

/-- **Carlson's combined theta function** (DLMF 20.11.6–20.11.8),
`φ_{p,q}(z|τ) = c_q θ_p(z|τ) / (c_p θ_q(z|τ))`, where the letters `s, c, d, n` stand for the indices
`1, 2, 3, 4` and `c₁ = θ₁′(0|τ)`, `cⱼ = θⱼ(0|τ)` for `j = 2, 3, 4`. -/
noncomputable def combinedTheta (p q : JacobiLetter) (z τ : ℂ) : ℂ :=
  q.thetaConst τ * p.theta z τ / (p.thetaConst τ * q.theta z τ)

/-- The defining formula of `combinedTheta`. -/
theorem combinedTheta_def (p q : JacobiLetter) (z τ : ℂ) : combinedTheta p q z τ =
    q.thetaConst τ * p.theta z τ / (p.thetaConst τ * q.theta z τ) :=
  (rfl)

variable {z τ : ℂ}

/-- Carlson's combined theta function vanishes for `τ.im ≤ 0`. -/
theorem combinedTheta_undef (p q : JacobiLetter) (hτ : τ.im ≤ 0) (z : ℂ) :
    combinedTheta p q z τ = 0 := by
  rw [combinedTheta_def, q.thetaConst_undef hτ, zero_mul, zero_div]

/-- `φ_{p,q} = 1/φ_{q,p}` (DLMF 20.11.9), including at the zeros of the theta functions. -/
theorem combinedTheta_swap (p q : JacobiLetter) (z τ : ℂ) :
    combinedTheta p q z τ = (combinedTheta q p z τ)⁻¹ := by
  rw [combinedTheta_def, combinedTheta_def, inv_div]

/-- `φ_{p,p}(z|τ) = 1` away from the zeros of `θ_p`. -/
@[simp] theorem combinedTheta_self {p : JacobiLetter} (hp : p.theta z τ ≠ 0) :
    combinedTheta p p z τ = 1 := by
  have hτ : 0 < τ.im := by
    by_contra h
    exact hp (p.theta_undef (not_lt.1 h) z)
  exact div_self (mul_ne_zero (p.thetaConst_ne_zero hτ) hp)

/-- `φ_{p,r} φ_{r,q} = φ_{p,q}` away from the zeros of `θ_r`. With `r = s` this is the relation
`φ_{m,n} = φ_{m,1} φ_{1,n}` of DLMF 20.11.9. -/
theorem combinedTheta_mul_combinedTheta (p q : JacobiLetter) {r : JacobiLetter}
    (hr : r.theta z τ ≠ 0) :
    combinedTheta p r z τ * combinedTheta r q z τ = combinedTheta p q z τ := by
  have h := combinedTheta_self hr
  rw [combinedTheta_def] at h
  simp only [combinedTheta_def]
  calc _ = r.thetaConst τ * r.theta z τ / (r.thetaConst τ * r.theta z τ) *
        (q.thetaConst τ * p.theta z τ / (p.thetaConst τ * q.theta z τ)) := by ring
    _ = _ := by rw [h, one_mul]

/-- `φ_{p,r}/φ_{q,r} = φ_{p,q}` away from the zeros of `θ_r`. With `r = s` this is the relation
`φ_{m,n} = φ_{m,1}/φ_{n,1}` of DLMF 20.11.9. -/
theorem combinedTheta_div_combinedTheta_right (p q : JacobiLetter) {r : JacobiLetter}
    (hr : r.theta z τ ≠ 0) :
    combinedTheta p r z τ / combinedTheta q r z τ = combinedTheta p q z τ := by
  rw [div_eq_mul_inv, ← combinedTheta_swap, combinedTheta_mul_combinedTheta p q hr]

/-- `φ_{r,q}/φ_{r,p} = φ_{p,q}` away from the zeros of `θ_r`. With `r = s` this is the relation
`φ_{m,n} = φ_{1,n}/φ_{1,m}` of DLMF 20.11.9. -/
theorem combinedTheta_div_combinedTheta_left (p q : JacobiLetter) {r : JacobiLetter}
    (hr : r.theta z τ ≠ 0) :
    combinedTheta r q z τ / combinedTheta r p z τ = combinedTheta p q z τ := by
  rw [div_eq_mul_inv, ← combinedTheta_swap, mul_comm, combinedTheta_mul_combinedTheta p q hr]

/-- `φ_{p,q}(0|τ) = 1` for `p, q ≠ s` and `0 < τ.im`. -/
@[simp] theorem combinedTheta_zero {p q : JacobiLetter}
    (hp : p ≠ .s) (hq : q ≠ .s) (hτ : 0 < τ.im) :
    combinedTheta p q 0 τ = 1 := by
  rw [combinedTheta_def, ← p.thetaConst_of_ne_s hp, ← q.thetaConst_of_ne_s hq, mul_comm]
  exact div_self (mul_ne_zero (p.thetaConst_ne_zero hτ) (q.thetaConst_ne_zero hτ))

/-- Neville's theta function at `u = θ₃²(0|τ) z` is the normalized theta function at `z`, with an
additional factor `θ₃²(0|τ)` for the letter `s`. -/
theorem nevilleTheta_jacobiThetaThree_zero_sq_mul (p : JacobiLetter) (τ z : ℂ) :
    nevilleTheta p τ (jacobiThetaThree 0 τ ^ 2 * z) =
      (if p = .s then jacobiThetaThree 0 τ ^ 2 else 1) * (p.theta z τ / p.thetaConst τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [nevilleTheta_undef p hτ, p.theta_undef hτ, zero_div, mul_zero]
  have h3 := pow_ne_zero 2 (jacobiThetaThree_zero_ne_zero hτ)
  cases p <;>
  simp [nevilleTheta_s, nevilleTheta_c, nevilleTheta_d, nevilleTheta_n, mul_div_cancel_left₀ z h3,
    mul_div_assoc]

/-- **The Jacobian elliptic functions as combined theta functions** (DLMF 20.11.6–20.11.8 and
22.2.4–22.2.9): `pq(θ₃²(0|τ) z|τ) = φ_{p,q}(z|τ)` when neither letter is `s`, with an additional
factor `θ₃²(0|τ)` when `p = s` and `θ₃⁻²(0|τ)` when `q = s`. -/
theorem jacobiGlaisherTau_jacobiThetaThree_zero_sq_mul (p q : JacobiLetter) (τ z : ℂ) :
    jacobiGlaisherTau p q τ (jacobiThetaThree 0 τ ^ 2 * z) =
      (if p = .s then jacobiThetaThree 0 τ ^ 2 else 1) /
        (if q = .s then jacobiThetaThree 0 τ ^ 2 else 1) * combinedTheta p q z τ := by
  rw [jacobiGlaisherTau_def, nevilleTheta_jacobiThetaThree_zero_sq_mul,
    nevilleTheta_jacobiThetaThree_zero_sq_mul, mul_div_mul_comm, div_div_div_eq,
    combinedTheta_def, mul_comm (p.theta z τ)]

/-- `φ_{4,1}(π/2|τ) = θ₃²(0|τ)`, for every `τ`. -/
@[simp] theorem combinedTheta_n_s_pi_div_two (τ : ℂ) :
    combinedTheta .n .s (π / 2) τ = jacobiThetaThree 0 τ ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [combinedTheta_undef _ _ hτ, jacobiThetaThree_undef _ hτ, zero_pow (by decide)]
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  simp only [combinedTheta_def, JacobiLetter.thetaConst_s, JacobiLetter.thetaConst_n,
    JacobiLetter.theta_n, JacobiLetter.theta_s, jacobiThetaFour_pi_div_two,
    jacobiThetaOne_pi_div_two, deriv_jacobiThetaOne_zero]
  field_simp

/-- `φ_{3,4}(π/2|τ) = k′(τ)`, the complementary modulus `θ₄²(0|τ)/θ₃²(0|τ)`, for every `τ`. -/
@[simp] theorem combinedTheta_d_n_pi_div_two (τ : ℂ) :
    combinedTheta .d .n (π / 2) τ = thetaComplModulus τ := by
  simp [combinedTheta_def, thetaComplModulus_def, jacobiThetaThree_pi_div_two,
    jacobiThetaFour_pi_div_two, sq]

end TauCeti
