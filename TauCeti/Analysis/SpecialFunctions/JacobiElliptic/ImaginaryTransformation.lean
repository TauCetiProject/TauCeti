/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Inversion
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# Jacobi's imaginary transformation of the Jacobian elliptic functions

The inversion `τ ↦ -1/τ` interchanges the modulus `k` and the complementary modulus `k′`. For
`τ` in the upper half-plane, with the complementary quarter period `K′ = -iτ K`, it sends the
quarter-period pair `(K, iK′)` to `(K′, iK)`: `K(-1/τ) = K′(τ)` and `K′(-1/τ) = K(τ)`. For the
Neville thetas it gives, with the nowhere vanishing factor `E(u) = exp(iu²/(πτ θ₃⁴(0|τ)))`,

  `θ_s(iu|τ) = i E(u) θ_s(u|-1/τ)`, `θ_c(iu|τ) = E(u) θ_n(u|-1/τ)`,
  `θ_d(iu|τ) = E(u) θ_d(u|-1/τ)`, `θ_n(iu|τ) = E(u) θ_c(u|-1/τ)`,

that is `θ_p(iu|τ) = E(u) μ_p θ_p′(u|-1/τ)`, where `p ↦ p′` exchanges `c` and `n` and fixes `s`
and `d`, and `μ_s = i`, `μ_c = μ_d = μ_n = 1`. So `E` cancels in every quotient:
`pq(iu|τ) = (μ_p / μ_q) p′q′(u|-1/τ)`. In particular `sn(iu|τ) = i sc(u|-1/τ)`,
`cn(iu|τ) = nc(u|-1/τ)`, `dn(iu|τ) = dc(u|-1/τ)`, and likewise for the other nine Glaisher
quotients (DLMF Table 22.6.1). In terms of the modulus this is `sn(iu, k) = i sc(u, k′)`,
`cn(iu, k) = nc(u, k′)`, `dn(iu, k) = dc(u, k′)`.

All statements hold for every `τ : ℂ` and every `u : ℂ`. At a pole of a Glaisher quotient both
sides are Lean's junk value `0`, since the poles of the two sides coincide. For `τ.im ≤ 0`
(including `τ = 0`, where `-1/τ = 0`) also `(-1/τ).im ≤ 0`, so the Neville thetas, the Glaisher
quotients and `θ₃(0|·)` vanish at `τ` and at `-1/τ`, and the factor `E(u)` is `1`.

## Main definitions

* `TauCeti.JacobiLetter.imagSwap`: the letter `p′`, exchanging `c` and `n`.
* `TauCeti.JacobiLetter.imagFactor`: the multiplier `μ_p`.

## Main results

* `TauCeti.thetaModulus_neg_inv`, `TauCeti.thetaComplModulus_neg_inv`: `k(-1/τ) = k′(τ)` and
  `k′(-1/τ) = k(τ)` (in `TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus`).
* `TauCeti.jacobiK_neg_inv`: `K(-1/τ) = -iτ K(τ)`
  (in `TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville`).
* `TauCeti.nevilleTheta_s_I_mul`, `TauCeti.nevilleTheta_c_I_mul`, `TauCeti.nevilleTheta_d_I_mul`,
  `TauCeti.nevilleTheta_n_I_mul`: the four laws for the Neville thetas, and
  `TauCeti.nevilleTheta_I_mul`: the law for an arbitrary letter.
* `TauCeti.jacobiGlaisherTau_I_mul`: the law for an arbitrary Glaisher quotient `pq`.
* `TauCeti.jacobiSnTau_I_mul`: the laws for `sn`, `cn`, `dn`.
* `TauCeti.jacobiGlaisherTau_I_mul_other_nine`: the laws for the other nine Glaisher quotients.

## Attribution

Adapted from B. Braams, `lean-DLMF` (https://github.com/bjbraams/lean-DLMF),
`DLMF/JacobiElliptic/ElementaryIdentities.lean` (`jacobiLetterTheta_neg_inv`, `jacobiPQ_I_mul`,
`jacobi_imaginary_transformation`), where the functions take a modulus in place of `τ`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §22.4, p. 505.
* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (2.6.9)–(2.6.11),
  pp. 38–39.
* NIST *Digital Library of Mathematical Functions*, Table 22.6.1.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-! ### The letters of the transformation -/

namespace JacobiLetter

/-- The letter `p′` that Jacobi's imaginary transformation attaches to `p`: it exchanges `c` and
`n` and fixes `s` and `d`. -/
def imagSwap : JacobiLetter → JacobiLetter
  | .s => .s
  | .c => .n
  | .d => .d
  | .n => .c

@[simp] theorem imagSwap_s : imagSwap .s = .s := (rfl)

@[simp] theorem imagSwap_c : imagSwap .c = .n := (rfl)

@[simp] theorem imagSwap_d : imagSwap .d = .d := (rfl)

@[simp] theorem imagSwap_n : imagSwap .n = .c := (rfl)

/-- The letter exchange of the imaginary transformation is an involution. -/
@[simp]
theorem imagSwap_imagSwap (p : JacobiLetter) : p.imagSwap.imagSwap = p := by
  cases p <;> rfl

/-- The multiplier `μ_p` of Jacobi's imaginary transformation of `θ_p`: `μ_s = i` and
`μ_c = μ_d = μ_n = 1`. -/
noncomputable def imagFactor : JacobiLetter → ℂ
  | .s => I
  | .c => 1
  | .d => 1
  | .n => 1

@[simp] theorem imagFactor_s : imagFactor .s = I := (rfl)

@[simp] theorem imagFactor_c : imagFactor .c = 1 := (rfl)

@[simp] theorem imagFactor_d : imagFactor .d = 1 := (rfl)

@[simp] theorem imagFactor_n : imagFactor .n = 1 := (rfl)

/-- The multiplier of the imaginary transformation is nonzero. -/
theorem imagFactor_ne_zero (p : JacobiLetter) : p.imagFactor ≠ 0 := by
  cases p <;> simp

end JacobiLetter

/-! ### The Neville thetas -/

/-- The Neville thetas at `-1/τ` take the junk value `0` for `τ.im ≤ 0`. -/
private theorem nevilleTheta_neg_inv_undef (p : JacobiLetter) {τ : ℂ} (hτ : τ.im ≤ 0) (u : ℂ) :
    nevilleTheta p (-1 / τ) u = 0 := by
  refine nevilleTheta_undef p (not_lt.1 fun h ↦ hτ.not_gt ?_) u
  -- the inversion is an involution, also at `τ = 0`
  simpa using im_neg_one_div_pos h

/-- The theta argument of `iu` at `τ`, multiplied by `-1/τ`, is minus the theta argument of `u`
at `-1/τ`; for `τ.im ≤ 0` both sides are `0`. -/
private theorem thetaArg_I_mul (τ u : ℂ) :
    I * u / jacobiThetaThree 0 τ ^ 2 * (-1 / τ) = -(u / jacobiThetaThree 0 (-1 / τ) ^ 2) := by
  rw [jacobiThetaThree_zero_neg_inv, mul_pow, one_div, cpow_ofNat_inv_pow]
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiThetaThree_undef 0 hτ]
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  field_simp
  simp

/-- The exponential factor of the theta inversion at the theta argument of `iu`; for `τ.im ≤ 0`
both sides are `1`. -/
private theorem cexp_thetaArg_I_mul (τ u : ℂ) :
    cexp (I * (-1 / τ) * (I * u / jacobiThetaThree 0 τ ^ 2) ^ 2 / π) =
      cexp (I * u ^ 2 / (π * τ * jacobiThetaThree 0 τ ^ 4)) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiThetaThree_undef 0 hτ]
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  congr 1
  field_simp
  simp

/-- **Jacobi's imaginary transformation of `θ_c`**:
`θ_c(iu|τ) = exp(iu²/(πτ θ₃⁴(0|τ))) θ_n(u|-1/τ)`, for every `τ` and `u`. -/
theorem nevilleTheta_c_I_mul (τ u : ℂ) : nevilleTheta .c τ (I * u) =
    cexp (I * u ^ 2 / (π * τ * jacobiThetaThree 0 τ ^ 4)) * nevilleTheta .n (-1 / τ) u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [nevilleTheta_undef _ hτ, nevilleTheta_neg_inv_undef _ hτ, mul_zero]
  have hs := neg_I_mul_cpow_half_ne_zero (τ := τ) (by rintro rfl; simp at hτ)
  have key := jacobiThetaTwo_neg_inv (I * u / jacobiThetaThree 0 τ ^ 2) τ
  rw [thetaArg_I_mul, jacobiThetaFour_neg, cexp_thetaArg_I_mul] at key
  rw [nevilleTheta_c, nevilleTheta_n, ← mul_div_assoc, ← key, jacobiThetaFour_zero_neg_inv,
    mul_div_mul_left _ _ hs]

/-- **Jacobi's imaginary transformation of `θ_d`**:
`θ_d(iu|τ) = exp(iu²/(πτ θ₃⁴(0|τ))) θ_d(u|-1/τ)`, for every `τ` and `u`. -/
theorem nevilleTheta_d_I_mul (τ u : ℂ) : nevilleTheta .d τ (I * u) =
    cexp (I * u ^ 2 / (π * τ * jacobiThetaThree 0 τ ^ 4)) * nevilleTheta .d (-1 / τ) u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [nevilleTheta_undef _ hτ, nevilleTheta_neg_inv_undef _ hτ, mul_zero]
  have hs := neg_I_mul_cpow_half_ne_zero (τ := τ) (by rintro rfl; simp at hτ)
  have key := jacobiThetaThree_neg_inv (I * u / jacobiThetaThree 0 τ ^ 2) τ
  rw [thetaArg_I_mul, jacobiThetaThree_neg, cexp_thetaArg_I_mul] at key
  rw [nevilleTheta_d, nevilleTheta_d, ← mul_div_assoc, ← key, jacobiThetaThree_zero_neg_inv,
    mul_div_mul_left _ _ hs]

/-- **Jacobi's imaginary transformation of `θ_n`**:
`θ_n(iu|τ) = exp(iu²/(πτ θ₃⁴(0|τ))) θ_c(u|-1/τ)`, for every `τ` and `u`. -/
theorem nevilleTheta_n_I_mul (τ u : ℂ) : nevilleTheta .n τ (I * u) =
    cexp (I * u ^ 2 / (π * τ * jacobiThetaThree 0 τ ^ 4)) * nevilleTheta .c (-1 / τ) u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [nevilleTheta_undef _ hτ, nevilleTheta_neg_inv_undef _ hτ, mul_zero]
  have hs := neg_I_mul_cpow_half_ne_zero (τ := τ) (by rintro rfl; simp at hτ)
  have key := jacobiThetaFour_neg_inv (I * u / jacobiThetaThree 0 τ ^ 2) τ
  rw [thetaArg_I_mul, jacobiThetaTwo_neg, cexp_thetaArg_I_mul] at key
  rw [nevilleTheta_n, nevilleTheta_c, ← mul_div_assoc, ← key, jacobiThetaTwo_zero_neg_inv,
    mul_div_mul_left _ _ hs]

/-- **Jacobi's imaginary transformation of `θ_s`**:
`θ_s(iu|τ) = exp(iu²/(πτ θ₃⁴(0|τ))) · i θ_s(u|-1/τ)`, for every `τ` and `u`. -/
theorem nevilleTheta_s_I_mul (τ u : ℂ) : nevilleTheta .s τ (I * u) =
    cexp (I * u ^ 2 / (π * τ * jacobiThetaThree 0 τ ^ 4)) * (I * nevilleTheta .s (-1 / τ) u) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [nevilleTheta_undef _ hτ, nevilleTheta_neg_inv_undef _ hτ, mul_zero, mul_zero]
  have hs := neg_I_mul_cpow_half_ne_zero (τ := τ) (by rintro rfl; simp at hτ)
  have h1 := deriv_jacobiThetaOne_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have key := jacobiThetaOne_neg_inv (I * u / jacobiThetaThree 0 τ ^ 2) τ
  rw [thetaArg_I_mul, jacobiThetaOne_neg, cexp_thetaArg_I_mul] at key
  rw [nevilleTheta_s, nevilleTheta_s]
  generalize jacobiThetaOne (u / jacobiThetaThree 0 (-1 / τ) ^ 2) (-1 / τ) = B at key ⊢
  rw [deriv_jacobiThetaOne_zero_neg_inv, jacobiThetaThree_zero_neg_inv,
    eq_div_of_mul_eq hs ((mul_comm _ _).trans key)]
  field_simp

/-- **Jacobi's imaginary transformation of `θ_p`** for an arbitrary letter `p`:
`θ_p(iu|τ) = exp(iu²/(πτ θ₃⁴(0|τ))) · μ_p θ_p′(u|-1/τ)`, for every `τ` and `u`. -/
theorem nevilleTheta_I_mul (p : JacobiLetter) (τ u : ℂ) : nevilleTheta p τ (I * u) =
    cexp (I * u ^ 2 / (π * τ * jacobiThetaThree 0 τ ^ 4)) *
      (p.imagFactor * nevilleTheta p.imagSwap (-1 / τ) u) := by
  cases p
  · exact nevilleTheta_s_I_mul τ u
  · rw [JacobiLetter.imagFactor_c, one_mul]; exact nevilleTheta_c_I_mul τ u
  · rw [JacobiLetter.imagFactor_d, one_mul]; exact nevilleTheta_d_I_mul τ u
  · rw [JacobiLetter.imagFactor_n, one_mul]; exact nevilleTheta_n_I_mul τ u

/-! ### The Glaisher quotients -/

/-- **Jacobi's imaginary transformation of `pq`** for arbitrary letters `p` and `q`:
`pq(iu|τ) = (μ_p / μ_q) p′q′(u|-1/τ)`, for every `τ` and `u`. At a pole, both sides are the junk
value `0`. -/
theorem jacobiGlaisherTau_I_mul (p q : JacobiLetter) (τ u : ℂ) :
    jacobiGlaisherTau p q τ (I * u) =
      p.imagFactor / q.imagFactor * jacobiGlaisherTau p.imagSwap q.imagSwap (-1 / τ) u := by
  rw [jacobiGlaisherTau_def, jacobiGlaisherTau_def, nevilleTheta_I_mul, nevilleTheta_I_mul,
    mul_div_mul_left _ _ (exp_ne_zero _), mul_div_mul_comm]

/-- **Jacobi's imaginary transformation** (DLMF Table 22.6.1): for every `τ` and `u`,
`sn(iu|τ) = i sc(u|-1/τ)`, `cn(iu|τ) = nc(u|-1/τ)` and `dn(iu|τ) = dc(u|-1/τ)`. At a pole, both
sides are the junk value `0`, and for `τ.im ≤ 0` all six functions are `0`. -/
theorem jacobiSnTau_I_mul (τ u : ℂ) :
    jacobiSnTau τ (I * u) = I * jacobiGlaisherTau .s .c (-1 / τ) u ∧
      jacobiCnTau τ (I * u) = jacobiGlaisherTau .n .c (-1 / τ) u ∧
      jacobiDnTau τ (I * u) = jacobiGlaisherTau .d .c (-1 / τ) u := by
  simp [jacobiGlaisherTau_I_mul]

/-- **Jacobi's imaginary transformation, the other nine quotients** (DLMF Table 22.6.1): for
every `τ` and `u`, `cd(iu|τ) = nd(u|-1/τ)`, `sd(iu|τ) = i sd(u|-1/τ)`, `nd(iu|τ) = cd(u|-1/τ)`,
`dc(iu|τ) = dn(u|-1/τ)`, `nc(iu|τ) = cn(u|-1/τ)`, `sc(iu|τ) = i sn(u|-1/τ)`,
`ns(iu|τ) = -i cs(u|-1/τ)`, `ds(iu|τ) = -i ds(u|-1/τ)` and `cs(iu|τ) = -i ns(u|-1/τ)`. At a pole,
both sides are the junk value `0`. -/
theorem jacobiGlaisherTau_I_mul_other_nine (τ u : ℂ) :
    jacobiGlaisherTau .c .d τ (I * u) = jacobiGlaisherTau .n .d (-1 / τ) u ∧
      jacobiGlaisherTau .s .d τ (I * u) = I * jacobiGlaisherTau .s .d (-1 / τ) u ∧
      jacobiGlaisherTau .n .d τ (I * u) = jacobiGlaisherTau .c .d (-1 / τ) u ∧
      jacobiGlaisherTau .d .c τ (I * u) = jacobiDnTau (-1 / τ) u ∧
      jacobiGlaisherTau .n .c τ (I * u) = jacobiCnTau (-1 / τ) u ∧
      jacobiGlaisherTau .s .c τ (I * u) = I * jacobiSnTau (-1 / τ) u ∧
      jacobiGlaisherTau .n .s τ (I * u) = -I * jacobiGlaisherTau .c .s (-1 / τ) u ∧
      jacobiGlaisherTau .d .s τ (I * u) = -I * jacobiGlaisherTau .d .s (-1 / τ) u ∧
      jacobiGlaisherTau .c .s τ (I * u) = -I * jacobiGlaisherTau .n .s (-1 / τ) u := by
  simp [jacobiGlaisherTau_I_mul]

end TauCeti
