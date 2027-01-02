/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Inversion
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# Neville's theta functions and the Jacobian elliptic functions of a complex variable

For `0 < τ.im` and `ζ = u/θ₃²(0|τ)` (that is, `ζ = πu/(2K)` with `K = (π/2) θ₃²(0|τ)`),
Neville's theta functions are (DLMF 22.2.11, Whittaker–Watson §22.11)

  `θ_s(u|τ) = θ₃²(0|τ) θ₁(ζ|τ)/θ₁′(0|τ)`, `θ_c(u|τ) = θ₂(ζ|τ)/θ₂(0|τ)`,
  `θ_d(u|τ) = θ₃(ζ|τ)/θ₃(0|τ)`, `θ_n(u|τ) = θ₄(ζ|τ)/θ₄(0|τ)`,

and the twelve Jacobian elliptic functions are Glaisher's quotients `pq(u|τ) = θ_p(u|τ)/θ_q(u|τ)`
for letters `p ≠ q` among `s, c, d, n`, among them `sn = θ_s/θ_n`, `cn = θ_c/θ_n` and
`dn = θ_d/θ_n`.
At a zero of `θ_q` the quotient takes Lean's junk value `0`. For `τ.im ≤ 0` all of them are `0`.

The normalization makes `θ_s(u) = u + O(u²)` and `θ_c(0) = θ_d(0) = θ_n(0) = 1`, so that
`sn(u|τ) = u + O(u²)`. The Neville thetas are entire, and two different ones have no common zero:
the zeros of `θ_s, θ_c, θ_d, θ_n` lie on the four disjoint translates `(Λ + ω)·θ₃²(0|τ)π` of the
lattice `Λ = ℤ + τℤ` by `ω = 0, 1/2, (1 + τ)/2, τ/2`. So each `pq` is a meromorphic function in
lowest terms, and its junk values are exactly at its poles.

## Main definitions

* `TauCeti.JacobiLetter`: the four letters `s, c, d, n` of Glaisher's notation.
* `TauCeti.nevilleTheta p τ u`: Neville's theta function `θ_p(u|τ)`.
* `TauCeti.jacobiGlaisherTau p q τ u`: the quotient `pq(u|τ) = θ_p(u|τ)/θ_q(u|τ)`, and
  `TauCeti.jacobiSnTau`, `TauCeti.jacobiCnTau`, `TauCeti.jacobiDnTau`: `sn`, `cn`, `dn`.
* `TauCeti.jacobiK τ`: the quarter period `K(τ) = (π/2) θ₃²(0|τ)`.

## Main results

* `TauCeti.jacobiK_neg_inv`: `K(-1/τ) = -iτ K(τ)`, for every `τ`; for `0 < τ.im` this is the
  complementary quarter period `K′(τ)`.
* `TauCeti.jacobiK_ne_zero`: `K(τ) ≠ 0` for `0 < τ.im`.

* `TauCeti.jacobiSnTau_jacobiThetaThree_zero_sq_mul`,
  `TauCeti.jacobiCnTau_jacobiThetaThree_zero_sq_mul`,
  `TauCeti.jacobiDnTau_jacobiThetaThree_zero_sq_mul`: `sn`, `cn`, `dn` at `θ₃²(0|τ) ζ` as
  quotients of theta functions at `ζ`.
* `TauCeti.nevilleTheta_s_neg`, `TauCeti.nevilleTheta_c_neg`, `TauCeti.nevilleTheta_d_neg`,
  `TauCeti.nevilleTheta_n_neg` give the parity of the four Neville thetas.
* `TauCeti.jacobiGlaisherTau_neg` gives the sign of each quotient under negation, and
  `TauCeti.jacobiGlaisherTau_neg_sq` shows that its square is even.
* `TauCeti.nevilleTheta_conj`, `TauCeti.jacobiGlaisherTau_conj` give the conjugation laws for
  Neville's theta functions and the elliptic functions.
* `TauCeti.nevilleTheta_zero`: `θ_s(0) = 0`, `θ_s′(0) = 1` and `θ_c(0) = θ_d(0) = θ_n(0) = 1`,
  also as the separate lemmas `TauCeti.nevilleTheta_s_zero`, `TauCeti.nevilleTheta_c_zero`,
  `TauCeti.nevilleTheta_d_zero`, `TauCeti.nevilleTheta_n_zero` and
  `TauCeti.hasDerivAt_nevilleTheta_s_zero`; hence `sn(0) = 0`, `cn(0) = dn(0) = 1`
  (`TauCeti.jacobiSnTau_zero`, `TauCeti.jacobiCnTau_zero`, `TauCeti.jacobiDnTau_zero`).
* `TauCeti.differentiable_nevilleTheta`: each `θ_p(·|τ)` is entire.
* `TauCeti.hasDerivAt_jacobiGlaisherTau`: the quotient rule for `pq(·|τ) = θ_p/θ_q`.
* `TauCeti.nevilleTheta_n_ne_zero_iff`: `θ_n(u|τ) ≠ 0 ↔ θ₄(u/θ₃²(0|τ)|τ) ≠ 0`, for every `τ`.
* `TauCeti.nevilleTheta_eq_zero_iff_zeroOffset`: the zero set of each Neville theta, using
  `TauCeti.JacobiLetter.zeroOffset` for its half-period offset;
  `TauCeti.countable_setOf_nevilleTheta_eq_zero`: it is countable.
* `TauCeti.nevilleTheta_ne_zero_of_eq_zero`: two different Neville thetas have no common zero.
* `TauCeti.meromorphic_jacobiGlaisherTau`: these two facts, and each `pq(·|τ)` is meromorphic.

## Attribution

Adapted from lean-DLMF (https://github.com/bjbraams/lean-DLMF),
`DLMF/JacobiElliptic/Basic/Definitions.lean` (`JacobiLetter`, `jacobiLetterTheta`,
`jacobiGlaisher`, `completeEllipticKOfTau`) and `DLMF/JacobiElliptic/AnalyticProperties.lean`
(`differentiableAt_jacobiLetterTheta_uncurry`, `jacobiPQ_meromorphicAt`), where the functions
take the theta argument `ζ` and a modulus in place of `u` and `τ`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §§22.11, 22.122.
* D. F. Lawden, *Elliptic Functions and Applications*, (2.1.1)–(2.1.3).
* NIST *Digital Library of Mathematical Functions*, 22.2.4–22.2.11.
-/

public section

open Complex
open scoped Real ComplexConjugate

namespace TauCeti

/-! ### Definitions -/

/-- The four letters `s, c, d, n` of Glaisher's notation for the Jacobian elliptic functions,
labelling the theta functions `θ₁, θ₂, θ₃, θ₄` and the lattice points `0, K, K + iK′, iK′`. -/
inductive JacobiLetter
  | s
  | c
  | d
  | n
  deriving DecidableEq

/-- Neville's theta function `θ_p(u|τ)` (DLMF 22.2.11): with `ζ = u/θ₃²(0|τ)`,
`θ_s(u|τ) = θ₃²(0|τ) θ₁(ζ|τ)/θ₁′(0|τ)`, `θ_c(u|τ) = θ₂(ζ|τ)/θ₂(0|τ)`,
`θ_d(u|τ) = θ₃(ζ|τ)/θ₃(0|τ)` and `θ_n(u|τ) = θ₄(ζ|τ)/θ₄(0|τ)`. It is `0` for `τ.im ≤ 0`. -/
noncomputable def nevilleTheta : JacobiLetter → ℂ → ℂ → ℂ
  | .s, τ, u => jacobiThetaThree 0 τ ^ 2 * jacobiThetaOne (u / jacobiThetaThree 0 τ ^ 2) τ /
      deriv (fun z ↦ jacobiThetaOne z τ) 0
  | .c, τ, u => jacobiThetaTwo (u / jacobiThetaThree 0 τ ^ 2) τ / jacobiThetaTwo 0 τ
  | .d, τ, u => jacobiThetaThree (u / jacobiThetaThree 0 τ ^ 2) τ / jacobiThetaThree 0 τ
  | .n, τ, u => jacobiThetaFour (u / jacobiThetaThree 0 τ ^ 2) τ / jacobiThetaFour 0 τ

/-- The Jacobian elliptic function `pq(u|τ) = θ_p(u|τ)/θ_q(u|τ)` in Glaisher's notation
(DLMF 22.2.10), with Lean's junk value `0` at the zeros of `θ_q`. -/
noncomputable def jacobiGlaisherTau (p q : JacobiLetter) (τ u : ℂ) : ℂ :=
  nevilleTheta p τ u / nevilleTheta q τ u

/-- The Jacobian elliptic function `sn(u|τ) = θ_s(u|τ)/θ_n(u|τ)`. -/
noncomputable abbrev jacobiSnTau (τ u : ℂ) : ℂ := jacobiGlaisherTau .s .n τ u

/-- The Jacobian elliptic function `cn(u|τ) = θ_c(u|τ)/θ_n(u|τ)`. -/
noncomputable abbrev jacobiCnTau (τ u : ℂ) : ℂ := jacobiGlaisherTau .c .n τ u

/-- The Jacobian elliptic function `dn(u|τ) = θ_d(u|τ)/θ_n(u|τ)`. -/
noncomputable abbrev jacobiDnTau (τ u : ℂ) : ℂ := jacobiGlaisherTau .d .n τ u

/-- The quarter period `K(τ) = (π/2) θ₃²(0|τ)` of the Jacobian elliptic functions; the other
quarter period is `iK′ = τK`. -/
noncomputable def jacobiK (τ : ℂ) : ℂ := π / 2 * jacobiThetaThree 0 τ ^ 2

/-- The defining equation of `θ_s`. -/
theorem nevilleTheta_s (τ u : ℂ) :
    nevilleTheta .s τ u = jacobiThetaThree 0 τ ^ 2 *
      jacobiThetaOne (u / jacobiThetaThree 0 τ ^ 2) τ / deriv (fun z ↦ jacobiThetaOne z τ) 0 :=
  (rfl)

/-- The defining equation of `θ_c`. -/
theorem nevilleTheta_c (τ u : ℂ) :
    nevilleTheta .c τ u = jacobiThetaTwo (u / jacobiThetaThree 0 τ ^ 2) τ / jacobiThetaTwo 0 τ :=
  (rfl)

/-- The defining equation of `θ_d`. -/
theorem nevilleTheta_d (τ u : ℂ) : nevilleTheta .d τ u =
    jacobiThetaThree (u / jacobiThetaThree 0 τ ^ 2) τ / jacobiThetaThree 0 τ :=
  (rfl)

/-- The defining equation of `θ_n`. -/
theorem nevilleTheta_n (τ u : ℂ) : nevilleTheta .n τ u =
    jacobiThetaFour (u / jacobiThetaThree 0 τ ^ 2) τ / jacobiThetaFour 0 τ :=
  (rfl)

/-- The defining equation of `pq(u|τ)`. -/
theorem jacobiGlaisherTau_def (p q : JacobiLetter) (τ u : ℂ) :
    jacobiGlaisherTau p q τ u = nevilleTheta p τ u / nevilleTheta q τ u :=
  (rfl)

/-- `pp(u|τ) = 1` away from the zeros of `θ_p`. -/
@[simp]
theorem jacobiGlaisherTau_self (p : JacobiLetter) (τ u : ℂ)
    (hp : nevilleTheta p τ u ≠ 0) : jacobiGlaisherTau p p τ u = 1 := by
  simp [jacobiGlaisherTau_def, hp]

/-- Interchanging the letters takes the reciprocal, including at zeros of either theta. -/
theorem jacobiGlaisherTau_swap (p q : JacobiLetter) (τ u : ℂ) :
    jacobiGlaisherTau p q τ u = (jacobiGlaisherTau q p τ u)⁻¹ := by
  simp [jacobiGlaisherTau_def]

/-- `pq(u|τ) · qp(u|τ) = 1` away from the zeros of both Neville thetas. -/
@[simp]
theorem jacobiGlaisherTau_mul_swap (p q : JacobiLetter) (τ u : ℂ)
    (hp : nevilleTheta p τ u ≠ 0) (hq : nevilleTheta q τ u ≠ 0) :
    jacobiGlaisherTau p q τ u * jacobiGlaisherTau q p τ u = 1 := by
  rw [jacobiGlaisherTau_def, jacobiGlaisherTau_def, div_mul_div_cancel₀ hq, div_self hp]

/-- The defining equation of `K(τ)`. -/
theorem jacobiK_def (τ : ℂ) : jacobiK τ = π / 2 * jacobiThetaThree 0 τ ^ 2 := (rfl)

/-- **The quarter period at `-1/τ`**: `K(-1/τ) = -iτ K(τ)` for every `τ`. For `τ` in the upper
half-plane, `-iτ K(τ)` is the complementary quarter period `K′(τ)` attached to `τ`, the quarter
period `K` of the complementary modulus `k′`. -/
theorem jacobiK_neg_inv (τ : ℂ) : jacobiK (-1 / τ) = -I * τ * jacobiK τ := by
  rw [jacobiK_def, jacobiK_def, jacobiThetaThree_zero_neg_inv, mul_pow, one_div, cpow_ofNat_inv_pow]
  ring

/-- The quarter period does not vanish: `K(τ) ≠ 0` for `0 < τ.im`, since `θ₃(0|τ) ≠ 0`. -/
theorem jacobiK_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiK τ ≠ 0 := by
  rw [jacobiK_def]
  exact mul_ne_zero (div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) two_ne_zero)
    (pow_ne_zero 2 (jacobiThetaThree_zero_ne_zero hτ))

/-! ### Values at the origin and holomorphy -/

/-- The Neville thetas take the junk value `0` for `τ.im ≤ 0`. -/
theorem nevilleTheta_undef (p : JacobiLetter) {τ : ℂ} (hτ : τ.im ≤ 0) (u : ℂ) :
    nevilleTheta p τ u = 0 := by
  cases p <;>
  simp [nevilleTheta_s, nevilleTheta_c, nevilleTheta_d, nevilleTheta_n, jacobiThetaOne_undef _ hτ,
    jacobiThetaTwo_undef _ hτ, jacobiThetaThree_undef _ hτ, jacobiThetaFour_undef _ hτ]

/-- `θ_s(0|τ) = 0`, for every `τ`. -/
@[simp]
theorem nevilleTheta_s_zero (τ : ℂ) : nevilleTheta .s τ 0 = 0 := by
  simp [nevilleTheta_s, jacobiThetaOne_zero]

/-- `θ_c(0|τ) = 1` for `0 < τ.im`. -/
@[simp]
theorem nevilleTheta_c_zero {τ : ℂ} (hτ : 0 < τ.im) : nevilleTheta .c τ 0 = 1 := by
  simp [nevilleTheta_c, jacobiThetaTwo_zero_ne_zero hτ]

/-- `θ_d(0|τ) = 1` for `0 < τ.im`. -/
@[simp]
theorem nevilleTheta_d_zero {τ : ℂ} (hτ : 0 < τ.im) : nevilleTheta .d τ 0 = 1 := by
  simp [nevilleTheta_d, jacobiThetaThree_zero_ne_zero hτ]

/-- `θ_n(0|τ) = 1` for `0 < τ.im`. -/
@[simp]
theorem nevilleTheta_n_zero {τ : ℂ} (hτ : 0 < τ.im) : nevilleTheta .n τ 0 = 1 := by
  simp [nevilleTheta_n, jacobiThetaFour_zero_ne_zero hτ]

/-- `sn(0|τ) = 0`, for every `τ`. -/
@[simp]
theorem jacobiSnTau_zero (τ : ℂ) : jacobiSnTau τ 0 = 0 := by
  simp [jacobiGlaisherTau_def]

/-- `cn(0|τ) = 1` for `0 < τ.im`. -/
@[simp]
theorem jacobiCnTau_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiCnTau τ 0 = 1 := by
  simp [jacobiGlaisherTau_def, hτ]

/-- `dn(0|τ) = 1` for `0 < τ.im`. -/
@[simp]
theorem jacobiDnTau_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiDnTau τ 0 = 1 := by
  simp [jacobiGlaisherTau_def, hτ]

/-! ### Parity -/

/-- `θ_s(·|τ)` is odd. -/
@[simp]
theorem nevilleTheta_s_neg (τ u : ℂ) : nevilleTheta .s τ (-u) = -nevilleTheta .s τ u := by
  rw [nevilleTheta_s, nevilleTheta_s, neg_div, jacobiThetaOne_neg, mul_neg, neg_div]

/-- `θ_c(·|τ)` is even. -/
@[simp]
theorem nevilleTheta_c_neg (τ u : ℂ) : nevilleTheta .c τ (-u) = nevilleTheta .c τ u := by
  rw [nevilleTheta_c, nevilleTheta_c, neg_div, jacobiThetaTwo_neg]

/-- `θ_d(·|τ)` is even. -/
@[simp]
theorem nevilleTheta_d_neg (τ u : ℂ) : nevilleTheta .d τ (-u) = nevilleTheta .d τ u := by
  rw [nevilleTheta_d, nevilleTheta_d, neg_div, jacobiThetaThree_neg]

/-- `θ_n(·|τ)` is even. -/
@[simp]
theorem nevilleTheta_n_neg (τ u : ℂ) : nevilleTheta .n τ (-u) = nevilleTheta .n τ u := by
  rw [nevilleTheta_n, nevilleTheta_n, neg_div, jacobiThetaFour_neg]

/-- A Glaisher quotient changes sign under negation exactly when one letter is `s`
and the other is different from `s`. -/
theorem jacobiGlaisherTau_neg (p q : JacobiLetter) (τ u : ℂ) :
    jacobiGlaisherTau p q τ (-u) =
      if p = .s ↔ q = .s then jacobiGlaisherTau p q τ u else -jacobiGlaisherTau p q τ u := by
  cases p <;> cases q <;> simp [jacobiGlaisherTau_def, neg_div, div_neg]

/-- The square of every Glaisher quotient `pq(·|τ)` is even. -/
theorem jacobiGlaisherTau_neg_sq (p q : JacobiLetter) (τ u : ℂ) :
    jacobiGlaisherTau p q τ (-u) ^ 2 = jacobiGlaisherTau p q τ u ^ 2 := by
  rw [jacobiGlaisherTau_neg]
  split <;> simp

/-- `θ_p(conj u|-conj τ) = conj (θ_p(u|τ))` for Neville's theta functions. -/
theorem nevilleTheta_conj (p : JacobiLetter) (τ u : ℂ) :
    nevilleTheta p (-conj τ) (conj u) = conj (nevilleTheta p τ u) := by
  have h2 := jacobiThetaTwo_conj 0 τ
  have h3 := jacobiThetaThree_conj 0 τ
  have h4 := jacobiThetaFour_conj 0 τ
  rw [map_zero] at h2 h3 h4
  have hu : conj u / conj (jacobiThetaThree 0 τ) ^ 2 = conj (u / jacobiThetaThree 0 τ ^ 2) := by
    simp
  cases p
  · rw [nevilleTheta_s, nevilleTheta_s, deriv_jacobiThetaOne_zero, deriv_jacobiThetaOne_zero, h2,
      h3, h4, hu, jacobiThetaOne_conj]
    simp only [map_div₀, map_mul, map_pow]
  · rw [nevilleTheta_c, nevilleTheta_c, h2, h3, hu, jacobiThetaTwo_conj, map_div₀]
  · rw [nevilleTheta_d, nevilleTheta_d, h3, hu, jacobiThetaThree_conj, map_div₀]
  · rw [nevilleTheta_n, nevilleTheta_n, h3, h4, hu, jacobiThetaFour_conj, map_div₀]

/-- `pq(conj u|-conj τ) = conj (pq(u|τ))` for the Jacobian elliptic functions. -/
theorem jacobiGlaisherTau_conj (p q : JacobiLetter) (τ u : ℂ) :
    jacobiGlaisherTau p q (-conj τ) (conj u) = conj (jacobiGlaisherTau p q τ u) := by
  rw [jacobiGlaisherTau_def, jacobiGlaisherTau_def, nevilleTheta_conj, nevilleTheta_conj, map_div₀]

/-! ### The Jacobian elliptic functions as quotients of theta functions -/

/-- `sn(θ₃²(0|τ) ζ | τ) = θ₃(0|τ)/θ₂(0|τ) · θ₁(ζ|τ)/θ₄(ζ|τ)` (DLMF 22.2.4). For `τ.im ≤ 0` both
sides are `0`. -/
theorem jacobiSnTau_jacobiThetaThree_zero_sq_mul (τ ζ : ℂ) :
    jacobiSnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
      jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ * (jacobiThetaOne ζ τ / jacobiThetaFour ζ τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, jacobiThetaFour_undef _ hτ]
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  simp only [jacobiGlaisherTau_def, nevilleTheta_s, nevilleTheta_n]
  rw [mul_div_cancel_left₀ ζ (pow_ne_zero 2 h3), deriv_jacobiThetaOne_zero]
  field_simp

/-- `cn(θ₃²(0|τ) ζ | τ) = θ₄(0|τ)/θ₂(0|τ) · θ₂(ζ|τ)/θ₄(ζ|τ)` (DLMF 22.2.5). For `τ.im ≤ 0` both
sides are `0`. -/
theorem jacobiCnTau_jacobiThetaThree_zero_sq_mul (τ ζ : ℂ) :
    jacobiCnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
      jacobiThetaFour 0 τ / jacobiThetaTwo 0 τ * (jacobiThetaTwo ζ τ / jacobiThetaFour ζ τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, jacobiThetaFour_undef _ hτ]
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  simp only [jacobiGlaisherTau_def, nevilleTheta_c, nevilleTheta_n]
  rw [mul_div_cancel_left₀ ζ (pow_ne_zero 2 h3)]
  field_simp

/-- `dn(θ₃²(0|τ) ζ | τ) = θ₄(0|τ)/θ₃(0|τ) · θ₃(ζ|τ)/θ₄(ζ|τ)` (DLMF 22.2.6). For `τ.im ≤ 0` both
sides are `0`. -/
theorem jacobiDnTau_jacobiThetaThree_zero_sq_mul (τ ζ : ℂ) :
    jacobiDnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
      jacobiThetaFour 0 τ / jacobiThetaThree 0 τ *
        (jacobiThetaThree ζ τ / jacobiThetaFour ζ τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, jacobiThetaFour_undef _ hτ]
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  simp only [jacobiGlaisherTau_def, nevilleTheta_d, nevilleTheta_n]
  rw [mul_div_cancel_left₀ ζ (pow_ne_zero 2 h3)]
  field_simp

/-- `θ_s′(0|τ) = 1` for `0 < τ.im`, so that `θ_s(u|τ) = u + O(u²)`. -/
theorem hasDerivAt_nevilleTheta_s_zero {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (nevilleTheta .s τ) 1 0 := by
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h1 := deriv_jacobiThetaOne_zero_ne_zero hτ
  -- the chain rule through `ζ = u/θ₃²(0|τ)`
  have hζ : HasDerivAt (fun u : ℂ ↦ u / jacobiThetaThree 0 τ ^ 2)
      (1 / jacobiThetaThree 0 τ ^ 2) 0 := (hasDerivAt_id 0).div_const _
  have hθ : HasDerivAt (fun z ↦ jacobiThetaOne z τ) (deriv (fun z ↦ jacobiThetaOne z τ) 0)
      (0 / jacobiThetaThree 0 τ ^ 2) := by
    rw [zero_div]
    exact (differentiable_jacobiThetaOne hτ 0).hasDerivAt
  have h := ((hθ.comp 0 hζ).const_mul (jacobiThetaThree 0 τ ^ 2)).div_const
    (deriv (fun z ↦ jacobiThetaOne z τ) 0)
  convert h using 1
  · exact funext (nevilleTheta_s τ)
  · field_simp

/-- The normalization of the Neville thetas (DLMF 22.2.4–22.2.9): `θ_s(0|τ) = 0` with
`θ_s′(0|τ) = 1`, and `θ_c(0|τ) = θ_d(0|τ) = θ_n(0|τ) = 1`, so that `sn(u|τ) = u + O(u²)`. -/
theorem nevilleTheta_zero {τ : ℂ} (hτ : 0 < τ.im) :
    nevilleTheta .s τ 0 = 0 ∧ HasDerivAt (nevilleTheta .s τ) 1 0 ∧
      nevilleTheta .c τ 0 = 1 ∧ nevilleTheta .d τ 0 = 1 ∧ nevilleTheta .n τ 0 = 1 :=
  ⟨nevilleTheta_s_zero τ, hasDerivAt_nevilleTheta_s_zero hτ, nevilleTheta_c_zero hτ,
    nevilleTheta_d_zero hτ, nevilleTheta_n_zero hτ⟩

/-- **Neville's thetas are entire**: each `θ_p(·|τ)` is differentiable on `ℂ` (for
`τ.im ≤ 0` it is the constant `0`). -/
theorem differentiable_nevilleTheta (p : JacobiLetter) (τ : ℂ) :
    Differentiable ℂ (nevilleTheta p τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp only [funext (nevilleTheta_undef p hτ)]
    exact differentiable_const 0
  have hζ : Differentiable ℂ fun u : ℂ ↦ u / jacobiThetaThree 0 τ ^ 2 :=
    differentiable_id.div_const _
  cases p
  · simp only [funext (nevilleTheta_s τ)]
    exact (((differentiable_jacobiThetaOne hτ).comp hζ).const_mul _).div_const _
  · simp only [funext (nevilleTheta_c τ)]
    exact ((differentiable_jacobiThetaTwo hτ).comp hζ).div_const _
  · simp only [funext (nevilleTheta_d τ)]
    exact ((differentiable_jacobiThetaThree hτ).comp hζ).div_const _
  · simp only [funext (nevilleTheta_n τ)]
    exact ((differentiable_jacobiThetaFour hτ).comp hζ).div_const _

/-- The quotient rule for `pq(·|τ) = θ_p/θ_q` at a point where `θ_q` does not vanish. -/
theorem hasDerivAt_jacobiGlaisherTau (p q : JacobiLetter) {τ u : ℂ}
    (hu : nevilleTheta q τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau p q τ)
      ((deriv (nevilleTheta p τ) u * nevilleTheta q τ u -
        nevilleTheta p τ u * deriv (nevilleTheta q τ) u) / nevilleTheta q τ u ^ 2) u := by
  rw [funext (jacobiGlaisherTau_def p q τ)]
  exact (differentiable_nevilleTheta p τ u).hasDerivAt.div
    (differentiable_nevilleTheta q τ u).hasDerivAt hu

/-! ### Zeros -/

namespace JacobiLetter

/-- The half-period `ω_p = a + bτ` with `(a, b)` returned here, such that the zeros of `θ_p` in
the theta argument `ζ` are the points `(Λ + ω_p)π`, `Λ = ℤ + τℤ`. -/
noncomputable def zeroOffset : JacobiLetter → ℝ × ℝ
  | .s => (0, 0)
  | .c => (1 / 2, 0)
  | .d => (1 / 2, 1 / 2)
  | .n => (0, 1 / 2)

/-- The zero offset of `θ_s` is `0`. -/
@[simp]
theorem zeroOffset_s : zeroOffset .s = (0, 0) := (rfl)

/-- The zero offset of `θ_c` is `1/2`. -/
@[simp]
theorem zeroOffset_c : zeroOffset .c = (1 / 2, 0) := (rfl)

/-- The zero offset of `θ_d` is `(1 + τ)/2`. -/
@[simp]
theorem zeroOffset_d : zeroOffset .d = (1 / 2, 1 / 2) := (rfl)

/-- The zero offset of `θ_n` is `τ/2`. -/
@[simp]
theorem zeroOffset_n : zeroOffset .n = (0, 1 / 2) := (rfl)

end JacobiLetter

/-- `θ_n(u|τ) ≠ 0` if and only if `θ₄(u/θ₃²(0|τ)|τ) ≠ 0`, for all `τ` and `u`. -/
theorem nevilleTheta_n_ne_zero_iff (τ u : ℂ) :
    nevilleTheta .n τ u ≠ 0 ↔ jacobiThetaFour (u / jacobiThetaThree 0 τ ^ 2) τ ≠ 0 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ, jacobiThetaFour_undef _ hτ]
  rw [nevilleTheta_n, div_ne_zero_iff, and_iff_left (jacobiThetaFour_zero_ne_zero hτ)]

/-- The zeros of the Neville thetas: `θ_p(u|τ) = 0` exactly when `u/θ₃²(0|τ)` is
`(m + a + (n + b)τ)π` with `(a, b) = JacobiLetter.zeroOffset p` and `m, n ∈ ℤ`. -/
theorem nevilleTheta_eq_zero_iff_zeroOffset {τ : ℂ} (hτ : 0 < τ.im) (p : JacobiLetter)
    (u : ℂ) : nevilleTheta p τ u = 0 ↔ ∃ m n : ℤ, u / jacobiThetaThree 0 τ ^ 2 =
      (((m + p.zeroOffset.1 : ℝ) : ℂ) + ((n + p.zeroOffset.2 : ℝ) : ℂ) * τ) * π := by
  cases p
  · simp [nevilleTheta_s, JacobiLetter.zeroOffset, jacobiThetaThree_zero_ne_zero hτ,
      deriv_jacobiThetaOne_zero_ne_zero hτ, jacobiThetaOne_eq_zero_iff hτ]
  · simp [nevilleTheta_c, JacobiLetter.zeroOffset, jacobiThetaTwo_zero_ne_zero hτ,
      jacobiThetaTwo_eq_zero_iff hτ]
  · simp [nevilleTheta_d, JacobiLetter.zeroOffset, jacobiThetaThree_zero_ne_zero hτ,
      jacobiThetaThree_eq_zero_iff hτ]
  · simp [nevilleTheta_n, JacobiLetter.zeroOffset, jacobiThetaFour_zero_ne_zero hτ,
      jacobiThetaFour_eq_zero_iff hτ]

/-- For `0 < τ.im`, each Neville theta has only countably many zeros. -/
theorem countable_setOf_nevilleTheta_eq_zero {τ : ℂ} (hτ : 0 < τ.im) (p : JacobiLetter) :
    {u | nevilleTheta p τ u = 0}.Countable := by
  refine (Set.countable_range fun mn : ℤ × ℤ ↦ jacobiThetaThree 0 τ ^ 2 *
    ((((mn.1 + p.zeroOffset.1 : ℝ) : ℂ) + ((mn.2 + p.zeroOffset.2 : ℝ) : ℂ) * τ) * π)).mono
    fun u hu ↦ ?_
  obtain ⟨m, n, h⟩ := (nevilleTheta_eq_zero_iff_zeroOffset hτ p u).1 hu
  refine ⟨(m, n), ?_⟩
  dsimp only
  rw [← h, mul_div_cancel₀ _ (pow_ne_zero 2 (jacobiThetaThree_zero_ne_zero hτ))]

/-- **Two different Neville thetas have no common zero**: the zeros of `θ_s, θ_c, θ_d, θ_n` are
the four disjoint translates of the lattice `2Kℤ + 2iK′ℤ` by `0, K, K + iK′, iK′`. -/
theorem nevilleTheta_ne_zero_of_eq_zero {τ : ℂ} (hτ : 0 < τ.im) {p q : JacobiLetter}
    (hpq : p ≠ q) {u : ℂ} (hp : nevilleTheta p τ u = 0) : nevilleTheta q τ u ≠ 0 := by
  intro hq
  obtain ⟨m, n, hmn⟩ := (nevilleTheta_eq_zero_iff_zeroOffset hτ p u).1 hp
  obtain ⟨m', n', hmn'⟩ := (nevilleTheta_eq_zero_iff_zeroOffset hτ q u).1 hq
  -- `1` and `τ` are linearly independent over `ℝ`
  have key : ∀ a b c d : ℝ, ((a : ℂ) + b * τ) * π = (c + d * τ) * π → a = c ∧ b = d := by
    intro a b c d h
    have h' := mul_right_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) h
    have him := congrArg im h'
    have hre := congrArg re h'
    simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add, add_re,
      mul_re, sub_zero] at him hre
    obtain rfl := mul_right_cancel₀ hτ.ne' him
    exact ⟨by linarith, rfl⟩
  obtain ⟨h1, h2⟩ := key _ _ _ _ (hmn.symm.trans hmn')
  have half : ∀ k l : ℤ, (k : ℝ) + 1 / 2 ≠ l := by
    intro k l h
    have : ((2 * (l - k) : ℤ) : ℝ) = 1 := by push_cast; linarith
    have : 2 * (l - k) = 1 := by exact_mod_cast this
    omega
  cases p <;> cases q <;> simp only [JacobiLetter.zeroOffset, add_zero] at h1 h2 <;>
    first
    | exact hpq rfl
    | exact half _ _ h1 | exact half _ _ h1.symm | exact half _ _ h2 | exact half _ _ h2.symm

/-- Each Glaisher quotient is meromorphic on `ℂ`, for every `τ`. -/
theorem meromorphic_jacobiGlaisherTau_of_any (p q : JacobiLetter) (τ : ℂ) :
    Meromorphic (jacobiGlaisherTau p q τ) := by
  rw [funext (jacobiGlaisherTau_def p q τ)]
  exact fun u ↦ ((differentiable_nevilleTheta p τ).analyticAt u).meromorphicAt.div
    ((differentiable_nevilleTheta q τ).analyticAt u).meromorphicAt

/-- **The Jacobian elliptic functions are meromorphic**: for `0 < τ.im`, each Neville theta
`θ_p(·|τ)` is entire, two different Neville thetas have no common zero, and each quotient
`pq(·|τ)` is meromorphic on `ℂ`. -/
theorem meromorphic_jacobiGlaisherTau {τ : ℂ} (hτ : 0 < τ.im) (p q : JacobiLetter) :
    Differentiable ℂ (nevilleTheta p τ) ∧
      (p ≠ q → ∀ u, nevilleTheta p τ u = 0 → nevilleTheta q τ u ≠ 0) ∧
      Meromorphic (jacobiGlaisherTau p q τ) :=
  ⟨differentiable_nevilleTheta p τ, fun hpq _ ↦ nevilleTheta_ne_zero_of_eq_zero hτ hpq,
    meromorphic_jacobiGlaisherTau_of_any p q τ⟩

end TauCeti
